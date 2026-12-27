import Challenge
set_option linter.all false

/-! # The gain function: estimates (3) and (4) of the paper, and the loss bound -/

open Filter Topology Set

noncomputable section

namespace C01

lemma gainExponent_coe (p : ℕ) : gainExponent (p : ℕ∞) = (2 : ℝ) ^ (-(p : ℝ) - 2) := rfl

@[simp] lemma gainExponent_top : gainExponent ⊤ = 0 := rfl

lemma gainExponent_nonneg (p : ℕ∞) : 0 ≤ gainExponent p := by
  induction p using ENat.recTopCoe with
  | top => simp
  | coe p => rw [gainExponent_coe]; positivity

lemma gainExponent_succ_le {p r : ℕ∞} (h : p + 1 ≤ r) : 2 * gainExponent r ≤ gainExponent p := by
  induction r using ENat.recTopCoe with
  | top => simpa using gainExponent_nonneg p
  | coe r =>
    induction p using ENat.recTopCoe with
    | top => simp at h
    | coe p =>
      have h' : p + 1 ≤ r := by exact_mod_cast h
      rw [gainExponent_coe, gainExponent_coe]
      calc (2 : ℝ) * 2 ^ (-(r : ℝ) - 2) = 2 ^ (1 + (-(r : ℝ) - 2)) := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]
        _ ≤ _ := by
            apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
            have : ((p + 1 : ℕ) : ℝ) ≤ r := by exact_mod_cast h'
            push_cast at this; linarith

lemma gainExponent_le {p : ℕ∞} (hp : 1 ≤ p) : gainExponent p ≤ 1 / 8 := by
  induction p using ENat.recTopCoe with
  | top => simp
  | coe p =>
    have h' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    rw [gainExponent_coe]
    calc (2 : ℝ) ^ (-(p : ℝ) - 2) ≤ 2 ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 8 := by rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num

lemma continuous_gainExponent : Continuous gainExponent := by
  rw [continuous_iff_continuousAt]
  intro p
  induction p using ENat.recTopCoe with
  | coe p =>
    have : 𝓝 (p : ℕ∞) = pure (p : ℕ∞) := by simpa using ENat.nhds_natCast p
    rw [ContinuousAt, this]; exact tendsto_pure_nhds _ _
  | top =>
    rw [ContinuousAt, gainExponent_top, Metric.tendsto_nhds]
    intro ε hε
    have h1 : Tendsto (fun p : ℕ => (2 : ℝ) ^ (-(p : ℝ) - 2)) atTop (𝓝 0) := by
      have : Tendsto (fun p : ℕ => ((1 / 2 : ℝ)) ^ p * (1 / 4)) atTop (𝓝 (0 * (1 / 4))) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const _
      rw [zero_mul] at this
      refine this.congr fun p => ?_
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [show (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 by
        rw [show (-2 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; norm_num]
      simp
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 h1) ε hε
    filter_upwards [Ioi_mem_nhds (ENat.coe_lt_top N)] with p hp
    induction p using ENat.recTopCoe with
    | top => simpa using hε
    | coe p => exact hN p (by exact_mod_cast (le_of_lt (mem_Ioi.1 hp)))

lemma one_le_gain (p : ℕ∞) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ gain p n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact le_min (Real.one_le_rpow h1 (gainExponent_nonneg p)) (by linarith [Real.log_nonneg h1])

lemma gain_pos (p : ℕ∞) {n : ℕ} (hn : 1 ≤ n) : 0 < gain p n := one_pos.trans_le (one_le_gain p hn)

@[simp] lemma gain_one (p : ℕ∞) : gain p 1 = 1 := by simp [gain]

@[simp] lemma slotWeight_one (p : ℕ∞) : slotWeight p 1 = 1 := by simp [slotWeight]

lemma slotWeight_nonneg (p : ℕ∞) (n : ℕ) : 0 ≤ slotWeight p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [slotWeight]
  · exact div_nonneg (gain_pos p hn).le (by positivity)

lemma slotWeight_pos (p : ℕ∞) {n : ℕ} (hn : 1 ≤ n) : 0 < slotWeight p n :=
  div_pos (gain_pos p hn) (by exact_mod_cast hn)

lemma gain_mono (p : ℕ∞) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : gain p m ≤ gain p n := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  exact min_le_min (Real.rpow_le_rpow (by linarith) h2 (gainExponent_nonneg p))
    (by linarith [Real.log_le_log (by linarith) h2])

/-- The upper bound in (3). -/
lemma gain_div_le (p : ℕ∞) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    gain p n ≤ ((n : ℝ) / m) ^ gainExponent p * gain p m := by
  have h1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ n := by exact_mod_cast hmn
  set b := gainExponent p
  have hb : 0 ≤ b := gainExponent_nonneg p
  have hm0 : (0 : ℝ) < m := by linarith
  have hn0 : (0 : ℝ) < n := by linarith
  have hr : 0 ≤ ((n : ℝ) / m) ^ b := by positivity
  rcases hm.eq_or_lt with rfl | hm1
  · rw [gain_one, Nat.cast_one, div_one, mul_one]; exact min_le_left _ _
  rcases min_choice ((m : ℝ) ^ b) (1 + Real.log m) with h | h
  · rw [show gain p m = (m : ℝ) ^ b from h, ← Real.mul_rpow (by positivity) hm0.le,
      div_mul_cancel₀ _ hm0.ne']
    exact min_le_left _ _
  · rw [show gain p m = 1 + Real.log m from h]
    refine (min_le_right _ _).trans ?_
    set x := Real.log m
    set y := Real.log n
    have hx : 0 ≤ x := Real.log_nonneg h1
    have hxy : x ≤ y := Real.log_le_log hm0 h2
    have h3 : 1 + x ≤ Real.exp (b * x) := by
      have := min_eq_right_iff.1 h
      rwa [Real.rpow_def_of_pos hm0, mul_comm] at this
    have h4 : 1 ≤ b * (1 + x) := by
      have h0 : 0 < x := Real.log_pos (by exact_mod_cast hm1)
      have h7 : (1 + x) * (1 - b * x) ≤ 1 := by
        have h8 := Real.add_one_le_exp (-(b * x))
        calc (1 + x) * (1 - b * x) ≤ Real.exp (b * x) * Real.exp (-(b * x)) :=
              (mul_le_mul_of_nonneg_left (by linarith) (by linarith)).trans
                (mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le)
          _ = 1 := by rw [← Real.exp_add]; simp
      by_contra hc
      push Not at hc
      nlinarith
    have h5 : ((n : ℝ) / m) ^ b = Real.exp (b * (y - x)) := by
      rw [Real.rpow_def_of_pos (by positivity), Real.log_div hn0.ne' hm0.ne', mul_comm]
    rw [h5]
    have h6 : 1 + b * (y - x) ≤ Real.exp (b * (y - x)) := by
      linarith [Real.add_one_le_exp (b * (y - x))]
    nlinarith [mul_le_mul_of_nonneg_right h6 (by linarith : 0 ≤ 1 + x)]

/-- Estimate (4). -/
lemma slotWeight_le {p : ℕ∞} (hp : 1 ≤ p) {n : ℕ} (hn : 2 ≤ n) : slotWeight p n ≤ 5 / 8 := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have h1 : gain p n ≤ (n : ℝ) ^ (1 / 8 : ℝ) := (min_le_left _ _).trans
    (Real.rpow_le_rpow_of_exponent_le (by linarith) (gainExponent_le hp))
  have h3 : slotWeight p n ≤ (n : ℝ) ^ (-(7 / 8) : ℝ) := by
    rw [slotWeight, div_le_iff₀ hn0]
    refine h1.trans (le_of_eq ?_)
    nth_rewrite 3 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_add hn0]; norm_num
  refine h3.trans ((Real.rpow_le_rpow_of_nonpos (by norm_num) h2 (by norm_num)).trans ?_)
  have h4 : ((2 : ℝ) ^ (-(7 / 8) : ℝ)) ^ 8 = (1 / 2) ^ 7 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num [Real.rpow_neg]
  refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) (by norm_num) ?_
  rw [h4]; norm_num

lemma log_three_lt : Real.log 3 < 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have := Real.exp_one_gt_d9
  calc (3 : ℝ) < 2 * 2 := by norm_num
    _ ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num

lemma loss_nonneg (p : ℕ∞) {n : ℕ} (hn : 2 ≤ n) : 0 ≤ loss p n := by
  have hm : 1 ≤ n / 2 := by omega
  rw [loss, sub_nonneg, div_le_one (gain_pos p (by omega))]
  exact gain_mono p hm (Nat.div_le_self _ _)

/-- `d_p(n) ≤ b_p log 3 ≤ 2 b_p`. -/
lemma loss_le (p : ℕ∞) {n : ℕ} (hn : 2 ≤ n) : loss p n ≤ 2 * gainExponent p := by
  have hm : 1 ≤ n / 2 := by omega
  have hm0 : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hm
  have hb := gainExponent_nonneg p
  have h1 : gain p n ≤ (3 : ℝ) ^ gainExponent p * gain p (n / 2) := by
    refine (gain_div_le p hm (Nat.div_le_self _ _)).trans
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) ?_ hb) (gain_pos p hm).le)
    rw [div_le_iff₀ hm0]
    have : n ≤ 3 * (n / 2) := by omega
    exact_mod_cast this
  have h2 : (0 : ℝ) < 3 ^ gainExponent p := by positivity
  have h3 : ((3 : ℝ) ^ gainExponent p)⁻¹ ≤ gain p (n / 2) / gain p n := by
    rw [inv_le_iff_one_le_mul₀ h2, div_mul_eq_mul_div, le_div_iff₀ (gain_pos p (by omega)), one_mul,
      mul_comm]
    exact h1
  have h4 : 1 - Real.log 3 * gainExponent p ≤ ((3 : ℝ) ^ gainExponent p)⁻¹ := by
    rw [Real.rpow_def_of_pos (by norm_num), ← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(Real.log 3 * gainExponent p))]
  rw [loss]
  nlinarith [log_three_lt]

lemma continuous_gain (n : ℕ) (hn : 1 ≤ n) : Continuous fun p => gain p n := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  exact ((Real.continuous_const_rpow hn0).comp continuous_gainExponent).min continuous_const

lemma continuous_slotWeight (n : ℕ) : Continuous fun p => slotWeight p n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [slotWeight, Nat.cast_zero, div_zero]; exact continuous_const
  · exact (continuous_gain n hn).div_const _

lemma continuous_loss {n : ℕ} (hn : 2 ≤ n) : Continuous fun p => loss p n :=
  continuous_const.sub ((continuous_gain _ (by omega)).div (continuous_gain n (by omega))
    fun p => (gain_pos p (by omega)).ne')

/-! ### Uniform subsets -/

section choose
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

lemma sum_powersetCard_sum {n m : ℕ} (hn : 1 ≤ n) (f : Fin n → V) :
    ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), ∑ j ∈ S, f j =
      ((n.choose m : ℝ) * (m / n)) • ∑ j, f j := by
  have hc : ∀ j : Fin n, (((Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter
      (j ∈ ·)).card : ℝ) = n.choose m - (n - 1).choose m := by
    intro j
    have h1 := Finset.card_filter_add_card_filter_not
      (s := Finset.powersetCard m (Finset.univ : Finset (Fin n))) (j ∈ ·)
    have h2 : (Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter (j ∉ ·) =
        Finset.powersetCard m (Finset.univ.erase j) := by
      ext S; simp [Finset.mem_powersetCard, Finset.subset_erase, and_comm]
    rw [h2, Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_erase_of_mem (by simp)] at h1
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    have h3 : ((((Finset.powersetCard m (Finset.univ : Finset (Fin n))).filter (j ∈ ·)).card
      + (n - 1).choose m : ℕ) : ℝ) = n.choose m := by exact_mod_cast h1
    push_cast at h3; linarith
  have key : ∀ g : Fin n → V, ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), ∑ j ∈ S, g j =
      ((n.choose m : ℝ) - (n - 1).choose m) • ∑ j, g j := by
    intro g
    rw [Finset.smul_sum]
    calc _ = ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), ∑ j, if j ∈ S then g j else 0 := by
          refine Finset.sum_congr rfl fun S _ => ?_
          rw [← Finset.sum_filter]; congr 1; ext; simp
      _ = _ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, ← hc j, Nat.cast_smul_eq_nsmul]
  have h5 : ((n.choose m : ℝ) - (n - 1).choose m) = (n.choose m : ℝ) * (m / n) := by
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have h6 : (n : ℝ) * ((n - 1).choose m) = (n - m) * n.choose m := by
      rcases le_or_gt m n with h | h
      · have := Nat.choose_mul_succ_eq (n - 1) m
        rw [Nat.sub_add_cancel hn] at this
        have h7 : ((((n - 1).choose m * n : ℕ)) : ℝ) = ((n.choose m * (n - m) : ℕ) : ℝ) := by
          exact_mod_cast this
        push_cast [Nat.cast_sub h] at h7; linarith
      · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (by omega)]; simp
    field_simp
    linarith
  rw [key, h5]

lemma sum_orderEmb_sum {n m : ℕ} (hn : 1 ≤ n) (f : Fin n → V) :
    ∑ e : Fin m ↪o Fin n, ∑ k, f (e k) = ((Fintype.card (Fin m ↪o Fin n) : ℝ) * (m / n)) • ∑ j, f j := by
  have h1 : ∀ g : Finset (Fin n) → V, ∑ e : Fin m ↪o Fin n, g (Finset.univ.map e.toEmbedding) =
      ∑ S ∈ Finset.powersetCard m (Finset.univ : Finset (Fin n)), g S := by
    intro g
    refine Finset.sum_bij' (fun e _ => Finset.univ.map e.toEmbedding)
      (fun S hS => S.orderEmbOfFin (Finset.mem_powersetCard.1 hS).2) ?_ ?_ ?_ ?_ ?_
    · intro e _; simp [Finset.mem_powersetCard]
    · intro S _; simp
    · intro e _
      exact (Finset.orderEmbOfFin_unique' _ fun x => by simp).symm
    · intro S hS; exact Finset.map_orderEmbOfFin_univ _ _
    · intro e _; rfl
  have h2 : Fintype.card (Fin m ↪o Fin n) = n.choose m := by
    have := Finset.card_powersetCard m (Finset.univ : Finset (Fin n))
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [← this, ← Finset.card_univ]
    refine Finset.card_bij' (fun e _ => Finset.univ.map e.toEmbedding)
      (fun S hS => S.orderEmbOfFin (Finset.mem_powersetCard.1 hS).2) ?_ ?_ ?_ ?_
    · intro e _; simp [Finset.mem_powersetCard]
    · intro S _; simp
    · intro e _
      exact (Finset.orderEmbOfFin_unique' _ fun x => by simp).symm
    · intro S hS; exact Finset.map_orderEmbOfFin_univ _ _
  rw [h2, ← sum_powersetCard_sum hn, ← h1]
  refine Finset.sum_congr rfl fun e _ => by rw [Finset.sum_map]; rfl

end choose

end C01
