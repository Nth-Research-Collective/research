import SoftValues

/-! Totals over all sectors of the two-copy traces in the quadratic form. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone SecondVar Pairing

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {a : X → X → ℝ} {β : ℝ}

/-! ### Product kernels -/

theorem mat_ten (S T : Op1 X) (M : ℕ) :
    mat hard M M (ten S T) = block₂ (ker2 (word hard S) (word hard T)) M := by
  ext p q
  exact ent_ten S T _ _

variable (w U v β) in
def e2 (hard : X → Bool) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  NormedSpace.exp (A2 w U v β hard M)

theorem e2_entry (M : ℕ) (p q : Sector₂ hard M) : e2 w U v β hard M p q =
    lift (eK w U v β hard) p.1.1 q.1.1 * lift (eK w U v β hard) p.1.2 q.1.2 := by
  rw [e2, ← block₂_T0, exp_double (np_T0 w U v β)]
  rfl

theorem trace_e2_hasSum (h : Sys w U β) {S T : Config hard → Config hard → ℂ} (hS : Mild S)
    (hT : Mild T) : HasSum (fun M => trace (e2 w U v β hard M * block₂ (ker2 S T) M))
      (tt w U v β S * tt w U v β T) :=
  trace_product_hasSum (light_exp h) (light_exp h) hS hT e2_entry

theorem pair_hasSum (h : Sys w U β) {S T : Config hard → Config hard → ℂ} (hS : Mild S)
    (hT : Mild T) :
    HasSum (fun M => pair (A2 w U v β hard M) (curA w a hard M) (block₂ (ker2 S T) M))
      (kt w U v a β S * tt w U v β T + tt w U v β S * kt w U v a β T) := by
  let E₁ (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ := fun p q =>
    lift (kK w U v a β hard) p.1.1 q.1.1 * lift (eK w U v β hard) p.1.2 q.1.2
  let E₂ (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ := fun p q =>
    lift (eK w U v β hard) p.1.1 q.1.1 * lift (kK w U v a β hard) p.1.2 q.1.2
  have h₁ := trace_product_hasSum (light_kernel h) (light_exp h) hS hT (E := E₁) fun _ _ _ => rfl
  have h₂ := trace_product_hasSum (light_exp h) (light_kernel h) hS hT (E := E₂) fun _ _ _ => rfl
  refine (h₁.add h₂).congr_fun fun M => ?_
  rw [← trace_add, ← Matrix.add_mul, pair, ← block₂_T0, ← block₂_J0]
  congr 2
  ext p q
  exact kernel_double (np_T0 w U v β) (np_J0 w a) M p q

/-! ### The exchange bilinear -/

theorem E2_sh (x y : X) : Sh hard (E2 hard x y) 0 0 :=
  ((Sh1.rai x).ten (Sh1.low y)).cancel.add ((Sh1.low y).ten (Sh1.rai x)).cancel

/-- A family of functionals that factors on product operators also gives the exchange terms. -/
theorem exchange_hasSum (G : (M : ℕ) → Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ)
    (Φ : Op1 X → Op1 X → ℂ)
    (hΦ : ∀ S T, Mild (word hard S) → Mild (word hard T) →
      HasSum (fun M => trace (G M * mat hard M M (ten S T))) (Φ S T)) (u x y : X) :
    HasSum (fun M => trace (G M * ((1 / 2 : ℂ) •
        antiComm (mat hard M M (E2 hard u u)) (mat hard M M (E2 hard x y)))))
      (1 / 2 * ((Φ (rai hard u * rai hard x) (low hard u * low hard y) +
          Φ (rai hard u * low hard y) (low hard u * rai hard x) +
          (Φ (low hard u * rai hard x) (rai hard u * low hard y) +
          Φ (low hard u * low hard y) (rai hard u * rai hard x))) +
        (Φ (rai hard x * rai hard u) (low hard y * low hard u) +
          Φ (rai hard x * low hard u) (low hard y * rai hard u) +
          (Φ (low hard y * rai hard u) (rai hard x * low hard u) +
          Φ (low hard y * low hard u) (rai hard x * rai hard u))))) := by
  have rr (x y : X) := (mild_words (hard := hard) x y).2.2.1
  have ll (x y : X) := (mild_words (hard := hard) x y).2.2.2
  have rl (x y : X) := (mild_words (hard := hard) x y).1
  have lr (x y : X) := (mild_words (hard := hard) x y).2.1
  have hs := ((((hΦ _ _ (rr u x) (ll u y)).add (hΦ _ _ (rl u y) (lr u x))).add
    ((hΦ _ _ (lr u x) (rl u y)).add (hΦ _ _ (ll u y) (rr u x)))).add
    (((hΦ _ _ (rr x u) (ll y u)).add (hΦ _ _ (rl x u) (lr y u))).add
    ((hΦ _ _ (lr y u) (rl x u)).add (hΦ _ _ (ll y u) (rr x u))))).mul_left (1 / 2 : ℂ)
  refine hs.congr_fun fun M => ?_
  rw [antiComm, mat_mul _ (E2_sh x y) (M := M) (by omega), mat_mul _ (E2_sh u u) (M := M) (by omega),
    ← mat_add, Matrix.mul_smul, trace_smul, smul_eq_mul]
  congr 1
  simp only [E2, mul_add, add_mul, ten_mul, mat_add, Matrix.mul_add, trace_add]
  ring

theorem shift_words (x y : X) :
    (∀ p q, word hard (rai hard x * rai hard y) p q ≠ 0 → number p ≠ number q) ∧
    (∀ p q, word hard (low hard x * low hard y) p q ≠ 0 → number p ≠ number q) := by
  constructor <;> intro p q h
  · have := ((Sh1.rai x).mul (Sh1.rai y) p.1 q.1 q.2 h).2
    change num p.1 ≠ num q.1
    omega
  · have := ((Sh1.low x).mul (Sh1.low y) p.1 q.1 q.2 h).2
    change num p.1 ≠ num q.1
    omega

theorem tt_shift (x y : X) : tt w U v β (word hard (rai hard x * rai hard y)) = 0 ∧
    tt w U v β (word hard (low hard x * low hard y)) = 0 :=
  ⟨wt_shift_zero _ (shift_words x y).1, wt_shift_zero _ (shift_words x y).2⟩

theorem kt_shift (x y : X) : kt w U v a β (word hard (rai hard x * rai hard y)) = 0 ∧
    kt w U v a β (word hard (low hard x * low hard y)) = 0 :=
  ⟨wt_shift_zero _ (shift_words x y).1, wt_shift_zero _ (shift_words x y).2⟩

/-- Expectation of the exchange term. -/
theorem value_hasSum (h : Sys w U β) {x y : X} (hxy : x ≠ y) (u : X) :
    HasSum (fun M => trace (e2 w U v β hard M * ((1 / 2 : ℂ) •
        antiComm (mat hard M M (E2 hard u u)) (mat hard M M (E2 hard x y)))))
      ((2 * Zp hard w U v β ^ 2 * (symmCorr hard w U v β x u * symmCorr hard w U v β y u) : ℝ) : ℂ) := by
  have hs := exchange_hasSum (e2 w U v β hard)
    (fun S T => tt w U v β (word hard S) * tt w U v β (word hard T)) (fun S T hS hT => by
      simp only [mat_ten]
      exact trace_e2_hasSum h hS hT) u x y
  refine (congrArg (HasSum _) ?_).mp hs
  simp only [(tt_shift _ _).1, (tt_shift _ _).2, zero_mul, mul_zero, zero_add, add_zero]
  rw [← hop_word, ← hop_word]
  have s₁ := symm_total (hard := hard) (v := v) h x u
  have s₂ := symm_total (hard := hard) (v := v) h u y
  have g (x u : X) (hne : x ≠ u) : tt w U v β (hop (hard := hard) x u) =
      ((Zp hard w U v β * symmCorr hard w U v β x u : ℝ) : ℂ) := by
    rw [tt_hop h, symmCorr, if_neg hne]
  rw [symmCorr_symm h y u]
  have e₁ := eq_sub_of_add_eq' s₁
  have e₂ := eq_sub_of_add_eq' s₂
  rw [e₁, e₂]
  by_cases hu : x = u
  · have hu' : u ≠ y := fun e => hxy (hu.trans e)
    rw [g u y hu']
    push_cast
    ring
  · rw [g x u hu]
    push_cast
    ring

/-- Mixed pairing of the exchange term with the physical current. -/
theorem mixed_hasSum (h : Sys w U β) (ha : IsAntisymm a) (u x y : X) :
    HasSum (fun M => pair (A2 w U v β hard M) (curA w a hard M) ((1 / 2 : ℂ) •
        antiComm (mat hard M M (E2 hard u u)) (mat hard M M (E2 hard x y))))
      (2 * Zp hard w U v β * (kt w U v a β (hop (hard := hard) u y) * symmCorr hard w U v β x u +
        kt w U v a β (hop (hard := hard) x u) * symmCorr hard w U v β y u)) := by
  have hs := exchange_hasSum (fun M => TraceDerivatives.kernel (A2 w U v β hard M) (A2 w U v β hard M)
      (curA w a hard M))
    (fun S T => kt w U v a β (word hard S) * tt w U v β (word hard T) +
      tt w U v β (word hard S) * kt w U v a β (word hard T)) (fun S T hS hT => by
      simp only [mat_ten]
      exact pair_hasSum h hS hT) u x y
  refine (congrArg (HasSum _) ?_).mp hs
  simp only [(tt_shift _ _).1, (tt_shift _ _).2, (kt_shift _ _).1, (kt_shift _ _).2, zero_mul,
    mul_zero, zero_add, add_zero, kt_swap h ha]
  rw [← hop_word, ← hop_word, symmCorr_symm h y u]
  have s₁ := symm_total (hard := hard) (v := v) h x u
  have s₂ := symm_total (hard := hard) (v := v) h u y
  push_cast at s₁ s₂
  linear_combination kt w U v a β (hop (hard := hard) u y) * s₁ +
    kt w U v a β (hop (hard := hard) x u) * s₂

/-! ### Totals of the second-order terms -/

theorem double_ker (T : Config hard → Config hard → ℂ) (M : ℕ) :
    block₂ (double T) M = block₂ (ker2 T del) M + block₂ (ker2 del T) M := rfl

theorem double_hasSum (h : Sys w U β) {T : Config hard → Config hard → ℂ} (hT : Mild T) :
    HasSum (fun M => trace (e2 w U v β hard M * block₂ (double T) M))
      (2 * Zp hard w U v β * tt w U v β T) := by
  have hs := (trace_e2_hasSum (v := v) h hT mild_del).add (trace_e2_hasSum (v := v) h mild_del hT)
  have e : tt w U v β T * tt w U v β (del : Config hard → Config hard → ℂ) +
      tt w U v β (del : Config hard → Config hard → ℂ) * tt w U v β T =
      2 * Zp hard w U v β * tt w U v β T := by
    rw [tt_del h]
    ring
  rw [e] at hs
  refine hs.congr_fun fun M => ?_
  rw [double_ker, Matrix.mul_add, trace_add]

theorem current_hasSum (h : Sys w U β) (ha : IsAntisymm a) :
    HasSum (fun M => pair (A2 w U v β hard M) (curA w a hard M) (curA w a hard M))
      (2 * Zp hard w U v β * kt w U v a β (J0 w a : Config hard → Config hard → ℂ)) := by
  have hs := (pair_hasSum (hard := hard) (v := v) (a := a) h (mild_J0 w a) mild_del).add
    (pair_hasSum (hard := hard) (v := v) (a := a) h mild_del (mild_J0 w a))
  rw [tt_del h, kt_del h ha, tt_J0 h ha] at hs
  have e (z Z : ℂ) : z * Z + 0 * 0 + (0 * 0 + Z * z) = 2 * Z * z := by ring
  rw [e] at hs
  refine hs.congr_fun fun M => ?_
  rw [← pair_add_right, ← double_ker, block₂_J0]

theorem quadA_eq (M : ℕ) : quadA w a hard M = block₂ (hard := hard) (double (P0 w a)) M := by
  ext p q
  rw [quadA, Matrix.sum_apply, block₂, double, P0, P0, Finset.sum_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, ← block₂_hop, block₂, double, smul_eq_mul]
  ring

/-! ### Growth on two copies -/

theorem card₂_EB : EB fun M => (Fintype.card (Sector₂ hard M) : ℝ) := by
  refine EB.of (A := 1) (B := 2 * Fintype.card X) fun M => ?_
  have h : Fintype.card (Sector₂ hard M) ≤ (M + 1) ^ Fintype.card X * (M + 1) ^ Fintype.card X := by
    have := Fintype.card_le_of_injective (fun (p : Sector₂ hard M) =>
      ((fun x => ⟨p.1.1.1 x, Nat.lt_succ_of_le ((le_number p.1.1 x).trans
          ((Nat.le_add_right _ _).trans p.2.le))⟩ : X → Fin (M + 1)),
       (fun x => ⟨p.1.2.1 x, Nat.lt_succ_of_le ((le_number p.1.2 x).trans
          ((Nat.le_add_left _ _).trans p.2.le))⟩ : X → Fin (M + 1)))) (by
        intro p q h
        have h₁ := (Prod.ext_iff.mp h).1
        have h₂ := (Prod.ext_iff.mp h).2
        apply Subtype.ext
        apply Prod.ext <;> apply Subtype.ext <;> funext x
        · exact congrArg Fin.val (congrFun h₁ x)
        · exact congrArg Fin.val (congrFun h₂ x))
    simpa using this
  have h' : (Fintype.card (Sector₂ hard M) : ℝ) ≤
      ((M : ℝ) + 1) ^ Fintype.card X * ((M : ℝ) + 1) ^ Fintype.card X := by exact_mod_cast h
  have p : ((M : ℝ) + 1) ^ Fintype.card X ≤ Real.exp M ^ Fintype.card X := by
    gcongr; exact nat_le_exp M
  calc _ ≤ Real.exp M ^ Fintype.card X * Real.exp M ^ Fintype.card X :=
        h'.trans (mul_le_mul p p (by positivity) (by positivity))
    _ = _ := by rw [one_mul, ← Real.exp_nat_mul, ← Real.exp_add]; ring_nf

theorem ten_EB {S T : Op1 X} (hS : EntB S) (hT : EntB T) :
    EB fun M => ‖mat hard M M (ten S T)‖ := by
  obtain ⟨K, k₀, k⟩ := hS
  obtain ⟨L, l₀, l⟩ := hT
  refine ((card₂_EB (hard := hard)).mul (g := fun M => K * L * Real.exp ((K + L) * M))
    (EB.of (A := K * L) (B := K + L) fun M => le_rfl) fun M => by positivity).mono fun M => ?_
  refine norm_le_card (by positivity) fun p q => ?_
  have hM : num (occ q).1 + num (occ q).2 = M := q.2
  have h₁ : (num (occ q).1 : ℝ) ≤ M := by exact_mod_cast (by omega : num (occ q).1 ≤ M)
  have h₂ : (num (occ q).2 : ℝ) ≤ M := by exact_mod_cast (by omega : num (occ q).2 ≤ M)
  rw [mat, ent_ten, norm_mul]
  calc _ ≤ (K * Real.exp (K * num (occ q).1)) * (L * Real.exp (L * num (occ q).2)) :=
        mul_le_mul (k _ _) (l _ _) (norm_nonneg _) (by positivity)
    _ ≤ (K * Real.exp (K * M)) * (L * Real.exp (L * M)) := by gcongr
    _ = K * L * (Real.exp (K * M) * Real.exp (L * M)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem lift_eK_bound {K C : ℝ} (hC : ∀ N, ‖eK w U v β hard N‖ ≤ C * Real.exp (-K * N)) (hC₀ : 0 ≤ C)
    (p q : Config hard) : ‖lift (eK w U v β hard) p q‖ ≤ C * Real.exp (-K * number p) := by
  unfold lift
  split_ifs with e
  · rw [e]
    exact (norm_entry_le _ _ _).trans (hC _)
  · rw [norm_zero]
    positivity

theorem e2_decay (h : Sys w U β) : Decay fun M => ‖e2 w U v β hard M‖ := by
  intro K
  obtain ⟨L, l₀, l⟩ := card₂_EB (hard := hard)
  obtain ⟨C, c₀, c⟩ := exp_decay (hard := hard) (v := v) h (K + L)
  refine ⟨L * C ^ 2, by positivity, fun M => ?_⟩
  have hent (p q : Sector₂ hard M) : ‖e2 w U v β hard M p q‖ ≤ C ^ 2 * Real.exp (-(K + L) * M) := by
    rw [e2_entry, norm_mul]
    refine (mul_le_mul (lift_eK_bound c c₀ _ _) (lift_eK_bound c c₀ _ _) (norm_nonneg _)
      (by positivity)).trans (le_of_eq ?_)
    have hM : ((number p.1.1 : ℕ) : ℝ) + number p.1.2 = M := by exact_mod_cast p.2
    calc _ = C ^ 2 * (Real.exp (-(K + L) * number p.1.1) * Real.exp (-(K + L) * number p.1.2)) := by
          ring
      _ = _ := by rw [← Real.exp_add, ← mul_add, hM]
  refine (norm_le_card (by positivity) hent).trans ?_
  calc _ ≤ (L * Real.exp (L * M)) * (C ^ 2 * Real.exp (-(K + L) * M)) :=
        mul_le_mul_of_nonneg_right (l M) (by positivity)
    _ = L * C ^ 2 * (Real.exp (L * M) * Real.exp (-(K + L) * M)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

theorem trace_e2_summable (h : Sys w U β)
    {T : (M : ℕ) → Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ} (hT : EB fun M => ‖T M‖) :
    Summable fun M => trace (e2 w U v β hard M * T M) := by
  have hd := (e2_decay (hard := hard) (v := v) h).mul_EB ((card₂_EB (hard := hard)).mul hT
    fun M => norm_nonneg _) fun M => by positivity
  refine Summable.of_norm_bounded (hd.summable fun M => by positivity) fun M => ?_
  refine (norm_trace_le _).trans ?_
  calc _ ≤ (Fintype.card (Sector₂ hard M) : ℝ) * (‖e2 w U v β hard M‖ * ‖T M‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (Nat.cast_nonneg _)
    _ = _ := by ring

theorem antiComm_EB {P Q : (M : ℕ) → Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ}
    (hP : EB fun M => ‖P M‖) (hQ : EB fun M => ‖Q M‖) : EB fun M => ‖antiComm (P M) (Q M)‖ :=
  ((hP.mul hQ fun M => norm_nonneg _).add (hQ.mul hP fun M => norm_nonneg _)).mono fun M =>
    (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))

theorem E2_EB (x y : X) : EB fun M => ‖mat hard M M (E2 hard x y)‖ :=
  ((ten_EB (hard := hard) (EntB.rai (hard := hard) x) (EntB.low (hard := hard) y)).add
    (ten_EB (EntB.low y) (EntB.rai x))).mono fun M => norm_add_le _ _

theorem K2_EB (x y : X) : EB fun M => ‖mat hard M M (K2 hard x y)‖ :=
  ((ten_EB (hard := hard) ((EntB.rai (hard := hard) x).mul_low (hard := hard) y) EntB.one).add
    (ten_EB EntB.one ((EntB.rai x).mul_low y))).mono fun M => norm_add_le _ _

theorem anch_EB (c : X → X → X → ℝ) (x y : X) : EB fun M => ‖anch c hard x y M‖ :=
  (EB.sum Finset.univ fun u _ => (EB.const |c u x y|).mul (E2_EB (hard := hard) u u)
    fun M => norm_nonneg _).mono fun M => (norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ => by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs])

end Bec.Soft

#print axioms Bec.Soft.value_hasSum
#print axioms Bec.Soft.mixed_hasSum
#print axioms Bec.Soft.anch_EB
