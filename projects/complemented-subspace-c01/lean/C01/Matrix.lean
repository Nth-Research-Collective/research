import C01.Average
set_option linter.all false

/-! # Proposition 3: the projection `Q` on `c₀(ℤ, B)` -/

open Filter Topology Set
open scoped NNReal ZeroAtInfty

noncomputable section

namespace C01

/-! ### The row weights `2^{-|d|/2}` -/

/-- `2^{-|d|/2}`. -/
def wt (d : ℤ) : ℝ := ((√2)⁻¹) ^ d.natAbs

lemma wt_nonneg (d : ℤ) : 0 ≤ wt d := by unfold wt; positivity

lemma one_lt_sqrt_two : 1 < √(2 : ℝ) := by
  rw [Real.lt_sqrt (by norm_num)]; norm_num

lemma hasSum_wt : HasSum wt (3 + 2 * √2) := by
  have h2 := one_lt_sqrt_two
  have hs : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hr : (√(2 : ℝ))⁻¹ < 1 := inv_lt_one_of_one_lt₀ h2
  have h1 : HasSum (fun n : ℕ => wt n) (1 - (√2)⁻¹)⁻¹ := by
    simpa [wt] using hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ (√2)⁻¹) hr
  have h3 : HasSum (fun n : ℕ => wt (-(n + 1))) ((√2)⁻¹ * (1 - (√2)⁻¹)⁻¹) := by
    refine (h1.mul_left (√2)⁻¹).congr_fun fun n => ?_
    have : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    simp only [wt, this, Int.natAbs_natCast, pow_succ]; ring
  convert h1.of_nat_of_neg_add_one h3 using 1
  have h4 : √(2 : ℝ) - 1 ≠ 0 := by linarith
  have h5 : √(2 : ℝ) ≠ 0 := by positivity
  have h6 : 1 - (√(2 : ℝ))⁻¹ = (√2 - 1) / √2 := by field_simp
  rw [h6, inv_div]
  field_simp
  nlinarith

lemma sqrt_zpow_eq (n : ℕ) : √((2 : ℝ) ^ (-(n : ℤ))) = ((√2)⁻¹) ^ n := by
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity), ← mul_pow, ← mul_inv,
    Real.mul_self_sqrt (by norm_num)]
  simp

lemma coef_mul_min_le (d : ℤ) : √((2 : ℝ) ^ d) * min 1 ((2 : ℝ) ^ (-d)) ≤ wt d := by
  obtain ⟨n, rfl | rfl⟩ := d.eq_nat_or_neg
  · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [wt, Int.natAbs_natCast, ← sqrt_zpow_eq, zpow_neg, Real.sqrt_inv]
    rw [← div_eq_mul_inv, Real.sqrt_div_self', one_div]
  · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (Real.sqrt_nonneg _)).trans (le_of_eq ?_)
    rw [mul_one, wt, Int.natAbs_neg, Int.natAbs_natCast, sqrt_zpow_eq]

/-! ### Operators on `c₀(ℤ, B)` given by a matrix with small rows -/

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [NormedAddCommGroup B] [NormedSpace 𝕜 B] [CompleteSpace B]

lemma norm_apply_le (h : C₀(ℤ, B)) (k : ℤ) : ‖h k‖ ≤ ‖h‖ := h.toBCF.norm_coe_le_norm k

lemma norm_le_of_forall {h : C₀(ℤ, B)} {C : ℝ} (hC : 0 ≤ C) (H : ∀ k, ‖h k‖ ≤ C) : ‖h‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := h.toBCF) hC).2 H

lemma summable_wt_sub (j : ℤ) (C : ℝ) : Summable fun k => wt (j - k) * C :=
  (((Equiv.subLeft j).summable_iff (f := wt)).2 hasSum_wt.summable).mul_right C

lemma tsum_wt_sub (j : ℤ) : ∑' k, wt (j - k) = 3 + 2 * √2 := by
  rw [← hasSum_wt.tsum_eq]; exact (Equiv.subLeft j).tsum_eq wt

section matOp

variable (M : ℤ → ℤ → B →L[𝕜] B) (hM : ∀ j k x, ‖M j k x‖ ≤ wt (j - k) * ‖x‖)
include hM

lemma term_le (h : C₀(ℤ, B)) (j k : ℤ) : ‖M j k (h k)‖ ≤ wt (j - k) * ‖h‖ :=
  (hM j k _).trans (mul_le_mul_of_nonneg_left (norm_apply_le h k) (wt_nonneg _))

lemma row_summable (h : C₀(ℤ, B)) (j : ℤ) : Summable fun k => M j k (h k) :=
  Summable.of_norm_bounded (summable_wt_sub j _) (term_le M hM h j)

lemma row_tendsto (h : C₀(ℤ, B)) : Tendsto (fun j => ∑' k, M j k (h k)) (cocompact ℤ) (𝓝 0) := by
  have h1 : ∀ j, ∑' k, M j k (h k) = ∑' d, M j (j - d) (h (j - d)) := fun j =>
    ((Equiv.subLeft j).tsum_eq fun k => M j k (h k)).symm
  simp only [h1]
  have h2 := tendsto_tsum_of_dominated_convergence (𝓕 := cocompact ℤ) (f := fun j d => M j (j - d) (h (j - d)))
    (g := fun _ => (0 : B)) (hasSum_wt.summable.mul_right ‖h‖) (fun d => ?_) (Eventually.of_forall fun j d => ?_)
  · simpa using h2
  · have h3 : Tendsto (fun j : ℤ => h (j - d)) (cocompact ℤ) (𝓝 0) :=
      (zero_at_infty h).comp (Homeomorph.subRight d).isClosedEmbedding.tendsto_cocompact
    refine squeeze_zero_norm (fun j => hM j (j - d) _) ?_
    have := h3.norm.const_mul (wt d)
    simpa using this
  · have := term_le M hM h j (j - d)
    rwa [sub_sub_cancel] at this

/-- The operator with matrix `M`. -/
def matOp : C₀(ℤ, B) →L[𝕜] C₀(ℤ, B) :=
  LinearMap.mkContinuous
    { toFun := fun h => ⟨⟨fun j => ∑' k, M j k (h k), continuous_of_discreteTopology⟩, row_tendsto M hM h⟩
      map_add' := fun h g => by
        ext j
        change ∑' k, M j k ((h + g) k) = ∑' k, M j k (h k) + ∑' k, M j k (g k)
        rw [← (row_summable M hM h j).tsum_add (row_summable M hM g j)]
        exact tsum_congr fun k => by simp
      map_smul' := fun a h => by
        ext j
        change ∑' k, M j k ((a • h) k) = a • ∑' k, M j k (h k)
        rw [← (row_summable M hM h j).tsum_const_smul a]
        exact tsum_congr fun k => by simp } (3 + 2 * √2)
    fun h => norm_le_of_forall (by positivity) fun j => by
      have h1 : HasSum (fun k => wt (j - k) * ‖h‖) ((3 + 2 * √2) * ‖h‖) := by
        rw [← tsum_wt_sub j, ← tsum_mul_right]; exact (summable_wt_sub j _).hasSum
      exact tsum_of_norm_bounded h1 (term_le M hM h j)

lemma matOp_apply (h : C₀(ℤ, B)) (j : ℤ) : matOp M hM h j = ∑' k, M j k (h k) := rfl

lemma matOp_hasSum (h : C₀(ℤ, B)) (j : ℤ) : HasSum (fun k => M j k (h k)) (matOp M hM h j) :=
  (row_summable M hM h j).hasSum

lemma norm_matOp_le : ‖matOp M hM‖ ≤ 3 + 2 * √2 := LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- The square of the matrix. -/
lemma matOp_idem (hsq : ∀ j l x, HasSum (fun k => M j k (M k l x)) (M j l x)) :
    (matOp M hM).comp (matOp M hM) = matOp M hM := by
  ext h j
  rw [ContinuousLinearMap.comp_apply, matOp_apply]
  have hb : ∀ k l, ‖M j k (M k l (h l))‖ ≤ wt (j - k) * wt (k - l) * ‖h‖ := fun k l => by
    refine (hM j k _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (term_le M hM h k l) (wt_nonneg _)
  have hs : Summable fun p : ℤ × ℤ => M j p.1 (M p.1 p.2 (h p.2)) := by
    have h1 : Summable fun p : ℤ × ℤ => wt p.1 * wt p.2 :=
      hasSum_wt.summable.mul_of_nonneg hasSum_wt.summable wt_nonneg wt_nonneg
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p => (j - p.1, p.1 - p.2), invFun := fun q => (j - q.1, j - q.1 - q.2)
        left_inv := fun p => by ext <;> simp
        right_inv := fun q => by ext <;> simp }
    exact Summable.of_norm_bounded (((e.summable_iff (f := fun p : ℤ × ℤ => wt p.1 * wt p.2)).2 h1).mul_right ‖h‖)
      fun p => hb p.1 p.2
  calc ∑' k, M j k (matOp M hM h k) = ∑' k, ∑' l, M j k (M k l (h l)) :=
        tsum_congr fun k => ((matOp_hasSum M hM h k).mapL (M j k)).tsum_eq.symm
    _ = ∑' l, ∑' k, M j k (M k l (h l)) := hs.tsum_comm.symm
    _ = matOp M hM h j := tsum_congr fun l => (hsq j l (h l)).tsum_eq

end matOp

/-! ### The matrix of the paper -/

variable [NormedSpace ℝ B] [IsScalarTower ℝ 𝕜 B] {A : ℝ≥0 → B →L[𝕜] B} (hA : IsContractionSemigroup A)

/-- `Q_{jk} = √(t_j / t_k) T_j H_k`. -/
def Qm (j k : ℤ) : B →L[𝕜] B := ((√((2 : ℝ) ^ j / (2 : ℝ) ^ k) : ℝ) : 𝕜) • (avgOp hA j).comp (halfOp A k)

lemma Qm_apply (j k : ℤ) (x : B) :
    Qm hA j k x = ((√((2 : ℝ) ^ j / (2 : ℝ) ^ k) : ℝ) : 𝕜) • avgOp hA j (halfOp A k x) := rfl

lemma norm_Qm_le (j k : ℤ) (x : B) : ‖Qm hA j k x‖ ≤ wt (j - k) * ‖x‖ := by
  rw [Qm_apply, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (Real.sqrt_nonneg _), ← zpow_sub₀ (by norm_num)]
  have h1 : ‖avgOp hA j (halfOp A k x)‖ ≤ min 1 ((2 : ℝ) ^ (-(j - k))) * ‖x‖ := by
    rw [min_mul_of_nonneg _ _ (norm_nonneg x)]
    refine le_min ?_ ?_
    · refine ((avgOp hA j).le_of_opNorm_le (norm_avgOp_le hA j) _).trans ?_
      rw [one_mul]; exact (halfOp A k).le_of_opNorm_le (norm_halfOp_le hA k) x
    · rw [neg_sub]; exact norm_avg_half_le hA j k x
  calc _ ≤ √((2 : ℝ) ^ (j - k)) * (min 1 ((2 : ℝ) ^ (-(j - k))) * ‖x‖) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (coef_mul_min_le _) (norm_nonneg _)

lemma sum_Ico_telescope (f : ℤ → B) (n : ℕ) :
    ∑ k ∈ Finset.Ico (-n : ℤ) n, (f k - f (k + 1)) = f (-n) - f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : Finset.Ico (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (-((n + 1 : ℕ) : ℤ)) (insert (n : ℤ) (Finset.Ico (-n : ℤ) n)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [h1, Finset.sum_insert (by simp), Finset.sum_insert (by simp), ih]
    have h2 : -((n + 1 : ℕ) : ℤ) + 1 = -n := by push_cast; ring
    have h3 : ((n + 1 : ℕ) : ℤ) = n + 1 := by push_cast; ring
    rw [h2, h3]; abel

lemma Qm_sq (j l : ℤ) (x : B) : HasSum (fun k => Qm hA j k (Qm hA k l x)) (Qm hA j l x) := by
  have hs : Summable fun k => Qm hA j k (Qm hA k l x) := by
    have h1 : Summable fun k => wt (j - k) * (1 * ‖x‖) := summable_wt_sub j _
    refine Summable.of_norm_bounded h1 fun k => (norm_Qm_le hA j k _).trans
      (mul_le_mul_of_nonneg_left ((norm_Qm_le hA k l x).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))) (wt_nonneg _))
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ one_lt_sqrt_two.le)
  -- telescoping
  set c : 𝕜 := ((√((2 : ℝ) ^ j / (2 : ℝ) ^ l) : ℝ) : 𝕜) with hc
  set y := halfOp A l x with hy
  have hterm : ∀ k, Qm hA j k (Qm hA k l x) = c • avgOp hA j (avgOp hA k y) - c • avgOp hA j (avgOp hA (k + 1) y) := by
    intro k
    have h1 : ((√((2 : ℝ) ^ j / (2 : ℝ) ^ k) : ℝ) : 𝕜) * ((√((2 : ℝ) ^ k / (2 : ℝ) ^ l) : ℝ) : 𝕜) = c := by
      rw [hc, ← RCLike.ofReal_mul, ← Real.sqrt_mul (by positivity)]
      congr 2; field_simp
    rw [Qm_apply, Qm_apply, map_smul, map_smul, smul_smul, h1, ← avg_half_comm, avg_half_self, map_sub, smul_sub]
  have h2 : Tendsto (fun n : ℕ => c • avgOp hA j (avgOp hA (-n : ℤ) y) - c • avgOp hA j (avgOp hA n y)) atTop
      (𝓝 (c • avgOp hA j y - c • avgOp hA j 0)) := by
    refine Tendsto.sub ?_ ?_
    · exact (((avgOp hA j).continuous.tendsto _).comp (tendsto_avgOp_neg hA y)).const_smul c
    · refine (((avgOp hA j).continuous.tendsto _).comp ?_).const_smul c
      refine squeeze_zero_norm (fun n => norm_avg_half_le hA n l x) ?_
      have h3 : Tendsto (fun n : ℕ => (2 : ℝ) ^ l * ((2 : ℝ)⁻¹ ^ n) * ‖x‖) atTop (𝓝 ((2 : ℝ) ^ l * 0 * ‖x‖)) :=
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul _).mul_const _
      simp only [mul_zero, zero_mul] at h3
      refine h3.congr fun n => ?_
      rw [zpow_sub₀ (by norm_num)]; simp [div_eq_mul_inv]
  have h4 : ∑' k, Qm hA j k (Qm hA k l x) = Qm hA j l x := by
    refine tendsto_nhds_unique (hs.hasSum.comp (Finset.tendsto_Ico_neg (R := ℤ))) ?_
    simp only [map_zero, smul_zero, sub_zero] at h2
    refine h2.congr fun n => ?_
    simp only [Function.comp_apply, hterm]
    simpa using (sum_Ico_telescope (fun k => c • avgOp hA j (avgOp hA k y)) n).symm
  rw [← h4]; exact hs.hasSum

/-- The projection `Q`. -/
def Qop : C₀(ℤ, B) →L[𝕜] C₀(ℤ, B) := matOp (Qm hA) (norm_Qm_le hA)

lemma isAverageMatrix_iff {Q : C₀(ℤ, B) →L[𝕜] C₀(ℤ, B)} : IsAverageMatrix A Q ↔ Q = Qop hA := by
  have h1 : ∀ (h : C₀(ℤ, B)) (j k : ℤ), √((2 : ℝ) ^ j / (2 : ℝ) ^ k) • timeAverage A j (halfDifference A k (h k)) =
      Qm hA j k (h k) := fun h j k => by
    rw [Qm_apply, avgOp_apply, halfOp_apply, real_smul_eq (𝕜 := 𝕜)]
  constructor
  · intro H; ext h j
    have := H h j
    simp only [h1] at this
    exact this.unique (matOp_hasSum _ _ h j)
  · rintro rfl h j
    simp only [h1]; exact matOp_hasSum _ _ h j

lemma Qop_idem : (Qop hA).comp (Qop hA) = Qop hA := matOp_idem _ _ (Qm_sq hA)

/-! ### The copy of the eigenspace -/

/-- `U_0 x`: the vector `x` at the coordinate zero. -/
def U0 (𝕜 : Type*) [RCLike 𝕜] (B : Type*) [NormedAddCommGroup B] [NormedSpace 𝕜 B] : B →L[𝕜] C₀(ℤ, B) :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨⟨fun k => if k = 0 then x else 0, continuous_of_discreteTopology⟩, by
        rw [cocompact_eq_cofinite]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [(finite_singleton (0 : ℤ)).compl_mem_cofinite] with k hk
        exact (if_neg (by simpa using hk)).symm⟩
      map_add' := fun x y => by
        ext k; change (if k = 0 then x + y else 0) = (if k = 0 then x else 0) + (if k = 0 then y else 0)
        split_ifs <;> simp
      map_smul' := fun a x => by
        ext k; change (if k = 0 then a • x else 0) = a • (if k = 0 then x else 0)
        split_ifs <;> simp } 1
    fun x => by
      rw [one_mul]
      refine (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun k => ?_
      change ‖if k = 0 then x else 0‖ ≤ ‖x‖
      split_ifs <;> simp

lemma U0_apply (x : B) (k : ℤ) : U0 𝕜 B x k = if k = 0 then x else 0 := rfl

lemma Qop_U0 (x : B) (j : ℤ) : Qop hA (U0 𝕜 B x) j = Qm hA j 0 x := by
  refine (matOp_hasSum _ _ _ j).unique ?_
  convert hasSum_single (0 : ℤ) fun k hk => ?_ using 1
  · simp [U0_apply]
  · simp [U0_apply, hk]

/-- (mode): on a common eigenvector the entry at zero is `(1 - e^{-1})² x / 2`. -/
lemma Qm_mode {x : B} (hx : ∀ s : ℝ≥0, A s x = (Real.exp (-s) : 𝕜) • x) :
    Qm hA 0 0 x = (((1 - Real.exp (-1)) ^ 2 / 2 : ℝ) : 𝕜) • x := by
  have h1 : halfOp A 0 x = (((1 - Real.exp (-1)) / 2 : ℝ) : 𝕜) • x := by
    rw [halfOp, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, zpow_zero, hx,
      ContinuousLinearMap.id_apply]
    push_cast
    module
  have h2 : avgOp hA 0 x = ((1 - Real.exp (-1) : ℝ) : 𝕜) • x := by
    rw [avgOp_apply, timeAverage, zpow_zero, inv_one, one_smul]
    have h3 : ∫ s in (0 : ℝ)..1, A s.toNNReal x = ∫ s in (0 : ℝ)..1, Real.exp (-s) • x := by
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      rw [hx, Real.coe_toNNReal _ hs.1, real_smul_eq (𝕜 := 𝕜)]
    rw [h3, intervalIntegral.integral_smul_const, real_smul_eq (𝕜 := 𝕜)]
    congr 2
    rw [intervalIntegral.integral_comp_neg fun s => Real.exp s]
    simp
  rw [Qm_apply, h1, map_smul, h2]
  simp only [zpow_zero, div_one, Real.sqrt_one, RCLike.ofReal_one, one_smul, smul_smul]
  rw [← RCLike.ofReal_mul]; congr 2; ring_nf

theorem exists_copy (E : Submodule 𝕜 B) (hE : IsClosed (E : Set B))
    (h : ∀ s : ℝ≥0, ∀ x ∈ E, A s x = (Real.exp (-s) : 𝕜) • x) :
    ∃ F : Submodule 𝕜 C₀(ℤ, B), F ≤ (Qop hA).toLinearMap.range ∧ Nonempty (E ≃L[𝕜] F) := by
  let L : E →L[𝕜] C₀(ℤ, B) := ((Qop hA).comp (U0 𝕜 B)).comp E.subtypeL
  have hc : 0 < (1 - Real.exp (-1)) ^ 2 / 2 := by
    have : Real.exp (-1) < 1 := Real.exp_lt_one_iff.2 (by norm_num)
    have : 0 < 1 - Real.exp (-1) := by linarith
    positivity
  have hb : ∀ x : E, (1 - Real.exp (-1)) ^ 2 / 2 * ‖x‖ ≤ ‖L x‖ := by
    intro x
    refine le_trans (le_of_eq ?_) (norm_apply_le (L x) 0)
    change _ = ‖Qop hA (U0 𝕜 B x) 0‖
    rw [Qop_U0, Qm_mode hA (fun s => h s x x.2), norm_smul, RCLike.norm_ofReal, abs_of_pos hc]; rfl
  have : CompleteSpace E := hE.completeSpace_coe
  have hanti : AntilipschitzWith (Real.toNNReal ((1 - Real.exp (-1)) ^ 2 / 2)⁻¹) L :=
    L.antilipschitz_of_bound fun x => by
      rw [Real.coe_toNNReal _ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact hb x
  refine ⟨L.toLinearMap.range, ?_, ⟨L.equivRange hanti.injective ?_⟩⟩
  · rintro _ ⟨x, rfl⟩; exact ⟨U0 𝕜 B x, rfl⟩
  · exact hanti.isClosed_range L.uniformContinuous

theorem proposition3 (𝕜 : Type) [RCLike 𝕜] : Proposition3 𝕜 := by
  intro B _ _ _ _ _ A hA
  exact ⟨Qop hA, (isAverageMatrix_iff hA).2 rfl, Qop_idem hA, norm_matOp_le _ _, fun E hE h => exists_copy hA E hE h⟩

end C01
