import LeeYang.FlowCalc

/-! Generic initial data: along the flow no polynomial has a degenerate zero. -/

open MvPolynomial Finset Filter Topology Module MeasureTheory

set_option linter.unusedSimpArgs false

namespace LeeYang

variable {n d : ℕ}

/-- The 1-jet of `Φ w` at the origin. -/
noncomputable def jet0 (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin d) ℂ) : Co n →ₗ[ℂ] ℂ × (Fin d → ℂ) :=
  LinearMap.prod
    { toFun := fun w => eval 0 (Φ w)
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp [smul_eval] }
    { toFun := fun w i => eval 0 (pderiv i (Φ w))
      map_add' := by intro x y; funext i; simp
      map_smul' := by intro c x; funext i; simp [smul_eval, Derivation.map_smul] }

/-- The range of a `C¹` map from a space of smaller dimension has measure zero. -/
theorem volume_range_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → Co n} (hf : ContDiff ℝ 1 f)
    (h : finrank ℝ E < finrank ℝ (Co n)) : volume (Set.range f) = 0 := by
  have h1 : dimH (Set.range f) < ((finrank ℝ (Co n) : NNReal) : ENNReal) :=
    hf.dimH_range_le.trans_lt (by exact_mod_cast h)
  have h2 := hausdorffMeasure_of_dimH_lt h1
  rw [NNReal.coe_natCast] at h2
  exact Measure.absolutelyContinuous_isAddHaarMeasure volume
    (Measure.hausdorffMeasure (finrank ℝ (Co n))) h2

/-- **Lemma 3.2** in coordinates: outside a set of Lebesgue measure zero no polynomial of the flow
has a degenerate zero. -/
theorem generic_ae (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin d) ℂ) (A : Co n →L[ℂ] Co n)
    (one : Co n) (hone : Φ one = 1) (co : Fin d → Co n) (hco : ∀ i, Φ (co i) = X i) :
    ∀ᵐ w : Co n, ∀ (t : ℝ) (q : Fin d → ℂ),
      eval q (Φ (NormedSpace.exp (t • A) w)) = 0 →
        ∃ i, eval q (pderiv i (Φ (NormedSpace.exp (t • A) w))) ≠ 0 := by
  classical
  -- subtract the 1-jet at `q`
  let J : (Fin d → ℂ) → Co n → Co n := fun q w =>
    (eval q (Φ w) - ∑ i, q i * eval q (pderiv i (Φ w))) • one +
      ∑ i, eval q (pderiv i (Φ w)) • co i
  let K := LinearMap.ker (jet0 Φ)
  let f : ℝ × (Fin d → ℂ) × K → Co n := fun p =>
    NormedSpace.exp (p.1 • (-A)) ((p.2.2 : Co n) - J p.2.1 p.2.2)
  have hKc : ContDiff ℝ 1 fun p : ℝ × (Fin d → ℂ) × K => (p.2.2 : Co n) :=
    (K.subtypeL.restrictScalars ℝ).contDiff.comp (contDiff_snd.comp contDiff_snd)
  have hq : ContDiff ℝ 1 fun p : ℝ × (Fin d → ℂ) × K => p.2.1 := contDiff_fst.comp contDiff_snd
  have hpoly : ∀ g : MvPolynomial (Fin d) ℂ,
      ContDiff ℝ 1 fun p : ℝ × (Fin d → ℂ) × K => eval p.2.1 g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p q hp hq => simpa using hp.add hq
    | mul_X p k hp => simpa using hp.mul ((contDiff_apply ℝ ℂ k).comp hq)
  have hev : ContDiff ℝ 1 fun p : ℝ × (Fin d → ℂ) × K => eval p.2.1 (Φ (p.2.2 : Co n)) := by
    rw [show (fun p : ℝ × (Fin d → ℂ) × K => eval p.2.1 (Φ (p.2.2 : Co n))) = fun p =>
      ∑ b, (p.2.2 : Co n) b * eval p.2.1 (Φ (Pi.single b 1)) from funext fun p => eval_phi Φ _ _]
    exact ContDiff.sum fun b _ => ((contDiff_apply ℝ ℂ b).comp hKc).mul (hpoly _)
  have hdv : ∀ i, ContDiff ℝ 1 fun p : ℝ × (Fin d → ℂ) × K =>
      eval p.2.1 (pderiv i (Φ (p.2.2 : Co n))) := by
    intro i
    rw [show (fun p : ℝ × (Fin d → ℂ) × K => eval p.2.1 (pderiv i (Φ (p.2.2 : Co n)))) = fun p =>
      ∑ b, (p.2.2 : Co n) b * eval p.2.1 (pderiv i (Φ (Pi.single b 1))) from
      funext fun p => eval_pderiv_phi Φ _ _ _]
    exact ContDiff.sum fun b _ => ((contDiff_apply ℝ ℂ b).comp hKc).mul (hpoly _)
  have hJ : ContDiff ℝ 1 fun p : ℝ × (Fin d → ℂ) × K => J p.2.1 p.2.2 := by
    refine ContDiff.add (ContDiff.smul (hev.sub ?_) contDiff_const) ?_
    · exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℂ i).comp hq).mul (hdv i)
    · exact ContDiff.sum fun i _ => (hdv i).smul contDiff_const
  have hf : ContDiff ℝ 1 f := by
    have h1 : ContDiff ℝ 1 fun p : ℝ × (Fin d → ℂ) × K =>
        (NormedSpace.exp (p.1 • (-A))).restrictScalars ℝ :=
      (ContinuousLinearMap.restrictScalarsL ℂ (Co n) (Co n) ℝ ℝ).contDiff.comp
        ((contDiff_exp_smul (-A) 1).comp contDiff_fst)
    exact h1.clm_apply (hKc.sub hJ)
  -- dimensions
  have hsurj : Function.Surjective (jet0 Φ) := by
    rintro ⟨a, b⟩
    refine ⟨a • one + ∑ i, b i • co i, ?_⟩
    refine Prod.ext ?_ (funext fun k => ?_)
    · simp [jet0, hone, hco, smul_eval]
    · simp [jet0, hone, hco, smul_eval, Derivation.map_smul, pderiv_X, Pi.single_apply, apply_ite]
  have hrk : finrank ℂ K + (1 + d) = n := by
    have := LinearMap.finrank_range_add_finrank_ker (jet0 Φ)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, finrank_prod] at this
    simp only [finrank_self, finrank_fintype_fun_eq_card, Fintype.card_fin] at this
    show finrank ℂ (LinearMap.ker (jet0 Φ)) + (1 + d) = n
    omega
  have hdim : finrank ℝ (ℝ × (Fin d → ℂ) × K) < finrank ℝ (Co n) := by
    rw [finrank_prod, finrank_prod, finrank_self, finrank_real_of_complex K,
      finrank_real_of_complex (Fin d → ℂ), finrank_real_of_complex (Co n)]
    simp only [finrank_fintype_fun_eq_card, Fintype.card_fin]
    omega
  filter_upwards [compl_mem_ae_iff.2 (volume_range_eq_zero hf hdim)]
  intro w hw t q h0
  by_contra hcon
  push Not at hcon
  apply hw
  set p := NormedSpace.exp (t • A) w with hp
  -- the 1-jet at the origin
  set a : ℂ := eval 0 (Φ p) with ha
  set b : Fin d → ℂ := fun i => eval 0 (pderiv i (Φ p)) with hb
  set aff : Co n := a • one + ∑ i, b i • co i with haff
  have hΦaff : Φ aff = C a + ∑ i, C (b i) * X i := by
    simp [haff, hone, hco, smul_eq_C_mul]
  have hker : p - aff ∈ K := by
    show jet0 Φ (p - aff) = 0
    refine Prod.ext ?_ (funext fun k => ?_)
    · show eval 0 (Φ (p - aff)) = 0
      rw [map_sub, map_sub, ← ha, hΦaff, map_add, map_sum, eval_C,
        sum_eq_zero fun i _ => by rw [map_mul, eval_X]; simp]
      ring
    · show eval 0 (pderiv k (Φ (p - aff))) = 0
      rw [map_sub, map_sub, map_sub, hΦaff, map_add, map_sum, pderiv_C, zero_add,
        sum_eq_single k (fun i _ hik => by rw [pderiv_C_mul, pderiv_X_of_ne hik]; simp) (by simp),
        pderiv_C_mul, pderiv_X_self]
      simp only [mul_one, eval_C, hb, sub_self]
  have hJp : J q (p - aff) = -aff := by
    have e1 : ∀ i, eval q (pderiv i (Φ (p - aff))) = -b i := by
      intro i
      rw [map_sub, map_sub, map_sub, hcon i, hΦaff]
      simp [pderiv_X, Pi.single_apply, apply_ite]
    have e2 : eval q (Φ (p - aff)) = -(a + ∑ i, b i * q i) := by
      rw [map_sub, map_sub, h0, hΦaff]; simp
    simp only [J, e1, e2]
    have e3 : -(a + ∑ i, b i * q i) - ∑ i, q i * -b i = -a := by
      have : ∑ i, q i * -b i = -∑ i, b i * q i := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
      rw [this]; ring
    rw [e3, haff, neg_add, neg_smul]
    simp [neg_smul]
  refine ⟨(t, q, ⟨p - aff, hker⟩), ?_⟩
  show NormedSpace.exp (t • (-A)) ((p - aff) - J q (p - aff)) = w
  rw [hJp, sub_neg_eq_add, sub_add_cancel, hp, smul_neg]
  have : NormedSpace.exp (-(t • A)) * NormedSpace.exp (t • A) = 1 := by
    rw [← exp_add_comm ((Commute.refl (t • A)).neg_left), neg_add_cancel,
      NormedSpace.exp_zero]
  exact congrArg (fun T : Co n →L[ℂ] Co n => T w) this

/-- The good initial data are dense. -/
theorem generic_dense (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin d) ℂ) (A : Co n →L[ℂ] Co n)
    (one : Co n) (hone : Φ one = 1) (co : Fin d → Co n) (hco : ∀ i, Φ (co i) = X i) :
    Dense {w : Co n | ∀ (t : ℝ) (q : Fin d → ℂ),
      eval q (Φ (NormedSpace.exp (t • A) w)) = 0 →
        ∃ i, eval q (pderiv i (Φ (NormedSpace.exp (t • A) w))) ≠ 0} :=
  Measure.dense_of_ae (generic_ae Φ A one hone co hco)

end LeeYang
