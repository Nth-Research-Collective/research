import LeeYang.Challenge
import LeeYang.Moments

/-! Remark 7.3: the exact integral for three rotors with four components. -/

open Finset MeasureTheory Challenge
open scoped RealInnerProductSpace

namespace LeeYang

local notation "ES" m => EuclideanSpace ℝ (Fin (m + 2))

variable {m : ℕ}

/-- The integral over the sphere as a linear map. -/
noncomputable def Eσ (m : ℕ) : C(Sph m, ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∫ s, f s ∂(sigma m)
  map_add' f g := integral_add (sph_int f.continuous) (sph_int g.continuous)
  map_smul' c _ := integral_const_mul c _

/-- The linear form `s ↦ u · s`. -/
noncomputable def lf : (ES m) →ₗ[ℝ] C(Sph m, ℝ) where
  toFun u := ⟨fun s => ⟪u, (s : ES m)⟫, by fun_prop⟩
  map_add' u v := by
    ext s; show ⟪u + v, (s : ES m)⟫ = ⟪u, (s : ES m)⟫ + ⟪v, (s : ES m)⟫; exact inner_add_left _ _ _
  map_smul' c u := by
    ext s; show ⟪c • u, (s : ES m)⟫ = c * ⟪u, (s : ES m)⟫; exact real_inner_smul_left _ _ _

theorem lf_apply (u : ES m) (s : Sph m) : lf u s = ⟪u, (s : ES m)⟫ := rfl

theorem lf_neg (u : ES m) (s : Sph m) : lf u (sphMap (LinearIsometryEquiv.neg ℝ) s) = -lf u s := by
  show ⟪u, -(s : ES m)⟫ = -⟪u, (s : ES m)⟫
  exact inner_neg_right _ _

theorem Eσ_one : Eσ m 1 = 1 := by show ∫ _, (1 : ℝ) ∂(sigma m) = 1; simp

theorem Eσ_odd {f : C(Sph m, ℝ)} (h : ∀ s, f (sphMap (LinearIsometryEquiv.neg ℝ) s) = -f s) : Eσ m f = 0 :=
  sph_odd f.continuous h

theorem Eσ_pow (u : ES m) (n : ℕ) : Eσ m (lf u ^ n) = ‖u‖ ^ n * mom m n := by
  have h := sph_axis u (f := fun x => x ^ n) (by fun_prop)
  rw [mom, ← integral_const_mul]
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    show ⟪u, (s : ES m)⟫ ^ n = _
    rw [PiLp.inner_apply]; congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  · simp only [mul_pow]

theorem Eσ_two (u v : ES m) : Eσ m (lf u * lf v) = ⟪u, v⟫ / (m + 2) := by
  have h : lf u * lf v = (1 / 4 : ℝ) • (lf (u + v) ^ 2 - lf (u - v) ^ 2) := by
    ext s; simp [map_add, map_sub]; ring
  rw [h, map_smul, map_sub, Eσ_pow, Eσ_pow, mom_two, norm_add_sq_real, norm_sub_sq_real, smul_eq_mul]
  ring

theorem Eσ_four (p q r t : ES m) : Eσ m (lf p * lf q * lf r * lf t) =
    (⟪p, q⟫ * ⟪r, t⟫ + ⟪p, r⟫ * ⟪q, t⟫ + ⟪p, t⟫ * ⟪q, r⟫) / ((m + 2) * (m + 4)) := by
  have h : lf p * lf q * lf r * lf t = (1 / 192 : ℝ) •
      (lf (p + q + r + t) ^ 4 - lf (p + q + r - t) ^ 4 - lf (p + q - r + t) ^ 4 + lf (p + q - r - t) ^ 4
        - lf (p - q + r + t) ^ 4 + lf (p - q + r - t) ^ 4 + lf (p - q - r + t) ^ 4 - lf (p - q - r - t) ^ 4) := by
    ext s; simp [map_add, map_sub]; ring
  have h4 : ∀ u : ES m, Eσ m (lf u ^ 4) = ⟪u, u⟫ ^ 2 * (3 / ((m + 2) * (m + 4))) := fun u => by
    rw [Eσ_pow, mom_four, real_inner_self_eq_norm_sq]; ring
  rw [h]
  simp only [map_smul (Eσ m), map_sub (Eσ m), map_add (Eσ m), h4, smul_eq_mul]
  simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
  rw [real_inner_comm p q, real_inner_comm p r, real_inner_comm p t, real_inner_comm q r, real_inner_comm q t,
    real_inner_comm r t]
  ring

theorem Eσ_split (f g : C(Sph m, ℝ))
    (h : ∀ s, (f - g) (sphMap (LinearIsometryEquiv.neg ℝ) s) = -(f - g) s) : Eσ m f = Eσ m g := by
  have := Eσ_odd h
  rwa [map_sub, sub_eq_zero] at this

/-- The integral over the third spin. -/
theorem int_inner (t : ℝ) {a b e : ES 2} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ∫ s : Sph 2, (1 - ⟪a, (s : ES 2)⟫ / 2) ^ 2 * (1 - ⟪b, (s : ES 2)⟫ / 2) ^ 2 * (1 + t * ⟪e, (s : ES 2)⟫) ∂(sigma 2) =
      433 / 384 + ⟪a, b⟫ / 4 + ⟪a, b⟫ ^ 2 / 192 +
        t * (-(⟪e, a⟫ + ⟪e, b⟫) / 4 - (⟪e, a⟫ + ⟪e, b⟫) * (1 + 2 * ⟪a, b⟫) / 96) := by
  have h := Eσ_split (m := 2)
    ((1 - (1 / 2 : ℝ) • lf a) ^ 2 * (1 - (1 / 2 : ℝ) • lf b) ^ 2 * (1 + t • lf e))
    (1 + lf a * lf b + (1 / 4 : ℝ) • (lf a * lf a) + (1 / 4 : ℝ) • (lf b * lf b) +
      (1 / 16 : ℝ) • (lf a * lf a * lf b * lf b) - t • (lf e * lf a) - t • (lf e * lf b)
      - (t / 4) • (lf e * lf a * lf b * lf b) - (t / 4) • (lf e * lf b * lf a * lf a))
    (fun s => by simp [lf_neg]; ring)
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp [lf_apply]; left; ring
  · simp only [map_add, map_sub, map_smul, Eσ_one, Eσ_two, Eσ_four, smul_eq_mul, real_inner_self_eq_norm_sq, ha, hb,
      real_inner_comm a b]
    norm_num; ring

/-- The integral over the second spin. -/
theorem int_middle (t : ℝ) {a e : ES 2} (ha : ‖a‖ = 1) (he : ‖e‖ = 1) :
    ∫ s : Sph 2, (1 - ⟪a, (s : ES 2)⟫ / 2) ^ 2 * (1 + t * ⟪e, (s : ES 2)⟫) *
      (433 / 384 + ⟪a, (s : ES 2)⟫ / 4 + ⟪a, (s : ES 2)⟫ ^ 2 / 192 + t * (-(⟪e, a⟫ + ⟪e, (s : ES 2)⟫) / 4 -
        (⟪e, a⟫ + ⟪e, (s : ES 2)⟫) * (1 + 2 * ⟪a, (s : ES 2)⟫) / 96)) ∂(sigma 2) =
      3493 / 3072 - 163 / 384 * t * ⟪e, a⟫ - 617 / 9216 * t ^ 2 + t ^ 2 * ⟪e, a⟫ ^ 2 / 18 := by
  set x := ⟪e, a⟫ with hx
  have h := Eσ_split (m := 2)
    ((1 - (1 / 2 : ℝ) • lf a) ^ 2 * (1 + t • lf e) *
      ((433 / 384 : ℝ) • 1 + (1 / 4 : ℝ) • lf a + (1 / 192 : ℝ) • lf a ^ 2 + t • ((-(1 / 4) : ℝ) • (x • 1 + lf e) -
        (1 / 96 : ℝ) • ((x • 1 + lf e) * (1 + (2 : ℝ) • lf a)))))
    ((1 / 768 : ℝ) • (lf a * lf a * lf a * lf a) + (-t * (t * x - 10) / 192) • (lf e * lf a * lf a * lf a) +
      (-17 * t ^ 2 / 384) • (lf a * lf a * lf e * lf e) + (-(68 * t * x - 57) / 1536) • (lf a * lf a) +
      (t * (92 * t * x - 245) / 384) • (lf e * lf a) + (-25 * t ^ 2 / 96) • (lf e * lf e) +
      (-(100 * t * x - 433) / 384) • 1)
    (fun s => by simp [lf_neg]; ring)
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp [lf_apply]; ring
  · simp only [map_add, map_smul, Eσ_one, Eσ_two, Eσ_four, smul_eq_mul, real_inner_self_eq_norm_sq, ha, he,
      real_inner_comm e a, ← hx]
    norm_num; ring

/-- The integral over the first spin. -/
theorem int_outer (t : ℝ) {e : ES 2} (he : ‖e‖ = 1) :
    ∫ s : Sph 2, (1 + t * ⟪e, (s : ES 2)⟫) * (3493 / 3072 - 163 / 384 * t * ⟪e, (s : ES 2)⟫ - 617 / 9216 * t ^ 2 +
      t ^ 2 * ⟪e, (s : ES 2)⟫ ^ 2 / 18) ∂(sigma 2) = 3493 / 3072 - 163 / 1024 * t ^ 2 := by
  have h := Eσ_split (m := 2)
    ((1 + t • lf e) * ((3493 / 3072 : ℝ) • 1 - (163 / 384 * t) • lf e - (617 / 9216 * t ^ 2) • 1 +
      (t ^ 2 / 18) • lf e ^ 2))
    ((3493 / 3072 - 617 / 9216 * t ^ 2) • 1 + (-425 / 1152 * t ^ 2) • (lf e * lf e))
    (fun s => by simp [lf_neg]; ring)
  refine Eq.trans ?_ (h.trans ?_)
  · refine integral_congr_ae (Filter.Eventually.of_forall fun s => ?_)
    simp [lf_apply]; left; ring
  · simp only [map_add, map_smul, Eσ_one, Eσ_two, smul_eq_mul, real_inner_self_eq_norm_sq, he]
    norm_num; ring

theorem integral_pi_cons {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [BorelSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {n : ℕ} {F : (Fin (n + 1) → X) → ℝ} (hF : Continuous F) :
    ∫ s, F s ∂(Measure.pi fun _ => μ) = ∫ a, ∫ s, F (Fin.cons a s) ∂(Measure.pi fun _ => μ) ∂μ := by
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0).symm
  rw [← h.integral_comp', integral_prod]
  · congr 1; funext a; congr 1; funext s
    show F (Fin.insertNth 0 a s) = _
    rw [Fin.insertNth_zero']
  · obtain ⟨K, hK⟩ := (isCompact_univ (X := Fin (n + 1) → X)).exists_bound_of_continuousOn hF.continuousOn
    exact Integrable.of_bound ((hF.measurable.comp h.measurable).aestronglyMeasurable) K
      (Filter.Eventually.of_forall fun p => hK _ trivial)

/-- The integrand of Remark 7.3 without the field. -/
noncomputable def triG (s : Fin 3 → Sph 2) : ℝ :=
  ∏ e : Fin 3, (1 - ⟪(s (![0, 0, 1] e) : ES 2), (s (![1, 2, 2] e) : ES 2)⟫ / 2) ^ 2

theorem triG_cont : Continuous triG := by unfold triG; fun_prop

theorem tri_real (t : ℝ) : ∫ s : Fin 3 → Sph 2, triG s * ∏ x, (1 + t * co (s x) 0) ∂(Measure.pi fun _ => sigma 2) =
    3493 / 3072 - 163 / 1024 * t ^ 2 := by
  let e : ES 2 := EuclideanSpace.single 0 1
  have he : ‖e‖ = 1 := by simp [e]
  have hco : ∀ s : Sph 2, co s 0 = ⟪e, (s : ES 2)⟫ := fun s => by simp [e, co, EuclideanSpace.inner_single_left]
  have hn : ∀ s : Sph 2, ‖(s : ES 2)‖ = 1 := fun s => mem_sphere_zero_iff_norm.1 s.2
  have hc : Continuous fun s : Fin 3 → Sph 2 => triG s * ∏ x, (1 + t * co (s x) 0) := triG_cont.mul (by fun_prop)
  rw [integral_pi_cons hc, ← int_outer t he]
  congr 1; funext a
  have hc1 : Continuous fun s : Fin 2 → Sph 2 => triG (Fin.cons a s) * ∏ x, (1 + t * co ((Fin.cons a s : Fin 3 → Sph 2) x) 0) :=
    hc.comp (show Continuous fun s : Fin 2 → Sph 2 => (Fin.cons a s : Fin 3 → Sph 2) by fun_prop)
  rw [integral_pi_cons hc1, ← int_middle t (hn a) he, ← integral_const_mul]
  congr 1; funext b
  have hc2 : Continuous fun s : Fin 1 → Sph 2 => triG (Fin.cons a (Fin.cons b s : Fin 2 → Sph 2)) *
      ∏ x, (1 + t * co ((Fin.cons a (Fin.cons b s : Fin 2 → Sph 2) : Fin 3 → Sph 2) x) 0) := hc1.comp (show Continuous fun s : Fin 1 → Sph 2 => (Fin.cons b s : Fin 2 → Sph 2) by fun_prop)
  rw [integral_pi_cons hc2, ← int_inner t (hn a) (hn b), ← integral_const_mul, ← integral_const_mul]
  congr 1; funext c
  rw [Measure.pi_of_empty, integral_dirac]
  simp only [triG, hco]
  rw [Fin.prod_univ_three, Fin.prod_univ_three]
  show (1 - ⟪(a : ES 2), (b : ES 2)⟫ / 2) ^ 2 * (1 - ⟪(a : ES 2), (c : ES 2)⟫ / 2) ^ 2 *
    (1 - ⟪(b : ES 2), (c : ES 2)⟫ / 2) ^ 2 * ((1 + t * ⟪e, (a : ES 2)⟫) * (1 + t * ⟪e, (b : ES 2)⟫) *
      (1 + t * ⟪e, (c : ES 2)⟫)) = _
  ring

theorem rem_7_3 : Rem_7_3 := by
  unfold Rem_7_3
  intro I₃
  let k : Fin 4 → (Fin 3 → Sph 2) → ℝ := ![fun s => triG s, fun s => triG s * (co (s 0) 0 + co (s 1) 0 + co (s 2) 0),
    fun s => triG s * (co (s 0) 0 * co (s 1) 0 + co (s 0) 0 * co (s 2) 0 + co (s 1) 0 * co (s 2) 0),
    fun s => triG s * (co (s 0) 0 * co (s 1) 0 * co (s 2) 0)]
  have hk : ∀ i, Continuous (k i) := by
    have := triG_cont
    intro i; fin_cases i
    · exact triG_cont
    · show Continuous fun s => triG s * _; fun_prop
    · show Continuous fun s => triG s * _; fun_prop
    · show Continuous fun s => triG s * _; fun_prop
  have hki : ∀ i, Integrable (k i) (Measure.pi fun _ => sigma 2) := fun i => by
    obtain ⟨K, hK⟩ := (isCompact_univ (X := Fin 3 → Sph 2)).exists_bound_of_continuousOn (hk i).continuousOn
    exact Integrable.of_bound (hk i).aestronglyMeasurable K (Filter.Eventually.of_forall fun p => hK _ trivial)
  set K : Fin 4 → ℝ := fun i => ∫ s, k i s ∂(Measure.pi fun _ => sigma 2) with hK
  have hz : ∀ z : ℂ, I₃ z = K 0 + K 1 * z + K 2 * z ^ 2 + K 3 * z ^ 3 := by
    intro z
    have h1 : ∀ s : Fin 3 → Sph 2, (∏ e : Fin 3, (1 - 1 / 2 * Challenge.dot (cvec (s (![0, 0, 1] e)))
        (cvec (s (![1, 2, 2] e)))) ^ 2) * ∏ x, (1 + z * cvec (s x) 0) = ∑ i : Fin 4, (k i s : ℂ) * z ^ (i : ℕ) := by
      intro s
      have h2 : ∀ a b : Sph 2, Challenge.dot (cvec a) (cvec b) = ((⟪(a : ES 2), (b : ES 2)⟫ : ℝ) : ℂ) := fun a b => by
        rw [PiLp.inner_apply, Challenge.dot]; push_cast
        exact sum_congr rfl fun j _ => by simp [cvec, mul_comm]
      have h3 : (∏ e : Fin 3, (1 - 1 / 2 * Challenge.dot (cvec (s (![0, 0, 1] e)))
        (cvec (s (![1, 2, 2] e)))) ^ 2) = (triG s : ℂ) := by
        rw [triG]; push_cast
        exact prod_congr rfl fun e _ => by rw [h2]; ring
      have h4 : ∀ a : Sph 2, cvec a 0 = ((co a 0 : ℝ) : ℂ) := fun a => rfl
      rw [h3, Fin.prod_univ_three, Fin.sum_univ_four, h4, h4, h4]
      simp [k]; ring
    refine (integral_congr_ae (Filter.Eventually.of_forall h1)).trans ?_
    rw [integral_finsetSum _ fun i _ => ((hki i).ofReal).mul_const _]
    simp only [integral_mul_const, integral_complex_ofReal]
    rw [Fin.sum_univ_four]; simp [hK]; rfl
  have hr : ∀ t : ℝ, K 0 + K 1 * t + K 2 * t ^ 2 + K 3 * t ^ 3 = 3493 / 3072 - 163 / 1024 * t ^ 2 := by
    intro t
    rw [← tri_real t]
    have h1 : ∀ s, triG s * ∏ x, (1 + t * co (s x) 0) = ∑ i : Fin 4, k i s * t ^ (i : ℕ) := fun s => by
      rw [Fin.prod_univ_three, Fin.sum_univ_four]; simp [k]; ring
    simp only [h1]
    rw [integral_finsetSum _ fun i _ => (hki i).mul_const _]
    simp only [integral_mul_const]
    rw [Fin.sum_univ_four]; simp [hK]
  have hv : ∀ z, I₃ z = 3493 / 3072 - 163 / 1024 * z ^ 2 := by
    have a0 := hr 0
    have a1 := hr 1
    have a2 := hr (-1)
    have a3 := hr 2
    norm_num at a0 a1 a2 a3
    have b2 : K 2 = -163 / 1024 := by linarith
    have b3 : K 3 = 0 := by linarith
    have b1 : K 1 = 0 := by linarith
    intro z
    rw [hz, a0, b1, b2, b3]; push_cast; ring
  refine ⟨hv, Real.sqrt (3493 / 489), by positivity, fun z => ?_⟩
  have h1 : ((Real.sqrt (3493 / 489) : ℝ) : ℂ) ^ 2 = 3493 / 489 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; push_cast; rfl
  rw [hv, ← sq_eq_sq_iff_eq_or_eq_neg, h1]
  constructor <;> intro h
  · linear_combination (-1024 / 163 : ℂ) * h
  · linear_combination (-163 / 1024 : ℂ) * h

end LeeYang
