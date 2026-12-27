import MinNorm
import Mathlib.Analysis.CStarAlgebra.ApproximateUnit
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Unique
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric

/-!
# Lifting matrices with norm control

If `0 → J → B → Q → 0` is exact and `x` is a matrix over `B`, then `x (1 - e)` has norm close to
the norm of the image of `x` over `Q`, for a suitable `e` of the approximate unit of `J`.
-/

open Filter
open scoped Topology ComplexOrder

universe u v w

namespace PropA

section Lift

variable {D : Type u} {E : Type v} [NonUnitalCStarAlgebra D] [PartialOrder D] [StarOrderedRing D]
  [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E]

omit [PartialOrder D] [StarOrderedRing D] [PartialOrder E] [StarOrderedRing E] in
lemma continuous_starHom (φ : D →⋆ₙₐ[ℂ] E) : Continuous φ :=
  AddMonoidHomClass.continuous_of_bound φ 1 fun x => by
    rw [one_mul]; exact NonUnitalStarAlgHom.norm_apply_le φ x

/-- The cut-off function: `0` on `[0, c²]`, and `1 - c²/t` above. -/
noncomputable def cutoff (c t : ℝ) : ℝ := 1 - c ^ 2 / max t (c ^ 2)

lemma continuous_cutoff {c : ℝ} (hc : 0 < c) : Continuous (cutoff c) := by
  unfold cutoff
  refine continuous_const.sub (continuous_const.div (by fun_prop) fun t => ?_)
  have : 0 < c ^ 2 := by positivity
  exact (lt_of_lt_of_le this (le_max_right _ _)).ne'

lemma cutoff_eq_zero {c t : ℝ} (hc : 0 < c) (ht : t ≤ c ^ 2) : cutoff c t = 0 := by
  have : c ^ 2 ≠ 0 := by positivity
  rw [cutoff, max_eq_right ht, div_self this, sub_self]

lemma cutoff_bound {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t) :
    |(t - t * cutoff c t) - cutoff c t * (t - t * cutoff c t)| ≤ c ^ 2 := by
  have hc2 : 0 < c ^ 2 := by positivity
  set m := max t (c ^ 2)
  have hm : 0 < m := lt_of_lt_of_le hc2 (le_max_right _ _)
  have h1 : (t - t * cutoff c t) - cutoff c t * (t - t * cutoff c t) = t * (c ^ 2 / m) ^ 2 := by
    unfold cutoff; ring
  rw [h1, abs_of_nonneg (by positivity)]
  have h2 : t * (c ^ 2 / m) ≤ c ^ 2 := by
    rw [mul_div_assoc', div_le_iff₀ hm]
    nlinarith [le_max_left t (c ^ 2)]
  have h3 : c ^ 2 / m ≤ 1 := (div_le_one hm).2 (le_max_right _ _)
  have h4 : 0 ≤ c ^ 2 / m := by positivity
  calc t * (c ^ 2 / m) ^ 2 = t * (c ^ 2 / m) * (c ^ 2 / m) := by ring
    _ ≤ c ^ 2 * 1 := by gcongr
    _ = c ^ 2 := mul_one _

omit [PartialOrder E] [StarOrderedRing E] in
/-- Each `x` differs from an element of the kernel by at most `‖φ x‖`, up to any `c`. -/
lemma exists_kernel_near (φ : D →⋆ₙₐ[ℂ] E) (x : D) {c : ℝ} (hc : 0 < c) (hx : ‖φ x‖ ≤ c) :
    ∃ j : D, φ j = 0 ∧ ‖x - j‖ ≤ c := by
  set h : D := star x * x
  have hh : 0 ≤ h := star_mul_self_nonneg x
  have hsa : IsSelfAdjoint h := IsSelfAdjoint.star_mul_self x
  have hk0 : cutoff c 0 = 0 := cutoff_eq_zero hc (by positivity)
  have hkc : ∀ s : Set ℝ, ContinuousOn (cutoff c) s := fun s => (continuous_cutoff hc).continuousOn
  set k : D := cfcₙ (cutoff c) h
  have hksa : star k = k := (cfcₙ_predicate (cutoff c) h : IsSelfAdjoint k).star_eq
  refine ⟨x * k, ?_, ?_⟩
  · have h1 : φ k = cfcₙ (cutoff c) (φ h) :=
      (φ.restrictScalars ℝ).map_cfcₙ (cutoff c) h (hkc _) hk0
        (continuous_starHom φ) hsa (hsa.map φ)
    have h2 : cfcₙ (cutoff c) (φ h) = 0 := by
      rw [cfcₙ_congr' (g := fun _ => (0 : ℝ)), cfcₙ_const_zero]
      intro t ht
      refine cutoff_eq_zero hc ?_
      have h3 : ‖t‖ ≤ ‖φ h‖ := quasispectrum.norm_le_norm_of_mem ht
      have h4 : ‖φ h‖ = ‖φ x‖ * ‖φ x‖ := by
        rw [map_mul, map_star, CStarRing.norm_star_mul_self]
      calc t ≤ ‖t‖ := le_abs_self t
        _ ≤ ‖φ x‖ * ‖φ x‖ := h4 ▸ h3
        _ ≤ c * c := by gcongr
        _ = c ^ 2 := (sq c).symm
    rw [map_mul, h1, h2, mul_zero]
  · have e1 : star (x - x * k) * (x - x * k) = (h - h * k) - k * (h - h * k) := by
      rw [star_sub, star_mul, hksa]
      simp only [h, sub_mul, mul_sub, mul_assoc]
      abel
    have e2 : (h - h * k) - k * (h - h * k) = cfcₙ
        (fun t => (t - t * cutoff c t) - cutoff c t * (t - t * cutoff c t)) h := by
      have c1 : ContinuousOn (fun t : ℝ => t * cutoff c t) (quasispectrum ℝ h) :=
        continuousOn_id.mul (hkc _)
      have c2 : ContinuousOn (fun t : ℝ => t - t * cutoff c t) (quasispectrum ℝ h) :=
        continuousOn_id.sub c1
      have m1 : cfcₙ (fun t => t * cutoff c t) h = h * k := by
        rw [cfcₙ_mul (fun t => t) (cutoff c) h continuousOn_id rfl (hkc _) hk0, cfcₙ_id' ℝ h]
      have m2 : cfcₙ (fun t => t - t * cutoff c t) h = h - h * k := by
        rw [cfcₙ_sub (fun t => t) (fun t => t * cutoff c t) h continuousOn_id rfl c1 (by simp),
          cfcₙ_id' ℝ h, m1]
      rw [cfcₙ_sub (fun t => t - t * cutoff c t) (fun t => cutoff c t * (t - t * cutoff c t)) h c2
        (by simp) ((hkc _).mul c2) (by simp), m2,
        cfcₙ_mul (cutoff c) (fun t => t - t * cutoff c t) h (hkc _) hk0 c2 (by simp), m2]
    have h5 : ‖x - x * k‖ * ‖x - x * k‖ ≤ c ^ 2 := by
      rw [← CStarRing.norm_star_mul_self, e1, e2]
      exact norm_cfcₙ_le fun t ht => cutoff_bound hc (quasispectrum_nonneg_of_nonneg h hh t ht)
    rw [← sq] at h5
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc.le two_ne_zero).1 h5

omit [NonUnitalCStarAlgebra E] [PartialOrder E] [StarOrderedRing E] in
/-- `‖y (1 - d)‖ ≤ ‖y‖` for `0 ≤ d ≤ 1`. -/
lemma norm_sub_mul_le {d : D} (hd : 0 ≤ d) (hd1 : ‖d‖ ≤ 1) (y : D) : ‖y - y * d‖ ≤ ‖y‖ := by
  have h := CStarAlgebra.norm_sub_mul_self_le_of_inr (star y) le_rfl hd hd1 (norm_nonneg y) (by
    rw [Unitization.inr_zero, sub_zero, mul_one, ← Unitization.inr_star, star_star,
      ← Unitization.inr_mul, Unitization.norm_inr, CStarRing.norm_self_mul_star, sq])
  have e : star (y - y * d) = star y - d * star y := by
    rw [star_sub, star_mul, (IsSelfAdjoint.of_nonneg hd).star_eq]
  rw [← norm_star, e]; exact h

end Lift

section MatrixLift

variable {B : Type v} [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
  {n : Type w} [Fintype n] [DecidableEq n]

/-- The scalar matrix of `b`, as a `*`-homomorphism. -/
noncomputable def diagHom : B →⋆ₙₐ[ℂ] CStarMatrix n n B where
  toFun b := CStarMatrix.ofMatrix fun i j => if i = j then b else 0
  map_smul' c b := by
    ext i j; show (if i = j then c • b else 0) = c • (if i = j then b else 0)
    split_ifs <;> simp
  map_zero' := by ext i j; show (if i = j then (0 : B) else 0) = 0; simp
  map_add' a b := by
    ext i j; show (if i = j then a + b else 0) = (if i = j then a else 0) + if i = j then b else 0
    split_ifs <;> simp
  map_mul' a b := by
    ext i j
    rw [CStarMatrix.mul_apply]
    show (if i = j then a * b else 0) =
      ∑ k, (if i = k then a else 0) * (if k = j then b else 0)
    simp [ite_mul]
  map_star' a := by
    ext i j
    rw [CStarMatrix.star_apply]
    show (if i = j then star a else 0) = star (if j = i then a else 0)
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]

omit [PartialOrder B] [StarOrderedRing B] in
lemma diagHom_apply (b : B) (i j : n) : diagHom b i j = if i = j then b else 0 := rfl

omit [PartialOrder B] [StarOrderedRing B] in
lemma mul_diagHom_apply (x : CStarMatrix n n B) (b : B) (i j : n) :
    (x * diagHom b : CStarMatrix n n B) i j = x i j * b := by
  rw [CStarMatrix.mul_apply, Finset.sum_eq_single j]
  · simp [diagHom_apply]
  · intro k _ hk; simp [diagHom_apply, hk]
  · simp

lemma diagHom_nonneg {b : B} (hb : 0 ≤ b) : 0 ≤ diagHom (n := n) b := by
  obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 hb
  rw [map_mul, map_star]
  exact star_mul_self_nonneg _

variable {J Q : Type v} [NonUnitalCStarAlgebra J] [PartialOrder J] [StarOrderedRing J]
  [NonUnitalCStarAlgebra Q] [PartialOrder Q] [StarOrderedRing Q]

theorem exists_unit_matrix {ι : J →⋆ₙₐ[ℂ] B} {π : B →⋆ₙₐ[ℂ] Q}
    (hex : ∀ b, π b = 0 ↔ b ∈ Set.range ι) (x : CStarMatrix n n B) {C ε : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) (hx : ‖CStarMatrix.mapₙₐ π x‖ ≤ C) :
    ∃ e : J, 0 ≤ ι e ∧ ‖ι e‖ ≤ 1 ∧ ‖x - x * diagHom (ι e)‖ ≤ C + ε := by
  obtain ⟨j, hj, hxj⟩ := exists_kernel_near (CStarMatrix.mapₙₐ (n := n) π) x
    (c := C + ε / 2) (by positivity) (by linarith)
  have hj' : ∀ r s, ∃ i : J, ι i = j r s := fun r s =>
    (hex _).1 (congrFun (congrFun hj r) s)
  choose i hi using hj'
  have hl := CStarAlgebra.increasingApproximateUnit J
  -- `j (1 - e)` tends to zero
  have hlim : Tendsto (fun e : J => j - j * diagHom (ι e)) (CStarAlgebra.approximateUnit J)
      (𝓝 0) := by
    have hent : ∀ r s, Tendsto (fun e : J => (j - j * diagHom (ι e) : CStarMatrix n n B) r s)
        (CStarAlgebra.approximateUnit J) (𝓝 0) := fun r s => by
      have h1 : ∀ e : J, (j - j * diagHom (ι e) : CStarMatrix n n B) r s = ι (i r s - i r s * e) := fun e => by
        rw [map_sub, map_mul, hi, ← mul_diagHom_apply]; rfl
      simp_rw [h1]
      have h2 : Tendsto (fun e : J => i r s - i r s * e) (CStarAlgebra.approximateUnit J)
          (𝓝 (i r s - i r s)) := tendsto_const_nhds.sub (hl.tendsto_mul_left (i r s))
      rw [sub_self] at h2
      have h3 := ((continuous_starHom ι).tendsto 0).comp h2
      rw [map_zero] at h3
      exact h3
    exact tendsto_pi_nhds.2 fun r => tendsto_pi_nhds.2 fun s => hent r s
  have hsmall : ∀ᶠ e in CStarAlgebra.approximateUnit J, ‖j - j * diagHom (ι e)‖ < ε / 2 := by
    have := hlim.norm
    rw [norm_zero] at this
    exact this.eventually (gt_mem_nhds (by positivity))
  obtain ⟨e, he1, he2, he3⟩ := (hsmall.and (hl.eventually_nonneg.and hl.eventually_norm)).exists
  have hιe : 0 ≤ ι e := by
    obtain ⟨c, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.1 he2
    rw [map_mul, map_star]; exact star_mul_self_nonneg _
  have hιe1 : ‖ι e‖ ≤ 1 := (NonUnitalStarAlgHom.norm_apply_le ι e).trans he3
  refine ⟨e, hιe, hιe1, ?_⟩
  have e1 : x - x * diagHom (ι e) =
      ((x - j) - (x - j) * diagHom (ι e)) + (j - j * diagHom (ι e)) := by
    rw [sub_mul]; abel
  calc ‖x - x * diagHom (ι e)‖ ≤ ‖(x - j) - (x - j) * diagHom (ι e)‖ +
        ‖j - j * diagHom (ι e)‖ := by rw [e1]; exact norm_add_le _ _
    _ ≤ ‖x - j‖ + ε / 2 := by
        gcongr
        exact norm_sub_mul_le (diagHom_nonneg hιe)
          ((NonUnitalStarAlgHom.norm_apply_le (diagHom (n := n)) (ι e)).trans hιe1) _
    _ ≤ C + ε := by linarith

end MatrixLift

end PropA
