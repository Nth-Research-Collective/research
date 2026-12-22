import LeeYang.HeatOps

/-! The uniform measure on the sphere: invariance and the mean of a polynomial. -/

open MvPolynomial Finset Filter Topology MeasureTheory

set_option linter.unusedSimpArgs false

namespace LeeYang

variable {m : ℕ}

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ
local notation "ES" m => EuclideanSpace ℝ (Fin (m + 2))

instance sigma_prob (m : ℕ) : IsProbabilityMeasure (sigma m) := by
  constructor
  rw [sigma, Measure.smul_apply, smul_eq_mul]
  refine ENNReal.inv_mul_cancel ?_ (measure_ne_top _ _)
  rw [Measure.measure_univ_ne_zero]
  exact Measure.toSphere_ne_zero _

/-- An isometry acting on the sphere. -/
noncomputable def sphMap (U : (ES m) ≃ₗᵢ[ℝ] (ES m)) (s : Sph m) : Sph m :=
  ⟨U s, by have := s.2; rw [mem_sphere_zero_iff_norm] at this ⊢; rw [U.norm_map, this]⟩

theorem continuous_sphMap (U : (ES m) ≃ₗᵢ[ℝ] (ES m)) : Continuous (sphMap U) :=
  Continuous.subtype_mk (U.continuous.comp continuous_subtype_val) _

theorem sigma_invariant (U : (ES m) ≃ₗᵢ[ℝ] (ES m)) :
    MeasurePreserving (sphMap U) (sigma m) (sigma m) := by
  refine ⟨(continuous_sphMap U).measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply (continuous_sphMap U).measurable hs, sigma, Measure.smul_apply,
    Measure.smul_apply, Measure.toSphere_apply' _ hs,
    Measure.toSphere_apply' _ ((continuous_sphMap U).measurable hs)]
  congr 2
  conv_rhs => rw [← U.measurePreserving.measure_preimage_equiv
    (f := U.toHomeomorph.toMeasurableEquiv)]
  congr 1
  ext x
  simp only [Set.mem_smul, Set.mem_image, Set.mem_preimage]
  constructor
  · rintro ⟨r, hr, y, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨r, hr, _, ⟨sphMap U z, hz, rfl⟩, (U.map_smul r (z : ES m)).symm⟩
  · rintro ⟨r, hr, y, ⟨z, hz, rfl⟩, h⟩
    refine ⟨r, hr, _, ⟨sphMap U.symm z, ?_, rfl⟩, ?_⟩
    · have : sphMap U (sphMap U.symm z) = z := Subtype.ext (U.apply_symm_apply _)
      show sphMap U (sphMap U.symm z) ∈ s
      rw [this]; exact hz
    · apply U.injective
      show U (r • U.symm z) = U x
      rw [U.map_smul, U.apply_symm_apply]; exact h

theorem integral_sphMap (U : (ES m) ≃ₗᵢ[ℝ] (ES m)) {F : Sph m → ℂ} (hF : Continuous F) :
    ∫ s, F (sphMap U s) ∂(sigma m) = ∫ s, F s ∂(sigma m) := by
  have h := (sigma_invariant U).map_eq
  conv_rhs => rw [← h]
  rw [integral_map (continuous_sphMap U).aemeasurable hF.aestronglyMeasurable]

theorem continuous_onSphere : Continuous (onSphere : Sph m → _) := by
  refine continuous_pi fun o => ?_
  cases o with
  | none => exact continuous_const
  | some i =>
    show Continuous fun s : Sph m => (((s : ES m) i : ℝ) : ℂ)
    fun_prop

theorem continuous_eval_onSphere (P : PolyS m) :
    Continuous fun s : Sph m => eval (onSphere s) P :=
  (MvPolynomial.continuous_eval P).comp continuous_onSphere

theorem bdd_onSphere {F : Sph m → ℂ} (hF : Continuous F) : ∃ K, ∀ s, ‖F s‖ ≤ K := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact ⟨K, fun s => hK s (Set.mem_univ _)⟩

theorem integrable_sph {F : Sph m → ℂ} (hF : Continuous F) : Integrable F (sigma m) := by
  obtain ⟨K, hK⟩ := bdd_onSphere hF
  exact Integrable.of_bound hF.aestronglyMeasurable K (Eventually.of_forall hK)

/-- The mean of a polynomial over the real sphere. -/
noncomputable def mean (m : ℕ) : (PolyS m) →ₗ[ℂ] ℂ where
  toFun P := ∫ s, eval (onSphere s) P ∂(sigma m)
  map_add' P Q := by
    simp only [map_add]
    exact integral_add (integrable_sph (continuous_eval_onSphere P))
      (integrable_sph (continuous_eval_onSphere Q))
  map_smul' c P := by
    simp only [smul_eval, RingHom.id_apply, smul_eq_mul]
    exact integral_const_mul _ _

theorem mean_apply (P : PolyS m) : mean m P = ∫ s, eval (onSphere s) P ∂(sigma m) := rfl

theorem onSphere_cone (s : Sph m) :
    ∑ k : Fin (m + 2), onSphere s (some k) ^ 2 = onSphere s none ^ 2 := by
  have h := s.2
  rw [mem_sphere_zero_iff_norm] at h
  have h1 := EuclideanSpace.real_norm_sq_eq (s : ES m)
  rw [h, one_pow] at h1
  show ∑ k : Fin (m + 2), (((s : ES m) k : ℝ) : ℂ) ^ 2 = 1 ^ 2
  rw [one_pow]; exact_mod_cast h1.symm

/-! ### Rotations in a coordinate plane -/

/-- The rotation by the angle `θ` in the plane of the coordinates `i ≠ j`. -/
noncomputable def rotFun (i j : Fin (m + 2)) (θ : ℝ) (x : Fin (m + 2) → ℝ) : Fin (m + 2) → ℝ :=
  fun k => if k = j then Real.cos θ * x j + Real.sin θ * x i
    else if k = i then Real.cos θ * x i - Real.sin θ * x j else x k

theorem sum_rot {i j : Fin (m + 2)} (hij : i ≠ j) (f : Fin (m + 2) → ℂ) :
    ∑ k, f k = f j + (f i + ∑ k ∈ ((univ : Finset (Fin (m + 2))).erase j).erase i, f k) := by
  classical
  have hi' : i ∈ (univ : Finset (Fin (m + 2))).erase j := by simp [hij]
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ hi']

theorem rotFun_sq {i j : Fin (m + 2)} (hij : i ≠ j) (θ : ℝ) (x : Fin (m + 2) → ℝ) :
    ∑ k, rotFun i j θ x k ^ 2 = ∑ k, x k ^ 2 := by
  classical
  have hi' : i ∈ (univ : Finset (Fin (m + 2))).erase j := by simp [hij]
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase _ _ hi', ← add_sum_erase _ _ hi']
  have e1 : ∑ k ∈ ((univ : Finset (Fin (m + 2))).erase j).erase i, rotFun i j θ x k ^ 2 =
      ∑ k ∈ ((univ : Finset (Fin (m + 2))).erase j).erase i, x k ^ 2 := by
    refine sum_congr rfl fun k hk => ?_
    simp only [mem_erase, mem_univ, and_true] at hk
    rw [rotFun, if_neg hk.2, if_neg hk.1]
  rw [e1]
  simp only [rotFun, if_true, if_neg hij]
  linear_combination (x i ^ 2 + x j ^ 2) * Real.sin_sq_add_cos_sq θ

noncomputable def rotLin (i j : Fin (m + 2)) (θ : ℝ) : (ES m) →ₗ[ℝ] (ES m) where
  toFun x := WithLp.toLp 2 (rotFun i j θ x)
  map_add' x y := by
    ext k; simp only [rotFun, PiLp.add_apply]; split_ifs <;> ring
  map_smul' c x := by
    ext k; simp only [rotFun, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

noncomputable def rotIso {i j : Fin (m + 2)} (hij : i ≠ j) (θ : ℝ) : (ES m) ≃ₗᵢ[ℝ] (ES m) :=
  LinearIsometry.toLinearIsometryEquiv
    { rotLin i j θ with
      norm_map' := fun x => by
        have h : ‖rotLin i j θ x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
          exact rotFun_sq hij θ x
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h } rfl

theorem rotIso_apply {i j : Fin (m + 2)} (hij : i ≠ j) (θ : ℝ) (x : ES m) (k : Fin (m + 2)) :
    rotIso hij θ x k = rotFun i j θ x k := rfl

theorem hasDerivAt_rot {i j : Fin (m + 2)} (hij : i ≠ j) (P : PolyS m) (s : Sph m) (θ : ℝ) :
    HasDerivAt (fun θ => eval (onSphere (sphMap (rotIso hij θ) s)) P)
      (eval (onSphere (sphMap (rotIso hij θ) s)) (rot i j P)) θ := by
  classical
  set x : ES m := (s : ES m)
  set y := onSphere (sphMap (rotIso hij θ) s) with hy
  let y' : Option (Fin (m + 2)) → ℂ := fun o => o.elim 0 fun k =>
    if k = j then y (some i) else if k = i then - y (some j) else 0
  have hyi : y (some i) = ((Real.cos θ * x i - Real.sin θ * x j : ℝ) : ℂ) := by
    show ((rotFun i j θ x i : ℝ) : ℂ) = _
    rw [rotFun, if_neg hij, if_pos rfl]
  have hyj : y (some j) = ((Real.cos θ * x j + Real.sin θ * x i : ℝ) : ℂ) := by
    show ((rotFun i j θ x j : ℝ) : ℂ) = _
    rw [rotFun, if_pos rfl]
  have hd := hasDerivAt_eval P (fun θ => onSphere (sphMap (rotIso hij θ) s)) y' θ (by
    intro o
    cases o with
    | none => exact hasDerivAt_const _ _
    | some k =>
      show HasDerivAt (fun θ => ((rotFun i j θ x k : ℝ) : ℂ)) _ θ
      show HasDerivAt _ (if k = j then y (some i) else if k = i then - y (some j) else 0) θ
      by_cases h1 : k = j
      · rw [if_pos h1, hyi]
        refine HasDerivAt.ofReal_comp ?_
        simp only [rotFun, if_pos h1]
        have := ((Real.hasDerivAt_cos θ).mul_const (x j)).add
          ((Real.hasDerivAt_sin θ).mul_const (x i))
        exact this.congr_deriv (by ring)
      · rw [if_neg h1]
        by_cases h2 : k = i
        · rw [if_pos h2, hyj, ← Complex.ofReal_neg]
          refine HasDerivAt.ofReal_comp ?_
          simp only [rotFun, if_neg h1, if_pos h2]
          have := ((Real.hasDerivAt_cos θ).mul_const (x i)).sub
            ((Real.hasDerivAt_sin θ).mul_const (x j))
          exact this.congr_deriv (by ring)
        · rw [if_neg h2]
          simp only [rotFun, if_neg h1, if_neg h2]
          exact hasDerivAt_const _ _)
  convert hd using 1
  rw [D1, Fintype.sum_option, sum_rot hij,
    sum_eq_zero (s := ((univ : Finset (Fin (m + 2))).erase j).erase i)]
  · have ej : y' (some j) = y (some i) := if_pos rfl
    have ei : y' (some i) = - y (some j) := (if_neg hij).trans (if_pos rfl)
    rw [ej, ei]
    simp only [rot, map_sub, map_mul, eval_X]
    show _ = (0 : ℂ) * _ + _
    ring
  · intro k hk
    simp only [mem_erase, mem_univ, and_true] at hk
    have : y' (some k) = 0 := (if_neg hk.2).trans (if_neg hk.1)
    rw [this, zero_mul]

theorem mean_rot (i j : Fin (m + 2)) (P : PolyS m) : mean m (rot i j P) = 0 := by
  by_cases hij : i = j
  · subst hij; simp [rot]
  obtain ⟨K, hK⟩ := bdd_onSphere (continuous_eval_onSphere (rot i j P))
  have hc : ∀ (Q : PolyS m) (θ : ℝ),
      Continuous fun s => eval (onSphere (sphMap (rotIso hij θ) s)) Q := fun Q θ =>
    (continuous_eval_onSphere Q).comp (continuous_sphMap _)
  have h := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := sigma m) (𝕜 := ℝ)
    (F := fun θ s => eval (onSphere (sphMap (rotIso hij θ) s)) P)
    (F' := fun θ s => eval (onSphere (sphMap (rotIso hij θ) s)) (rot i j P))
    (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => K) univ_mem
    (Eventually.of_forall fun θ => (hc P θ).aestronglyMeasurable)
    (integrable_sph (hc P 0)) (hc _ 0).aestronglyMeasurable
    (Eventually.of_forall fun s θ _ => hK _) (integrable_const K)
    (Eventually.of_forall fun s θ _ => hasDerivAt_rot hij P s θ)).2
  have h1 : (fun θ : ℝ => ∫ s, eval (onSphere (sphMap (rotIso hij θ) s)) P ∂(sigma m)) =
      fun _ => mean m P := by
    funext θ
    exact integral_sphMap (rotIso hij θ) (continuous_eval_onSphere P)
  rw [h1] at h
  have h2 := h.unique (hasDerivAt_const _ _)
  rw [← h2]
  exact (integral_sphMap (rotIso hij 0) (continuous_eval_onSphere (rot i j P))).symm

/-- The Laplacian has mean zero. -/
theorem mean_lap (P : PolyS m) : mean m (lap P) = 0 := by
  have h1 : mean m ((2 : ℂ) • lap P) = 0 := by
    rw [two_lap, map_add, map_sum, sum_eq_zero fun i _ => ?_, zero_add, map_smul, mean_apply]
    · have : ∀ s : Sph m, eval (onSphere s) ((X none ^ 2 - ∑ i : Fin (m + 2), X (some i) ^ 2) *
          ∑ j, pderiv (some j) (pderiv (some j) P)) = 0 := by
        intro s
        rw [map_mul, map_sub, map_pow, eval_X, map_sum]
        simp only [map_pow, eval_X]
        rw [onSphere_cone, sub_self, zero_mul]
      simp only [this, integral_zero, smul_zero]
    · rw [map_sum]; exact sum_eq_zero fun j _ => mean_rot i j _
  rw [map_smul, smul_eq_mul] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

theorem mean_X0 (N : ℕ) : mean m (X none ^ N) = 1 := by
  have : ∀ s : Sph m, eval (onSphere s) (X none ^ N) = 1 := fun s => by
    rw [map_pow, eval_X]; exact one_pow _
  rw [mean_apply]; simp only [this]; simp

end LeeYang
