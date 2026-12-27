import Geometry

/-!
# Conical geodesic bicombings

After Corollary 3.2 the paper says that its argument for Busemann convex spaces "works for a conical
geodesic bicombing". This is not a numbered statement. Here is the proof.
-/

open Set

universe u

namespace PropA

/-- A conical geodesic bicombing (Descombes and Lang): a choice of a constant-speed geodesic
`σ x y` from `x` to `y` for each pair of points, with the conical inequality. -/
def IsConicalBicombing {X : Type u} [MetricSpace X] (σ : X → X → ℝ → X) : Prop :=
  (∀ x y, IsGeodesicPath (σ x y) x y) ∧
    ∀ x y x' y', ∀ t ∈ Icc (0 : ℝ) 1,
      dist (σ x y t) (σ x' y' t) ≤ (1 - t) * dist x x' + t * dist y y'

variable {X : Type u} [MetricSpace X]

/-- The radial inequalities hold with `E = 1` and `D = 0`. -/
theorem IsConicalBicombing.radial {σ : X → X → ℝ → X} (h : IsConicalBicombing σ) :
    RadialHypotheses X 1 0 := by
  refine ⟨fun t p x => σ p x t, fun t ht p x y => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨h0, -, h2⟩ := h.1 p x
    have := h2 0 ⟨le_rfl, zero_le_one⟩ t ht
    rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
    linarith
  · obtain ⟨-, h1, h2⟩ := h.1 p x
    have := h2 1 ⟨zero_le_one, le_rfl⟩ t ht
    rw [h1, abs_of_nonneg (by linarith [ht.2])] at this
    linarith
  · have := h.2 p x p y t ht
    rw [dist_self] at this
    linarith

/-- A space of bounded geometry with a conical geodesic bicombing has the conclusions of
Corollary 3.2. -/
theorem conicalBicombing_conclusion [Nonempty X] (hB : BoundedGeometry X) {σ : X → X → ℝ → X}
    (h : IsConicalBicombing σ) : SpaceConclusion X :=
  spaceConclusion_of_radial le_rfl le_rfl h.radial hB

/-- Example: the straight lines in the real line. -/
theorem isConicalBicombing_real :
    IsConicalBicombing fun x y t : ℝ => (1 - t) * x + t * y := by
  refine ⟨fun x y => ⟨by ring, by ring, fun s _ t _ => ?_⟩, fun x y x' y' t ht => ?_⟩
  · rw [Real.dist_eq, Real.dist_eq, ← abs_mul, ← abs_neg]
    congr 1; ring
  · rw [Real.dist_eq, Real.dist_eq, Real.dist_eq]
    calc _ = |(1 - t) * (x - x') + t * (y - y')| := by congr 1; ring
      _ ≤ |(1 - t) * (x - x')| + |t * (y - y')| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2])]

#print axioms conicalBicombing_conclusion

end PropA
