import Mathlib

/-! Definitions used in the statements.  The number of spin components is `D = m + 2`, so that
`m : ℕ` ranges over all `D ≥ 2`.  Component `0` is the first one and the components `i.succ`,
`i : Fin (m + 1)`, are the transverse ones. -/

open MvPolynomial MeasureTheory

namespace LeeYang

/-- The tube `Ω = {h ∈ ℂ^D : Re h₁ > |Im h_⊥|}`. -/
def Omega (m : ℕ) : Set (Fin (m + 2) → ℂ) :=
  {h | Real.sqrt (∑ i : Fin (m + 1), (h i.succ).im ^ 2) < (h 0).re}

/-- The unit sphere `S^{D-1}` in `ℝ^D`. -/
abbrev Sph (m : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1

/-- The uniform probability measure on `S^{D-1}`. -/
noncomputable def sigma (m : ℕ) : Measure (Sph m) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere

/-- The point `(X₀(q), X(q)) = (1 + q·q, 1 - q·q, 2 q)`; `none` is the index of `X₀`. -/
noncomputable def Xq {m : ℕ} (q : Fin (m + 1) → ℂ) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim (1 + ∑ i, q i ^ 2) (Fin.cons (1 - ∑ i, q i ^ 2) fun i => 2 * q i)

/-- The Lie norm `L(q) = (|q|² + (|q|⁴ - |q·q|²)^{1/2})^{1/2}`. -/
noncomputable def lieNorm {m : ℕ} (q : Fin (m + 1) → ℂ) : ℝ :=
  Real.sqrt (∑ i, ‖q i‖ ^ 2 + Real.sqrt ((∑ i, ‖q i‖ ^ 2) ^ 2 - ‖∑ i, q i ^ 2‖ ^ 2))

/-- The Euler operator `E = ∑ⱼ sⱼ ∂ⱼ` in the variables `s₁, …, s_D`. -/
noncomputable def euler {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Option (Fin (m + 2))) ℂ :=
  ∑ j, X (some j) * pderiv (some j) P

/-- The Laplacian of the sphere, `∑ⱼ ∂ⱼ² - E² - (D - 2) E`, on homogeneous polynomials in
`(X₀, X)`; the first term carries `X₀²`, which is `1` on the sphere. -/
noncomputable def lap {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Option (Fin (m + 2))) ℂ :=
  X none ^ 2 * ∑ j, pderiv (some j) (pderiv (some j) P) - euler (euler P) - (m : ℂ) • euler P

/-- The value at `x` of `e^{tΔ} P = ∑ₖ tᵏ Δᵏ P / k!`. -/
noncomputable def heat {m : ℕ} (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (t : ℝ)
    (x : Option (Fin (m + 2)) → ℂ) : ℂ :=
  ∑' k : ℕ, ((t ^ k / (k.factorial : ℝ) : ℝ) : ℂ) * eval x (lap^[k] P)

/-- The point `(1, s)` for `s` on the real sphere. -/
noncomputable def onSphere {m : ℕ} (s : Sph m) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim 1 fun i => ((s : EuclideanSpace ℝ (Fin (m + 2))) i : ℂ)

end LeeYang
