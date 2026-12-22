import Mathlib

/-!
Frozen reference statements. Compiled before `Solution.lean` existed.
Beam-spreading theorem of the paper in the parallel frame of the screen space.
-/

namespace Challenge

open Matrix

/-- `A` solves `A'' + R A = 0` on `[0,∞)` with first derivative `A'`, `A(0) = 0`,
`R` symmetric with nonnegative trace (null energy condition), and `A(s)` is invertible
for `s > 0` (no conjugate points). The derivatives at `0` are one-sided. -/
structure IsBeam (R A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ) : Prop where
  deriv_A : ∀ s, 0 ≤ s → ∀ i j,
    HasDerivWithinAt (fun u => A u i j) (A' s i j) (Set.Ici 0) s
  deriv_A' : ∀ s, 0 ≤ s → ∀ i j,
    HasDerivWithinAt (fun u => A' u i j) (-(R s * A s) i j) (Set.Ici 0) s
  symm : ∀ s, 0 ≤ s → (R s)ᵀ = R s
  nec : ∀ s, 0 ≤ s → 0 ≤ (R s).trace
  vertex : A 0 = 0
  noConj : ∀ s, 0 < s → (A s).det ≠ 0

/-- Euclidean norm on the screen. -/
noncomputable def nrm (x : Fin 2 → ℝ) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2)

/-- The spreading exponent. -/
noncomputable def c : ℝ := (1 + Real.sqrt 2) / 2

/-- `‖A(s₂)A(s₁)⁻¹‖ ≤ e^{√2} (s₂/s₁)^c`, written for each vector. -/
def spreading : Prop :=
  ∀ R A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ, IsBeam R A A' →
    ∀ s₁ s₂ : ℝ, 0 < s₁ → s₁ ≤ s₂ → ∀ x : Fin 2 → ℝ,
      nrm ((A s₂ * (A s₁)⁻¹) *ᵥ x) ≤ Real.exp (Real.sqrt 2) * (s₂ / s₁) ^ c * nrm x

/-- Sharpness: a trace-free `R` whose beam has growth at least `2^{-c}(s₂/s₁)^c`. -/
def sharp : Prop :=
  ∃ R A A' : ℝ → Matrix (Fin 2) (Fin 2) ℝ, IsBeam R A A' ∧ A' 0 = 1 ∧
    (∀ s, 0 ≤ s → (R s).trace = 0) ∧
    ∀ s₁ s₂ : ℝ, 1 ≤ s₁ → s₁ ≤ s₂ → ∃ x : Fin 2 → ℝ, 0 < nrm x ∧
      (2 : ℝ) ^ (-c) * (s₂ / s₁) ^ c * nrm x ≤ nrm ((A s₂ * (A s₁)⁻¹) *ᵥ x)

def frozen : Prop := spreading ∧ sharp

end Challenge
