import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
Frozen scalar target for the stationary horizon inequality.
All geometric inputs are hypotheses. The variable `genus` is the genus of
the closed connected oriented cut. `B` and `C` are the integrated nonnegative
normal connection and stress terms. No geometry is defined in this module.
-/
namespace Challenge

def frozen : Prop :=
  ∀ (A κ lam B C : ℝ) (genus : ℕ),
    0 < A → 0 < κ → 0 ≤ B → 0 ≤ C →
    16 * Real.pi * κ ^ 2 ≤ A * (max lam 0) ^ 2 →
    A * lam = 4 * Real.pi * (1 - (genus : ℝ)) - B - C →
    0 < lam ∧ genus = 0 ∧
    κ * Real.sqrt (A / Real.pi) ≤ 1 - (B + C) / (4 * Real.pi) ∧
    κ ^ 2 * A ≤ Real.pi ∧
    (κ ^ 2 * A = Real.pi → B = 0 ∧ C = 0 ∧ A * lam = 4 * Real.pi)

end Challenge
