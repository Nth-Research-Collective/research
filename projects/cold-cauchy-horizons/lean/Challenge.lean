import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Set

namespace Challenge

/-- Scalar data supplied by the contact estimate and Raychaudhuri comparison. -/
def Contact (n b c : ℝ) (theta dTheta ric : ℝ → ℝ) : Prop :=
  c ≤ -theta 0 ∧
  (∀ s ∈ Icc 0 b, HasDerivAt theta (dTheta s) s) ∧
  ContinuousOn dTheta (Icc 0 b) ∧ ContinuousOn ric (Icc 0 b) ∧
  (∀ s ∈ Icc 0 b, dTheta s ≤ -(theta s)^2 / n - ric s)

def IndexComparison : Prop :=
  ∀ (n b c : ℝ) (theta dTheta ric phi dPhi : ℝ → ℝ),
    0 < n → 0 < b → Contact n b c theta dTheta ric →
    phi 0 = 1 → phi b = 0 →
    (∀ s ∈ Icc 0 b, HasDerivAt phi (dPhi s) s) →
    ContinuousOn dPhi (Icc 0 b) →
    c ≤ ∫ s in 0..b, (n * (dPhi s)^2 - ric s * (phi s)^2)

/-- Each subcritical `c` has arbitrarily long contact segments. Their Ricci
negative-part integrals have a common bound `N`. -/
def LongContacts (n a w N : ℝ) : Prop :=
  ∀ c, 0 < c → c < a / w → ∀ R, 0 < R →
    ∃ b : ℝ, R < b ∧ ∃ theta dTheta ric : ℝ → ℝ,
      Contact n b c theta dTheta ric ∧
      (∫ s in 0..b, max 0 (-ric s)) ≤ N

def IntegralComparison : Prop :=
  ∀ (n a w N : ℝ), 0 < n → 0 < a → 0 < w → 0 ≤ N →
    LongContacts n a w N → a / w ≤ N

/-- The scalar index estimate and its integrated negative-curvature consequence. -/
def frozen : Prop := IndexComparison ∧ IntegralComparison

end Challenge
