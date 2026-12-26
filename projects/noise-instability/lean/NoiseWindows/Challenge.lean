import NoiseWindows.Statement

/-! # The claim, compiled from the definitions of `Statement` alone, before any proof is imported -/

/-- The outside theorems imply Theorems 1 and 2. -/
def Challenge.frozen : Prop :=
  NoiseWindows.OutsideTheorems →
    NoiseWindows.Statement.windows ∧ NoiseWindows.Statement.undecidable
