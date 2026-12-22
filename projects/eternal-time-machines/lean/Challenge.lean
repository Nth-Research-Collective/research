import Mathlib.Analysis.Real.Sqrt

namespace Challenge

noncomputable section

def flatD (s w : ℝ) : ℝ :=
  let q := s - 1
  s * ((2 - q)^2 + 12*q*w + 3*q^2*w) + 16*q*(1 - w)

def flatC (s w : ℝ) : ℝ :=
  let q := s - 1
  225*q*(1 - w)*s^5 + 16*s^4*((2 - 4*q)^2 + 24*q*w - 12*q^2*w)

def warpA (x : ℝ) : ℝ := (1 + x + x^2) / (1 + x)

def warpU (x w : ℝ) : ℝ := 256*(4*w + (1 - w)*(1 - x^2 + x^3))

def warpV (x w : ℝ) : ℝ :=
  256*(4*w + (1 - w)*(16*x^3 + (1 - x^2)*(2*warpA x + 3*x)^2))

def flat : Prop :=
  ∀ (s w : ℝ), 1 ≤ s → 0 ≤ w → w ≤ 1 →
    0 < flatD s w ∧ 4 * flatC s w < 6400 * (flatD s w)^2

def warped : Prop :=
  ∀ (x w : ℝ), 0 ≤ x → x ≤ 1 → 0 ≤ w → w ≤ 1 →
    max (6*x) (9*x - warpA x) < warpU x w / 2 - Real.sqrt (warpV x w)

def frozen : Prop := flat ∧ warped

end

end Challenge

#check Challenge.frozen
