import QueueInput
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

namespace FossHalfLoad

open Filter MeasureTheory
open scoped ENNReal Topology

noncomputable section

def equivTail (P R : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < R x) ∧ Tendsto (fun x => P x / R x) atTop (𝓝 1)

def H (F : ℝ → ℝ) (x : ℝ) : ℝ := x * F x

def V {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (A₀ B₀ : Ω → ℝ)
    (k x : ℝ) : ℝ :=
  let net := fun ω => B₀ ω - k * A₀ ω
  ∫ ω, Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω ∂μ

def T (α : ℝ) (F variance : ℝ → ℝ) (x : ℝ) : ℝ :=
  if α < 2 then 1 / F x else x ^ (2 : ℕ) / variance x

def bm (m : ℕ) (β : ℝ) : ℝ :=
  1 / ((Nat.factorial (m - 1) : ℝ) * β ^ (m - 1))

/-- The rational-time coordinates of the limiting process. -/
abbrev Path := ℚ → ℝ

def supOnUnit (f : Path) : ℝ :=
  sSup (f '' Set.Icc (0 : ℚ) 1)

def characteristicExponent (α u : ℝ) : ℂ :=
  if α < 2 then
    ∫ z in Set.Ioi (0 : ℝ),
      ((α * z ^ (-α - 1) : ℝ) : ℂ) *
        (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 -
          ((u * z : ℝ) : ℂ) * Complex.I)
  else ((-(u ^ (2 : ℕ)) / 2 : ℝ) : ℂ)

/-- Independence and the characteristic function fix every rational-time
    increment law. The support and boundedness clauses describe the paths on
    the unit interval. The conclusion also requires existence of this law. -/
def CriticalLaw (α : ℝ) (ν : Measure Path) : Prop :=
  IsProbabilityMeasure ν ∧
  (∀ᵐ f ∂ν, f 0 = 0 ∧ BddAbove (f '' Set.Icc (0 : ℚ) 1)) ∧
  (∀ a b : ℚ, 0 ≤ a → a ≤ b → ∀ u : ℝ,
    (∫ f : Path, Complex.exp (((u * (f b - f a) : ℝ) : ℂ) * Complex.I) ∂ν) =
      Complex.exp (((((b - a : ℚ) : ℝ) : ℂ)) * characteristicExponent α u)) ∧
  ∀ (n : ℕ) (a : Fin (n + 1) → ℚ), StrictMono a → 0 ≤ a 0 →
    ProbabilityTheory.iIndepFun (fun (i : Fin n) (f : Path) => f (a i.succ) - f (a i.castSucc)) ν

def Mpower (k q : ℝ) (f : Path) : ℝ := (supOnUnit f / k) ^ q

def criticalMoment (ν : Measure Path) (k q : ℝ) : ℝ := ∫ f, Mpower k q f ∂ν

def Iterm (F time : ℝ → ℝ) (k β : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  bm m β * F (k * x) * (∫ u in x..time x, H F u ^ m)

def Jterm (F time : ℝ → ℝ) (α k : ℝ) (m : ℕ) (ν : Measure Path) (x : ℝ) : ℝ :=
  let β := α - 1
  let p := (m : ℝ) * β
  bm m β / p * criticalMoment ν k (min α 2 * p) * H F (time x) ^ m

end

end FossHalfLoad
