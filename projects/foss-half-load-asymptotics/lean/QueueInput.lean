import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.List.Sort

namespace FossHalfLoad

open Filter MeasureTheory
open scoped ENNReal Topology

/-- The service joins the least workload. The next arrival sees the
    remaining positive workloads, sorted. -/
def queueStep {R : Type*} [LinearOrder R] [Sub R] [Add R] [Zero R]
    (b a : R) : List R → List R
  | [] => []
  | w :: ws =>
    (((w + b) :: ws).map (fun u => max 0 (u - a))).insertionSort (· ≤ ·)

/-- Start empty just before arrival `-n` and observe just before arrival zero.
    `A i` is the gap after arrival `i`. -/
def fromEmpty {R : Type*} [LinearOrder R] [Sub R] [Add R] [Zero R]
    (s n : ℕ) (A B : ℤ → R) : List R :=
  (List.range n).foldl
    (fun w (j : ℕ) => let i : ℤ := (j : ℤ) - (n : ℤ); queueStep (B i) (A i) w)
    (List.replicate s 0)

noncomputable section

/-- Supremum of the waiting times obtained by increasing the empty past.
    An infinite workload must not be converted to zero. -/
def wait {Ω : Type*} (s : ℕ) (A B : ℤ → Ω → ℝ) (ω : Ω) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal ((fromEmpty s n (fun i => A i ω) (fun i => B i ω)).headD 0)

def tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (x : ℝ) : ℝ :=
  (μ {ω | x < X ω}).toReal

def waitTail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (s : ℕ) (A B : ℤ → Ω → ℝ) (x : ℝ) : ℝ :=
  (μ {ω | ENNReal.ofReal x < wait s A B ω}).toReal

def IsSlowlyVarying (ℓ : ℝ → ℝ) : Prop :=
  (∀ᶠ x in atTop, 0 < ℓ x) ∧
    ∀ u : ℝ, 0 < u → Tendsto (fun x => ℓ (u * x) / ℓ x) atTop (𝓝 1)

def RegularServiceTail (α : ℝ) (F : ℝ → ℝ) : Prop :=
  ∃ ℓ : ℝ → ℝ, IsSlowlyVarying ℓ ∧ ∀ᶠ x in atTop, F x = x ^ (-α) * ℓ x

/-- Independence on the sum index covers both input sequences together. -/
structure QueueInput {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℤ → Ω → ℝ) (ρ : ℝ) : Prop where
  measurableA : ∀ i, Measurable (A i)
  measurableB : ∀ i, Measurable (B i)
  nonnegativeA : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ A i ω
  nonnegativeB : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ B i ω
  sameA : ∀ i, μ.map (A i) = μ.map (A 0)
  sameB : ∀ i, μ.map (B i) = μ.map (B 0)
  independent : ProbabilityTheory.iIndepFun (fun j : ℤ ⊕ ℤ => Sum.elim A B j) μ
  integrableA : Integrable (A 0) μ
  integrableB : Integrable (B 0) μ
  meanA : ∫ ω, A 0 ω ∂μ = 1
  meanB : ∫ ω, B 0 ω ∂μ = ρ

end

section Controls

example : queueStep (5 : ℤ) 3 [1, 4] = [1, 3] := by decide +kernel
example : queueStep (5 : ℤ) 3 [1, 4] ≠ [0, 6] := by decide +kernel

private def exampleA (i : ℤ) : ℤ := if i = -1 then 1 else 0
private def exampleB (i : ℤ) : ℤ := if i = -1 then 2 else 5

example : fromEmpty 2 0 exampleA exampleB = [0, 0] := by decide +kernel
example : fromEmpty 2 1 exampleA exampleB = [0, 1] := by decide +kernel
example : fromEmpty 2 2 exampleA exampleB = [1, 4] := by decide +kernel

end Controls

end FossHalfLoad
