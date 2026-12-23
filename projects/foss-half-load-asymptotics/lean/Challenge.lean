import Fluid
import Critical

open Filter MeasureTheory
open scoped ENNReal Topology

namespace FossHalfLoad

noncomputable section

def positiveFinite (C : ℝ≥0∞) : Prop := 0 < C ∧ C < ∞

def nonintegerTails (s : ℕ) (ρ α : ℝ) (F delay : ℝ → ℝ) : Prop :=
  let m := s - ⌊ρ⌋₊
  let C := fluidCoefficient s ρ α m
  positiveFinite C ∧ equivTail delay (fun x => C.toReal * H F x ^ m)

def integerTails (s k : ℕ) (α : ℝ) (ν : Measure Path) (F time delay : ℝ → ℝ) : Prop :=
  let m := s - k
  let β := α - 1
  let p := (m : ℝ) * β
  let C := fluidCoefficient s k α (m + 1)
  let q := min α 2 * p
  let J := Jterm F time α k m ν
  let extra := fun x => if m = 1 then J x else 0
  (p > 1 → positiveFinite C) ∧
  (p < 1 ∨ m = 1 → Integrable (Mpower k q) ν ∧ 0 < criticalMoment ν k q) ∧
  equivTail delay (fun x =>
    if p < 1 then J x
    else if p = 1 then Iterm F time k β m x + extra x
    else C.toReal * H F x ^ (m + 1) + extra x)

def halfLoadTails (α : ℝ) (ν : Measure Path) (F time delay : ℝ → ℝ) : Prop :=
  let β := α - 1
  equivTail delay (fun x =>
    if α < 2 then criticalMoment ν 1 (α * β) / β * H F (time x)
    else if α = 2 then F x * (∫ u in x..time x, H F u) + H F (time x)
    else (1 / (β * (β - 1)) + 1 / β ^ (2 : ℕ)) * H F x ^ (2 : ℕ) +
      criticalMoment ν 1 (2 * β) / β * H F (time x)) ∧
  (α = 2 → ∀ c : ℝ, 0 < c → equivTail F (fun x => c * x ^ (-2 : ℝ)) →
    equivTail delay (fun x => 3 * c ^ (2 : ℕ) * x ^ (-2 : ℝ) * Real.log x))

end

end FossHalfLoad

namespace Challenge

open FossHalfLoad

universe u

/-- Exact tail statements for every stipulated load and service exponent.
    The delay is the Kiefer–Wolfowitz waiting time obtained from the empty past.
    Keep its stationarity and its correspondence to the paper as proof duties. -/
def frozen : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (s : ℕ) (ρ α : ℝ) (A B : ℤ → Ω → ℝ),
    0 < ρ → ρ < (s : ℝ) → 1 < α → QueueInput μ A B ρ →
    let F := tail μ (B 0)
    RegularServiceTail α F →
    let D := waitTail μ s A B
    (ρ ≠ (⌊ρ⌋₊ : ℝ) → nonintegerTails s ρ α F D) ∧
    (∀ k : ℕ, ρ = (k : ℝ) →
      Tendsto (fun x => tail μ (A 0) x / F x) atTop (𝓝 0) →
      let variance := V μ (A 0) (B 0) k
      let time := T α F variance
      (∀ᶠ x in atTop, F x > 0 ∧ (2 ≤ α → variance x > 0) ∧ x < time x) ∧
      (∃ ν : Measure Path, CriticalLaw α ν) ∧
      ∀ ν : Measure Path, CriticalLaw α ν →
        integerTails s k α ν F time D ∧ (s = 2 → k = 1 → halfLoadTails α ν F time D))

#check (frozen : Prop)

end Challenge
