import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat

open scoped BigOperators

namespace Challenge

/-- Jobs are indexed separately, so parallel edges are allowed. A job with
one eligible machine has that machine at both endpoints. -/
structure Instance (m n : ℕ) where
  endpoint : Fin n → Bool → Fin m
  weight : Fin n → ℚ

abbrev Fraction (n : ℕ) := Fin n → ℚ
abbrev Schedule (n : ℕ) := Fin n → Bool

variable {m n : ℕ}

def incident (g : Instance m n) (v : Fin m) (i : Fin n) : Prop :=
  g.endpoint i false = v ∨ g.endpoint i true = v

/-- `x i` is the fraction at the first endpoint. A loop contributes once. -/
def fractionAt (g : Instance m n) (x : Fraction n) (v : Fin m) (i : Fin n) : ℚ :=
  if g.endpoint i false = v then x i
  else if g.endpoint i true = v then 1 - x i else 0

def load (g : Instance m n) (σ : Schedule n) (v : Fin m) : ℚ :=
  ∑ i : Fin n, if g.endpoint i (σ i) = v then g.weight i else 0

/-- Pair-constraint LP feasibility at the unscaled load bound `T`. -/
def feasible (g : Instance m n) (T : ℚ) (x : Fraction n) : Prop :=
  0 ≤ T ∧
  (∀ i, 0 ≤ g.weight i ∧ g.weight i ≤ T) ∧
  (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
  (∀ i, g.endpoint i false = g.endpoint i true → x i = 1) ∧
  (∀ v, ∑ i : Fin n, g.weight i * fractionAt g x v i ≤ T) ∧
  (∀ v, (∑ i : Fin n, if T < 2 * g.weight i then fractionAt g x v i else 0) ≤ 1) ∧
  (∀ v i j, i ≠ j → incident g v i → incident g v j →
    T < g.weight i + g.weight j → fractionAt g x v i + fractionAt g x v j ≤ 1)

def ratio : ℚ := 7 / 4 - 1 / 100000000

abbrev Rounder := ∀ {m n : ℕ}, Instance m n → ℚ → Fraction n → Schedule n

/-- `round` must return an endpoint for every job. The inequalities on all
machines give the makespan bound, including when `T = 0`. -/
def guarantee (round : Rounder) : Prop :=
  ∀ (m n : ℕ) (g : Instance m n) (T : ℚ) (x : Fraction n),
    feasible g T x → ∀ v, load g (round g T x) v ≤ ratio * T

def frozen : Prop := ∃ round : Rounder, guarantee round

end Challenge
