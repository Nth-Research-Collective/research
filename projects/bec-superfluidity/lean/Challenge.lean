import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic

/-! Frozen statements for the hard-core versions. This file imports no solution. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator Topology
open Filter

namespace Challenge

abbrev Config (X : Type) := X → Bool
abbrev Op (X : Type) := Matrix (Config X) (Config X) ℂ
abbrev DoubleOp (X : Type) := Matrix (Config X × Config X) (Config X × Config X) ℂ

variable {X : Type} [Fintype X] [DecidableEq X]

def annihilate (x : X) : Op X := fun p q =>
  if q x = true ∧ p = Function.update q x false then 1 else 0

def hop (x y : X) : Op X := (annihilate x)ᴴ * annihilate y

def hamiltonian (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (s : ℝ) : Op X :=
  -(∑ x, ∑ y, ((w x y : ℂ) * Complex.exp (Complex.I * (s * a x y : ℝ))) • hop x y) +
    ∑ x, (v x : ℂ) • hop x x

def heat (H : Op X) (β : ℝ) : Op X := NormedSpace.exp ((-β : ℂ) • H)

def expect (H : Op X) (β : ℝ) (C : Op X) : ℂ :=
  (Matrix.trace (heat H β * C)) / Matrix.trace (heat H β)

def freeEnergy (H : Op X) (β : ℝ) : ℝ :=
  -(1 / β) * Real.log (Matrix.trace (heat H β)).re

def curvature (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (β : ℝ) : ℝ :=
  deriv (deriv (fun s => freeEnergy (hamiltonian w v a s) β)) 0

def corr (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (x y : X) : ℝ :=
  (expect (hamiltonian w v (fun _ _ => 0) 0) β (hop x y)).re

def symmCorr (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (x y : X) : ℝ :=
  if x = y then 1 / 2 else corr w v β x y

def tensor (S T : Op X) : DoubleOp X := fun p q => S p.1 q.1 * T p.2 q.2

def doubledExpect (H : Op X) (β : ℝ) (C : DoubleOp X) : ℂ :=
  Matrix.trace (tensor (heat H β) (heat H β) * C) / (Matrix.trace (heat H β)) ^ 2

def exchange (x : X) : DoubleOp X :=
  tensor (annihilate x)ᴴ (annihilate x) + tensor (annihilate x) (annihilate x)ᴴ

def doubleHop (x y : X) : DoubleOp X := tensor (hop x y) 1 + tensor 1 (hop x y)

def antiComm (S T : DoubleOp X) : DoubleOp X := S * T + T * S

def anchorOp (w : X → X → ℝ) (v : X → ℝ) (β : ℝ)
    (j : X → X → X → ℝ) (x y : X) : DoubleOp X :=
  ∑ u, ((j u x y / (w x y * symmCorr w v β x u * symmCorr w v β y u) : ℝ) : ℂ) • exchange u

def flowCost (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (j : X → X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * (doubledExpect (hamiltonian w v (fun _ _ => 0) 0) β
    ((1 / 4 : ℂ) • antiComm (anchorOp w v β j x y)
      (antiComm (anchorOp w v β j x y) (doubleHop x y)))).re

def IsAntisymm (a : X → X → ℝ) : Prop := ∀ x y, a y x = -a x y

def folding : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X], 2 ≤ Fintype.card X →
    ∀ (w : X → X → ℝ) (v : X → ℝ) (β : ℝ),
      0 < β → (∀ x y, 0 ≤ w x y) → (∀ x y, w x y = w y x) → (∀ x, w x x = 0) →
      (∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y) →
    ∀ (a : X → X → ℝ) (j : X → X → X → ℝ),
      IsAntisymm a → (∀ u, IsAntisymm (j u)) →
      (∀ u x y, w x y = 0 → j u x y = 0) → (∀ u x, ∑ y, j u x y = 0) →
      curvature w v a β * flowCost w v β j ≥ 2 * (∑ u, ∑ x, ∑ y, a x y * j u x y) ^ 2

/-- The actual dimension and side are `d+1` and `L+3`. -/
abbrev Torus (d L : ℕ) := Fin (d + 1) → ZMod (L + 3)

def direction {d L : ℕ} (i : Fin (d + 1)) : Torus d L := fun k => if k = i then 1 else 0

def torusWeights {d L : ℕ} (t : ℝ) (x y : Torus d L) : ℝ :=
  if ∃ i, x = y + direction i ∨ y = x + direction i then t else 0

def profile {d L : ℕ} (q : Torus d L) (α : ℝ) (x : Torus d L) : ℝ :=
  Real.cos ((2 * Real.pi / ((L : ℝ) + 3)) * (∑ i, ((q i).val : ℝ) * (x i).val) + α)

def torusPhase {d L : ℕ} (a : Torus d L → ℝ) (x y : Torus d L) : ℝ :=
  if x = y + direction 0 then a y else if y = x + direction 0 then -a x else 0

def normSq {d L : ℕ} (a : Torus d L → ℝ) : ℝ := ∑ x, a x ^ 2

def condensate (d L : ℕ) (t μ β : ℝ) : ℝ :=
  (∑ x : Torus d L, ∑ y : Torus d L, corr (torusWeights t) (fun _ => -μ) β x y) /
    (Fintype.card (Torus d L) : ℝ) ^ 2

def stiffness {d L : ℕ} (t μ β : ℝ) (a : Torus d L → ℝ) : ℝ :=
  curvature (torusWeights t) (fun _ => -μ) (torusPhase a) β / (2 * t * normSq a)

def bound (L : ℕ) (n : ℝ) : ℝ := 2 * Real.exp (-8 / (n - 1 / ((L : ℝ) + 3)))

def hardCoreFinite : Prop :=
  ∀ (d L : ℕ) (t μ : ℝ), 0 < t →
    ∀ (q : Torus d L) (α : ℝ), q 0 = 0 → 0 < normSq (profile q α) →
      (∀ β : ℝ, 0 < β → 1 / ((L : ℝ) + 3) < condensate d L t μ β →
        stiffness t μ β (profile q α) ≥ bound L (condensate d L t μ β)) ∧
      (∃ n s : ℝ,
        Tendsto (condensate d L t μ) atTop (𝓝 n) ∧
        Tendsto (fun β => stiffness t μ β (profile q α)) atTop (𝓝 s) ∧
        (1 / ((L : ℝ) + 3) < n → s ≥ bound L n))

def frozen : Prop := hardCoreFinite ∧ folding

end Challenge

#check Challenge.frozen
#print axioms Challenge.frozen
