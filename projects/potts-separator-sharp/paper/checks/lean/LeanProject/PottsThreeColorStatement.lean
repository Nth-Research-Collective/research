import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Frozen specification for the 4,804-vertex three-color counterexample to the
coefficient-one Simon inequality for the ferromagnetic Potts and
random-cluster models (Grimmett Open Problem 4).

This file imports only Mathlib modules and defines the finite graph `G n`
on `2*n + 4` vertices (two disjoint `n`-cliques joined to `{x, u, v}` and
`{y, u, v}` respectively), the separator `W = {u, v}`, the Fortuin-Kasteleyn
random-cluster measure, the `q`-state Potts spin model, and the frozen claim
`Challenge.frozen` at `n = 2400`, `q = 3`, `v = 1 / 872`.
-/

open scoped BigOperators

namespace PottsThreeColor

/-- Vertices of `G n`: four terminals `0=x, 1=y, 2=u, 3=v` plus two cliques of size `n`. -/
abbrev V (n : ℕ) := Fin 4 ⊕ (Fin 2 × Fin n)

def vx (n : ℕ) : V n := Sum.inl 0
def vy (n : ℕ) : V n := Sum.inl 1
def vu (n : ℕ) : V n := Sum.inl 2
def vv (n : ℕ) : V n := Sum.inl 3

/-- The two-vertex separator `W = {u, v}`. -/
def W (n : ℕ) : Finset (V n) := {vu n, vv n}

/-- Adjacency predicate for `G n`. -/
def adjPred (n : ℕ) : V n → V n → Prop
  | Sum.inr (s₁, i₁), Sum.inr (s₂, i₂) => s₁ = s₂ ∧ i₁ ≠ i₂
  | Sum.inl t, Sum.inr (0, _) => t = 0 ∨ t = 2 ∨ t = 3
  | Sum.inr (0, _), Sum.inl t => t = 0 ∨ t = 2 ∨ t = 3
  | Sum.inl t, Sum.inr (1, _) => t = 1 ∨ t = 2 ∨ t = 3
  | Sum.inr (1, _), Sum.inl t => t = 1 ∨ t = 2 ∨ t = 3
  | Sum.inl _, Sum.inl _ => False

/-- The simple graph `G n` on `2*n + 4` vertices. -/
def G (n : ℕ) : SimpleGraph (V n) where
  Adj := adjPred n
  symm := ⟨by
    intro a b h
    cases a with
    | inl t =>
      cases b with
      | inl t' => exact h
      | inr p =>
        rcases p with ⟨s, i⟩
        have hs : s = 0 ∨ s = 1 := by omega
        rcases hs with rfl | rfl <;> exact h
    | inr p =>
      rcases p with ⟨s, i⟩
      cases b with
      | inl t =>
        have hs : s = 0 ∨ s = 1 := by omega
        rcases hs with rfl | rfl <;> exact h
      | inr p' =>
        rcases p' with ⟨s', i'⟩
        exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro a h
    cases a with
    | inl t => exact h
    | inr p => exact h.2 rfl⟩

/-- The subgraph of `G n` induced by an open edge set `A`. -/
def openSubgraph (n : ℕ) (A : Finset (Sym2 (V n))) : SimpleGraph (V n) where
  Adj a b := a ≠ b ∧ s(a, b) ∈ A
  symm := ⟨by
    intro a b h
    exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨by
    intro a h
    exact h.1 rfl⟩

/-- Vertex set `S` separates distinct vertices `x` and `y` in `G n`. -/
def Separates (n : ℕ) (x y : V n) (S : Finset (V n)) : Prop :=
  x ≠ y ∧ x ∉ S ∧ y ∉ S ∧ ∀ p : (G n).Walk x y, ∃ w ∈ S, w ∈ p.support

/-- Number of connected components of the open subgraph for edge set `A`. -/
noncomputable def numComponents (n : ℕ) (A : Finset (Sym2 (V n))) : ℕ :=
  Nat.card (openSubgraph n A).ConnectedComponent

/-- Unnormalized random-cluster weight `q^{c(A)} v^{|A|}`. -/
noncomputable def fkWeight (n : ℕ) (q v : ℚ) (A : Finset (Sym2 (V n))) : ℚ :=
  q ^ numComponents n A * v ^ A.card

/-- Random-cluster partition function `Z_{G n}(q, v)`. -/
noncomputable def Z_fk (n : ℕ) (q v : ℚ) : ℚ :=
  open Classical in
  ∑ A ∈ (G n).edgeFinset.powerset, fkWeight n q v A

/-- Sum of random-cluster weights of configurations connecting `a` and `b`. -/
noncomputable def connWeight (n : ℕ) (q v : ℚ) (a b : V n) : ℚ :=
  open Classical in
  ∑ A ∈ (G n).edgeFinset.powerset,
    if (openSubgraph n A).Reachable a b then fkWeight n q v A else 0

/-- Random-cluster connection probability `tau_{G n}(a, b)`. -/
noncomputable def tauFK (n : ℕ) (q v : ℚ) (a b : V n) : ℚ :=
  connWeight n q v a b / Z_fk n q v

/-- Unnormalized `q`-state Potts spin weight on `G n` with uniform coupling `v`. -/
noncomputable def pottsWeight (n q : ℕ) (v : ℚ) (σ : V n → Fin q) : ℚ :=
  open Classical in
  ∏ e ∈ (G n).edgeFinset, (1 + if (e.map σ).IsDiag then v else 0)

/-- Potts spin partition function on `G n`. -/
noncomputable def Z_potts (n q : ℕ) (v : ℚ) : ℚ :=
  ∑ σ : V n → Fin q, pottsWeight n q v σ

/-- Potts probability that `σ(a) = σ(b)`. -/
noncomputable def probSame (n q : ℕ) (v : ℚ) (a b : V n) : ℚ :=
  (∑ σ : V n → Fin q, if σ a = σ b then pottsWeight n q v σ else 0) / Z_potts n q v

/-- Potts two-point correlation `(q P(σ_a = σ_b) - 1) / (q - 1)`. -/
noncomputable def tauPotts (n q : ℕ) (v : ℚ) (a b : V n) : ℚ :=
  ((q : ℚ) * probSame n q v a b - 1) / ((q : ℚ) - 1)

end PottsThreeColor

namespace Challenge

open PottsThreeColor

/-- Frozen theorem statement for the 4,804-vertex `q = 3`, `v = 1 / 872` counterexample. -/
def frozen : Prop :=
  Fintype.card (V 2400) = 4804 ∧
  Separates 2400 (vx 2400) (vy 2400) (W 2400) ∧
  (G 2400).Reachable (vx 2400) (vy 2400) ∧
  (W 2400).card = 2 ∧
  Z_fk 2400 3 (1 / 872) ≠ 0 ∧
  Z_potts 2400 3 (1 / 872) = Z_fk 2400 3 (1 / 872) ∧
  tauPotts 2400 3 (1 / 872) (vx 2400) (vy 2400) = tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) ∧
  (∀ w ∈ W 2400,
    tauPotts 2400 3 (1 / 872) (vx 2400) w = tauFK 2400 3 (1 / 872) (vx 2400) w ∧
    tauPotts 2400 3 (1 / 872) w (vy 2400) = tauFK 2400 3 (1 / 872) w (vy 2400)) ∧
  tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) >
    ∑ w ∈ W 2400, tauFK 2400 3 (1 / 872) (vx 2400) w * tauFK 2400 3 (1 / 872) w (vy 2400) ∧
  (100320159 : ℚ) / 100000000 <
    tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) /
      (∑ w ∈ W 2400, tauFK 2400 3 (1 / 872) (vx 2400) w * tauFK 2400 3 (1 / 872) w (vy 2400)) ∧
  tauFK 2400 3 (1 / 872) (vx 2400) (vy 2400) /
    (∑ w ∈ W 2400, tauFK 2400 3 (1 / 872) (vx 2400) w * tauFK 2400 3 (1 / 872) w (vy 2400)) <
    (100320160 : ℚ) / 100000000

end Challenge
