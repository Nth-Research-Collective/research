import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
Frozen specification for the four-cycle nine-color counterexample to the
coefficient-one Simon inequality for the ferromagnetic Potts and
random-cluster models (Grimmett Open Problem 4).

This file imports only Mathlib modules and defines the finite graph C4,
the separator W = {1, 3}, the Fortuin-Kasteleyn random-cluster measure,
the 9-state Potts spin model, and the frozen claim `Challenge.frozen`.
-/

open scoped BigOperators

namespace PottsC4

abbrev V := Fin 4
abbrev E := Fin 4

/-- Endpoints of edge `e` in the four-cycle `0 - 1 - 2 - 3 - 0`. -/
def edgeEnds (e : E) : V × V := (e, e + 1)

/-- The simple graph `C_4` on four vertices. -/
def C4 : SimpleGraph V where
  Adj u v := ∃ e : E, edgeEnds e = (u, v) ∨ edgeEnds e = (v, u)
  symm := ⟨by
    rintro u v ⟨e, h | h⟩
    · exact ⟨e, Or.inr h⟩
    · exact ⟨e, Or.inl h⟩⟩
  loopless := ⟨by
    intro u ⟨e, h⟩
    have hne : ∀ e : E, e ≠ e + 1 := by decide
    rcases h with h | h <;> (have ⟨h1, h2⟩ := Prod.mk.inj h; exact hne e (h1.trans h2.symm))⟩

/-- The subgraph formed by the open edge set `A ⊆ E`. -/
def openGraph (A : Finset E) : SimpleGraph V where
  Adj u v := ∃ e ∈ A, edgeEnds e = (u, v) ∨ edgeEnds e = (v, u)
  symm := ⟨by
    rintro u v ⟨e, he, h | h⟩
    · exact ⟨e, he, Or.inr h⟩
    · exact ⟨e, he, Or.inl h⟩⟩
  loopless := ⟨by
    intro u ⟨e, _, h⟩
    have hne : ∀ e : E, e ≠ e + 1 := by decide
    rcases h with h | h <;> (have ⟨h1, h2⟩ := Prod.mk.inj h; exact hne e (h1.trans h2.symm))⟩

/-- Vertex set `S` separates distinct vertices `x` and `y` in `G`. -/
def Separates (G : SimpleGraph V) (x y : V) (S : Finset V) : Prop :=
  x ≠ y ∧ x ∉ S ∧ y ∉ S ∧ ∀ p : G.Walk x y, ∃ w ∈ S, w ∈ p.support

/-- The two-vertex separator `W = {1, 3}` between `0` and `2` in `C_4`. -/
def W : Finset V := {1, 3}

/-- Number of connected components of the open subgraph for edge set `A`. -/
noncomputable def numComponents (A : Finset E) : ℕ :=
  Nat.card (openGraph A).ConnectedComponent

/-- Unnormalized random-cluster weight `q^{c(A)} v^{|A|}`. -/
noncomputable def fkWeight (q v : ℚ) (A : Finset E) : ℚ :=
  q ^ numComponents A * v ^ A.card

/-- Random-cluster partition function `Z_G(q, v)`. -/
noncomputable def Z_fk (q v : ℚ) : ℚ :=
  ∑ A : Finset E, fkWeight q v A

/-- Sum of random-cluster weights of configurations connecting `u` and `w`. -/
noncomputable def connWeight (q v : ℚ) (u w : V) : ℚ :=
  open Classical in
  ∑ A : Finset E, if (openGraph A).Reachable u w then fkWeight q v A else 0

/-- Random-cluster connection probability `tau_G(u, w)`. -/
noncomputable def tauFK (q v : ℚ) (u w : V) : ℚ :=
  connWeight q v u w / Z_fk q v

/-- Unnormalized `q`-state Potts spin weight on `C_4` with uniform coupling `v`. -/
def pottsWeight (q : ℕ) (v : ℚ) (σ : V → Fin q) : ℚ :=
  ∏ e : E, (1 + if σ (edgeEnds e).1 = σ (edgeEnds e).2 then v else 0)

/-- Potts spin partition function on `C_4`. -/
def Z_potts (q : ℕ) (v : ℚ) : ℚ :=
  ∑ σ : V → Fin q, pottsWeight q v σ

/-- Potts probability that `σ(u) = σ(w)`. -/
def probSame (q : ℕ) (v : ℚ) (u w : V) : ℚ :=
  (∑ σ : V → Fin q, if σ u = σ w then pottsWeight q v σ else 0) / Z_potts q v

/-- Potts two-point correlation `(q P(σ_u = σ_w) - 1) / (q - 1)`. -/
def tauPotts (q : ℕ) (v : ℚ) (u w : V) : ℚ :=
  ((q : ℚ) * probSame q v u w - 1) / ((q : ℚ) - 1)

end PottsC4

namespace Challenge

open PottsC4

/-- Frozen theorem statement for the `C_4`, `q = 9`, `v = 1` counterexample. -/
def frozen : Prop :=
  Separates C4 0 2 W ∧
  C4.Reachable 0 2 ∧
  W.card = 2 ∧
  Z_fk 9 1 = 10008 ∧
  Z_fk 9 1 ≠ 0 ∧
  tauFK 9 1 0 2 = 23 / 1112 ∧
  (∀ w ∈ W, tauFK 9 1 0 w = 113 / 1112 ∧ tauFK 9 1 w 2 = 113 / 1112) ∧
  tauFK 9 1 0 2 / (∑ w ∈ W, tauFK 9 1 0 w * tauFK 9 1 w 2) = 12788 / 12769 ∧
  tauFK 9 1 0 2 > ∑ w ∈ W, tauFK 9 1 0 w * tauFK 9 1 w 2 ∧
  Z_potts 9 1 = Z_fk 9 1 ∧
  tauPotts 9 1 0 2 = tauFK 9 1 0 2 ∧
  (∀ w ∈ W, tauPotts 9 1 0 w = tauFK 9 1 0 w ∧ tauPotts 9 1 w 2 = tauFK 9 1 w 2)

end Challenge
