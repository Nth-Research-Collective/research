import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Data.Fintype.Defs

namespace Challenge

universe u

def Primitive {X : Type u} (G : Subgroup (Equiv.Perm X)) : Prop :=
  (∀ x y : X, ∃ g : G, (g : Equiv.Perm X) x = y) ∧
    ∀ r : X → X → Prop, Equivalence r →
      (∀ (g : G) (x y : X), r x y → r ((g : Equiv.Perm X) x) ((g : Equiv.Perm X) y)) →
      (∀ x y, r x y → x = y) ∨ (∀ x y, r x y)

def HasNonsingletonFibre {X : Type u} (f : X → X) (v : X) : Prop :=
  ∃ x y, x ≠ y ∧ f x = v ∧ f y = v

def AtMostTwo {X : Type u} (f : X → X) : Prop :=
  ∀ a b c : X, HasNonsingletonFibre f a → HasNonsingletonFibre f b →
    HasNonsingletonFibre f c → a = b ∨ a = c ∨ b = c

def Generated {X : Type u} (G : Subgroup (Equiv.Perm X)) (f : Function.End X) :
    Submonoid (Function.End X) :=
  Submonoid.closure (insert f (Set.range fun (g : G) (x : X) => (g : Equiv.Perm X) x))

def frozen : Prop :=
  ∀ (X : Type u) [Fintype X] [Nonempty X] (G : Subgroup (Equiv.Perm X)) (f : X → X),
    Primitive G → ¬ Function.Injective f → AtMostTwo f →
    ∃ w : Function.End X, w ∈ Generated G f ∧ ∃ a : X, ∀ x : X, w x = a

end Challenge
