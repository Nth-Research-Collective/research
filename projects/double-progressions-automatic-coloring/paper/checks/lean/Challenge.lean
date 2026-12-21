import Std

/- Frozen reference for the two infinite coloring claims. This file imports no solution. -/
namespace Challenge

def occurrenceRank {C : Type} [DecidableEq C] (f : Nat → C) (c : C) (x : Nat) : Nat :=
  (List.range x).countP (fun i => f i == c)

def Triple {C : Type} [DecidableEq C] (f : Nat → C) (x d : Nat) : Prop :=
  let r := occurrenceRank f (f x)
  0 < d ∧ f x = f (x+d) ∧ f x = f (x+2*d) ∧ r x + r (x+2*d) = 2*r (x+d)

def Quadruple {C : Type} [DecidableEq C] (f : Nat → C) (x d : Nat) : Prop :=
  let r := occurrenceRank f (f x)
  Triple f x d ∧ f x = f (x+3*d) ∧ r (x+d) + r (x+3*d) = 2*r (x+2*d)

/-- Least significant digit first, with the empty word for zero. -/
def digitsRev (b : Nat) (hb : 2 ≤ b) (n : Nat) : List Nat :=
  if _ : n = 0 then [] else n%b :: digitsRev b hb (n/b)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹n ≠ 0›) (by omega)

/-- `foldr` over the reversed digit list reads the most significant digit first.
    The transition takes a natural number but only digits less than `b` are read. -/
def Realizes {S C : Type} (b : Nat) (hb : 2 ≤ b) (s : S) (tr : S → Nat → S)
    (out : S → C) (f : Nat → C) : Prop :=
  tr s 0 = s ∧ ∀ n, out ((digitsRev b hb n).foldr (fun d q => tr q d) s) = f n

def frozen : Prop :=
  (∃ (f : Nat → Fin 11 × Bool) (s : Fin 31 × Fin 352)
      (tr : (Fin 31 × Fin 352) → Nat → (Fin 31 × Fin 352))
      (out : (Fin 31 × Fin 352) → (Fin 11 × Bool)),
    Realizes 68 (by decide) s tr out f ∧ (∀ x d, ¬ Triple f x d) ∧
    (∀ (n : Nat) (c : Fin 11 × Bool), ∃ r : Fin 352, f (352*n+r.val) = c)) ∧
  (∃ (f : Nat → Bool) (s : Bool) (tr : Bool → Nat → Bool),
    Realizes 9 (by decide) s tr id f ∧ (∀ x d, ¬ Quadruple f x d))

-- Rank progression, not merely a monochromatic arithmetic progression.
def irregular (n : Nat) : Bool := n == 0 || n == 1 || n == 2 || n == 4
example : Quadruple (fun n => n % 2 == 0) 2 2 := by
  unfold Quadruple Triple
  decide +kernel
example : Triple irregular 0 2 → False := by
  unfold Triple
  decide +kernel
example : irregular 0 = irregular 2 ∧ irregular 0 = irregular 4 := by decide +kernel
example : digitsRev 9 (by decide) 165 = [3,0,2] := by decide +kernel

end Challenge
