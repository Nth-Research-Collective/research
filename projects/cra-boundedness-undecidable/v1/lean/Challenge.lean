import Mathlib.Computability.Halting
import Mathlib.Algebra.Order.Monoid.WithTop

/-! Frozen problem. The raw code uses a finite table with initial state 0.
The state count is the row count. `Admissible` checks the table format and
the restrictions of the 12-register theorem. -/

namespace Challenge

abbrev Expr (r : ℕ) := Sum ℤ (List (Fin r × ℤ))
abbrev Edge (r : ℕ) := ℕ × List (Expr r)
abbrev Row (r : ℕ) := Edge r × Edge r × Expr r
abbrev Code (r : ℕ) := List (Row r)
abbrev Value := WithTop ℤ
abbrev Valuation (r : ℕ) := Fin r → Value

def inputs {r : ℕ} : Expr r → List (Fin r)
  | .inl _ => []
  | .inr ts => ts.map Prod.fst

def evalExpr {r : ℕ} (v : Valuation r) : Expr r → Value
  | .inl c => (c : Value)
  | .inr ts => ts.foldl (fun acc (i, c) => min acc (v i + (c : Value))) ⊤

def step {r : ℕ} (A : Code r) (cfg : ℕ × Valuation r) (b : Bool) : ℕ × Valuation r :=
  match A[cfg.1]? with
  | none => cfg
  | some row =>
    let e := if b then row.2.1 else row.1
    (e.1, fun i => (e.2[i.val]?).elim ⊤ (evalExpr cfg.2))

def cost {r : ℕ} (A : Code r) (w : List Bool) : Value :=
  let (q, v) := w.foldl (step A) (0, fun _ => 0)
  (A[q]?).elim ⊤ (fun row => evalExpr v row.2.2)

def Bounded {r : ℕ} (A : Code r) : Prop :=
  ∃ B : ℕ, ∀ w : List Bool, cost A w < ((B : ℤ) : Value)

def unitTerms {r : ℕ} (ts : List (Fin r × ℤ)) : Bool :=
  !ts.isEmpty && ts.all (fun (_, c) => decide (-1 ≤ c ∧ c ≤ 1))

def unitUpdate {r : ℕ} : Expr r → Bool
  | .inl c => decide (c = 0)
  | .inr ts => unitTerms ts

def unitOutput {r : ℕ} : Expr r → Bool
  | .inl _ => false
  | .inr ts => unitTerms ts && decide ((ts.map Prod.fst).Nodup)

def edgeOK {r : ℕ} (n : ℕ) (e : Edge r) : Bool :=
  decide (e.1 < n) && decide (e.2.length = r) &&
    e.2.all unitUpdate && decide ((e.2.flatMap inputs).Nodup)

def Admissible {r : ℕ} (A : Code r) : Prop :=
  (!A.isEmpty && A.all (fun (lo, hi, out) =>
    edgeOK A.length lo && edgeOK A.length hi && unitOutput out)) = true

/-- An effective many-one reduction from the complement of Mathlib halting,
and no computable decision procedure on admissible input tables. -/
def frozen : Prop :=
  (∃ compile : Nat.Partrec.Code → Code 12,
    Computable compile ∧ ∀ e,
      Admissible (compile e) ∧ (Bounded (compile e) ↔ ¬(e.eval 0).Dom)) ∧
  ¬∃ test : Code 12 → Bool, Computable test ∧ ∀ A,
    Admissible A → (test A = true ↔ Bounded A)

end Challenge
