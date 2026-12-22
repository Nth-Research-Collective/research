import Challenge
import Mathlib.Algebra.Order.Field.Rat

/-! Frozen six-register targets. The raw table syntax is shared by the two models.
    Admissible constants are zero in the integer interpretation and one in the
    rational interpretation. The shift codes -1, 0, 1 represent factors 2, 1, 1/2. -/

namespace SixChallenge

def IsSigma2 (P : α → Prop) [Primcodable α] : Prop :=
  ∃ R : α × ℕ × ℕ → Bool, Computable R ∧
    ∀ x, P x ↔ ∃ a : ℕ, ∀ b : ℕ, R (x, a, b) = true

def evalRat {r : ℕ} (v : Fin r → ℚ) : Challenge.Expr r → ℚ
  | .inl c => (2 : ℚ) ^ (-c)
  | .inr ts => ts.foldl (fun acc (i, c) => acc + v i * (2 : ℚ) ^ (-c)) 0

def stepRat {r : ℕ} (A : Challenge.Code r) (cfg : ℕ × (Fin r → ℚ)) (b : Bool) :
    ℕ × (Fin r → ℚ) :=
  match A[cfg.1]? with
  | none => cfg
  | some row =>
    let e := if b then row.2.1 else row.1
    (e.1, fun i => (e.2[i.val]?).elim 0 (evalRat cfg.2))

def costRat {r : ℕ} (A : Challenge.Code r) (w : List Bool) : ℚ :=
  let (q, v) := w.foldl (stepRat A) (0, fun _ => 1)
  (A[q]?).elim 0 (fun row => evalRat v row.2.2)

def Isolated {r : ℕ} (A : Challenge.Code r) : Prop :=
  ∃ ε : ℚ, 0 < ε ∧ ∀ w : List Bool, ε ≤ costRat A w

def NumeratorOne {r : ℕ} (A : Challenge.Code r) : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∀ w : List Bool, 1 ≤ (d : ℚ) * costRat A w

def frozen : Prop :=
  IsSigma2 (fun A : Challenge.Code 6 => Challenge.Admissible A ∧ Challenge.Bounded A) ∧
  ∀ T : ℕ × ℕ × ℕ → Bool, Computable T →
    ∃ compile : ℕ → Challenge.Code 6, Computable compile ∧ ∀ z,
      Challenge.Admissible (compile z) ∧
      (Challenge.Bounded (compile z) ↔ ∃ a : ℕ, ∀ b : ℕ, T (z, a, b) = true)

def frozenRat : Prop :=
  IsSigma2 (fun A : Challenge.Code 6 => Challenge.Admissible A ∧ Isolated A) ∧
  IsSigma2 (fun A : Challenge.Code 6 => Challenge.Admissible A ∧ NumeratorOne A) ∧
  ∀ T : ℕ × ℕ × ℕ → Bool, Computable T →
    ∃ compile : ℕ → Challenge.Code 6, Computable compile ∧ ∀ z,
      Challenge.Admissible (compile z) ∧
      (Isolated (compile z) ↔ ∃ a : ℕ, ∀ b : ℕ, T (z, a, b) = true) ∧
      (NumeratorOne (compile z) ↔ ∃ a : ℕ, ∀ b : ℕ, T (z, a, b) = true)

end SixChallenge

#check SixChallenge.frozen
#check SixChallenge.frozenRat
