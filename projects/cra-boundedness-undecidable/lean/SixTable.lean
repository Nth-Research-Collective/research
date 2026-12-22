import SixUpdates

namespace SixTable

open Challenge SixUpdates

inductive Output where
  | preScale
  | zero
  | final (minusActive : Bool)
  deriving DecidableEq

def Output.expr : Output → Expr 6
  | .preScale => preOutput
  | .zero => zeroOutput
  | .final a => finalOutput a

theorem Output.ok (o : Output) : unitOutput o.expr = true := by
  cases o with
  | preScale => exact SixUpdates.output_ok.1
  | zero => exact SixUpdates.output_ok.2.1
  | final a => exact SixUpdates.output_ok.2.2 a

structure Controller (n : ℕ) where
  move : Fin n → Bool → Fin n × Action
  out : Fin n → Output

def Controller.edge {n : ℕ} (C : Controller n) (q : Fin n) (b : Bool) : Edge 6 :=
  let (p, a) := C.move q b
  (p.val, update a)

def Controller.row {n : ℕ} (C : Controller n) (q : Fin n) : Row 6 :=
  (C.edge q false, C.edge q true, (C.out q).expr)

def Controller.code {n : ℕ} (C : Controller n) : Code 6 := (List.finRange n).map C.row

@[simp] theorem Controller.length_code {n : ℕ} (C : Controller n) : C.code.length = n := by
  simp [Controller.code]

theorem Controller.code_at {n : ℕ} (C : Controller n) (q : Fin n) :
    C.code[q.val]? = some (C.row q) := by
  simp [Controller.code, q.isLt]

theorem Controller.admissible {n : ℕ} (C : Controller n) (h : 0 < n) :
    Admissible C.code := by
  unfold Admissible
  rw [Bool.and_eq_true]
  constructor
  · cases hl : C.code with
    | nil => have he := C.length_code; rw [hl] at he; simp at he; omega
    | cons r rs => rfl
  · rw [List.all_eq_true]
    intro row hr
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hr
    have hEdge (b) : edgeOK n (C.edge q b) = true :=
      edge_ok (C.move q b).2 (C.move q b).1.isLt
    simp [Controller.row, hEdge, (C.out q).ok]

def Controller.stepI {n : ℕ} (C : Controller n) (s : Fin n × Store) (b : Bool) :
    Fin n × Store :=
  let (p, a) := C.move s.1 b
  (p, stepInt s.2 a)

def Controller.stepR {n : ℕ} (C : Controller n) (s : Fin n × (Reg → ℚ)) (b : Bool) :
    Fin n × (Reg → ℚ) :=
  let (p, a) := C.move s.1 b
  (p, stepRat s.2 a)

def liftI {n : ℕ} (s : Fin n × Store) : ℕ × Valuation 6 := (s.1.val, fun i => (s.2 i : Value))
def liftR {n : ℕ} (s : Fin n × (Reg → ℚ)) : ℕ × (Reg → ℚ) := (s.1.val, s.2)

theorem Controller.step_int {n : ℕ} (C : Controller n) (s : Fin n × Store) (b : Bool) :
    step C.code (liftI s) b = liftI (C.stepI s b) := by
  cases b <;> simp only [liftI, step, C.code_at, Controller.row, Controller.edge,
    Controller.stepI, ite_true, Bool.false_eq_true, ite_false, eval_update_int]

theorem Controller.step_rat {n : ℕ} (C : Controller n) (s : Fin n × (Reg → ℚ)) (b : Bool) :
    SixChallenge.stepRat C.code (liftR s) b = liftR (C.stepR s b) := by
  cases b <;> simp only [liftR, SixChallenge.stepRat, C.code_at, Controller.row, Controller.edge,
    Controller.stepR, ite_true, Bool.false_eq_true, ite_false, eval_update_rat]

theorem Controller.cost_int {n : ℕ} (C : Controller n) (h : 0 < n) (w : List Bool) :
    cost C.code w =
      let (q, v) := w.foldl C.stepI (⟨0, h⟩, fun _ => 0)
      evalExpr (fun i => (v i : Value)) (C.out q).expr := by
  have he (s : Fin n × Store) : w.foldl (step C.code) (liftI s) = liftI (w.foldl C.stepI s) := by
    induction w generalizing s with
    | nil => rfl
    | cons b w ih => simp only [List.foldl_cons, C.step_int, ih]
  unfold cost
  change (let (q, v) := w.foldl (step C.code) (liftI (⟨0, h⟩, fun _ => 0))
    (C.code[q]?).elim ⊤ fun row => evalExpr v row.2.2) = _
  rw [he]
  simp only [liftI, C.code_at, Option.elim, Controller.row]

theorem Controller.cost_rat {n : ℕ} (C : Controller n) (h : 0 < n) (w : List Bool) :
    SixChallenge.costRat C.code w =
      let (q, v) := w.foldl C.stepR (⟨0, h⟩, fun _ => 1)
      SixChallenge.evalRat v (C.out q).expr := by
  have he (s : Fin n × (Reg → ℚ)) :
      w.foldl (SixChallenge.stepRat C.code) (liftR s) = liftR (w.foldl C.stepR s) := by
    induction w generalizing s with
    | nil => rfl
    | cons b w ih => simp only [List.foldl_cons, C.step_rat, ih]
  unfold SixChallenge.costRat
  change (let (q, v) := w.foldl (SixChallenge.stepRat C.code) (liftR (⟨0, h⟩, fun _ => 1))
    (C.code[q]?).elim 0 fun row => SixChallenge.evalRat v row.2.2) = _
  rw [he]
  simp only [liftR, C.code_at, Option.elim, Controller.row]

def scaleControl : Controller 1 := ⟨fun q _ => (q, .scale false), fun _ => .preScale⟩

/-- The same nonempty binary table has a nonconstant cost in both models. -/
theorem scale_control :
    Admissible scaleControl.code ∧ cost scaleControl.code [true, false] = 2 ∧
      SixChallenge.costRat scaleControl.code [true, false] = 1 / 4 := by
  refine ⟨scaleControl.admissible (by decide), by decide, ?_⟩
  rw [scaleControl.cost_rat (by decide)]
  norm_num [scaleControl, Controller.stepR, Output.expr, preOutput, SixChallenge.evalRat,
    stepRat, Action.plan, Assignment.rat]

end SixTable

#print axioms SixTable.Controller.admissible
#print axioms SixTable.Controller.cost_int
#print axioms SixTable.Controller.cost_rat
#print axioms SixTable.scale_control
