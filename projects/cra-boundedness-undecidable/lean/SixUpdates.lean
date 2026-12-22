import SixChallenge
import SixTrialSound
import Mathlib.Tactic.FinCases

namespace SixUpdates

open Challenge

abbrev Reg := Fin 6
abbrev Store := Reg → ℤ

def x (j : Bool) : Reg := if j then 1 else 0
def scratch : Reg := 2
def group (plus : Bool) : Reg := if plus then 3 else 4
def score : Reg := 5

inductive Assignment where
  | reset
  | shift (i : Reg) (c : ℤ)
  | merge (i : Reg) (c : ℤ) (j : Reg) (d : ℤ)

def Assignment.expr : Assignment → Expr 6
  | .reset => .inl 0
  | .shift i c => .inr [(i, c)]
  | .merge i c j d => .inr [(i, c), (j, d)]

def Assignment.int (v : Store) : Assignment → ℤ
  | .reset => 0
  | .shift i c => v i + c
  | .merge i c j d => min (v i + c) (v j + d)

def Assignment.rat (v : Reg → ℚ) : Assignment → ℚ
  | .reset => 1
  | .shift i c => v i * (2 : ℚ) ^ (-c)
  | .merge i c j d => v i * (2 : ℚ) ^ (-c) + v j * (2 : ℚ) ^ (-d)

theorem Assignment.eval_int (a : Assignment) (v : Store) :
    evalExpr (fun i => (v i : Value)) a.expr = (a.int v : Value) := by
  cases a <;> simp [expr, int, evalExpr, WithTop.coe_add]

theorem Assignment.eval_rat (a : Assignment) (v : Reg → ℚ) :
    SixChallenge.evalRat v a.expr = a.rat v := by
  cases a <;> simp [expr, rat, SixChallenge.evalRat]

/-- Register updates on the last bit of a symbol, or on an invalid input. -/
inductive Action where
  | stay
  | sink
  | openBody (plus : Bool)
  | openDrain
  | field (j : Bool)
  | slack (j first minusActive : Bool)
  | commit (j plus minusActive : Bool)
  | startDrain
  | endTrial
  | scale (minusActive : Bool)
  deriving DecidableEq

def Action.plan : Action → Reg → Assignment
  | .stay, i => .shift i 0
  | .sink, _ => .reset
  | .openBody plus, i => .shift i (if i = score then -SixTrialSound.delta plus else 0)
  | .openDrain, i => .shift i (if i = score ∨ i = x true then 1 else 0)
  | .field j, i => .shift i (if i = x j then -1 else if i = scratch then 1 else 0)
  | .slack j first active, i => .shift i
      (if i = group true ∨ (active = true ∧ i = group false) then -1
       else if first = true ∧ i = x j then 1 else 0)
  | .commit j plus active, i =>
      if i = x j then .shift scratch 0
      else if i = scratch then .reset
      else if i = group plus then
        if plus = true ∨ active = true then .merge i 0 (x j) 0 else .shift (x j) 0
      else .shift i 0
  | .startDrain, i => if i = x true then .reset else .shift i 0
  | .endTrial, i =>
      if i = score then .merge score 1 (x true) 0
      else if i = group true ∨ i = group false then .shift i 0 else .reset
  | .scale active, i => .shift i
      (if i = group true then 1 else if active = true ∧ i = group false then -1 else 0)

def update (a : Action) : List (Expr 6) := (List.finRange 6).map fun i => (a.plan i).expr

def stepInt (v : Store) (a : Action) : Store := fun i => (a.plan i).int v
def stepRat (v : Reg → ℚ) (a : Action) : Reg → ℚ := fun i => (a.plan i).rat v

theorem eval_update_int (a : Action) (v : Store) (i : Reg) :
    ((update a)[i.val]?).elim ⊤ (evalExpr fun j => (v j : Value)) =
      (stepInt v a i : Value) := by
  simpa [update, i.isLt, stepInt] using (a.plan i).eval_int v

theorem eval_update_rat (a : Action) (v : Reg → ℚ) (i : Reg) :
    ((update a)[i.val]?).elim 0 (SixChallenge.evalRat v) = stepRat v a i := by
  simpa [update, i.isLt, stepRat] using (a.plan i).eval_rat v

def updateOK (a : Action) : Bool :=
  decide ((update a).length = 6) && (update a).all unitUpdate &&
    decide (((update a).flatMap inputs).Nodup)

theorem update_ok (a : Action) : updateOK a = true := by
  cases a with
  | openBody p => cases p <;> decide
  | field j => cases j <;> decide
  | slack j f m => cases j <;> cases f <;> cases m <;> decide
  | commit j p m => cases j <;> cases p <;> cases m <;> decide
  | scale m => cases m <;> decide
  | _ => decide

theorem edge_ok (a : Action) {q n : ℕ} (h : q < n) :
    edgeOK n (q, update a) = true := by
  have ha := update_ok a
  simp only [updateOK, Bool.and_eq_true] at ha
  simp [edgeOK, h, ha.1.1, ha.1.2, ha.2]

def preOutput : Expr 6 := .inr [(group true, 0)]
def zeroOutput : Expr 6 := .inr [(scratch, 0)]
def finalOutput (active : Bool) : Expr 6 :=
  .inr (if active then [(group true, 0), (group false, 0), (score, 0)]
        else [(group true, 0), (score, 0)])

theorem output_ok : unitOutput preOutput = true ∧ unitOutput zeroOutput = true ∧
    ∀ active, unitOutput (finalOutput active) = true := by
  refine ⟨by decide, by decide, fun a => ?_⟩
  cases a <;> decide

@[simp] theorem step_int_startDrain (v : Store) (i : Reg) :
    stepInt v .startDrain i = if i = x true then 0 else v i := by
  by_cases h : i = x true <;> simp [stepInt, Action.plan, h, Assignment.int]

@[simp] theorem step_int_endTrial (v : Store) (i : Reg) :
    stepInt v .endTrial i =
      if i = score then min (v score + 1) (v (x true))
      else if i = group true ∨ i = group false then v i else 0 := by
  by_cases h : i = score <;> by_cases hg : i = group true ∨ i = group false <;>
    simp [stepInt, Action.plan, h, hg, Assignment.int]

theorem step_rat_endTrial_score (v : Reg → ℚ) :
    stepRat v .endTrial score = v score / 2 + v (x true) := by
  norm_num [stepRat, Action.plan, Assignment.rat, div_eq_mul_inv]

end SixUpdates

#print axioms SixUpdates.eval_update_int
#print axioms SixUpdates.eval_update_rat
#print axioms SixUpdates.update_ok
