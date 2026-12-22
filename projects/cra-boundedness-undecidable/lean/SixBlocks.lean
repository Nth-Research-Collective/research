import SixUpdates

namespace SixBlocks

open SixUpdates

inductive Change where
  | body (j plus : Bool)
  | drain
  deriving DecidableEq

def Change.j : Change → Bool
  | .body j _ => j
  | .drain => false

def Change.plus : Change → Bool
  | .body _ plus => plus
  | .drain => false

def Change.drainCount : Change → ℤ
  | .body _ _ => 0
  | .drain => 1

def Change.openAct : Change → Action
  | .body _ plus => .openBody plus
  | .drain => .openDrain

def run (v : Store) (as : List Action) : Store := as.foldl stepInt v

@[simp] theorem run_append (v : Store) (as bs : List Action) :
    run v (as ++ bs) = run (run v as) bs := List.foldl_append (f := stepInt) ..

def repeatActions {α : Type} (n : ℕ) (as : List α) : List α := (List.replicate n as).flatten

theorem run_repeat (as : List Action) (d : Store) (h : ∀ v i, run v as i = v i + d i)
    (n : ℕ) (v : Store) (i : Reg) : run v (repeatActions n as) i = v i + (n : ℤ) * d i := by
  induction n generalizing v with
  | zero => simp [repeatActions, run]
  | succ n ih =>
    simp only [repeatActions, List.replicate_succ, List.flatten_cons, run_append]
    rw [show (List.replicate n as).flatten = repeatActions n as from rfl, ih, h]
    simp only [Nat.cast_succ, add_mul, one_mul]
    omega

private def fieldShift (j : Bool) (i : Reg) : ℤ :=
  if i = x j then -1 else if i = scratch then 1 else 0

private def slackShift (j active : Bool) (i : Reg) : ℤ :=
  if i = group true ∨ (active = true ∧ i = group false) then -2
  else if i = x j then 1 else 0

private theorem run_fields (v : Store) (j : Bool) (n : ℕ) (i : Reg) :
    run v (repeatActions n [.field j]) i = v i + (n : ℤ) * fieldShift j i := by
  exact run_repeat _ _ (fun _ _ => rfl) _ _ _

private theorem run_slack (v : Store) (j active : Bool) (n : ℕ) (i : Reg) :
    run v (repeatActions n [.slack j true active, .slack j false active]) i =
      v i + (n : ℤ) * slackShift j active i := by
  apply run_repeat
  intro w k
  fin_cases k <;> cases j <;> cases active <;>
    norm_num [run, stepInt, Action.plan, Assignment.int, slackShift, group, x] <;> omega

def Change.beforeCommit (c : Change) (active : Bool) (y s : ℕ) : List Action :=
  [c.openAct] ++ repeatActions y [.field c.j] ++
    repeatActions s [.slack c.j true active, .slack c.j false active]

def Change.actions (c : Change) (active : Bool) (y s : ℕ) : List Action :=
  c.beforeCommit active y s ++ [.commit c.j c.plus active]

@[simp] private theorem x_ne_scratch (j : Bool) : x j ≠ scratch := by cases j <;> decide
@[simp] private theorem x_ne_group (j p : Bool) : x j ≠ group p := by cases j <;> cases p <;> decide
@[simp] private theorem x_ne_score (j : Bool) : x j ≠ score := by cases j <;> decide
@[simp] private theorem group_ne_score (p : Bool) : group p ≠ score := by cases p <;> decide
@[simp] private theorem group_ne_scratch (p : Bool) : group p ≠ scratch := by cases p <;> decide
@[simp] private theorem scratch_ne_score : scratch ≠ score := by decide
@[simp] private theorem x_ne_other (j : Bool) : x (!j) ≠ x j := by cases j <;> decide
@[simp] private theorem group_ne_other (p : Bool) : group (!p) ≠ group p := by cases p <;> decide

theorem before_values (v : Store) (c : Change) (active : Bool) (y s : ℕ) :
    let u := run v (c.beforeCommit active y s)
    u (x c.j) = v (x c.j) - y + s ∧
    u (x (!c.j)) = v (x (!c.j)) + c.drainCount ∧
    u scratch = v scratch + y ∧
    (∀ p : Bool, u (group p) = v (group p) - (if p || active then 2 * s else 0)) ∧
    u score = v score - SixTrialSound.delta c.plus := by
  simp only [Change.beforeCommit, run_append]
  simp only [run_slack, run_fields]
  cases c with
  | body j plus =>
    cases j <;> cases plus <;> cases active <;>
      simp [Change.j, Change.plus, Change.openAct, Change.drainCount,
        run, stepInt, Action.plan, Assignment.int, fieldShift, slackShift,
        x, scratch, group, score, SixTrialSound.delta] <;>
      (try constructor) <;> omega
  | drain =>
    cases active <;>
      simp [Change.j, Change.plus, Change.openAct, Change.drainCount,
        run, stepInt, Action.plan, Assignment.int, fieldShift, slackShift,
        x, scratch, group, score, SixTrialSound.delta] <;>
      (try constructor) <;> omega

theorem block_values (v : Store) (c : Change) (active : Bool) (y s : ℕ) :
    let u := run v (c.actions active y s)
    u (x c.j) = v scratch + y ∧
    u (x (!c.j)) = v (x (!c.j)) + c.drainCount ∧
    u scratch = 0 ∧
    (∀ p : Bool, u (group p) =
      let old := v (group p) - (if p || active then 2 * s else 0)
      let inserted := v (x c.j) - y + s
      if p = c.plus then (if p || active then min old inserted else inserted) else old) ∧
    u score = v score - SixTrialSound.delta c.plus := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := before_values v c active y s
  simp only [Change.actions, run_append, show ∀ q a, run q [a] = stepInt q a from fun _ _ => rfl]
  have hx (p j : Bool) : group p ≠ x j := (x_ne_group j p).symm
  have hy (j : Bool) : scratch ≠ x j := (x_ne_scratch j).symm
  have hz (j : Bool) : score ≠ x j := (x_ne_score j).symm
  have hw (p : Bool) : score ≠ group p := (group_ne_score p).symm
  simp only [stepInt, Action.plan, hx, hy, hz, hw, scratch_ne_score.symm,
    x_ne_other, x_ne_scratch, x_ne_group, ↓reduceIte, Assignment.int, add_zero]
  refine ⟨h₃, h₂, trivial, fun p => ?_, h₅⟩
  by_cases h : p = c.plus
  · subst p
    by_cases ha : c.plus = true ∨ active = true <;>
      simp [ha, h₁, h₄, Bool.or_eq_true]
  · have hinj : Function.Injective group := by
      intro a b
      cases a <;> cases b <;> decide
    have hn : group p ≠ group c.plus := fun e => h (hinj e)
    simpa [hn, h, Assignment.int] using h₄ p

structure Block where
  change : Change
  field : ℕ
  slack : ℕ

def Block.actions (b : Block) (active : Bool) : List Action :=
  b.change.actions active b.field b.slack

def Block.next (b : Block) (active : Bool) : Bool := active || !b.change.plus

def actions : List Block → Bool → List Action
  | [], _ => []
  | b :: bs, active => b.actions active ++ actions bs (b.next active)

def next : List Block → Bool → Bool
  | [], active => active
  | b :: bs, active => next bs (b.next active)

def imbalance (bs : List Block) : ℤ := (bs.map fun b => SixTrialSound.delta b.change.plus).sum

theorem score_actions (v : Store) (bs : List Block) (active : Bool) :
    run v (actions bs active) score = v score - imbalance bs := by
  induction bs generalizing v active with
  | nil => simp [actions, imbalance, run]
  | cons b bs ih =>
    have h := (block_values v b.change active b.field b.slack).2.2.2.2
    simp only [actions, run_append, ih, Block.actions, h, imbalance, List.map_cons, List.sum_cons]
    omega

theorem drain_actions (v : Store) (bs : List Block) (active : Bool)
    (h : ∀ b ∈ bs, b.change = .drain) :
    run v (actions bs active) (x true) = v (x true) + bs.length := by
  induction bs generalizing v active with
  | nil => simp [actions, run]
  | cons b bs ih =>
    have hb := h b (by simp)
    have ht : ∀ c ∈ bs, c.change = .drain := fun c hc => h c (by simp [hc])
    have he := (block_values v b.change active b.field b.slack).2.1
    rw [hb] at he
    change run v (Change.drain.actions active b.field b.slack) (x true) = v (x true) + 1 at he
    simp only [actions, run_append, ih _ _ ht, Block.actions, hb, he, List.length_cons, Nat.cast_succ]
    omega

def trialActions (body drain : List Block) (active : Bool) : List Action :=
  actions body active ++ [.startDrain] ++ actions drain (next body active) ++ [.endTrial]

/-- Zero tests do not change the registers. This is the score for a trial
    once control has accepted its syntax and the drain has been separated. -/
theorem trial_score (v : Store) (body drain : List Block) (active : Bool)
    (h : ∀ b ∈ drain, b.change = .drain) :
    run v (trialActions body drain active) score =
      min (v score + 1 - (imbalance body + imbalance drain)) (drain.length : ℤ) := by
  have hs : score ≠ x true := (x_ne_score true).symm
  simp only [trialActions, run_append,
    show ∀ q a, run q [a] = stepInt q a from fun _ _ => rfl,
    step_int_endTrial, ↓reduceIte, score_actions, drain_actions _ _ _ h, step_int_startDrain,
    hs, zero_add]
  congr 1
  omega

/-- Two trials with the same drain length. The extra increment removes the
    score gain. The first minus insertion does not keep a fictitious zero. -/
theorem block_controls :
    let v : Store := fun _ => 0
    let body : List Block := [⟨.body false true, 3, 1⟩]
    let drain : List Block := [⟨.drain, 0, 1⟩]
    run v (trialActions body drain false) score = 1 ∧
    run v (trialActions (body ++ [⟨.body true true, 0, 1⟩]) drain false) score = 0 ∧
    run v (Change.drain.actions false 0 2) (group false) = 2 ∧
    run v (Change.drain.actions true 0 2) (group false) = -4 := by decide

end SixBlocks

#print axioms SixBlocks.block_values
#print axioms SixBlocks.trial_score
#print axioms SixBlocks.block_controls
