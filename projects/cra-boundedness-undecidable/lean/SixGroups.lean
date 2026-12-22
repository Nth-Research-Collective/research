import SixBlocks

namespace SixGroups

open SixUpdates SixBlocks

def Good (U K : ℤ) (v : Store) (active : Bool) : Prop :=
  K - U < v (group true) ∧ (active = true → K + U < v (group false))

def Local (U K : ℤ) (v : Store) (b : Block) : Prop :=
  K - U * SixTrialSound.delta b.change.plus < v (x b.change.j) - b.field + b.slack

theorem good_block_iff (U K : ℤ) (v : Store) (active : Bool) (b : Block) :
    Good U K (run v (b.actions active)) (b.next active) ↔
    Good U (K + 2 * b.slack) v active ∧ Local U K v b := by
  have hg := (block_values v b.change active b.field b.slack).2.2.2.1
  change ∀ p, run v (b.actions active) (group p) = _ at hg
  unfold Good
  rw [hg true, hg false]
  cases active <;> cases hp : b.change.plus <;>
    simp [Block.next, Local, hp, SixTrialSound.delta, lt_min_iff] <;> omega

inductive Event where
  | block (b : Block)
  | test (j : Bool)
  | startDrain
  | endTrial

def Event.actions : Event → Bool → List Action
  | .block b, a => b.actions a
  | .test _, _ => [.stay]
  | .startDrain, _ => [.startDrain]
  | .endTrial, _ => [.endTrial]

def Event.next : Event → Bool → Bool
  | .block b, a => b.next a
  | _, a => a

def Event.slack : Event → ℤ
  | .block b => b.slack
  | _ => 0

def Event.ok (U K : ℤ) (v : Store) : Event → Prop
  | .block b => Local U K v b
  | _ => True

theorem good_event_iff (U K : ℤ) (v : Store) (active : Bool) (e : Event) :
    Good U K (run v (e.actions active)) (e.next active) ↔
    Good U (K + 2 * e.slack) v active ∧ e.ok U K v := by
  cases e with
  | block b => exact good_block_iff U K v active b
  | test j => simp [Event.actions, Event.next, Event.slack, Event.ok, Good,
      run, stepInt, Action.plan, Assignment.int]
  | startDrain =>
    have hp : group true ≠ x true := by decide
    have hm : group false ≠ x true := by decide
    simp [Event.actions, Event.next, Event.slack, Event.ok, Good,
      show ∀ w a, run w [a] = stepInt w a from fun _ _ => rfl, hp, hm]
  | endTrial =>
    have hp : group true ≠ score := by decide
    have hm : group false ≠ score := by decide
    simp [Event.actions, Event.next, Event.slack, Event.ok, Good,
      show ∀ w a, run w [a] = stepInt w a from fun _ _ => rfl, hp, hm]

def slacks (es : List Event) : ℤ := (es.map Event.slack).sum

theorem slacks_nonneg (es : List Event) : 0 ≤ slacks es := by
  induction es with
  | nil => simp [slacks]
  | cons e es ih =>
    have h₀ : 0 ≤ e.slack := by cases e <;> simp [Event.slack]
    change 0 ≤ e.slack + slacks es
    omega

def tape : List Event → Bool → List Action
  | [], _ => []
  | e :: es, a => e.actions a ++ tape es (e.next a)

def activeAfter : List Event → Bool → Bool
  | [], a => a
  | e :: es, a => activeAfter es (e.next a)

def Checks (U K : ℤ) : Store → Bool → List Event → Prop
  | _, _, [] => True
  | v, a, e :: es =>
      e.ok U (K + 2 * slacks es) v ∧ Checks U K (run v (e.actions a)) (e.next a) es

@[simp] theorem slacks_append (es fs : List Event) : slacks (es ++ fs) = slacks es + slacks fs := by
  simp [slacks]

theorem checks_append_iff (es fs : List Event) (U K : ℤ) (v : Store) (a : Bool) :
    Checks U K v a (es ++ fs) ↔
      Checks U (K + 2 * slacks fs) v a es ∧
      Checks U K (run v (tape es a)) (activeAfter es a) fs := by
  induction es generalizing v a with
  | nil => simp [Checks, run, tape, activeAfter]
  | cons e es ih =>
    simp only [List.cons_append, Checks, slacks_append, ih, tape, run_append, activeAfter]
    rw [show K + 2 * (slacks es + slacks fs) = K + 2 * slacks fs + 2 * slacks es by omega]
    simp only [and_assoc]

/-- The complete group test checks the initial plus term and each inserted
    term. Each insertion pays exactly the slack of blocks that follow it. -/
theorem good_tape_iff (es : List Event) (U K : ℤ) (v : Store) (active : Bool) :
    Good U K (run v (tape es active)) (activeAfter es active) ↔
    Good U (K + 2 * slacks es) v active ∧ Checks U K v active es := by
  induction es generalizing v active with
  | nil => simp [Good, run, tape, activeAfter, Checks, slacks]
  | cons e es ih =>
    rw [tape, activeAfter, run_append, ih, good_event_iff]
    change ((Good U (K + 2 * slacks es + 2 * e.slack) v active ∧ _) ∧ _) ↔
      Good U (K + 2 * (e.slack + slacks es)) v active ∧ _ ∧ _
    rw [show K + 2 * slacks es + 2 * e.slack = K + 2 * (e.slack + slacks es) by omega]
    simp only [and_assoc]

def origin : Store := fun _ => 0

theorem good_origin_iff (es : List Event) (U K : ℤ) :
    Good U K (run origin (tape es false)) (activeAfter es false) ↔
      K + 2 * slacks es < U ∧ Checks U K origin false es := by
  rw [good_tape_iff]
  simp [Good, origin, sub_lt_iff_lt_add]

theorem local_weak {U K : ℤ} {v : Store} {b : Block} (hK : 0 ≤ K)
    (h : Local U K v b) :
    (b.field : ℤ) ≤ v (x b.change.j) + U * SixTrialSound.delta b.change.plus + b.slack := by
  unfold Local at h
  omega

theorem scale_group (n : ℕ) (v : Store) (active p : Bool) (hp : p || active) :
    run v (repeatActions n [.scale active]) (group p) =
      v (group p) + (n : ℤ) * SixTrialSound.delta p := by
  let d : Store := fun i =>
    if i = group true then 1 else if active = true ∧ i = group false then -1 else 0
  have h := run_repeat [.scale active] d (fun _ _ => rfl) n v (group p)
  cases p <;> cases active <;> first | contradiction | exact h

@[simp] theorem scale_score (n : ℕ) (v : Store) (active : Bool) :
    run v (repeatActions n [.scale active]) score = v score := by
  let d : Store := fun i =>
    if i = group true then 1 else if active = true ∧ i = group false then -1 else 0
  have h := run_repeat [.scale active] d (fun _ _ => rfl) n v score
  have h₁ : score ≠ group true := by decide
  have h₂ : score ≠ group false := by decide
  simpa [d, h₁, h₂] using h

theorem final_output_iff (n : ℕ) (K : ℤ) (v : Store) (a : Bool) :
    let w := run v (repeatActions n [.scale a])
    (K : Challenge.Value) < Challenge.evalExpr (fun i => (w i : Challenge.Value)) (finalOutput a) ↔
      Good n K v a ∧ K < v score := by
  have hp := scale_group n v a true (by simp)
  cases a with
  | false =>
    simp [Challenge.evalExpr, finalOutput, Good, hp, lt_min_iff, SixTrialSound.delta]
    norm_cast
    omega
  | true =>
    have hm := scale_group n v true false (by decide)
    simp [Challenge.evalExpr, finalOutput, Good, hp, hm, lt_min_iff, SixTrialSound.delta]
    norm_cast
    change K < v score →
      (K < v (group true) + n ∧
        (K : Challenge.Value) < ((v (group false) + -(n : ℤ) : ℤ) : Challenge.Value) ↔
        K - n < v (group true) ∧ K + n < v (group false))
    rw [WithTop.coe_lt_coe]
    omega

end SixGroups

#print axioms SixGroups.good_tape_iff
#print axioms SixGroups.good_origin_iff
#print axioms SixGroups.final_output_iff
