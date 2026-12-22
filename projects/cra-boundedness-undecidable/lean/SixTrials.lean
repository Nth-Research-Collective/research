import SixChecked

namespace SixTrials

open SixUpdates SixBlocks SixGroups SixChecked

inductive Body where
  | change (j plus : Bool) (y s : ℕ)
  | test (j : Bool)

def Body.event : Body → Event
  | .change j p y s => .block ⟨.body j p, y, s⟩
  | .test j => .test j

structure Trial where
  body : List Body
  drain : List (ℕ × ℕ)

def drainBlock (p : ℕ × ℕ) : Block := ⟨.drain, p.1, p.2⟩

def Trial.bodyEvents (t : Trial) : List Event := t.body.map Body.event

def Trial.drainEvents (t : Trial) : List Event :=
  (t.drain.map fun p => Event.block (drainBlock p)) ++ [.test false]

def Trial.checkEvents (t : Trial) : List Event :=
  t.bodyEvents ++ [.startDrain] ++ t.drainEvents

def Trial.events (t : Trial) : List Event := t.checkEvents ++ [.endTrial]

def Trial.accepted (L : Language (Counter.Op Bool)) (t : Trial) : Prop :=
  ops t.bodyEvents ∈ L ∧ Flags false SixTrialSound.start.2 t.checkEvents

def LegalLength (L : Language (Counter.Op Bool)) (m : ℕ) : Prop :=
  ∃ w ∈ L, Counter.run (w ++ List.replicate m (.dec false) ++ [.zero false]) (fun _ => 0) =
    some (fun _ => 0)

@[simp] theorem tape_append (es fs : List Event) (a : Bool) :
    tape (es ++ fs) a = tape es a ++ tape fs (activeAfter es a) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => simp [tape, activeAfter, ih, List.append_assoc]

@[simp] theorem active_append (es fs : List Event) (a : Bool) :
    activeAfter (es ++ fs) a = activeAfter fs (activeAfter es a) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => exact ih (e.next a)

@[simp] theorem ops_append (es fs : List Event) : ops (es ++ fs) = ops es ++ ops fs := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [ops, ih]

private theorem drain_ops (ps : List (ℕ × ℕ)) :
    ops (ps.map fun p => Event.block (drainBlock p)) = List.replicate ps.length (.dec false) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, ops, ih, List.length_cons, List.replicate_succ]
    rfl

theorem ops_checkEvents (t : Trial) : ops t.checkEvents =
    ops t.bodyEvents ++ List.replicate t.drain.length (.dec false) ++ [.zero false] := by
  simp [Trial.checkEvents, Trial.drainEvents, ops, drain_ops, List.append_assoc]

private theorem no_end_score (es : List Event) (v : Store) (a : Bool)
    (h : Event.endTrial ∉ es) : run v (tape es a) score = v score - net es := by
  induction es generalizing v a with
  | nil => simp [tape, run, net]
  | cons e es ih =>
    have ht : Event.endTrial ∉ es := fun he => h (List.mem_cons_of_mem _ he)
    simp only [tape, run_append, ih _ _ ht]
    cases e with
    | block b =>
      have hb := (block_values v b.change a b.field b.slack).2.2.2.2
      simp only [Event.actions, Block.actions, hb, net]
      omega
    | test j => simp [Event.actions, run, stepInt, Action.plan, Assignment.int, net]
    | startDrain =>
      have hn : score ≠ x true := by decide
      simp [Event.actions, show ∀ w b, run w [b] = stepInt w b from fun _ _ => rfl, hn, net]
    | endTrial => exact False.elim (h (by simp))

private theorem drain_tape (ps : List (ℕ × ℕ)) (a : Bool) :
    tape (ps.map fun p => Event.block (drainBlock p)) a = actions (ps.map drainBlock) a := by
  induction ps generalizing a with
  | nil => rfl
  | cons p ps ih => simp [tape, actions, Event.actions, Event.next, ih]

private theorem check_drain_count (t : Trial) (v : Store) (a : Bool) :
    run v (tape t.checkEvents a) (x true) = (t.drain.length : ℤ) := by
  have h : ∀ b ∈ t.drain.map drainBlock, Block.change b = .drain := by
    intro b hb
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hb
    rfl
  have hs (e : Event) (p : Bool) : tape [e] p = e.actions p := by simp [tape]
  have hstay (w : Store) (i : Reg) : stepInt w .stay i = w i := by
    simp [stepInt, Action.plan, Assignment.int]
  simp only [Trial.checkEvents, Trial.drainEvents, tape_append, run_append, hs, Event.actions,
    show ∀ w b, run w [b] = stepInt w b from fun _ _ => rfl, hstay, drain_tape,
    drain_actions _ _ _ h, step_int_startDrain, ↓reduceIte, List.length_map, zero_add]

private theorem no_end (t : Trial) : Event.endTrial ∉ t.checkEvents := by
  simp [Trial.checkEvents, Trial.bodyEvents, Trial.drainEvents]
  intro b _
  cases b <;> simp [Body.event]

theorem score_trial (t : Trial) (v : Store) (a : Bool) :
    run v (tape t.events a) score = min (v score + 1 - net t.checkEvents) t.drain.length := by
  simp only [Trial.events, tape_append, tape, Event.actions, List.append_nil, run_append,
    show ∀ w b, run w [b] = stepInt w b from fun _ _ => rfl, step_int_endTrial, ↓reduceIte,
    no_end_score _ _ _ (no_end t), check_drain_count]
  congr 1
  omega

theorem aligned_after_trial (t : Trial) (v : Store) (a : Bool) :
    aligned false SixTrialSound.start.2 (run v (tape t.events a)) := by
  refine ⟨?_, fun j _ => ?_⟩
  · have hs : scratch ≠ score ∧ scratch ≠ group true ∧ scratch ≠ group false := by decide
    simp [Trial.events, tape, Event.actions,
      show ∀ w b, run w [b] = stepInt w b from fun _ _ => rfl, hs]
  · cases j <;> simp [Trial.events, tape, Event.actions,
      show ∀ w b, run w [b] = stepInt w b from fun _ _ => rfl,
      SixTrialSound.start, x, score, group]

def allEvents : List Trial → List Event := List.flatMap Trial.events

theorem score_bound {L : Language (Counter.Op Bool)} {T : ℤ} {ts : List Trial}
    {v : Store} {a : Bool} {U K : ℤ} (ha : aligned false SixTrialSound.start.2 v)
    (hv : v score ≤ T) (hK : 0 ≤ K) (hU : slacks (allEvents ts) < U)
    (hc : Checks U K v a (allEvents ts)) (ht : ∀ t ∈ ts, Trial.accepted L t)
    (hT : ∀ m, LegalLength L m → (m : ℤ) ≤ T) :
    run v (tape (allEvents ts) a) score ≤ T := by
  induction ts generalizing v a with
  | nil => exact hv
  | cons t ts ih =>
    have hts : ∀ u ∈ ts, Trial.accepted L u := fun u hu => ht u (List.mem_cons_of_mem _ hu)
    have hmem := ht t (List.mem_cons_self ..)
    change Checks U K v a (t.events ++ allEvents ts) at hc
    change slacks (t.events ++ allEvents ts) < U at hU
    obtain ⟨hleft, hright⟩ := (checks_append_iff t.events (allEvents ts) U K v a).mp hc
    have he := (checks_append_iff t.checkEvents [.endTrial] U
      (K + 2 * slacks (allEvents ts)) v a).mp hleft
    have hs₁ := slacks_nonneg (allEvents ts)
    have hs₂ : slacks [.endTrial] = 0 := rfl
    have hu : slacks t.checkEvents < U := by
      simp only [Trial.events, slacks_append, hs₂, add_zero] at hU
      omega
    obtain ⟨hn, hz⟩ := checked_trial hmem.2 (show 0 ≤ K + 2 * slacks (allEvents ts) +
      2 * slacks [.endTrial] by omega) ha he.1 hu
    have hscore : run v (tape t.events a) score ≤ T := by
      rw [score_trial]
      by_cases h : net t.checkEvents = 0
      · apply (min_le_right _ _).trans
        exact hT _ ⟨ops t.bodyEvents, hmem.1, by simpa only [ops_checkEvents] using hz h⟩
      · apply (min_le_left _ _).trans
        omega
    have hs₀ := slacks_nonneg t.events
    rw [slacks_append] at hU
    change run v (tape (t.events ++ allEvents ts) a) score ≤ T
    rw [tape_append, run_append]
    exact ih (aligned_after_trial t v a) hscore (by omega) hright hts

theorem final_bound {L : Language (Counter.Op Bool)} (ts : List Trial) (n : ℕ) {T : ℤ}
    (h0 : 0 ≤ T) (ht : ∀ t ∈ ts, Trial.accepted L t)
    (hT : ∀ m, LegalLength L m → (m : ℤ) ≤ T) :
    let a := activeAfter (allEvents ts) false
    let v := run origin (tape (allEvents ts) false)
    let w := run v (repeatActions n [.scale a])
    Challenge.evalExpr (fun i => (w i : Challenge.Value)) (finalOutput a) ≤ (T : Challenge.Value) := by
  apply le_of_not_gt
  intro h
  obtain ⟨hg, hs⟩ := (final_output_iff _ T _ _).mp h
  obtain ⟨hu, hc⟩ := (good_origin_iff (allEvents ts) n T).mp hg
  have hn := slacks_nonneg (allEvents ts)
  have hb := score_bound (v := origin) (by simp [aligned, origin, SixTrialSound.start])
    h0 h0 (by omega) hc ht hT
  exact not_lt_of_ge hb hs

end SixTrials

#print axioms SixTrials.score_trial
#print axioms SixTrials.final_bound
