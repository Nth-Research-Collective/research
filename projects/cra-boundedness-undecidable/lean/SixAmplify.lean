import SixForward

namespace SixAmplify

open BinaryCRA (OpDFA)
open SixUpdates SixBlocks SixGroups SixTrials SixMacro SixParse SixForward
open SixChecked (budget budget_eq aligned net)

def potential (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 3 * potential c n + c

def payment (c n : ℕ) : ℕ := c + 2 * potential c n

def Funded (c : ℕ) : List Event → Prop
  | [] => True
  | .block b :: es => c + 2 * budget es ≤ b.slack ∧ Funded c es
  | _ :: es => Funded c es

/-- A non-block occupies no part of the budget. A block pays for the whole
    suffix, including trials that have not started. -/
def Within (c n : ℕ) (es : List Event) : Prop := budget es ≤ potential c n ∧ Funded c es

theorem Within.next {c n es} (h : Within c n es) : Within c (n + 1) es := by
  exact ⟨by have := h.1; simp only [potential]; omega, h.2⟩

theorem Within.block {c n es} (h : Within c n es) (ch : Change) (v : ℕ) :
    Within c (n + 1) (.block ⟨ch, v, payment c n⟩ :: es) := by
  obtain ⟨hb, hf⟩ := h
  refine ⟨?_, ?_, hf⟩
  · simp only [budget, potential, payment]; omega
  · change c + 2 * budget es ≤ payment c n
    unfold payment; omega

theorem body_within (U c o : ℕ) (f : Cfg) (w : List (Counter.Op Bool))
    (suffix : List Event) (hs : Within c o suffix) :
    Within c (o + w.length) ((bodyOf U (payment c) o f w).map Body.event ++ suffix) := by
  induction w generalizing f with
  | nil => simpa [bodyOf] using hs
  | cons op w ih =>
    let g := (Counter.step op f).getD f
    have h := ih g
    cases op with
    | inc j => simpa [bodyOf, bodyHead, Body.event, g, Nat.add_assoc] using h.block (.body j true) (U * g j)
    | dec j => simpa [bodyOf, bodyHead, Body.event, g, Nat.add_assoc] using h.block (.body j false) (U * g j)
    | zero j => simpa [bodyOf, bodyHead, Body.event, g, Nat.add_assoc, Within, budget, Funded] using h.next

theorem drain_within (U c o m : ℕ) (suffix : List Event) (hs : Within c o suffix) :
    Within c (o + m) (drainTape (drainOf U (payment c) o m) ++ suffix) := by
  induction m with
  | zero => simpa [Within, budget, Funded, drainOf, drainTape, drainChecks] using hs
  | succ m ih => simpa [drainOf, drainBlock, Nat.add_assoc] using ih.block .drain (U * m)

theorem trial_within (U c o : ℕ) (w : List (Counter.Op Bool)) (m : ℕ)
    (suffix : List Event) (hs : Within c o suffix) :
    Within c (o + (m + w.length)) ((trialOf U (payment c) o w m).events ++ suffix) := by
  have hd := drain_within U c o m suffix hs
  have he : Within c (o + m) (.startDrain :: (drainTape (drainOf U (payment c) o m) ++ suffix)) := hd
  simpa [trialOf, Trial.events, Trial.checkEvents, Trial.bodyEvents, Trial.drainEvents,
    drainTape, drainChecks, List.append_assoc, Nat.add_assoc] using
    body_within U c (o + m) zeroCfg w _ he

private theorem step_field {j p : Bool} {f g : Cfg}
    (h : Counter.step (SixTrialSound.op j p) f = some g) :
    (g j : ℤ) = f j + SixTrialSound.delta p ∧
      ∀ U, Function.update (scaled U f) j (U * g j) = scaled U g := by
  have other (r : ℕ) (U : ℕ) :
      Function.update (scaled U f) j (U * (Function.update f j r) j) =
        scaled U (Function.update f j r) := by
    funext i
    by_cases hi : i = j <;> simp [scaled, hi]
  cases p <;> simp [SixTrialSound.op, Counter.step] at h
  · obtain ⟨hp, rfl⟩ := h
    refine ⟨?_, other _⟩
    simp [SixTrialSound.delta]; omega
  · subst g
    exact ⟨by simp [SixTrialSound.delta], other _⟩

theorem stay_int (v : Store) : stepInt v .stay = v := by
  funext i
  simp [stepInt, Action.plan, Assignment.int]

theorem Exact.checks {U c : ℕ} {d e : Bool} {f g : Cfg} {es : List Event}
    (hx : Exact U d f es e g) (hc : Funded (c + 1) es) (v : Store) (a : Bool)
    (hv : aligned d (scaled U f) v) : Checks U c v a es := by
  induction hx generalizing v a with
  | nil => trivial
  | @block d f g b es e h ha hs hf _ ih =>
    obtain ⟨hstep, hupdate⟩ := step_field hs
    obtain ⟨hpay, hrest⟩ := hc
    change Local U (c + 2 * slacks es) v b ∧ Checks U c (run v (b.actions a)) (b.next a) es
    refine ⟨?_, ih hrest _ _ ?_⟩
    · have hfield := hv.2 b.change.j (SixChecked.allowed_slot ha)
      simp only [scaled, Nat.cast_mul] at hfield
      have hy : (b.field : ℤ) = (U : ℤ) * (g b.change.j : ℤ) := by exact_mod_cast hf
      have hb : (c : ℤ) + 1 + 2 * slacks es ≤ b.slack := by
        rw [← budget_eq]
        exact_mod_cast (show c + 1 + 2 * budget es ≤ b.slack by omega)
      unfold Local
      rw [hfield, hy, hstep, mul_add]
      omega
    · have hh := SixChecked.aligned_block a hv ha
      rw [hf, hupdate U] at hh
      exact hh
  | test _ _ _ ih =>
    refine ⟨trivial, ih hc _ _ ?_⟩
    simpa [Event.actions, run, stay_int] using hv
  | enter _ ih => exact ⟨trivial, ih hc _ _ (SixChecked.aligned_enter hv)⟩
  | close _ ih =>
    refine ⟨trivial, ih hc _ _ ?_⟩
    have hs : scratch ≠ score ∧ scratch ≠ group true ∧ scratch ≠ group false := by decide
    have hx (j : Bool) : x j ≠ score ∧ x j ≠ group true ∧ x j ≠ group false := by cases j <;> decide
    exact ⟨by simp [run, Event.actions, hs.1, hs.2.1, hs.2.2], fun j _ =>
      by simp [run, Event.actions, (hx j).1, (hx j).2.1, (hx j).2.2, scaled, zeroCfg]⟩

def trials (U c : ℕ) (w : List (Counter.Op Bool)) (m : ℕ) : ℕ → List Trial
  | 0 => []
  | n + 1 => trialOf U (payment c) (n * (m + w.length)) w m :: trials U c w m n

theorem repeats_within (U c : ℕ) (w : List (Counter.Op Bool)) (m n : ℕ) :
    Within c (n * (m + w.length)) (allEvents (trials U c w m n)) := by
  induction n with
  | zero => simp [trials, Within, budget, Funded, potential, allEvents]
  | succ n ih => simpa [trials, allEvents, Nat.succ_mul] using trial_within U c _ w m _ ih

theorem repeats_forward (D : OpDFA) (U c : ℕ) (w : List (Counter.Op Bool)) (m n : ℕ)
    (hD : D.accepts w) (hw : Counter.run w zeroCfg = some (Counter.pairStore m 0)) (a : Bool) :
    let ts := trials U c w m n
    let es := allEvents ts
    play D (initial D a) (ts.flatMap trialWord) =
      (initial D (activeAfter es a), tape es a) ∧ Exact U false zeroCfg es false zeroCfg := by
  induction n generalizing a with
  | zero => exact ⟨rfl, .nil _ _⟩
  | succ n ih =>
    have h := trial_forward D U (payment c) (n * (m + w.length)) a w m hD hw
    have hh := ih (activeAfter (trialOf U (payment c) (n * (m + w.length)) w m).events a)
    simp only [trials, allEvents, List.flatMap_cons, play_append, h.1, hh.1, tape_append, active_append]
    exact ⟨trivial, h.2.append hh.2⟩

private theorem net_end (es : List Event) : net (es ++ [.endTrial]) = net es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases e <;> simp [net, ih]

@[simp] theorem drain_length (U : ℕ) (s : ℕ → ℕ) (o m : ℕ) :
    (drainOf U s o m).length = m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [drainOf, ih]

theorem repeats_score (D : OpDFA) (U c : ℕ) (w : List (Counter.Op Bool)) (m n : ℕ)
    (hD : D.accepts w) (hw : Counter.run w zeroCfg = some (Counter.pairStore m 0)) (a : Bool) (v : Store) :
    min (v score + (n : ℤ)) (m : ℤ) ≤ run v (tape (allEvents (trials U c w m n)) a) score := by
  induction n generalizing a v with
  | zero => simp [trials, allEvents, tape, run]
  | succ n ih =>
    let t := trialOf U (payment c) (n * (m + w.length)) w m
    have ht := trial_forward D U (payment c) (n * (m + w.length)) a w m hD hw
    have hz : net t.checkEvents = 0 := by
      have hn : net t.events = mass zeroCfg - mass zeroCfg := ht.2.net_eq
      simp [Trial.events, net_end] at hn
      exact hn
    have hlen : t.drain.length = m := by simp [t, trialOf]
    have hv := score_trial t v a
    rw [hz, hlen, sub_zero] at hv
    have hb := ih (activeAfter t.events a) (run v (tape t.events a))
    rw [hv] at hb
    simp only [trials, allEvents, List.flatMap_cons, tape_append, run_append]
    have hc : min (v score + (↑(n + 1) : ℤ)) (m : ℤ) ≤
        min (min (v score + 1) (m : ℤ) + (n : ℤ)) (m : ℤ) := by
      push_cast
      omega
    exact hc.trans hb

def witness (U : ℕ) (ts : List Trial) : List Bool :=
  (ts.flatMap trialWord ++ [Symbol.seal] ++ List.replicate U Symbol.scale).flatMap SixBits.encode

theorem witness_eval {α : Type} (D : OpDFA) (f : α → Action → α)
    (hf : ∀ v, f v .stay = v) (v : α) (U c : ℕ) (w : List (Counter.Op Bool)) (m n : ℕ)
    (hD : D.accepts w) (hw : Counter.run w zeroCfg = some (Counter.pairStore m 0)) :
    let ts := trials U c w m n
    let es := allEvents ts
    let a := activeAfter es false
    SixBits.evalBits D f (SixBits.start D, v) (witness U ts) =
      (⟨sealed a, 0⟩, (repeatActions U [.scale a]).foldl f ((tape es false).foldl f v)) := by
  simp only [witness, SixBits.start, binary_play D f hf]
  rw [List.append_assoc, play_append, (repeats_forward D U c w m n hD hw false).1]
  have h (a : Bool) : play D (initial D a) ([.seal] ++ List.replicate U .scale) =
      (sealed a, .stay :: List.replicate U (.scale a)) := by
    simp [play, advance, initial, sealed, play_scaling]
  have hr {β : Type} (x : β) (j : ℕ) : repeatActions j [x] = List.replicate j x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change x :: repeatActions j [x] = List.replicate (j + 1) x
      rw [ih, List.replicate_succ]
  simp only [h, List.foldl_append, List.foldl_cons, hf, hr]

/-- A legal drain of length greater than `k` yields an integer cost greater
    than `k` in the six-register controller. -/
theorem above (D : OpDFA) (m k : ℕ) (hm : k < m) (hl : LegalLength (language D) m) :
    ∃ bits : List Bool,
      let (q, v) := SixBits.evalBits D stepInt (SixBits.start D, origin) bits
      (↑(k : ℤ) : Challenge.Value) <
        Challenge.evalExpr (fun i => (v i : Challenge.Value)) (SixBits.out q).expr := by
  obtain ⟨w, hD, hw⟩ := legal_body D hl
  let n := k + 1
  let p := potential (k + 1) (n * (m + w.length))
  let U := k + 2 * p + 1
  let ts := trials U (k + 1) w m n
  let es := allEvents ts
  let a := activeAfter es false
  let v := run origin (tape es false)
  refine ⟨witness U ts, ?_⟩
  rw [witness_eval D stepInt stay_int origin U (k + 1) w m n hD hw]
  change (↑(k : ℤ) : Challenge.Value) <
    Challenge.evalExpr (fun i => (run v (repeatActions U [.scale a]) i : Challenge.Value))
      (finalOutput a)
  apply (final_output_iff U (k : ℤ) v a).2
  change Good U k (run origin (tape es false)) (activeAfter es false) ∧ (k : ℤ) < v score
  rw [good_origin_iff]
  have hb : Within (k + 1) (n * (m + w.length)) es := repeats_within U (k + 1) w m n
  have hx : SixForward.Exact U false zeroCfg es false zeroCfg :=
    (repeats_forward D U (k + 1) w m n hD hw false).2
  have hBudget : (budget es : ℤ) ≤ (p : ℤ) := by exact_mod_cast hb.1
  refine ⟨⟨?_, Exact.checks hx hb.2 origin false ?_⟩, ?_⟩
  · rw [← budget_eq]
    push_cast [U]
    omega
  · simp [aligned, origin, scaled, zeroCfg]
  · have hs : min (origin score + (n : ℤ)) (m : ℤ) ≤ v score :=
      repeats_score D U (k + 1) w m n hD hw false origin
    simp [origin, n] at hs
    omega

end SixAmplify

#print axioms SixAmplify.trial_within
#print axioms SixAmplify.Exact.checks
#print axioms SixAmplify.above
