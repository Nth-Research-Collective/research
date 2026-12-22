import SixFallback

namespace SixPayload

open SixBlocks SixMacro

inductive Payload : Stage → List Symbol → Prop
  | fieldsEnd : Payload .fields [.commit]
  | pairsEnd : Payload .pairs [.commit]
  | field {w} : Payload .fields w → Payload .fields (.field :: w)
  | firstField {w} : Payload .half w → Payload .fields (.slack1 :: w)
  | firstPair {w} : Payload .half w → Payload .pairs (.slack1 :: w)
  | second {w} : Payload .pairs w → Payload .half (.slack2 :: w)

def payloadWord (k : Stage) (y s : ℕ) : List Symbol :=
  match k with
  | .fields => blockTail y s
  | .pairs => blockTail 0 s
  | .half => .slack2 :: blockTail 0 s

theorem payload_shape {k : Stage} {pre : List Symbol} (h : Payload k pre) :
    ∃ y s, pre = payloadWord k y s := by
  induction h with
  | fieldsEnd => exact ⟨0, 0, rfl⟩
  | pairsEnd => exact ⟨0, 0, rfl⟩
  | field _ ih =>
    obtain ⟨y, s, rfl⟩ := ih
    exact ⟨y + 1, s, rfl⟩
  | firstField _ ih | firstPair _ ih =>
    obtain ⟨_, s, rfl⟩ := ih
    exact ⟨0, s + 1, rfl⟩
  | second _ ih =>
    obtain ⟨_, s, rfl⟩ := ih
    exact ⟨0, s, rfl⟩

theorem sink_absorbs (D : BinaryCRA.OpDFA) (q : State D.size) (w : List Symbol)
    (h : q.phase = .sink) : (play D q w).1.phase = .sink := by
  induction w generalizing q with
  | nil => exact h
  | cons s w ih =>
    have ha : advance D q s = dead D.size := by simp [advance, h]
    simp only [play, ha]
    exact ih (dead D.size).1 rfl

theorem sink_not_scaled (D : BinaryCRA.OpDFA) (w : List Symbol) :
    (play D (dead D.size).1 w).1.phase ≠ .scaling := by
  rw [sink_absorbs D _ _ rfl]
  simp

theorem scale_only (D : BinaryCRA.OpDFA) (q : State D.size) (w : List Symbol)
    (h : q.phase = .scaling) (hf : (play D q w).1.phase = .scaling) :
    w = List.replicate w.length .scale := by
  induction w generalizing q with
  | nil => rfl
  | cons s w ih =>
    cases s <;> simp only [play, advance, h] at hf <;>
      try exact False.elim (sink_not_scaled D w hf)
    rw [List.length_cons, List.replicate_succ]
    exact congrArg (Symbol.scale :: ·) (ih q h hf)

/-- A run that reaches the scale phase cannot leave an open block unfinished.
    It must finish the fields and slack pairs before its commit. -/
theorem extract_payload (D : BinaryCRA.OpDFA) (w : List Symbol) (p : Port D.size)
    (c : Change) (k : Stage) (seen : Bool) (f : Flags) (a : Bool)
    (h : (play D ⟨.block p c k seen, f, a⟩ w).1.phase = .scaling) :
    ∃ pre rest, Payload k pre ∧ w = pre ++ rest := by
  induction w generalizing p c k seen f a with
  | nil => simp [play] at h
  | cons x w ih =>
    cases k <;> cases x <;> simp only [play, advance] at h <;>
      try exact False.elim (sink_not_scaled D w h)
    · obtain ⟨pre, r, hp, hr⟩ := ih p c .fields true f a h
      exact ⟨.field :: pre, r, .field hp, congrArg (Symbol.field :: ·) hr⟩
    · obtain ⟨pre, r, hp, hr⟩ := ih p c .half seen f a h
      exact ⟨.slack1 :: pre, r, .firstField hp, congrArg (Symbol.slack1 :: ·) hr⟩
    · exact ⟨[.commit], w, .fieldsEnd, rfl⟩
    · obtain ⟨pre, r, hp, hr⟩ := ih p c .pairs seen f a h
      exact ⟨.slack2 :: pre, r, .second hp, congrArg (Symbol.slack2 :: ·) hr⟩
    · obtain ⟨pre, r, hp, hr⟩ := ih p c .half seen f a h
      exact ⟨.slack1 :: pre, r, .firstPair hp, congrArg (Symbol.slack1 :: ·) hr⟩
    · exact ⟨[.commit], w, .pairsEnd, rfl⟩

theorem extract_tail (D : BinaryCRA.OpDFA) (w : List Symbol) (p : Port D.size) (c : Change)
    (f : Flags) (a : Bool)
    (h : (play D ⟨.block p c .fields false, f, a⟩ w).1.phase = .scaling) :
    ∃ y s rest, w = blockTail y s ++ rest := by
  obtain ⟨pre, rest, hp, hr⟩ := extract_payload D w p c .fields false f a h
  obtain ⟨y, s, hpre⟩ := payload_shape hp
  exact ⟨y, s, rest, hr.trans (congrArg (· ++ rest) hpre)⟩

open SixBits SixUpdates

theorem evalTokens_some {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α)
    (q : State D.size) (v : α) (w : List Symbol) :
    evalTokens D f (q, v) (w.map some) = ((play D q w).1, (play D q w).2.foldl f v) := by
  induction w generalizing q v with
  | nil => rfl
  | cons s w ih => simp [evalTokens_cons, deliver, play, ih]

theorem token_sink {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α)
    (q : State D.size) (v : α) (ts : List (Option Symbol)) (h : q.phase = .sink) :
    (evalTokens D f (q, v) ts).1.phase = .sink := by
  induction ts generalizing q v with
  | nil => exact h
  | cons t ts ih =>
    have hd : deliver D q t = dead D.size := by cases t <;> simp [deliver, advance, h]
    rw [evalTokens_cons, hd]
    exact ih _ _ rfl

theorem only_symbols {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α)
    (q : State D.size) (v : α) (ts : List (Option Symbol))
    (h : (evalTokens D f (q, v) ts).1.phase = .scaling) : ∃ w : List Symbol, ts = w.map some := by
  induction ts generalizing q v with
  | nil => exact ⟨[], rfl⟩
  | cons t ts ih =>
    rw [evalTokens_cons] at h
    cases t with
    | none =>
      change (evalTokens D f ((dead D.size).1, f v .sink) ts).1.phase = .scaling at h
      rw [token_sink D f _ _ ts rfl] at h
      contradiction
    | some s =>
      obtain ⟨w, rfl⟩ := ih (advance D q s).1 (f v (advance D q s).2) h
      exact ⟨s :: w, rfl⟩

/-- A final output must come from full, valid tokens. No partial token or
    unused code appears in its macro word. -/
theorem final_bits_trace {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α)
    (hf : ∀ v, f v .stay = v) (v : α) (bits : List Bool) (a : Bool)
    (h : out (evalBits D f (start D, v) bits).1 = .final a) :
    ∃ w : List Symbol, readBits 0 bits = (0, w.map some) ∧
      (play D (initial D) w).1.phase = .scaling ∧
      (play D (initial D) w).1.active = a ∧
      (evalBits D f (start D, v) bits).2 = (play D (initial D) w).2.foldl f v := by
  have he := eval_bits_eq D f hf (start D) v bits
  change _ = (let (p, ts) := readBits 0 bits
                let (q, u) := evalTokens D f (initial D, v) ts
                ((⟨q, p⟩ : Config D.size), u)) at he
  rcases hr : readBits 0 bits with ⟨p, ts⟩
  rw [hr] at he
  let q := (evalTokens D f (initial D, v) ts).1
  let u := (evalTokens D f (initial D, v) ts).2
  change evalBits D f (start D, v) bits = (⟨q, p⟩, u) at he
  rw [he] at h
  have hph : q.phase = .scaling := by
    cases hh : q.phase <;> simp [out, output, hh] at h ⊢
  have hp : p = 0 := by
    by_contra! hp
    simp [out, output, hph, hp] at h
  have ha : q.active = a := by simpa [out, output, hph, hp] using h
  obtain ⟨w, rfl⟩ := only_symbols D f (initial D) v ts hph
  have hqw := evalTokens_some D f (initial D) v w
  refine ⟨w, by rw [hp], ?_, ?_, ?_⟩
  · simpa only [q, hqw] using hph
  · simpa only [q, hqw] using ha
  · simp only [he, u, hqw]

end SixPayload

#print axioms SixPayload.extract_tail
#print axioms SixPayload.scale_only
#print axioms SixPayload.final_bits_trace
