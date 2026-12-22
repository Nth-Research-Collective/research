import SixParse
import SixSpectrum

namespace SixForward

open BinaryCRA (OpDFA)
open SixUpdates SixBlocks SixGroups SixTrials SixMacro SixParse
open SixChecked (Allowed aligned net)

abbrev Cfg := Counter.Cfg Bool

def zeroCfg : Cfg := fun _ => 0
def scaled (U : ℕ) (f : Cfg) : Cfg := fun j => U * f j

/-- Exact counter fields. In the drain the second register is a meter,
    but the logical second counter does not change. -/
inductive Exact (U : ℕ) : Bool → Cfg → List Event → Bool → Cfg → Prop
  | nil (d f) : Exact U d f [] d f
  | block {d f g b es e h} : Allowed d b.change →
      Counter.step (SixTrialSound.op b.change.j b.change.plus) f = some g →
      b.field = U * g b.change.j → Exact U d g es e h → Exact U d f (.block b :: es) e h
  | test {d f j es e h} : (d = false ∨ j = false) → f j = 0 →
      Exact U d f es e h → Exact U d f (.test j :: es) e h
  | enter {f es e h} : Exact U true f es e h → Exact U false f (.startDrain :: es) e h
  | close {es e h} : Exact U false zeroCfg es e h → Exact U true zeroCfg (.endTrial :: es) e h

theorem Exact.append {U d f xs e g ys z h} (hx : Exact U d f xs e g)
    (hy : Exact U e g ys z h) : Exact U d f (xs ++ ys) z h := by
  induction hx with
  | nil => exact hy
  | block ha hs hf _ ih => exact .block ha hs hf (ih hy)
  | test hj hf _ ih => exact .test hj hf (ih hy)
  | enter _ ih => exact .enter (ih hy)
  | close _ ih => exact .close (ih hy)

def mass (f : Cfg) : ℤ := (f false : ℤ) + f true

theorem mass_step {f g : Cfg} {j p : Bool}
    (h : Counter.step (SixTrialSound.op j p) f = some g) :
    mass g = mass f + SixTrialSound.delta p := by
  cases p <;> cases j <;>
    simp [SixTrialSound.op, Counter.step] at h
  all_goals rcases h with ⟨hp, rfl⟩
  all_goals (simp [mass, SixTrialSound.delta]; omega)

theorem Exact.net_eq {U d f es e g} (hx : Exact U d f es e g) : net es = mass g - mass f := by
  induction hx with
  | nil => simp [net]
  | block _ hs _ _ ih => simp only [net, ih]; have h := mass_step hs; omega
  | test _ _ _ ih => exact ih
  | enter _ ih => exact ih
  | close _ ih => exact ih

def bodyHead (U s : ℕ) (g : Cfg) : Counter.Op Bool → Body
  | .inc j => .change j true (U * g j) s
  | .dec j => .change j false (U * g j) s
  | .zero j => .test j

/-- The schedule receives the slot index counted from the end of the
    full sequence. A zero test occupies a slot but does not spend slack. -/
def bodyOf (U : ℕ) (slack : ℕ → ℕ) (offset : ℕ) : Cfg → List (Counter.Op Bool) → List Body
  | _, [] => []
  | f, op :: ops =>
    let g := (Counter.step op f).getD f
    bodyHead U (slack (offset + ops.length)) g op :: bodyOf U slack offset g ops

def drainOf (U : ℕ) (slack : ℕ → ℕ) (offset : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => (U * n, slack (offset + n)) :: drainOf U slack offset n

def trialOf (U : ℕ) (slack : ℕ → ℕ) (offset : ℕ) (w : List (Counter.Op Bool)) (m : ℕ) : Trial :=
  ⟨bodyOf U slack (offset + m) zeroCfg w, drainOf U slack offset m⟩

private theorem head_fields {U s : ℕ} {f g : Cfg} {op : Counter.Op Bool}
    (h : Counter.step op f = some g) :
    let b := bodyHead U s g op
    bodyOK (scaled U f) b ∧ bodyFields (scaled U f) b = scaled U g ∧
      SixChecked.ops [b.event] = [op] ∧ Exact U false f [b.event] false g := by
  cases op with
  | inc j =>
    have hg : g = Function.update f j (f j + 1) := by simpa [Counter.step, eq_comm] using h
    refine ⟨trivial, ?_, rfl, .block ⟨j, true, rfl⟩ h rfl (.nil _ _)⟩
    subst g
    funext i
    by_cases e : i = j <;> simp [bodyHead, bodyFields, scaled, e]
  | dec j =>
    by_cases hpos : 0 < f j
    · have hg : g = Function.update f j (f j - 1) := by simpa [Counter.step, hpos, eq_comm] using h
      refine ⟨trivial, ?_, rfl, .block ⟨j, false, rfl⟩ h rfl (.nil _ _)⟩
      subst g
      funext i
      by_cases e : i = j <;> simp [bodyHead, bodyFields, scaled, e]
    · simp [Counter.step, hpos] at h
  | zero j =>
    by_cases hz : f j = 0
    · have he : f = g := by simpa [Counter.step, hz] using h
      subst g
      exact ⟨by simp [bodyHead, bodyOK, scaled, hz], rfl, rfl,
        .test (Or.inl rfl) hz (.nil _ _)⟩
    · simp [Counter.step, hz] at h

theorem body_forward (D : OpDFA) (U : ℕ) (slack : ℕ → ℕ) (offset : ℕ)
    (q : Fin D.size) (fresh : Bool) (a : Bool) (f g : Cfg) (w : List (Counter.Op Bool))
    (hr : Counter.run w f = some g) :
    let bs := bodyOf U slack offset f w
    let es := bs.map Body.event
    play D (bodyReady D q fresh (scaled U f) a) (bs.flatMap bodyWord) =
      (bodyReady D (D.eval q w) (fresh && w.isEmpty) (scaled U g) (activeAfter es a), tape es a) ∧
    Exact U false f es false g := by
  induction w generalizing q fresh a f g with
  | nil =>
    have he : f = g := Option.some.inj hr
    subst g
    simp [bodyOf, play, OpDFA.eval, activeAfter, tape, Exact.nil]
  | cons op w ih =>
    cases hs : Counter.step op f with
    | none => simp [Counter.run, hs] at hr
    | some u =>
      have hu : Counter.run w u = some g := by simpa [Counter.run, hs] using hr
      let b := bodyHead U (slack (offset + w.length)) u op
      obtain ⟨hb, hf, hop, hx⟩ := head_fields (U := U) (s := slack (offset + w.length)) hs
      change bodyOK (scaled U f) b at hb
      have hstep : bodyNext D q b = D.step q op := by
        simp only [bodyNext, show SixChecked.ops [b.event] = [op] from hop, OpDFA.eval,
          List.foldl_cons, List.foldl_nil]
      have htail := ih (bodyNext D q b) false (b.event.next a) u g hu
      simp only [bodyOf, hs, Option.getD_some, List.flatMap_cons, List.map_cons]
      refine ⟨?_, hx.append htail.2⟩
      change play D _ (bodyWord b ++ _) = _
      rw [play_append, play_body _ _ _ _ _ _ hb]
      change (fun r : State D.size × List Action => (r.1, b.event.actions a ++ r.2))
        (play D (bodyReady D (bodyNext D q b) false (bodyFields (scaled U f) b) (b.event.next a))
          ((bodyOf U slack offset u w).flatMap bodyWord)) = _
      rw [show bodyFields (scaled U f) b = scaled U u from hf, htail.1]
      simp [hstep, OpDFA.eval, activeAfter, tape, b]

theorem drain_forward (D : OpDFA) (U : ℕ) (slack : ℕ → ℕ) (offset : ℕ) (a : Bool)
    (m : ℕ) :
    let ds := drainOf U slack offset m
    play D ⟨.ready .drain, emptyFlags (scaled U (Counter.pairStore m 0)), a⟩ (drainSymbols ds) =
      (initial D (activeAfter (drainTape ds) a), tape (drainTape ds) a) ∧
    Exact U true (Counter.pairStore m 0) (drainTape ds) false zeroCfg := by
  induction m generalizing a with
  | zero =>
    have hz : Counter.pairStore 0 0 = zeroCfg := by funext j; cases j <;> rfl
    simp only [drainOf, hz]
    refine ⟨?_, .test (Or.inr rfl) rfl (.close (.nil _ _))⟩
    simp [scaled, zeroCfg, drainSymbols, drainTape, drainChecks, play, advance,
      tape, Event.actions, Event.next, activeAfter]
  | succ m ih =>
    have he : Function.update (scaled U (Counter.pairStore (m + 1) 0)) false (U * m) =
        scaled U (Counter.pairStore m 0) := by
      funext j
      cases j <;> simp [scaled]
    have hs : Counter.step (.dec false) (Counter.pairStore (m + 1) 0) =
        some (Counter.pairStore m 0) := by
      simp [Counter.step, Counter.pairStore_update_false]
    refine ⟨?_, .block rfl hs (by simp [drainBlock, Change.j]) (ih true).2⟩
    simp only [drainOf, drainSymbols_cons, drainTape_cons, play_append, play_drain_change,
      flag_update, he, activeAfter, tape, Event.next, Block.next, drainBlock, Change.plus,
      Bool.not_false, Bool.or_true, Event.actions, Block.actions]
    rw [(ih true).1]

private theorem drain_endpoint (m n t : ℕ)
    (h : Counter.run (List.replicate m (.dec false) ++ [.zero false]) (Counter.pairStore n t) =
      some zeroCfg) : n = m ∧ t = 0 := by
  induction m generalizing n with
  | zero =>
    by_cases hn : n = 0
    · have he : Counter.pairStore n t = zeroCfg := by
        simpa [Counter.run, Counter.step, hn] using h
      exact ⟨hn, congrFun he true⟩
    · simp [Counter.run, Counter.step, hn] at h
  | succ m ih =>
    by_cases hn : 0 < n
    · have he := ih (n - 1) (by simpa [List.replicate_succ, Counter.run, Counter.step, hn,
        Counter.pairStore_update_false] using h)
      omega
    · simp [List.replicate_succ, Counter.run, Counter.step, hn] at h

theorem legal_body (D : OpDFA) {m : ℕ} (hl : LegalLength (language D) m) :
    ∃ w, D.accepts w ∧ Counter.run w zeroCfg = some (Counter.pairStore m 0) := by
  obtain ⟨w, hw, hr⟩ := hl
  rw [List.append_assoc, Counter.run_append] at hr
  change (Counter.run w zeroCfg).bind _ = some zeroCfg at hr
  cases hb : Counter.run w zeroCfg with
  | none => simp [hb] at hr
  | some g =>
    have hg : Counter.pairStore (g false) (g true) = g := by funext j; cases j <;> rfl
    have hd : Counter.run (List.replicate m (.dec false) ++ [.zero false]) g = some zeroCfg := by
      simpa [hb] using hr
    rw [← hg] at hd
    obtain ⟨h0, h1⟩ := drain_endpoint m _ _ hd
    exact ⟨w, hw, by rw [hb, ← hg, h0, h1]⟩

theorem trial_forward (D : OpDFA) (U : ℕ) (slack : ℕ → ℕ) (offset : ℕ)
    (a : Bool) (w : List (Counter.Op Bool)) (m : ℕ) (ha : D.accepts w)
    (hr : Counter.run w zeroCfg = some (Counter.pairStore m 0)) :
    let t := trialOf U slack offset w m
    play D (initial D a) (trialWord t) =
      (initial D (activeAfter t.events a), tape t.events a) ∧
    Exact U false zeroCfg t.events false zeroCfg := by
  let q : Fin D.size := ⟨0, D.hpos⟩
  let bs := bodyOf U slack (offset + m) zeroCfg w
  let ds := drainOf U slack offset m
  have hbody := body_forward D U slack (offset + m) q true a zeroCfg _ w hr
  let a' := activeAfter (bs.map Body.event) a
  have hdr := drain_forward D U slack offset a' m
  have hinit : initial D a = bodyReady D q true (scaled U zeroCfg) a := by
    simp [initial, bodyReady, q, emptyFlags, scaled, zeroCfg]
  have ht : (trialOf U slack offset w m).events =
      bs.map Body.event ++ .startDrain :: drainTape ds := by
    simp [trialOf, bs, ds, Trial.events, Trial.checkEvents, Trial.bodyEvents, Trial.drainEvents,
      drainTape, drainChecks, List.append_assoc]
  dsimp only
  rw [ht]
  refine ⟨?_, hbody.2.append (.enter hdr.2)⟩
  have hac : D.accept (D.eval q w) = true := ha
  have hword : trialWord (trialOf U slack offset w m) = bs.flatMap bodyWord ++ .enter :: drainSymbols ds := by
    simp [trialWord, trialOf, bs, ds, drainSymbols, List.append_assoc]
  rw [hword, hinit, play_append]
  rw [hbody.1]
  simp only [play, bodyReady, advance, hac, ite_true, tape_append, active_append, tape, activeAfter,
    Event.actions, Event.next, List.cons_append]
  rw [hdr.1]
  rfl

theorem tokens_play {α : Type} (D : OpDFA) (f : α → Action → α)
    (q : State D.size) (v : α) (w : List Symbol) :
    SixBits.evalTokens D f (q, v) (w.map some) =
      let (p, acts) := play D q w
      (p, acts.foldl f v) := by
  induction w generalizing q v with
  | nil => rfl
  | cons s w ih =>
    simp only [List.map_cons, SixBits.evalTokens_cons, SixBits.deliver, play, List.foldl_cons]
    cases advance D q s
    exact ih _ _

theorem binary_play {α : Type} (D : OpDFA) (f : α → Action → α)
    (hf : ∀ v, f v .stay = v) (q : State D.size) (v : α) (w : List Symbol) :
    SixBits.evalBits D f (⟨q, 0⟩, v) (w.flatMap SixBits.encode) =
      let (p, acts) := play D q w
      (⟨p, 0⟩, acts.foldl f v) := by
  rw [SixBits.eval_bits_eq _ _ hf]
  change (let (p, toks) := SixBits.readBits 0 (w.flatMap SixBits.encode)
          let (u, r) := SixBits.evalTokens D f (q, v) toks
          (SixBits.Config.mk u p, r)) = _
  rw [SixBits.read_encoded_word]
  simp only [tokens_play]

private def control : OpDFA := ⟨1, by decide, fun q _ => q, fun _ => true⟩

private def controlCost (slack : ℕ → ℕ) (U : ℕ) : Challenge.Value :=
  let t := trialOf U slack 0 [.inc false] 1
  let w := trialWord t ++ [.seal] ++ List.replicate U .scale
  let (q, v) := SixBits.evalBits control stepInt (SixBits.start control, origin)
    (w.flatMap SixBits.encode)
  Challenge.evalExpr (fun i => (v i : Challenge.Value)) (SixBits.out q).expr

set_option maxRecDepth 4096 in
/-- The one-drain witness reaches 1. Removing all slack makes its cost 0. -/
theorem forward_controls :
    controlCost (fun n => if n = 0 then 1 else 3) 9 = 1 ∧ controlCost (fun _ => 0) 9 = 0 := by
  decide

end SixForward

#print axioms SixForward.legal_body
#print axioms SixForward.trial_forward
#print axioms SixForward.Exact.net_eq
#print axioms SixForward.binary_play
#print axioms SixForward.forward_controls
