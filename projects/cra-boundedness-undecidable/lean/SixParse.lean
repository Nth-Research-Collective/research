import SixPayload

namespace SixParse

open SixMacro SixPayload SixBlocks SixGroups SixTrials

def emptyFlags (f : Counter.Cfg Bool) : SixMacro.Flags := (decide (f false = 0), decide (f true = 0))

@[simp] theorem flag_read (f : Counter.Cfg Bool) (j : Bool) :
    getFlag (emptyFlags f) j = decide (f j = 0) := by cases j <;> rfl

@[simp] theorem flag_update (f : Counter.Cfg Bool) (j : Bool) (y : ℕ) :
    putFlag (emptyFlags f) j (decide (y = 0)) = emptyFlags (Function.update f j y) := by
  cases j <;> simp [putFlag, emptyFlags]

def drainSymbols (ds : List (ℕ × ℕ)) : List Symbol := ds.flatMap drainWord ++ [.test false, .close]

def drainChecks (ds : List (ℕ × ℕ)) : List Event :=
  ds.map (fun p => .block (drainBlock p)) ++ [.test false]

@[simp] theorem drainSymbols_cons (d : ℕ × ℕ) (ds : List (ℕ × ℕ)) :
    drainSymbols (d :: ds) = drainWord d ++ drainSymbols ds := by
  simp [drainSymbols, List.append_assoc]

@[simp] theorem drainChecks_cons (d : ℕ × ℕ) (ds : List (ℕ × ℕ)) :
    drainChecks (d :: ds) = .block (drainBlock d) :: drainChecks ds := rfl

def drainTape (ds : List (ℕ × ℕ)) : List Event := drainChecks ds ++ [.endTrial]

@[simp] theorem drainTape_cons (d : ℕ × ℕ) (ds : List (ℕ × ℕ)) :
    drainTape (d :: ds) = .block (drainBlock d) :: drainTape ds := rfl

@[simp] theorem play_scaling (D : BinaryCRA.OpDFA) (q : State D.size) (h : q.phase = .scaling)
    (n : ℕ) : play D q (List.replicate n .scale) = (q, List.replicate n (.scale q.active)) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, play, advance, h, ih]

theorem extract_drain (D : BinaryCRA.OpDFA) (w : List Symbol) (f : Counter.Cfg Bool) (a : Bool)
    (h : (play D ⟨.ready .drain, emptyFlags f, a⟩ w).1.phase = .scaling) :
    ∃ ds r, w = drainSymbols ds ++ r ∧ SixChecked.Flags true f (drainChecks ds) ∧
      play D ⟨.ready .drain, emptyFlags f, a⟩ (drainSymbols ds) =
        (initial D (activeAfter (drainTape ds) a), tape (drainTape ds) a) ∧
      (play D (initial D (activeAfter (drainTape ds) a)) r).1.phase = .scaling := by
  cases w with
  | nil => simp [play] at h
  | cons sym w =>
    have bad : advance D (⟨.ready .drain, emptyFlags f, a⟩ : State D.size) sym = dead D.size → False := by
      intro hz
      exact sink_not_scaled D w (by simpa only [play, hz] using h)
    cases sym with
    | move j p =>
      cases j <;> cases p <;> try exact (bad rfl).elim
      have hh : (play D ⟨.block .drain .drain .fields false, emptyFlags f, a⟩ w).1.phase = .scaling := h
      obtain ⟨y, s, rest, hw⟩ := extract_tail D w .drain .drain (emptyFlags f) a hh
      have hx : Symbol.move false false :: w = drainWord (y, s) ++ rest := by rw [hw]; rfl
      have ha := play_drain_change D (emptyFlags f) a y s
      have hrest : (play D ⟨.ready .drain, emptyFlags (Function.update f false y), true⟩ rest).1.phase = .scaling := by
        rw [hx, play_append, ha] at h
        simpa [flag_update] using h
      obtain ⟨ds, r, hr, hf, hp, ht⟩ := extract_drain D rest (Function.update f false y) true hrest
      refine ⟨(y, s) :: ds, r, ?_, .block rfl hf, ?_, ?_⟩
      · rw [hx, hr]
        simp [drainSymbols, List.append_assoc]
      · rw [drainSymbols_cons, play_append, ha, flag_update]
        dsimp only
        rw [hp]
        simp [tape, activeAfter, Event.next, drainBlock, Block.next, Change.plus,
          Event.actions, Block.actions]
      · simpa [activeAfter, Event.next, drainBlock, Block.next, Change.plus] using ht
    | test j =>
      cases j <;> try exact (bad rfl).elim
      have hf : f false = 0 := by
        by_contra! hf
        apply bad
        simp [advance, hf]
      cases w with
      | nil => simp [play, advance, hf] at h
      | cons sym w =>
        have hh : (play D ⟨.closeOnly, emptyFlags f, a⟩ (sym :: w)).1.phase = .scaling := by
          simpa [play, advance, hf] using h
        cases sym <;> try exact (sink_not_scaled D w hh).elim
        exact ⟨[], w, rfl, .test (Or.inr rfl) hf (.nil true f),
          by simp [play, advance, drainSymbols, drainTape, drainChecks, tape,
            activeAfter, Event.actions, Event.next, hf], hh⟩
    | _ => exact (bad rfl).elim
termination_by w.length
decreasing_by
  subst_vars
  simp [List.length_append]
  omega

def bodyReady (D : BinaryCRA.OpDFA) (q : Fin D.size) (fresh : Bool)
    (f : Counter.Cfg Bool) (a : Bool) : State D.size := ⟨.ready (.body q fresh), emptyFlags f, a⟩

def bodyFields (f : Counter.Cfg Bool) : Body → Counter.Cfg Bool
  | .change j _ y _ => Function.update f j y
  | .test _ => f

def bodyOK (f : Counter.Cfg Bool) : Body → Prop
  | .change .. => True
  | .test j => f j = 0

def bodyNext (D : BinaryCRA.OpDFA) (q : Fin D.size) (b : Body) : Fin D.size :=
  D.eval q (SixChecked.ops [b.event])

theorem play_body (D : BinaryCRA.OpDFA) (q : Fin D.size) (fresh : Bool)
    (f : Counter.Cfg Bool) (a : Bool) (b : Body) (hb : bodyOK f b) :
    play D (bodyReady D q fresh f a) (bodyWord b) =
    (bodyReady D (bodyNext D q b) false (bodyFields f b) (b.event.next a), b.event.actions a) := by
  cases b with
  | change j p y s =>
    simpa [bodyReady, bodyNext, bodyFields, Body.event, BinaryCRA.OpDFA.eval, SixChecked.ops,
      Event.next, Event.actions, Block.next, Block.actions, Change.j, Change.plus] using
      play_body_change D q fresh (emptyFlags f) a j p y s
  | test j =>
    simp [bodyReady, bodyNext, bodyFields, bodyWord, Body.event, BinaryCRA.OpDFA.eval,
      SixChecked.ops, Event.next, Event.actions, play, advance, show f j = 0 from hb]

def BodyCut (D : BinaryCRA.OpDFA) (w : List Symbol) (q : Fin D.size) (fresh : Bool)
    (f : Counter.Cfg Bool) (a : Bool) : Prop :=
  ∃ t r, w = trialWord t ++ r ∧
    D.accept (D.eval q (SixChecked.ops t.bodyEvents)) = true ∧
    SixChecked.Flags false f t.checkEvents ∧
    play D (bodyReady D q fresh f a) (trialWord t) =
      (initial D (activeAfter t.events a), tape t.events a) ∧
    (play D (initial D (activeAfter t.events a)) r).1.phase = .scaling

private theorem extend_body (D : BinaryCRA.OpDFA) (w r : List Symbol) (q : Fin D.size)
    (fresh : Bool) (f : Counter.Cfg Bool) (a : Bool) (b : Body) (hb : bodyOK f b)
    (hw : w = bodyWord b ++ r)
    (h : BodyCut D r (bodyNext D q b) false (bodyFields f b) (b.event.next a)) :
    BodyCut D w q fresh f a := by
  obtain ⟨t, rest, hr, hd, hf, he, hs⟩ := h
  let u : Trial := ⟨b :: t.body, t.drain⟩
  have huw : trialWord u = bodyWord b ++ trialWord t := by simp [u, trialWord, List.append_assoc]
  have hue : u.events = b.event :: t.events := rfl
  refine ⟨u, rest, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hw, hr, huw, List.append_assoc]
  · change D.accept (D.eval q (SixChecked.ops ([b.event] ++ t.bodyEvents))) = true
    rwa [ops_append, BinaryCRA.OpDFA.eval_append]
  · change SixChecked.Flags false f (b.event :: t.checkEvents)
    cases b with
    | change j p y s => exact .block ⟨j, p, rfl⟩ hf
    | test j => exact .test (Or.inl rfl) hb hf
  · rw [huw, play_append, play_body D q fresh f a b hb]
    dsimp only
    rw [he, hue]
    rfl
  · rwa [hue]

theorem extract_body (D : BinaryCRA.OpDFA) (w : List Symbol) (q : Fin D.size) (fresh : Bool)
    (f : Counter.Cfg Bool) (a : Bool)
    (h : (play D (bodyReady D q fresh f a) w).1.phase = .scaling) :
    (∃ n : ℕ, fresh = true ∧ w = .seal :: List.replicate n .scale) ∨ BodyCut D w q fresh f a := by
  cases w with
  | nil => simp [bodyReady, play] at h
  | cons sym w =>
    have bad : advance D (bodyReady D q fresh f a) sym = dead D.size → False := by
      intro hz
      exact sink_not_scaled D w (by simpa only [play, hz] using h)
    cases sym with
    | move j p =>
      have hh : (play D ⟨.block (.body (D.step q (SixTrialSound.op j p)) false)
        (.body j p) .fields false, emptyFlags f, a⟩ w).1.phase = .scaling := h
      obtain ⟨y, s, r, hw⟩ := extract_tail D w _ _ _ _ hh
      let b : Body := .change j p y s
      have hx : Symbol.move j p :: w = bodyWord b ++ r := by rw [hw]; rfl
      have hr : (play D (bodyReady D (bodyNext D q b) false (bodyFields f b) (b.event.next a)) r).1.phase =
          .scaling := by rwa [hx, play_append, play_body D q fresh f a b trivial] at h
      have he := extract_body D r (bodyNext D q b) false (bodyFields f b) (b.event.next a) hr
      apply Or.inr
      exact extend_body D _ r q fresh f a b trivial hx (he.resolve_left (by simp))
    | test j =>
      have hf : f j = 0 := by
        by_contra! hf
        exact bad (by simp [bodyReady, advance, hf])
      let b : Body := .test j
      have hx : Symbol.test j :: w = bodyWord b ++ w := rfl
      have hr : (play D (bodyReady D (bodyNext D q b) false (bodyFields f b) (b.event.next a)) w).1.phase =
          .scaling := by rwa [hx, play_append, play_body D q fresh f a b hf] at h
      have he := extract_body D w (bodyNext D q b) false (bodyFields f b) (b.event.next a) hr
      apply Or.inr
      exact extend_body D _ w q fresh f a b hf hx (he.resolve_left (by simp))
    | enter =>
      have hd : D.accept q = true := by
        by_contra! hd
        exact bad (by simp [bodyReady, advance, hd])
      have hh : (play D ⟨.ready .drain, emptyFlags f, a⟩ w).1.phase = .scaling := by
        simpa [bodyReady, play, advance, hd] using h
      obtain ⟨ds, r, hr, hf, he, hs⟩ := extract_drain D w f a hh
      refine Or.inr ⟨⟨[], ds⟩, r, congrArg (Symbol.enter :: ·) hr, hd, .enter hf, ?_, hs⟩
      change play D (bodyReady D q fresh f a) (.enter :: drainSymbols ds) =
        (initial D (activeAfter (.startDrain :: drainTape ds) a), tape (.startDrain :: drainTape ds) a)
      simp [bodyReady, play, advance, hd, he, tape, Event.actions, Event.next, activeAfter]
    | «seal» =>
      cases fresh
      · exact (bad rfl).elim
      · have hf : (play D (⟨.scaling, emptyFlags f, a⟩ : State D.size) w).1.phase = .scaling := h
        exact Or.inl ⟨w.length, rfl, congrArg (Symbol.seal :: ·) (scale_only D _ _ rfl hf)⟩
    | _ => exact (bad rfl).elim
termination_by w.length
decreasing_by
  all_goals (subst_vars; simp [List.length_append] <;> omega)

def language (D : BinaryCRA.OpDFA) : Language (Counter.Op Bool) := {w | D.accepts w}

def sealed {n : ℕ} (a : Bool) : State n := ⟨.scaling, (true, true), a⟩

def finishActions (ts : List Trial) (a : Bool) (n : ℕ) : List SixUpdates.Action :=
  tape (allEvents ts) a ++ .stay :: List.replicate n (.scale (activeAfter (allEvents ts) a))

theorem extract_trials (D : BinaryCRA.OpDFA) (w : List Symbol) (a : Bool)
    (h : (play D (initial D a) w).1.phase = .scaling) :
    ∃ ts n, (∀ t ∈ ts, Trial.accepted (language D) t) ∧
      w = ts.flatMap trialWord ++ .seal :: List.replicate n .scale ∧
      play D (initial D a) w = (sealed (activeAfter (allEvents ts) a), finishActions ts a n) := by
  have hz : bodyReady D ⟨0, D.hpos⟩ true SixTrialSound.start.2 a = initial D a := rfl
  rcases extract_body D w ⟨0, D.hpos⟩ true SixTrialSound.start.2 a (by rwa [hz]) with hs | ht
  · obtain ⟨n, _, hw⟩ := hs
    refine ⟨[], n, by simp, hw, ?_⟩
    rw [hw]
    change (let (q, xs) := play D (sealed a) (List.replicate n .scale)
      (q, SixUpdates.Action.stay :: xs)) = _
    rw [play_scaling _ _ rfl]
    rfl
  · obtain ⟨t, r, hw, hd, hf, hp, hr⟩ := ht
    rw [hz] at hp
    obtain ⟨ts, n, ha, hword, hplay⟩ := extract_trials D r (activeAfter t.events a) hr
    refine ⟨t :: ts, n, ?_, ?_, ?_⟩
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact ⟨hd, hf⟩
      · exact ha u hu
    · rw [hw, hword]
      simp [List.append_assoc]
    · rw [hw, play_append, hp]
      dsimp only
      rw [hplay]
      simp [finishActions, allEvents, List.append_assoc]
termination_by w.length
decreasing_by
  have hh := congrArg List.length hw
  simp only [List.length_append] at hh
  have hp : 0 < (trialWord t).length := by simp [trialWord]
  omega

open SixBits SixUpdates

private theorem int_stay (v : Store) : stepInt v .stay = v := by
  funext i
  simp [stepInt, Action.plan, Assignment.int]

private theorem repeat_single {α : Type} (x : α) (n : ℕ) :
    repeatActions n [x] = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [x] ++ repeatActions n [x] = List.replicate (n + 1) x
    rw [ih, List.replicate_succ]
    rfl

/-- A bound on all legal drain lengths bounds the cost of every binary input.
    This is the concrete controller before its finite states are enumerated. -/
theorem bit_bound (D : BinaryCRA.OpDFA) (bits : List Bool) {T : ℤ}
    (h0 : 0 ≤ T) (hT : ∀ m, LegalLength (language D) m → (m : ℤ) ≤ T) :
    let (q, v) := evalBits D stepInt (start D, fun _ => 0) bits
    Challenge.evalExpr (fun i => (v i : Challenge.Value)) (out q).expr ≤ (T : Challenge.Value) := by
  let res := evalBits D stepInt (start D, origin) bits
  change Challenge.evalExpr (fun i => (res.2 i : Challenge.Value)) (out res.1).expr ≤ _
  by_cases h : ∃ a, out res.1 = .final a
  · obtain ⟨a, ha⟩ := h
    obtain ⟨w, _, hph, hac, hv⟩ := final_bits_trace D stepInt int_stay origin bits a ha
    obtain ⟨ts, n, ht, _, hp⟩ := extract_trials D w false hph
    rw [hp] at hac hv
    have ha' : activeAfter (allEvents ts) false = a := hac
    change res.2 = _ at hv
    rw [ha, ← ha', hv]
    have he (v : Store) (as : List Action) : (Action.stay :: as).foldl stepInt v = as.foldl stepInt v := by
      rw [List.foldl_cons, int_stay]
    simpa only [finishActions, List.foldl_append, he, repeat_single, run, SixTable.Output.expr] using
      final_bound ts n h0 ht hT
  · have hf := SixFallback.fallback D bits (not_exists.mp h)
    exact hf.trans (by exact_mod_cast h0)

private def probeDFA : BinaryCRA.OpDFA := ⟨1, by decide, fun q _ => q, fun _ => true⟩

private def probeWord (body : List Body) : List Bool :=
  (trialWord ⟨body, [(0, 1)]⟩ ++ Symbol.seal :: List.replicate 9 .scale).flatMap encode

private def probeCost (bits : List Bool) : Challenge.Value :=
  let (q, v) := evalBits probeDFA stepInt (start probeDFA, origin) bits
  Challenge.evalExpr (fun i => (v i : Challenge.Value)) (out q).expr

set_option maxRecDepth 2048 in
theorem cost_controls :
    let b := Body.change false true 9 3
    probeCost (probeWord [b]) = 1 ∧
    probeCost (probeWord [b] ++ (encode .scale).take 3) = 0 ∧
    probeCost (probeWord [b, .test false]) = 0 := by decide

end SixParse

#print axioms SixParse.extract_drain
#print axioms SixParse.extract_body
#print axioms SixParse.extract_trials
#print axioms SixParse.bit_bound
#print axioms SixParse.cost_controls
