import SenderFirstEnd

namespace QueueLocal

open Challenge

/-- If a queue contains only `H` and `L` jobs and has zero `H` copies,
then it is an exact replicate of `L`. -/
theorem dataJobs_eq_replicate {H L : Job} {w : List Job}
    (hw : DataJobs H L w) (h0 : w.count H = 0) :
    w = List.replicate (w.count L) L := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hxs : DataJobs H L xs := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    rcases hw x (by simp) with rfl | rfl
    · simp [List.count_cons_self] at h0
    · have hxs0 : xs.count H = 0 := by
        rw [List.count_cons] at h0
        omega
      rw [List.count_cons_self, List.replicate_succ, ← ih hxs hxs0]

theorem gathered_count_eq_countP (a : ℕ → List Job) (job : Job) (P : ℕ → Bool) (k : ℕ)
    (h : ∀ t < k, (a t).count job = if P t then 1 else 0) :
    (gathered a k).count job = (List.range k).countP P := by
  induction k with
  | zero => simp [gathered]
  | succ k ih =>
    rw [gathered, List.count_append, ih (fun t ht => h t (by omega)), h k (by omega),
      List.range_succ, List.countP_append, List.countP_cons, List.countP_nil]
    cases P k <;> simp

private theorem gathered_nil (a : ℕ → List Job) (k : ℕ) (h : ∀ i < k, a i = []) :
    gathered a k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gathered, ih (fun i hi => h i (by omega)), h k (by omega), List.nil_append]

private theorem countP_range_eq_one (e c : ℕ) (hc : c < e) (b : Bool) :
    (List.range e).countP (fun j => decide (j = c) && b) = if b then 1 else 0 := by
  induction e with
  | zero => omega
  | succ e' ih =>
    rw [List.range_succ, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
    by_cases hce : c = e'
    · subst hce
      have h0 : (List.range c).countP (fun j => decide (j = c) && b) = 0 := by
        rw [List.countP_eq_zero]
        intro j hj
        have hlt := List.mem_range.mp hj
        simp [Nat.ne_of_lt hlt]
      rw [h0, Nat.zero_add]
      simp
    · rw [ih (by omega)]
      simp [Ne.symm hce]

theorem countP_range_mul_offset (e c : ℕ) (hc : c < e) (P : ℕ → Bool) (Q : ℕ → Bool)
    (M : ℕ) (h : ∀ t < M * e, P t = (decide (t % e = c) && Q (t / e))) :
    (List.range (M * e)).countP P = (List.range M).countP Q := by
  have he : 0 < e := by omega
  induction M with
  | zero => simp
  | succ M ih =>
    have hle : M * e ≤ (M + 1) * e := Nat.mul_le_mul_right e (Nat.le_succ M)
    rw [Nat.succ_mul, List.range_add, List.countP_append, List.countP_map,
      ih (fun t ht => h t (by omega)), List.range_succ, List.countP_append,
      List.countP_cons, List.countP_nil, Nat.zero_add]
    congr 1
    have hcongr : (List.range e).countP (P ∘ (M * e + ·)) =
        (List.range e).countP (fun j => decide (j = c) && Q M) := by
      apply List.countP_congr
      intro j hj
      have hjlt : j < e := List.mem_range.mp hj
      simp only [Function.comp_apply]
      have hlt : M * e + j < (M + 1) * e := by rw [Nat.succ_mul]; omega
      rw [h _ hlt, Nat.mul_comm M e, Nat.mul_add_mod, Nat.mod_eq_of_lt hjlt,
        Nat.mul_add_div he, Nat.div_eq_of_lt hjlt, Nat.add_zero]
    rw [hcongr, countP_range_eq_one e c hc (Q M)]

/-- Exact characterization of when a detector on the sender's routed grid
emits the receiver's high class `[h]`. -/
theorem first_detector_emits_high {N : Network} {src det c h e x : ℕ}
    {v : ℕ → ℕ → List Service} {probes : ℕ → DetectorBlock} (o : EventOrder)
    (fit : DetectorGridFits N det c e x (routedGrid e src [c, h] v probes))
    (hprobeTail : ∀ i, (probes i).probeTail ≠ [])
    (hprobeNe : ∀ i, (probes i).probeTail ≠ [h]) (t : ℕ) :
    let g := routedGrid e src [c, h] v probes
    let d := feed N det o (detectorGridTape e x [c, h] g) ([], []) t
    completed det d.2 = some [h] ↔
      (t % e = N.service c ∧ (g (t / e)).hasTransit = true) := by
  dsimp only
  have he : 0 < e := Nat.zero_lt_of_lt (fit.clear 0)
  have hmod : t % e < e := Nat.mod_lt t he
  have hdiv : e * (t / e) + t % e = t := Nat.div_add_mod t e
  conv_lhs => rw [← hdiv]
  rw [detector_grid_signal fit o [h] (t / e) (t % e) hmod (by simp) (hprobeTail _)]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    simp [hc.1, hc.2]
  · rename_i hnc
    simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hnc
    constructor
    · intro heq
      split_ifs at heq <;> exact (hprobeNe (t / e) (Option.some.inj heq)).elim
    · rintro ⟨hm, ht⟩; exact (hnc ht hm).elim

/-- Total count of high jobs `[h]` delivered by the sender's detector over
the entire first frame `[0, 900*e)`. Matches exact sender completions. -/
theorem first_detector_total_highs {N : Network} {src det p l c h e q x : ℕ}
    {v0 : List Service} (o : EventOrder) (sender aRecv : ℕ → List Job) (n : ℕ)
    (v : ℕ → ℕ → List Service) (probes : ℕ → DetectorBlock)
    (fit : DetectorGridFits N det c e x (routedGrid e src [c, h] v probes))
    (hprobeTail : ∀ i, (probes i).probeTail ≠ [])
    (hprobeNe : ∀ i, (probes i).probeTail ≠ [h])
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = src) (hlS : N.service l = e)
    (hps : N.station p = src) (hpS : N.service p = 500*e) (hpl : p < l)
    (hv0 : advance v0 = []) (hv0_none : completed src v0 = none)
    (ha0 : sender 0 = [[l, c, h]])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → sender i = []) (hP1 : sender (50*e) = [[p]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → sender i = [])
    (hP2 : sender ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → sender i = [])
    (hsource : ∀ t < 900*e, v t src = (feed N src o sender (List.replicate n [l, c, h], v0) t).2)
    (hrecv : ∀ t < 900*e, (aRecv t).count [h] =
      if completed det (feed N det o
        (detectorGridTape e x [c, h] (routedGrid e src [c, h] v probes)) ([], []) t).2 = some [h]
      then 1 else 0) :
    (gathered aRecv (900*e)).count [h] = min (n + 1) (400 - 100*q + finalPExtra o q n) := by
  let g := routedGrid e src [c, h] v probes
  let dTape := detectorGridTape e x [c, h] g
  let P : ℕ → Bool := fun t => decide (completed det (feed N det o dTape ([], []) t).2 = some [h])
  have hc : N.service c < e := by have := fit.clear 0; omega
  have h1 : (gathered aRecv (900*e)).count [h] = (List.range (900*e)).countP P := by
    apply gathered_count_eq_countP
    intro t ht
    simpa [P, dTape, g] using hrecv t ht
  have h2 : (List.range (900*e)).countP P = (List.range 900).countP (fun i => (g i).hasTransit) := by
    apply countP_range_mul_offset e (N.service c) hc P (fun i => (g i).hasTransit) 900
    intro t _
    have hem := first_detector_emits_high o fit hprobeTail hprobeNe t
    dsimp only at hem
    change decide (completed det (feed N det o dTape ([], []) t).2 = some [h]) =
      (decide (t % e = N.service c) && (g (t / e)).hasTransit)
    by_cases hcond : t % e = N.service c ∧ (g (t / e)).hasTransit = true
    · rw [decide_eq_true (hem.mpr hcond), decide_eq_true hcond.1, hcond.2]; rfl
    · rw [decide_eq_false (fun hc' => hcond (hem.mp hc'))]
      by_cases hm : t % e = N.service c
      · have htf : (g (t / e)).hasTransit = false := by
          cases hg : (g (t / e)).hasTransit <;> simp_all
        simp [hm, htf]
      · simp [hm]
  have h3 : (List.range (900*e)).countP
      (fun t => decide (0 < t ∧
        completed src (feed N src o sender (List.replicate n [l, c, h], v0) t).2 = some [c, h])) =
      (List.range 900).countP (fun i => (g i).hasTransit) := by
    apply countP_range_mul_offset e 0 he _ (fun i => (g i).hasTransit) 900
    intro t ht
    by_cases ht0 : 0 < t
    · by_cases hm : t % e = 0
      · have hmul : e * (t / e) = t := by
          have := Nat.div_add_mod t e; rw [hm, Nat.add_zero] at this; exact this
        have hv' : v (e * (t / e)) src =
            (feed N src o sender (List.replicate n [l, c, h], v0) t).2 := by
          rw [hmul]; exact hsource t ht
        simp [ht0, hm, g, routedGrid, hv']
      · have hnot : completed src (feed N src o sender (List.replicate n [l, c, h], v0) t).2 ≠
            some [c, h] := by
          intro hcomp
          have hgrid := (first_sender_completion_grid o sender n t he hq hls hlS hv0 ha0
            hps hpS hpl (by simp) hquiet1 hP1 hquiet2 hP2 hquiet3 ht0 (by omega) hcomp).2.1
          exact hm (Nat.dvd_iff_mod_eq_zero.mp hgrid)
        simp [ht0, hm, hnot]
    · have htz : t = 0 := by omega
      subst htz
      have hv0' : v (e * 0) src = v0 := by simpa [feed] using hsource 0 (by omega)
      have hg0 : (g 0).hasTransit = false := by
        simp only [g, routedGrid, hv0', hv0_none, reduceCtorEq, decide_false]
      simp [hg0]
  have hcount := (first_sender_completion_count o sender n he hq hls hlS hv0 ha0 hps hpS hpl
    (by simp) hquiet1 hP1 hquiet2 hP2 hquiet3).1
  rw [h1, h2, ← h3]
  exact hcount

/-- Every routed output of a detector with no transits is a probe, never
the receiver's high class. -/
theorem zero_transit_detector_no_high {N : Network} {det c e x : ℕ}
    {ct : Job} {g : ℕ → DetectorBlock} (o : EventOrder)
    (fit : DetectorGridFits N det c e x g) (hct : ct ≠ [])
    (hprobeTail : ∀ i, (g i).probeTail ≠ [])
    (hnone : ∀ i, (g i).hasTransit = false) (t : ℕ) :
    completed det (feed N det o (detectorGridTape e x (c::ct) g) ([], []) t).2 = none ∨
    completed det (feed N det o (detectorGridTape e x (c::ct) g) ([], []) t).2 =
      some (g (t / e)).probeTail := by
  have he : 0 < e := Nat.zero_lt_of_lt (fit.clear 0)
  have hmod : t % e < e := Nat.mod_lt t he
  have hdiv : e * (t / e) + t % e = t := Nat.div_add_mod t e
  have hrew : completed det (feed N det o (detectorGridTape e x (c::ct) g) ([], []) t).2 =
      completed det (feed N det o (detectorGridTape e x (c::ct) g) ([], []) (e * (t / e) + t % e)).2 :=
    congrArg (fun u => completed det (feed N det o (detectorGridTape e x (c::ct) g) ([], []) u).2) hdiv.symm
  rw [hrew, detector_grid_signal fit o ct (t / e) (t % e) hmod hct (hprobeTail _), hnone (t / e)]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- Parameters and station layout for a closed 4-station first frame
(receiver `recv`, sender `send`, receiver's detector `detA`, sender's detector `detB`). -/
structure FirstFrameSystem (N : Network) where
  recv : ℕ
  send : ℕ
  detA : ℕ
  detB : ℕ
  pA : ℕ
  qA : ℕ
  hA : ℕ
  lA : ℕ
  cA : ℕ
  pB : ℕ
  qB : ℕ
  hB : ℕ
  lB : ℕ
  cB : ℕ
  e : ℕ
  xA : ℕ
  xB : ℕ
  pMode : ℕ
  qMode : ℕ
  probesA : ℕ → DetectorBlock
  probesB : ℕ → DetectorBlock
  stations : N.stations = [recv, send, detA, detB]
  distinct : recv ≠ send ∧ recv ≠ detA ∧ recv ≠ detB ∧ send ≠ detA ∧ send ≠ detB ∧ detA ≠ detB
  he : 0 < e
  hpMode : 1 ≤ pMode ∧ pMode ≤ 3
  hqMode : 1 ≤ qMode ∧ qMode ≤ 3
  horderA : qA < hA ∧ hA < lA
  hstationA : N.station qA = recv ∧ N.station hA = recv ∧ N.station lA = recv
  hsvcA : N.service qA = 200*e ∧ N.service hA = 100*e
  horderB : pB < lB
  hstationB : N.station pB = send ∧ N.station lB = send ∧ N.station hB = send
  hsvcB : N.service pB = 500*e ∧ N.service lB = e
  hdetA_c : N.station cA = detA
  hdetB_c : N.station cB = detB
  hxA : 0 < xA ∧ xA < N.service cA
  hxB : 0 < xB ∧ xB < N.service cB
  hprobeA_s : ∀ i, N.station (probesA i).probeClass = detA
  hprobeB_s : ∀ i, N.station (probesB i).probeClass = detB
  hprobeA_pos : ∀ i, 0 < N.service (probesA i).probeClass
  hprobeB_pos : ∀ i, 0 < N.service (probesB i).probeClass
  hclearA : ∀ i, N.service cA + N.service (probesA i).probeClass < e
  hclearB : ∀ i, N.service cB + N.service (probesB i).probeClass < e
  hprobeA_tail : ∀ i, (probesA i).probeTail ≠ []
  hprobeB_tail : ∀ i, (probesB i).probeTail ≠ []
  hprobeA_out : ∀ i, ∀ s ∈ [recv, send, detA, detB], belongs N s (probesA i).probeTail = false
  hprobeB_out : ∀ i, ∀ s ∈ [recv, send, detA, detB], belongs N s (probesB i).probeTail = false

private theorem ext_waiting_split {N : Network} (s phase : ℕ) (v : ℕ → List Service) :
    waitingAt N s (arrivalsFrom N phase v) =
      waitingAt N s (N.stations.filterMap fun t => completed t (v t)) ++
      waitingAt N s ((N.2.2.filter fun (k, _) => k == phase).map Prod.snd) := by
  simp only [waitingAt, arrivalsFrom, List.filter_append]

private theorem belongs_of_station {N : Network} {s c : ℕ} {tail : Job}
    (h : N.station c = s) : belongs N s (c :: tail) = true := by
  simp [belongs, h]

private theorem not_belongs_of_ne {N : Network} {s t c : ℕ} {tail : Job}
    (h : N.station c = t) (hne : t ≠ s) : belongs N s (c :: tail) = false := by
  simp [belongs, h, hne]

private theorem waitingAt_filterMap4 {N : Network} (s : ℕ) (a b c d : Option Job) :
    waitingAt N s ([a, b, c, d].filterMap id) =
      (match a with | none => [] | some j => if belongs N s j then [j] else []) ++
      (match b with | none => [] | some j => if belongs N s j then [j] else []) ++
      (match c with | none => [] | some j => if belongs N s j then [j] else []) ++
      (match d with | none => [] | some j => if belongs N s j then [j] else []) := by
  have step (o : Option Job) (xs : List (Option Job)) :
      waitingAt N s ((o :: xs).filterMap id) =
        (match o with | none => [] | some j => if belongs N s j then [j] else []) ++
        waitingAt N s (xs.filterMap id) := by
    cases o with
    | none => rfl
    | some j =>
      simp only [List.filterMap_cons, id, waitingAt, List.filter_cons]
      cases belongs N s j <;> simp
  rw [step, step, step, step]
  simp [waitingAt, List.append_assoc]

/-- Close all four ordered station tapes on a concrete 4-station first
frame and lift them directly to the frozen `Challenge.step` trajectory
under either simultaneous-event rule. -/
theorem first_frame_concrete_closed {N : Network} (S : FirstFrameSystem N)
    (o : EventOrder) (z : State) (n : ℕ) (v0 : List Service)
    (hpm : S.pMode ≤ n + 1)
    (hv0 : advance v0 = []) (hv0_none : completed S.send v0 = none)
    (hz_recv : project N S.recv (z.waiting, z.serving) =
      ([], [⟨S.recv, [S.pA], (5 - S.pMode)*(100*S.e) + 1⟩]))
    (hz_send : project N S.send (z.waiting, z.serving) =
      (List.replicate n [S.lB, S.cB, S.hA], v0))
    (hz_detA : project N S.detA (z.waiting, z.serving) = ([], []))
    (hz_detB : project N S.detB (z.waiting, z.serving) = ([], []))
    (hext_send : ∀ i < 900*S.e,
      waitingAt N S.send ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lB, S.cB, S.hA]]
        else if i = 50*S.e then [[S.pB]]
        else if i = (900 - 100*S.qMode)*S.e then [[S.pB]]
        else [])
    (hext_recv : ∀ i < 900*S.e,
      waitingAt N S.recv ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lA, S.cA, S.hB]]
        else if i = 50*S.e then [[S.qA], [S.qA]]
        else [])
    (hext_detA : ∀ i < 900*S.e,
      waitingAt N S.detA ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if (S.probesA (i / S.e)).hasProbe && (i % S.e == S.xA) then
          [(S.probesA (i / S.e)).probeClass :: (S.probesA (i / S.e)).probeTail]
        else [])
    (hext_detB : ∀ i < 900*S.e,
      waitingAt N S.detB ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if (S.probesB (i / S.e)).hasProbe && (i % S.e == S.xB) then
          [(S.probesB (i / S.e)).probeClass :: (S.probesB (i / S.e)).probeTail]
        else []) :
    let u := (step N o)^[900*S.e] z
    let delivered := min (n + 1) (400 - 100*S.qMode + finalPExtra o S.qMode n)
    project N S.send (u.waiting, u.serving) =
      (List.replicate (n - (399 - 100*S.qMode) - finalPExtra o S.qMode n) [S.lB, S.cB, S.hA],
        [⟨S.send, [S.pB], (500 - 100*S.qMode)*S.e + finalPExtra o S.qMode n * S.e + 1⟩]) ∧
    (∃ wf : List Job,
      project N S.recv (u.waiting, u.serving) = (wf, [⟨S.recv, [S.hA], 1⟩]) ∧
      DataJobs [S.hA] [S.lA, S.cA, S.hB] wf ∧
      wf.count [S.hA] = delivered - S.pMode ∧
      wf.count [S.lA, S.cA, S.hB] = 1) ∧
    project N S.detA (u.waiting, u.serving) = ([], []) ∧
    project N S.detB (u.waiting, u.serving) = ([], []) := by
  dsimp only
  obtain ⟨hrs, hrA, hrB, hsA, hsB, hAB⟩ := S.distinct
  obtain ⟨hp1, hp3⟩ := S.hpMode
  obtain ⟨hq1, hq3⟩ := S.hqMode
  -- Define the four local tapes non-circularly.
  let aSend : ℕ → List Job := fun i =>
    if i = 0 then [[S.lB, S.cB, S.hA]]
    else if i = 50*S.e then [[S.pB]]
    else if i = (900 - 100*S.qMode)*S.e then [[S.pB]]
    else []
  let fSend : ℕ → Queues := feed N S.send o aSend (List.replicate n [S.lB, S.cB, S.hA], v0)
  let gB : ℕ → DetectorBlock := routedGrid S.e S.send [S.cB, S.hA]
    (fun t s => if s = S.send then (fSend t).2 else []) S.probesB
  let aDetB : ℕ → List Job := detectorGridTape S.e S.xB [S.cB, S.hA] gB
  let fDetB : ℕ → Queues := feed N S.detB o aDetB ([], [])
  let extR : ℕ → List Job := fun i =>
    if i = 0 then [[S.lA, S.cA, S.hB]] else if i = 50*S.e then [[S.qA], [S.qA]] else []
  let aRecv : ℕ → List Job := fun i =>
    (if completed S.detB (fDetB i).2 = some [S.hA] then [[S.hA]] else []) ++ extR i
  let fRecv : ℕ → Queues := feed N S.recv o aRecv
    ([], [⟨S.recv, [S.pA], (5 - S.pMode)*(100*S.e) + 1⟩])
  let gA : ℕ → DetectorBlock := fun i => { S.probesA i with hasTransit := false }
  let aDetA : ℕ → List Job := detectorGridTape S.e S.xA [S.cA, S.hB] gA
  let fDetA : ℕ → Queues := feed N S.detA o aDetA ([], [])
  let a : ℕ → ℕ → List Job := fun s =>
    if s = S.recv then aRecv
    else if s = S.send then aSend
    else if s = S.detA then aDetA
    else if s = S.detB then aDetB
    else fun _ => []
  have hfitB : DetectorGridFits N S.detB S.cB S.e S.xB gB :=
    ⟨S.hdetB_c, S.hxB.1, S.hxB.2, S.hprobeB_s, S.hprobeB_pos, S.hclearB⟩
  have hfitA : DetectorGridFits N S.detA S.cA S.e S.xA gA :=
    ⟨S.hdetA_c, S.hxA.1, S.hxA.2, S.hprobeA_s, S.hprobeA_pos, S.hclearA⟩
  have hq600 : 600*S.e ≤ (900 - 100*S.qMode)*S.e := by
    have := S.he; interval_cases S.qMode <;> simp <;> omega
  -- Sender hypotheses for `SenderFirstEnd`.
  have haS0 : aSend 0 = [[S.lB, S.cB, S.hA]] := rfl
  have hqS1 : ∀ i, 0 < i → i < 50*S.e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hPS1 : aSend (50*S.e) = [[S.pB]] := by
    dsimp only [aSend]; rw [if_neg (by have := S.he; omega), if_pos rfl]
  have hqS2 : ∀ i, 50*S.e < i → i < (900 - 100*S.qMode)*S.e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hPS2 : aSend ((900 - 100*S.qMode)*S.e) = [[S.pB]] := by
    dsimp only [aSend]; rw [if_neg (by have := S.he; omega), if_neg (by have := S.he; omega), if_pos rfl]
  have hqS3 : ∀ i, (900 - 100*S.qMode)*S.e < i → i < 900*S.e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  -- Probe tails never equal [hA] (since they do not belong to recv).
  have hprobeB_ne : ∀ i, (S.probesB i).probeTail ≠ [S.hA] := by
    intro i heq
    have hb := S.hprobeB_out i S.recv (by simp)
    rw [heq] at hb
    simp [belongs, S.hstationA.2.1] at hb
  -- Receiver first frame on `aRecv`.
  let rCut := (5 - S.pMode)*(100*S.e)
  have hrCut_gt : 50*S.e < rCut := by
    dsimp only [rCut]; have := S.he; interval_cases S.pMode <;> simp <;> omega
  have hdur : rCut + 4*(100*S.e) + S.pMode*(100*S.e) = 900*S.e := by
    have h := first_receiver_duration S.pMode (100*S.e) (by omega)
    dsimp only [rCut]
    omega
  -- Split `gathered aRecv rCut` into two Qs and a data list `d`.
  let detOnly : ℕ → List Job := fun i =>
    if completed S.detB (fDetB i).2 = some [S.hA] then [[S.hA]] else []
  have hdetOnly_data : ∀ t, DataJobs [S.hA] [S.lA, S.cA, S.hB] (detOnly t) := by
    intro t x hx
    dsimp only [detOnly] at hx
    split at hx
    · simp only [List.mem_singleton] at hx; exact Or.inl hx
    · simp at hx
  have haRecv_perm_split (k : ℕ) :
      (gathered aRecv k).Perm (gathered detOnly k ++ gathered extR k) := by
    induction k with
    | zero => simp [gathered]
    | succ k ih =>
      rw [gathered, gathered, gathered]
      have h1 : (gathered aRecv k ++ (detOnly k ++ extR k)).Perm
          ((gathered detOnly k ++ gathered extR k) ++ (detOnly k ++ extR k)) :=
        ih.append_right _
      exact h1.trans (by
        rw [List.append_assoc, List.append_assoc]
        apply List.Perm.append_left
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ (List.perm_append_comm))
  have hextR_rCut : gathered extR rCut = [[S.lA, S.cA, S.hB], [S.qA], [S.qA]] := by
    have h1 : gathered extR (50*S.e + 1) = [[S.lA, S.cA, S.hB], [S.qA], [S.qA]] := by
      have hg0 : gathered extR 1 = [[S.lA, S.cA, S.hB]] := by simp [gathered, extR]
      have hmid : gathered (fun j => extR (1 + j)) (50*S.e - 1) = [] :=
        gathered_nil _ _ (fun j hj => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
      have hg50 := gathered_add extR 1 (50*S.e - 1)
      rw [show 1 + (50*S.e - 1) = 50*S.e by have := S.he; omega, hg0, hmid, List.append_nil] at hg50
      rw [gathered, hg50]
      have h50 : extR (50*S.e) = [[S.qA], [S.qA]] := by
        dsimp only [extR]; rw [if_neg (by have := S.he; omega), if_pos rfl]
      rw [h50]
      rfl
    have htail : gathered (fun j => extR (50*S.e + 1 + j)) (rCut - (50*S.e + 1)) = [] :=
      gathered_nil _ _ (fun j hj => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
    have hadd := gathered_add extR (50*S.e + 1) (rCut - (50*S.e + 1))
    rw [show 50*S.e + 1 + (rCut - (50*S.e + 1)) = rCut by omega, h1, htail, List.append_nil] at hadd
    exact hadd
  let d : List Job := gathered detOnly rCut ++ [[S.lA, S.cA, S.hB]]
  have hctrl : (gathered aRecv rCut).Perm ([S.qA] :: [S.qA] :: d) := by
    have hp := haRecv_perm_split rCut
    rw [hextR_rCut] at hp
    refine hp.trans ?_
    dsimp only [d]
    have h1 : (gathered detOnly rCut ++ [[S.lA, S.cA, S.hB], [S.qA], [S.qA]]).Perm
        (gathered detOnly rCut ++ ([[S.lA, S.cA, S.hB]] ++ [[S.qA], [S.qA]])) := List.Perm.refl _
    refine h1.trans ?_
    rw [← List.append_assoc]
    exact List.perm_append_comm
  have hd_data : DataJobs [S.hA] [S.lA, S.cA, S.hB] d :=
    DataJobs.append (gathered_all rCut (fun t _ => hdetOnly_data t)) (by
      intro x hx; simp only [List.mem_singleton] at hx; exact Or.inr hx)
  have hdata_after : ∀ t, rCut ≤ t → t < rCut + 4*(100*S.e) + S.pMode*(100*S.e) →
      DataJobs [S.hA] [S.lA, S.cA, S.hB] (aRecv t) := by
    intro t ht1 _
    have hext0 : extR t = [] := by
      dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)]
    simpa only [aRecv, hext0, List.append_nil] using hdetOnly_data t
  -- Show `S.pMode ≤ (d ++ gathered (fun i => aRecv (rCut + i)) (4*(100*S.e))).count [S.hA]`.
  have hEnough : S.pMode ≤ (d ++ gathered (fun i => aRecv (rCut + i)) (4*(100*S.e))).count [S.hA] := by
    apply first_receiver_old_stock (q := S.qA) (h := S.hA) (by have := S.horderA.1; omega) hctrl
    have hcut51 : 51*S.e ≤ rCut + 4*(100*S.e) := first_receiver_cut_fits S.e S.pMode
    have hmin : S.pMode ≤ min (n + 1) 50 := Nat.le_min.mpr ⟨hpm, by omega⟩
    have hdetCount : min (n + 1) 50 ≤ (gathered aRecv (rCut + 4*(100*S.e))).count [S.hA] := by
      have hcB : N.service S.cB < S.e := by have := S.hclearB 0; omega
      let time := fun i => S.e * (i + 1) + N.service S.cB
      have hbound (i : ℕ) (hi : i < min (n + 1) 50) : S.e * (i + 1) ≤ 50*S.e := by
        simpa only [Nat.mul_comm S.e 50] using Nat.mul_le_mul_left S.e
          (show i + 1 ≤ 50 from hi.trans_le (Nat.min_le_right _ _))
      have hlt (i : ℕ) (hi : i < min (n + 1) 50) : time i < rCut + 4*(100*S.e) := by
        have := hbound i hi; dsimp only [time]; omega
      apply gathered_count_of_hits _ _ time
        (fun i j hij => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (by omega) S.he) _)
        _ _ hlt
      intro i hi
      have hsig := first_sender_nth_signal o aSend n i S.he S.hstationB.2.1 S.hsvcB.2 hv0
        (by simp) haS0 hi hqS1
      have hdetSig : completed S.detB (fDetB (time i)).2 = some [S.hA] := by
        dsimp only [fDetB, aDetB, time]
        rw [detector_grid_signal hfitB o [S.hA] (i + 1) (N.service S.cB) hcB (by simp) (S.hprobeB_tail _)]
        simp [gB, routedGrid, fSend, hsig]
      dsimp only [aRecv]
      rw [if_pos hdetSig]
      simp
    exact hmin.trans hdetCount
  -- Apply `receiver_first_frame`!
  obtain ⟨wf, hRecvEnd, hwfData, hwfH, hwfL, hRecvNone⟩ :=
    receiver_first_frame (p := S.pA) (q := S.qA) (h := S.hA) (l := S.lA) (lt := [S.cA, S.hB])
      o aRecv d rCut (100*S.e) S.pMode (by have := S.he; omega) (by omega)
      S.horderA ⟨S.hstationA.1, S.hstationA.2.1⟩ ⟨by rw [S.hsvcA.1]; omega, S.hsvcA.2⟩
      hctrl hd_data hdata_after hEnough
  rw [hdur] at hRecvEnd hRecvNone
  -- Compute exact `wf.count [S.hA]` and `wf.count [S.lA, S.cA, S.hB]`.
  have hArrPerm : (d ++ gathered (fun i => aRecv (rCut + i)) (4*(100*S.e)) ++
      gathered (fun i => aRecv (rCut + 4*(100*S.e) + i)) (S.pMode*(100*S.e))).Perm
      (gathered detOnly (900*S.e) ++ [[S.lA, S.cA, S.hB]]) := by
    have hsplit900 : gathered aRecv (900*S.e) =
        gathered aRecv rCut ++ gathered (fun i => aRecv (rCut + i)) (4*(100*S.e)) ++
        gathered (fun i => aRecv (rCut + 4*(100*S.e) + i)) (S.pMode*(100*S.e)) := by
      conv_lhs => rw [← hdur]
      rw [gathered_add, gathered_add]
    have hp1 : (gathered aRecv (900*S.e)).Perm
        ([S.qA] :: [S.qA] :: (d ++ gathered (fun i => aRecv (rCut + i)) (4*(100*S.e)) ++
          gathered (fun i => aRecv (rCut + 4*(100*S.e) + i)) (S.pMode*(100*S.e)))) := by
      rw [hsplit900]
      have h1 := (hctrl.append_right (gathered (fun i => aRecv (rCut + i)) (4*(100*S.e)))).append_right
        (gathered (fun i => aRecv (rCut + 4*(100*S.e) + i)) (S.pMode*(100*S.e)))
      simpa [List.cons_append] using h1
    have hp2 : (gathered aRecv (900*S.e)).Perm
        ([S.qA] :: [S.qA] :: (gathered detOnly (900*S.e) ++ [[S.lA, S.cA, S.hB]])) := by
      have hext900 : gathered extR (900*S.e) = [[S.lA, S.cA, S.hB], [S.qA], [S.qA]] := by
        have htail : gathered (fun j => extR (rCut + j)) (900*S.e - rCut) = [] :=
          gathered_nil _ _ (fun j _ => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
        have hadd := gathered_add extR rCut (900*S.e - rCut)
        rw [show rCut + (900*S.e - rCut) = 900*S.e by omega, hextR_rCut, htail, List.append_nil] at hadd
        exact hadd
      have hsp := haRecv_perm_split (900*S.e)
      rw [hext900] at hsp
      refine hsp.trans ?_
      have h1 : (gathered detOnly (900*S.e) ++ [[S.lA, S.cA, S.hB], [S.qA], [S.qA]]).Perm
          ((gathered detOnly (900*S.e) ++ [[S.lA, S.cA, S.hB]]) ++ [[S.qA], [S.qA]]) := by
        rw [List.append_assoc]; exact List.Perm.refl _
      exact h1.trans List.perm_append_comm
    exact List.Perm.cons_inv (List.Perm.cons_inv (hp1.symm.trans hp2))
  have hDetTotal : (gathered detOnly (900*S.e)).count [S.hA] =
      min (n + 1) (400 - 100*S.qMode + finalPExtra o S.qMode n) := by
    apply first_detector_total_highs (src := S.send) (det := S.detB) (p := S.pB) (l := S.lB)
      (c := S.cB) (h := S.hA) (e := S.e) (q := S.qMode) (x := S.xB)
      o aSend detOnly n (fun t s => if s = S.send then (fSend t).2 else []) S.probesB
      hfitB S.hprobeB_tail hprobeB_ne S.he S.hqMode S.hstationB.2.1 S.hsvcB.2
      S.hstationB.1 S.hsvcB.1 S.horderB hv0 hv0_none haS0 hqS1 hPS1 hqS2 hPS2 hqS3
    · intro t _; simp [fSend]
    · intro t _
      dsimp only [detOnly, fDetB, aDetB, gB]
      split <;> simp
  have hDetNoL : (gathered detOnly (900*S.e)).count [S.lA, S.cA, S.hB] = 0 := by
    rw [List.count_eq_zero]
    intro hm
    have hmem : [S.lA, S.cA, S.hB] = [S.hA] := gathered_all (900*S.e) (fun t _ => by
      intro x hx; dsimp only [detOnly] at hx; split at hx
      · exact List.mem_singleton.mp hx
      · simp at hx) [S.lA, S.cA, S.hB] hm
    simp at hmem
  have hLneH : [S.lA, S.cA, S.hB] ≠ [S.hA] := by simp
  have hwfH_exact : wf.count [S.hA] =
      min (n + 1) (400 - 100*S.qMode + finalPExtra o S.qMode n) - S.pMode := by
    rw [hwfH, hArrPerm.count_eq [S.hA], List.count_append, hDetTotal]
    simp [hLneH]
  have hwfL_exact : wf.count [S.lA, S.cA, S.hB] = 1 := by
    rw [hwfL, hArrPerm.count_eq [S.lA, S.cA, S.hB], List.count_append, hDetNoL]
    simp
  -- Verify `hroute` for all 4 stations and all `i < 900*S.e`, then apply `close_frame`!
  have hfeed_recv (i : ℕ) : feed N S.recv o (a S.recv) (project N S.recv (z.waiting, z.serving)) i =
      fRecv i := by
    simp [a, hz_recv, fRecv]
  have hfeed_send (i : ℕ) : feed N S.send o (a S.send) (project N S.send (z.waiting, z.serving)) i =
      fSend i := by
    simp [a, Ne.symm hrs, hz_send, fSend]
  have hfeed_detA (i : ℕ) : feed N S.detA o (a S.detA) (project N S.detA (z.waiting, z.serving)) i =
      fDetA i := by
    simp [a, Ne.symm hrA, Ne.symm hsA, hz_detA, fDetA]
  have hfeed_detB (i : ℕ) : feed N S.detB o (a S.detB) (project N S.detB (z.waiting, z.serving)) i =
      fDetB i := by
    simp [a, Ne.symm hrB, Ne.symm hsB, Ne.symm hAB, hz_detB, fDetB]
  have hroute : ∀ i < 900*S.e, ∀ s ∈ N.stations,
      a s i = waitingAt N s (arrivalsFrom N (phaseFrom N.period z.phase i)
        (fun t => (feed N t o (a t) (project N t (z.waiting, z.serving)) i).2)) := by
    intro i hi s hs
    rw [ext_waiting_split]
    have hRecNone : completed S.recv (fRecv i).2 = none := hRecvNone i (by omega)
    have hDetA_out := zero_transit_detector_no_high (ct := [S.hB]) o hfitA (by simp)
      S.hprobeA_tail (fun _ => rfl) i
    have hDetB_sig : completed S.detB (fDetB i).2 = none ∨
        completed S.detB (fDetB i).2 = some [S.hA] ∨
        completed S.detB (fDetB i).2 = some (S.probesB (i / S.e)).probeTail := by
      have hmod : i % S.e < S.e := Nat.mod_lt i S.he
      have hdiv : S.e * (i / S.e) + i % S.e = i := Nat.div_add_mod i S.e
      have hrew : completed S.detB (fDetB i).2 =
          completed S.detB (fDetB (S.e * (i / S.e) + i % S.e)).2 :=
        congrArg (fun u => completed S.detB (fDetB u).2) hdiv.symm
      rw [hrew]
      dsimp only [fDetB, aDetB]
      rw [detector_grid_signal hfitB o [S.hA] (i / S.e) (i % S.e) hmod (by simp) (S.hprobeB_tail _)]
      split_ifs <;> simp [gB, routedGrid]
    have hSend_sig : completed S.send (fSend i).2 = none ∨
        completed S.send (fSend i).2 = some [S.cB, S.hA] := by
      by_cases hi0 : i = 0
      · subst hi0; exact Or.inl hv0_none
      · have hsig := first_sender_completion_signal o aSend n i S.he S.hqMode
          S.hstationB.2.1 S.hsvcB.2 hv0 haS0 S.hstationB.1 S.hsvcB.1 S.horderB (by simp)
          hqS1 hPS1 hqS2 hPS2 hqS3 (by omega) (by omega)
        dsimp only [fSend]
        rw [hsig]
        split
        · exact Or.inr rfl
        · exact Or.inl rfl
    have hfm : (N.stations.filterMap fun t => completed t
        (feed N t o (a t) (project N t (z.waiting, z.serving)) i).2) =
        [completed S.recv (fRecv i).2, completed S.send (fSend i).2,
         completed S.detA (fDetA i).2, completed S.detB (fDetB i).2].filterMap id := by
      rw [S.stations]
      simp only [List.filterMap_cons, List.filterMap_nil, id,
        hfeed_recv, hfeed_send, hfeed_detA, hfeed_detB]
    rw [hfm, waitingAt_filterMap4, hRecNone]
    have hA_nil (hs' : s ∈ [S.recv, S.send, S.detA, S.detB]) :
        (match completed S.detA (fDetA i).2 with
          | none => [] | some j => if belongs N s j then [j] else []) = [] := by
      rcases hDetA_out with h | h
      · rw [h]
      · rw [h]; simp [gA, S.hprobeA_out (i / S.e) s hs']
    have hS_nil (hns : belongs N s [S.cB, S.hA] = false) :
        (match completed S.send (fSend i).2 with
          | none => [] | some j => if belongs N s j then [j] else []) = [] := by
      rcases hSend_sig with h | h
      · rw [h]
      · rw [h]; simp [hns]
    have hB_nil (hnh : belongs N s [S.hA] = false) (hs' : s ∈ [S.recv, S.send, S.detA, S.detB]) :
        (match completed S.detB (fDetB i).2 with
          | none => [] | some j => if belongs N s j then [j] else []) = [] := by
      rcases hDetB_sig with h | h | h
      · rw [h]
      · rw [h]; simp [hnh]
      · rw [h]; simp [S.hprobeB_out (i / S.e) s hs']
    rw [S.stations] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · -- s = recv
      rw [hext_recv i hi, hS_nil (not_belongs_of_ne S.hdetB_c (Ne.symm hrB)), hA_nil (by simp)]
      have hB_recv : (match completed S.detB (fDetB i).2 with
          | none => [] | some j => if belongs N S.recv j then [j] else []) =
          if completed S.detB (fDetB i).2 = some [S.hA] then [[S.hA]] else [] := by
        rcases hDetB_sig with h | h | h
        · rw [h]; rfl
        · rw [h]; simp [belongs_of_station S.hstationA.2.1]
        · rw [h]; simp [S.hprobeB_out (i / S.e) S.recv (by simp), hprobeB_ne (i / S.e)]
      rw [hB_recv]
      simp [a, aRecv, extR]
    · -- s = send
      rw [hext_send i hi, hS_nil (not_belongs_of_ne S.hdetB_c (Ne.symm hsB)), hA_nil (by simp),
        hB_nil (not_belongs_of_ne S.hstationA.2.1 hrs) (by simp)]
      simp [a, Ne.symm hrs, aSend]
    · -- s = detA
      rw [hext_detA i hi, hS_nil (not_belongs_of_ne S.hdetB_c (Ne.symm hAB)), hA_nil (by simp),
        hB_nil (not_belongs_of_ne S.hstationA.2.1 hrA) (by simp)]
      simp [a, Ne.symm hrA, Ne.symm hsA, aDetA, detectorGridTape, DetectorBlock.tape, detectorTape, gA]
    · -- s = detB
      rw [hext_detB i hi, hA_nil (by simp),
        hB_nil (not_belongs_of_ne S.hstationA.2.1 hrB) (by simp)]
      have hcomp_iff : (completed S.send (fSend i).2 = some [S.cB, S.hA]) ↔
          (completed S.send (fSend (S.e * (i / S.e))).2 = some [S.cB, S.hA] ∧ i % S.e = 0) := by
        constructor
        · intro hc
          have hi0 : 0 < i := by
            by_contra h0
            have hiZero : i = 0 := by omega
            rw [hiZero] at hc
            change completed S.send v0 = some [S.cB, S.hA] at hc
            rw [hv0_none] at hc
            cases hc
          have hdvd := (first_sender_completion_grid o aSend n i S.he S.hqMode
            S.hstationB.2.1 S.hsvcB.2 hv0 haS0 S.hstationB.1 S.hsvcB.1 S.horderB (by simp)
            hqS1 hPS1 hqS2 hPS2 hqS3 hi0 (by omega) hc).2.1
          have hm := Nat.dvd_iff_mod_eq_zero.mp hdvd
          have hmul : S.e * (i / S.e) = i := by
            have := Nat.div_add_mod i S.e; rw [hm, Nat.add_zero] at this; exact this
          exact ⟨hmul.symm ▸ hc, hm⟩
        · rintro ⟨hc, hm⟩
          have hmul : S.e * (i / S.e) = i := by
            have := Nat.div_add_mod i S.e; rw [hm, Nat.add_zero] at this; exact this
          exact hmul ▸ hc
      have hS_detB : (match completed S.send (fSend i).2 with
          | none => [] | some j => if belongs N S.detB j then [j] else []) =
          if decide (completed S.send (fSend (S.e * (i / S.e))).2 = some [S.cB, S.hA]) &&
            (i % S.e == 0) then [[S.cB, S.hA]] else [] := by
        rcases hSend_sig with h | h
        · rw [h]
          symm
          rw [if_neg]
          intro hcond
          have h1 : completed S.send (fSend i).2 = some [S.cB, S.hA] :=
            hcomp_iff.mpr (by simpa only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] using hcond)
          rw [h] at h1; cases h1
        · rw [h]
          have ⟨h1, h2⟩ := hcomp_iff.mp h
          simp [belongs_of_station S.hdetB_c, h1, h2]
      rw [hS_detB]
      simp [a, Ne.symm hrB, Ne.symm hsB, Ne.symm hAB, aDetB, detectorGridTape,
        DetectorBlock.tape, detectorTape, gB, routedGrid]
  -- Lift all four local feeds to `(step N o)^[900*S.e] z` via `close_frame`!
  have hclosed := close_frame o z (900*S.e) a hroute (900*S.e) le_rfl
  have hSendGlobal : project N S.send (((step N o)^[900*S.e] z).waiting,
      ((step N o)^[900*S.e] z).serving) = fSend (900*S.e) := by
    rw [← hfeed_send (900*S.e)]
    exact (hclosed S.send (by rw [S.stations]; simp)).symm
  have hRecvGlobal : project N S.recv (((step N o)^[900*S.e] z).waiting,
      ((step N o)^[900*S.e] z).serving) = fRecv (900*S.e) := by
    rw [← hfeed_recv (900*S.e)]
    exact (hclosed S.recv (by rw [S.stations]; simp)).symm
  have hDetAGlobal : project N S.detA (((step N o)^[900*S.e] z).waiting,
      ((step N o)^[900*S.e] z).serving) = fDetA (900*S.e) := by
    rw [← hfeed_detA (900*S.e)]
    exact (hclosed S.detA (by rw [S.stations]; simp)).symm
  have hDetBGlobal : project N S.detB (((step N o)^[900*S.e] z).waiting,
      ((step N o)^[900*S.e] z).serving) = fDetB (900*S.e) := by
    rw [← hfeed_detB (900*S.e)]
    exact (hclosed S.detB (by rw [S.stations]; simp)).symm
  refine ⟨?_, ⟨wf, ?_, hwfData, hwfH_exact, hwfL_exact⟩, ?_, ?_⟩
  · rw [hSendGlobal]
    exact first_sender_frame_end o aSend n S.he S.hqMode S.hstationB.2.1 S.hsvcB.2 hv0 haS0
      S.hstationB.1 S.hsvcB.1 S.horderB hqS1 hPS1 hqS2 hPS2 hqS3
  · rw [hRecvGlobal]
    exact hRecvEnd
  · rw [hDetAGlobal]
    simpa only [Nat.mul_comm S.e 900] using detector_grid_empty_cut hfitA o [S.hB] 900
  · rw [hDetBGlobal]
    simpa only [Nat.mul_comm S.e 900] using detector_grid_empty_cut hfitB o [S.hA] 900

/-- Full one-frame reset on the concrete 4-station frozen trajectory: when
`n + 1 = pMode` (`m = 1`), the pair swaps roles cleanly at `900*e` under
both event rules, with empty detectors, one waiting low at the old
receiver, and residual `(500 - 100*qMode)*e + 1` on `P` at the old sender. -/
theorem first_frame_one_frame_reset {N : Network} (S : FirstFrameSystem N)
    (o : EventOrder) (z : State) (n : ℕ) (v0 : List Service)
    (hm1 : n + 1 = S.pMode)
    (hv0 : advance v0 = []) (hv0_none : completed S.send v0 = none)
    (hz_recv : project N S.recv (z.waiting, z.serving) =
      ([], [⟨S.recv, [S.pA], (5 - S.pMode)*(100*S.e) + 1⟩]))
    (hz_send : project N S.send (z.waiting, z.serving) =
      (List.replicate n [S.lB, S.cB, S.hA], v0))
    (hz_detA : project N S.detA (z.waiting, z.serving) = ([], []))
    (hz_detB : project N S.detB (z.waiting, z.serving) = ([], []))
    (hext_send : ∀ i < 900*S.e,
      waitingAt N S.send ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lB, S.cB, S.hA]]
        else if i = 50*S.e then [[S.pB]]
        else if i = (900 - 100*S.qMode)*S.e then [[S.pB]]
        else [])
    (hext_recv : ∀ i < 900*S.e,
      waitingAt N S.recv ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lA, S.cA, S.hB]]
        else if i = 50*S.e then [[S.qA], [S.qA]]
        else [])
    (hext_detA : ∀ i < 900*S.e,
      waitingAt N S.detA ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if (S.probesA (i / S.e)).hasProbe && (i % S.e == S.xA) then
          [(S.probesA (i / S.e)).probeClass :: (S.probesA (i / S.e)).probeTail]
        else [])
    (hext_detB : ∀ i < 900*S.e,
      waitingAt N S.detB ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if (S.probesB (i / S.e)).hasProbe && (i % S.e == S.xB) then
          [(S.probesB (i / S.e)).probeClass :: (S.probesB (i / S.e)).probeTail]
        else []) :
    let u := (step N o)^[900*S.e] z
    project N S.send (u.waiting, u.serving) =
      ([], [⟨S.send, [S.pB], (500 - 100*S.qMode)*S.e + 1⟩]) ∧
    project N S.recv (u.waiting, u.serving) =
      ([[S.lA, S.cA, S.hB]], [⟨S.recv, [S.hA], 1⟩]) ∧
    project N S.detA (u.waiting, u.serving) = ([], []) ∧
    project N S.detB (u.waiting, u.serving) = ([], []) := by
  dsimp only
  obtain ⟨hp1, hp3⟩ := S.hpMode
  obtain ⟨hq1, hq3⟩ := S.hqMode
  obtain ⟨hS, ⟨wf, hR, hwfD, hwfH, hwfL⟩, hA, hB⟩ :=
    first_frame_concrete_closed S o z n v0 (by omega) hv0 hv0_none hz_recv hz_send hz_detA hz_detB
      hext_send hext_recv hext_detA hext_detB
  have hk2 : finalPExtra o S.qMode n = 0 := by
    simp [finalPExtra, show ¬ (400 - 100*S.qMode ≤ n) by omega]
  have hrem : n - (399 - 100*S.qMode) - 0 = 0 := by omega
  have hwf0 : wf.count [S.hA] = 0 := by
    rw [hwfH, hk2]
    omega
  have hwfEq : wf = [[S.lA, S.cA, S.hB]] := by
    have h := dataJobs_eq_replicate hwfD hwf0
    rw [hwfL] at h
    exact h
  rw [hk2, hrem, Nat.zero_mul, Nat.add_zero, List.replicate_zero] at hS
  rw [hwfEq] at hR
  exact ⟨hS, hR, hA, hB⟩

-- Nondegenerate 4-station witness (e = 4, pMode = 3, qMode = 1, n = 2, stations 1..4).
private def concretePairNet : Network :=
  (400,
    [(1, 2000), (1, 800), (1, 400), (1, 4),
     (2, 2000), (2, 800), (2, 400), (2, 4),
     (3, 2), (3, 1), (4, 2), (4, 1)],
    [(0, [3, 8, 6]), (0, [7, 10, 2]),
     (5, [9, 99]), (5, [11, 99]),
     (200, [1]), (200, [1]), (200, [4]), (3200, [4])])

private def concreteProbeA (i : ℕ) : DetectorBlock := ⟨false, i == 1, 9, [99]⟩
private def concreteProbeB (i : ℕ) : DetectorBlock := ⟨false, i == 1, 11, [99]⟩

private def concreteSystem : FirstFrameSystem concretePairNet where
  recv := 1
  send := 2
  detA := 3
  detB := 4
  pA := 0
  qA := 1
  hA := 2
  lA := 3
  cA := 8
  pB := 4
  qB := 5
  hB := 6
  lB := 7
  cB := 10
  e := 4
  xA := 1
  xB := 1
  pMode := 3
  qMode := 1
  probesA := concreteProbeA
  probesB := concreteProbeB
  stations := by decide
  distinct := by decide
  he := by decide
  hpMode := by decide
  hqMode := by decide
  horderA := by decide
  hstationA := by decide
  hsvcA := by decide
  horderB := by decide
  hstationB := by decide
  hsvcB := by decide
  hdetA_c := by decide
  hdetB_c := by decide
  hxA := by decide
  hxB := by decide
  hprobeA_s := fun _ => rfl
  hprobeB_s := fun _ => rfl
  hprobeA_pos := fun _ => by dsimp only [concreteProbeA]; decide
  hprobeB_pos := fun _ => by dsimp only [concreteProbeB]; decide
  hclearA := fun _ => by dsimp only [concreteProbeA]; decide
  hclearB := fun _ => by dsimp only [concreteProbeB]; decide
  hprobeA_tail := fun _ => by dsimp only [concreteProbeA]; decide
  hprobeB_tail := fun _ => by dsimp only [concreteProbeB]; decide
  hprobeA_out := fun _ s hs => by
    dsimp only [concreteProbeA]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide
  hprobeB_out := fun _ s hs => by
    dsimp only [concreteProbeB]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> decide

private def concreteInit : State := ⟨0, [[7, 10, 2], [7, 10, 2]], [⟨1, [0], 801⟩]⟩

private theorem phaseFrom_concrete (i : ℕ) (hi : i < 3600) :
    phaseFrom concretePairNet.period 0 i = i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [phaseFrom, ih (by omega)]
    exact Nat.mod_eq_of_lt (by change i + 1 < 18 * 400; omega)

/-- Nondegenerate instantiation of `first_frame_one_frame_reset` on a
concrete 4-station network: at tick 3600 under either event rule, the
pair swaps roles cleanly with empty detectors. -/
theorem concrete_pair_one_frame_reset (o : EventOrder) :
    let u := (step concretePairNet o)^[3600] concreteInit
    project concretePairNet 2 (u.waiting, u.serving) = ([], [⟨2, [4], 1601⟩]) ∧
    project concretePairNet 1 (u.waiting, u.serving) = ([[3, 8, 6]], [⟨1, [2], 1⟩]) ∧
    project concretePairNet 3 (u.waiting, u.serving) = ([], []) ∧
    project concretePairNet 4 (u.waiting, u.serving) = ([], []) := by
  have h := first_frame_one_frame_reset concreteSystem o concreteInit 2 []
    rfl rfl rfl (by decide) (by decide) (by decide) (by decide)
    (fun i hi => by
      dsimp only [concreteInit, concreteSystem] at hi ⊢
      rw [phaseFrom_concrete i hi]
      by_cases h0 : i = 0; · subst h0; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h200 : i = 200; · subst h200; decide
      by_cases h3200 : i = 3200; · subst h3200; decide
      simp [concretePairNet, waitingAt, h0, h5, h200, h3200])
    (fun i hi => by
      dsimp only [concreteInit, concreteSystem] at hi ⊢
      rw [phaseFrom_concrete i hi]
      by_cases h0 : i = 0; · subst h0; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h200 : i = 200; · subst h200; decide
      by_cases h3200 : i = 3200; · subst h3200; decide
      simp [concretePairNet, waitingAt, h0, h5, h200, h3200])
    (fun i hi => by
      dsimp only [concreteInit, concreteSystem] at hi ⊢
      rw [phaseFrom_concrete i hi]
      by_cases h0 : i = 0; · subst h0; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h200 : i = 200; · subst h200; decide
      by_cases h3200 : i = 3200; · subst h3200; decide
      have hne : ¬ (((concreteProbeA (i / 4)).hasProbe && (i % 4 == 1)) = true) := by
        simp only [concreteProbeA, Bool.and_eq_true, beq_iff_eq]; omega
      simp [concretePairNet, waitingAt, h0, h5, h200, h3200, hne])
    (fun i hi => by
      dsimp only [concreteInit, concreteSystem] at hi ⊢
      rw [phaseFrom_concrete i hi]
      by_cases h0 : i = 0; · subst h0; decide
      by_cases h5 : i = 5; · subst h5; decide
      by_cases h200 : i = 200; · subst h200; decide
      by_cases h3200 : i = 3200; · subst h3200; decide
      have hne : ¬ (((concreteProbeB (i / 4)).hasProbe && (i % 4 == 1)) = true) := by
        simp only [concreteProbeB, Bool.and_eq_true, beq_iff_eq]; omega
      simp [concretePairNet, waitingAt, h0, h5, h200, h3200, hne])
  exact h

-- Kernel check of the first 7 ticks on the concrete 4-station frozen step:
-- tick 4: sender completes transit to detB; tick 6: detB delivers H to recv
-- and detA emits its early probe; tick 7: detB emits its late probe.
example (o : EventOrder) :
    completed 2 ((step concretePairNet o)^[4] concreteInit).serving = some [10, 2] ∧
    completed 1 ((step concretePairNet o)^[4] concreteInit).serving = none ∧
    completed 4 ((step concretePairNet o)^[6] concreteInit).serving = some [2] ∧
    completed 3 ((step concretePairNet o)^[6] concreteInit).serving = some [99] ∧
    completed 4 ((step concretePairNet o)^[7] concreteInit).serving = some [99] := by
  cases o <;> decide +kernel

#print axioms dataJobs_eq_replicate
#print axioms first_detector_emits_high
#print axioms first_detector_total_highs
#print axioms first_frame_concrete_closed
#print axioms first_frame_one_frame_reset
#print axioms concrete_pair_one_frame_reset

end QueueLocal
