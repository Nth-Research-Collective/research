import SenderLaterEnd

namespace QueueLocal

open Challenge

/-- Static layout of a 4-station counter pair (`recv`, `send`, `detA`, `detB`)
independent of the frame parity, probe schedule, and run parameters `pMode`, `qMode`. -/
structure PairSystem (N : Network) where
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
  stations : N.stations = [recv, send, detA, detB]
  distinct : recv ≠ send ∧ recv ≠ detA ∧ recv ≠ detB ∧ send ≠ detA ∧ send ≠ detB ∧ detA ≠ detB
  he : 0 < e
  horderA : pA < qA ∧ qA < hA ∧ hA < lA
  hstationA : N.station pA = recv ∧ N.station qA = recv ∧ N.station hA = recv ∧ N.station lA = recv
  hsvcA : N.service pA = 500*e ∧ N.service qA = 200*e ∧ N.service hA = 100*e ∧ N.service lA = e
  horderB : pB < qB ∧ qB < hB ∧ hB < lB
  hstationB : N.station pB = send ∧ N.station qB = send ∧ N.station hB = send ∧ N.station lB = send
  hsvcB : N.service pB = 500*e ∧ N.service qB = 200*e ∧ N.service hB = 100*e ∧ N.service lB = e
  hdetA_c : N.station cA = detA
  hdetB_c : N.station cB = detB
  hxA : 0 < xA ∧ xA < N.service cA
  hxB : 0 < xB ∧ xB < N.service cB

/-- Valid per-frame probe schedules for both detectors of a `PairSystem`. -/
structure PairProbes {N : Network} (S : PairSystem N)
    (probesA probesB : ℕ → DetectorBlock) : Prop where
  probeA_s : ∀ i, N.station (probesA i).probeClass = S.detA
  probeB_s : ∀ i, N.station (probesB i).probeClass = S.detB
  probeA_pos : ∀ i, 0 < N.service (probesA i).probeClass
  probeB_pos : ∀ i, 0 < N.service (probesB i).probeClass
  clearA : ∀ i, N.service S.cA + N.service (probesA i).probeClass < S.e
  clearB : ∀ i, N.service S.cB + N.service (probesB i).probeClass < S.e
  probeA_tail : ∀ i, (probesA i).probeTail ≠ []
  probeB_tail : ∀ i, (probesB i).probeTail ≠ []
  probeA_out : ∀ i, ∀ s ∈ [S.recv, S.send, S.detA, S.detB], belongs N s (probesA i).probeTail = false
  probeB_out : ∀ i, ∀ s ∈ [S.recv, S.send, S.detA, S.detB], belongs N s (probesB i).probeTail = false

def PairSystem.toFirstFrameSystem {N : Network} (S : PairSystem N)
    (pMode qMode : ℕ) (hp : 1 ≤ pMode ∧ pMode ≤ 3) (hq : 1 ≤ qMode ∧ qMode ≤ 3)
    (probesA probesB : ℕ → DetectorBlock) (hP : PairProbes S probesA probesB) :
    FirstFrameSystem N where
  recv := S.recv
  send := S.send
  detA := S.detA
  detB := S.detB
  pA := S.pA
  qA := S.qA
  hA := S.hA
  lA := S.lA
  cA := S.cA
  pB := S.pB
  qB := S.qB
  hB := S.hB
  lB := S.lB
  cB := S.cB
  e := S.e
  xA := S.xA
  xB := S.xB
  pMode := pMode
  qMode := qMode
  probesA := probesA
  probesB := probesB
  stations := S.stations
  distinct := S.distinct
  he := S.he
  hpMode := hp
  hqMode := hq
  horderA := S.horderA.2
  hstationA := S.hstationA.2
  hsvcA := ⟨S.hsvcA.2.1, S.hsvcA.2.2.1⟩
  horderB := lt_trans S.horderB.1 (lt_trans S.horderB.2.1 S.horderB.2.2)
  hstationB := ⟨S.hstationB.1, S.hstationB.2.2.2, S.hstationB.2.2.1⟩
  hsvcB := ⟨S.hsvcB.1, S.hsvcB.2.2.2⟩
  hdetA_c := S.hdetA_c
  hdetB_c := S.hdetB_c
  hxA := S.hxA
  hxB := S.hxB
  hprobeA_s := hP.probeA_s
  hprobeB_s := hP.probeB_s
  hprobeA_pos := hP.probeA_pos
  hprobeB_pos := hP.probeB_pos
  hclearA := hP.clearA
  hclearB := hP.clearB
  hprobeA_tail := hP.probeA_tail
  hprobeB_tail := hP.probeB_tail
  hprobeA_out := hP.probeA_out
  hprobeB_out := hP.probeB_out

theorem frameAt_eq_feed (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job)
    (z : Queues) (t : ℕ) : frameAt N s o a z t = feed N s o a z (t + 1) := by
  have h := feed_add N s o a z 1 t
  have hfun : (fun i => a (1 + i)) = (fun i => a (i + 1)) := by funext i; congr 1; omega
  rw [show 1 + t = t + 1 by omega, hfun] at h
  simpa only [frameAt, feed] using h.symm

/-- When all four slots of a later receiver frame serve single-hop exit
jobs `[h]`, `[p]`, `[q]`, `[h]`, the receiver emits no routed completion
at any tick `t ≤ 9*eu`. -/
theorem receiver_later_no_completion {N : Network} {s p q h eu : ℕ}
    (o : EventOrder) (a : ℕ → List Job) (w w0 w1 w6 w8 : List Job) (v : List Service)
    (hv_none : completed s v = none)
    (at0 : frameAt N s o a (w, v) 0 = (w0, [⟨s, [h], eu⟩]))
    (at1 : frameAt N s o a (w, v) eu = (w1, [⟨s, [p], 5*eu⟩]))
    (at6 : frameAt N s o a (w, v) (6*eu) = (w6, [⟨s, [q], 2*eu⟩]))
    (at8 : frameAt N s o a (w, v) (8*eu) = (w8, [⟨s, [h], eu⟩]))
    (t : ℕ) (ht : t ≤ 9*eu) :
    completed s (feed N s o a (w, v) t).2 = none := by
  rw [frameAt_eq_feed] at at0 at1 at6 at8
  by_cases h0 : t = 0
  · subst h0; exact hv_none
  · by_cases h1 : t ≤ eu
    · rw [show t = 1 + (t - 1) by omega, feed_add, at0, feed_busy _ _ _ _ _ _ _ _ (by omega)]
      simp [completed]
    · by_cases h6 : t ≤ 6*eu
      · rw [show t = (eu + 1) + (t - (eu + 1)) by omega, feed_add, at1,
          feed_busy _ _ _ _ _ _ _ _ (by omega)]
        simp [completed]
      · by_cases h8 : t ≤ 8*eu
        · rw [show t = (6*eu + 1) + (t - (6*eu + 1)) by omega, feed_add, at6,
            feed_busy _ _ _ _ _ _ _ _ (by omega)]
          simp [completed]
        · rw [show t = (8*eu + 1) + (t - (8*eu + 1)) by omega, feed_add, at8,
            feed_busy _ _ _ _ _ _ _ _ (by omega)]
          simp [completed]

/-- Total count of high jobs `[h]` delivered by the sender's detector over
a later frame `[0, 900*e)`. Matches `later_sender_completion_count`. -/
theorem later_detector_total_highs {N : Network} {src det p qClass l c h e q dPrev x : ℕ}
    (o : EventOrder) (sender aRecv : ℕ → List Job) (b : ℕ)
    (v : ℕ → ℕ → List Service) (probes : ℕ → DetectorBlock)
    (fit : DetectorGridFits N det c e x (routedGrid e src [c, h] v probes))
    (hprobeTail : ∀ i, (probes i).probeTail ≠ [])
    (hprobeNe : ∀ i, (probes i).probeTail ≠ [h])
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hps : N.station p = src) (hpS : N.service p = 500*e) (hpl : p < l)
    (hqs : N.station qClass = src) (hls : N.station l = src) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e)
    (ha0 : sender 0 = [[l, c, h]])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → sender i = [])
    (hQ : sender (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → sender i = [])
    (hP : sender ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → sender i = [])
    (hsource : ∀ t < 900*e, v t src = (feed N src o sender
      (List.replicate b [l, c, h], [⟨src, [p], (500 - 100*q)*e + dPrev*e + 1⟩]) t).2)
    (hrecv : ∀ t < 900*e, (aRecv t).count [h] =
      if completed det (feed N det o
        (detectorGridTape e x [c, h] (routedGrid e src [c, h] v probes)) ([], []) t).2 = some [h]
      then 1 else 0) :
    (gathered aRecv (900*e)).count [h] = min (b + 1) (200 - dPrev + laterPExtra o dPrev b) := by
  let g := routedGrid e src [c, h] v probes
  let dTape := detectorGridTape e x [c, h] g
  let P : ℕ → Bool := fun t => decide (completed det (feed N det o dTape ([], []) t).2 = some [h])
  let zSend : Queues := (List.replicate b [l, c, h], [⟨src, [p], (500 - 100*q)*e + dPrev*e + 1⟩])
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
      (fun t => decide (completed src (feed N src o sender zSend t).2 = some [c, h])) =
      (List.range 900).countP (fun i => (g i).hasTransit) := by
    apply countP_range_mul_offset e 0 he _ (fun i => (g i).hasTransit) 900
    intro t ht
    by_cases hm : t % e = 0
    · have hmul : e * (t / e) = t := by
        have := Nat.div_add_mod t e; rw [hm, Nat.add_zero] at this; exact this
      have hv' : v (e * (t / e)) src = (feed N src o sender zSend t).2 := by
        rw [hmul]; exact hsource t ht
      simp [hm, g, routedGrid, hv']
    · have hnot : completed src (feed N src o sender zSend t).2 ≠ some [c, h] := by
        intro hcomp
        have hgrid := (later_sender_completion_grid (p := p) (qClass := qClass) (l := l) (lt := [c, h])
          o sender b t he hq hd hps hpS hpl hqs hls hql hqS hlS (by simp)
          ha0 hquiet1 hQ hquiet2 hP hquiet3 (by omega) hcomp).2.1
        exact hm (Nat.dvd_iff_mod_eq_zero.mp hgrid)
      simp [hm, hnot]
  have hcount := (later_sender_completion_count (p := p) (qClass := qClass) (l := l) (lt := [c, h])
    o sender b he hq hd hps hpS hpl hqs hls hql hqS hlS (by simp)
    ha0 hquiet1 hQ hquiet2 hP hquiet3).1
  rw [h1, h2, ← h3]
  exact hcount

private theorem gathered_nil_l (a : ℕ → List Job) (k : ℕ) (h : ∀ i < k, a i = []) :
    gathered a k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gathered, ih (fun i hi => h i (by omega)), h k (by omega), List.nil_append]

private theorem ext_waiting_split_l {N : Network} (s phase : ℕ) (v : ℕ → List Service) :
    waitingAt N s (arrivalsFrom N phase v) =
      waitingAt N s (N.stations.filterMap fun t => completed t (v t)) ++
      waitingAt N s ((N.2.2.filter fun (k, _) => k == phase).map Prod.snd) := by
  simp only [waitingAt, arrivalsFrom, List.filter_append]

private theorem waitingAt_filterMap4_l {N : Network} (s : ℕ) (a b c d : Option Job) :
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

private theorem gathered_split_later (a : ℕ → List Job) (eu : ℕ) (heu : 0 < eu) :
    gathered a (8*eu) =
      a 0 ++ gathered (fun i => a (i + 1)) (eu - 1) ++ a eu ++
      gathered (fun i => a (eu + i + 1)) (5*eu - 1) ++ a (6*eu) ++
      gathered (fun i => a (6*eu + i + 1)) (2*eu - 1) ∧
    gathered a (9*eu) =
      gathered a (8*eu) ++ a (8*eu) ++ gathered (fun i => a (8*eu + i + 1)) (eu - 1) := by
  have stepSplit (k len : ℕ) (hlen : 0 < len) :
      gathered a (k + len) = gathered a k ++ a k ++ gathered (fun i => a (k + i + 1)) (len - 1) := by
    have h1 := gathered_add a (k + 1) (len - 1)
    rw [show k + 1 + (len - 1) = k + len by omega, gathered] at h1
    have hfun : (fun i => a (k + 1 + i)) = (fun i => a (k + i + 1)) := by
      funext i; congr 1; omega
    rw [hfun] at h1
    exact h1
  have h1 := stepSplit 0 eu heu
  have h6 := stepSplit eu (5*eu) (by omega)
  have h8 := stepSplit (6*eu) (2*eu) (by omega)
  have h9 := stepSplit (8*eu) eu heu
  simp only [Nat.zero_add, gathered, List.nil_append] at h1
  rw [show eu + 5*eu = 6*eu by omega] at h6
  rw [show 6*eu + 2*eu = 8*eu by omega] at h8
  rw [show 8*eu + eu = 9*eu by omega] at h9
  exact ⟨by rw [h8, h6, h1], h9⟩

/-- Close all four ordered station tapes on a concrete 4-station later
frame via `FrameClosure.close_frame`, lifting them to `(step N o)^[900*S.e] z`
under either simultaneous-event rule. -/
theorem later_frame_concrete_closed {N : Network} (S : PairSystem N)
    (o : EventOrder) (z : State) (w : List Job) (b qMode dPrev : ℕ)
    (probesA probesB : ℕ → DetectorBlock) (hProbes : PairProbes S probesA probesB)
    (hq : 1 ≤ qMode ∧ qMode ≤ 3) (hd : dPrev ≤ 1)
    (hwData : DataJobs [S.hA] [S.lA, S.cA, S.hB] w)
    (hwH : 1 ≤ w.count [S.hA])
    (hz_recv : project N S.recv (z.waiting, z.serving) = (w, [⟨S.recv, [S.hA], 1⟩]))
    (hz_send : project N S.send (z.waiting, z.serving) =
      (List.replicate b [S.lB, S.cB, S.hA],
        [⟨S.send, [S.pB], (500 - 100*qMode)*S.e + dPrev*S.e + 1⟩]))
    (hz_detA : project N S.detA (z.waiting, z.serving) = ([], []))
    (hz_detB : project N S.detB (z.waiting, z.serving) = ([], []))
    (hext_send : ∀ i < 900*S.e,
      waitingAt N S.send ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lB, S.cB, S.hA]]
        else if i = 50*S.e then [[S.qB]]
        else if i = (900 - 100*qMode)*S.e then [[S.pB]]
        else [])
    (hext_recv : ∀ i < 900*S.e,
      waitingAt N S.recv ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if i = 0 then [[S.lA, S.cA, S.hB]]
        else if i = 50*S.e then [[S.pA], [S.qA]]
        else [])
    (hext_detA : ∀ i < 900*S.e,
      waitingAt N S.detA ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if (probesA (i / S.e)).hasProbe && (i % S.e == S.xA) then
          [(probesA (i / S.e)).probeClass :: (probesA (i / S.e)).probeTail]
        else [])
    (hext_detB : ∀ i < 900*S.e,
      waitingAt N S.detB ((N.2.2.filter fun (k, _) => k == phaseFrom N.period z.phase i).map Prod.snd) =
        if (probesB (i / S.e)).hasProbe && (i % S.e == S.xB) then
          [(probesB (i / S.e)).probeClass :: (probesB (i / S.e)).probeTail]
        else []) :
    let u := (step N o)^[900*S.e] z
    let k := laterPExtra o dPrev b
    let delivered := min (b + 1) (200 - dPrev + k)
    project N S.send (u.waiting, u.serving) =
      (List.replicate (b - (199 - dPrev) - k) [S.lB, S.cB, S.hA],
        [⟨S.send, [S.pB], (500 - 100*qMode)*S.e + k*S.e + 1⟩]) ∧
    (∃ wf : List Job,
      project N S.recv (u.waiting, u.serving) = (wf, [⟨S.recv, [S.hA], 1⟩]) ∧
      DataJobs [S.hA] [S.lA, S.cA, S.hB] wf ∧
      wf.count [S.hA] = w.count [S.hA] + delivered - 2 ∧
      wf.count [S.lA, S.cA, S.hB] = w.count [S.lA, S.cA, S.hB] + 1) ∧
    project N S.detA (u.waiting, u.serving) = ([], []) ∧
    project N S.detB (u.waiting, u.serving) = ([], []) ∧
    (b - (199 - dPrev) - k) + delivered = b + 1 := by
  dsimp only
  obtain ⟨hrs, hrA, hrB, hsA, hsB, hAB⟩ := S.distinct
  have hq1 : 1 ≤ qMode := hq.1
  have hq3 : qMode ≤ 3 := hq.2
  have hpBlB : S.pB < S.lB := lt_trans S.horderB.1 (lt_trans S.horderB.2.1 S.horderB.2.2)
  have hqBlB : S.qB < S.lB := lt_trans S.horderB.2.1 S.horderB.2.2
  -- Define the four local tapes non-circularly.
  let aSend : ℕ → List Job := fun i =>
    if i = 0 then [[S.lB, S.cB, S.hA]]
    else if i = 50*S.e then [[S.qB]]
    else if i = (900 - 100*qMode)*S.e then [[S.pB]]
    else []
  let zSend : Queues := (List.replicate b [S.lB, S.cB, S.hA],
    [⟨S.send, [S.pB], (500 - 100*qMode)*S.e + dPrev*S.e + 1⟩])
  let fSend : ℕ → Queues := feed N S.send o aSend zSend
  let gB : ℕ → DetectorBlock := routedGrid S.e S.send [S.cB, S.hA]
    (fun t s => if s = S.send then (fSend t).2 else []) probesB
  let aDetB : ℕ → List Job := detectorGridTape S.e S.xB [S.cB, S.hA] gB
  let fDetB : ℕ → Queues := feed N S.detB o aDetB ([], [])
  let extR : ℕ → List Job := fun i =>
    if i = 0 then [[S.lA, S.cA, S.hB]] else if i = 50*S.e then [[S.pA], [S.qA]] else []
  let detOnly : ℕ → List Job := fun i =>
    if completed S.detB (fDetB i).2 = some [S.hA] then [[S.hA]] else []
  let aRecv : ℕ → List Job := fun i => detOnly i ++ extR i
  let fRecv : ℕ → Queues := feed N S.recv o aRecv (w, [⟨S.recv, [S.hA], 1⟩])
  let gA : ℕ → DetectorBlock := fun i => { probesA i with hasTransit := false }
  let aDetA : ℕ → List Job := detectorGridTape S.e S.xA [S.cA, S.hB] gA
  let fDetA : ℕ → Queues := feed N S.detA o aDetA ([], [])
  let a : ℕ → ℕ → List Job := fun s =>
    if s = S.recv then aRecv
    else if s = S.send then aSend
    else if s = S.detA then aDetA
    else if s = S.detB then aDetB
    else fun _ => []
  have hfitB : DetectorGridFits N S.detB S.cB S.e S.xB gB :=
    ⟨S.hdetB_c, S.hxB.1, S.hxB.2, hProbes.probeB_s, hProbes.probeB_pos, hProbes.clearB⟩
  have hfitA : DetectorGridFits N S.detA S.cA S.e S.xA gA :=
    ⟨S.hdetA_c, S.hxA.1, S.hxA.2, hProbes.probeA_s, hProbes.probeA_pos, hProbes.clearA⟩
  have hq600 : 600*S.e ≤ (900 - 100*qMode)*S.e := by
    have := S.he; interval_cases qMode <;> simp <;> omega
  have haS0 : aSend 0 = [[S.lB, S.cB, S.hA]] := rfl
  have hqS1 : ∀ i, 0 < i → i < 50*S.e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hQS : aSend (50*S.e) = [[S.qB]] := by
    dsimp only [aSend]; rw [if_neg (by have := S.he; omega), if_pos rfl]
  have hqS2 : ∀ i, 50*S.e < i → i < (900 - 100*qMode)*S.e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hPS : aSend ((900 - 100*qMode)*S.e) = [[S.pB]] := by
    dsimp only [aSend]; rw [if_neg (by have := S.he; omega), if_neg (by have := S.he; omega), if_pos rfl]
  have hqS3 : ∀ i, (900 - 100*qMode)*S.e < i → i < 900*S.e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend]; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hprobeB_ne : ∀ i, (probesB i).probeTail ≠ [S.hA] := by
    intro i heq
    have hb := hProbes.probeB_out i S.recv (by simp)
    rw [heq] at hb
    simp [belongs, S.hstationA.2.2.1] at hb
  -- DataJobs helpers on `detOnly` and `aRecv`.
  have hdetOnly_data : ∀ t, DataJobs [S.hA] [S.lA, S.cA, S.hB] (detOnly t) := by
    intro t x hx
    dsimp only [detOnly] at hx
    split at hx
    · simp only [List.mem_singleton] at hx; exact Or.inl hx
    · simp at hx
  have haRecv_data_after : ∀ t, 100*S.e ≤ t → DataJobs [S.hA] [S.lA, S.cA, S.hB] (aRecv t) := by
    intro t ht
    have hext0 : extR t = [] := by
      dsimp only [extR]; rw [if_neg (by have := S.he; omega), if_neg (by have := S.he; omega)]
    simpa only [aRecv, hext0, List.append_nil] using hdetOnly_data t
  have hzero_data : DataJobs [S.hA] [S.lA, S.cA, S.hB] (aRecv 0) :=
    DataJobs.append (hdetOnly_data 0) (by
      intro x hx; simp only [extR, ↓reduceIte, List.mem_singleton] at hx; exact Or.inr hx)
  -- Split `gathered (fun i => aRecv (i + 1)) (100*S.e - 1)` into `[pA], [qA]` and `d`.
  have haRecv_perm_shift (start len : ℕ) :
      (gathered (fun i => aRecv (start + i)) len).Perm
        (gathered (fun i => detOnly (start + i)) len ++ gathered (fun i => extR (start + i)) len) := by
    induction len with
    | zero => simp [gathered]
    | succ len ih =>
      rw [gathered, gathered, gathered]
      have h1 := ih.append_right (detOnly (start + len) ++ extR (start + len))
      refine h1.trans ?_
      rw [List.append_assoc, List.append_assoc]
      apply List.Perm.append_left
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
  let d : List Job := gathered (fun i => detOnly (i + 1)) (100*S.e - 1)
  have hd_data : DataJobs [S.hA] [S.lA, S.cA, S.hB] d :=
    gathered_all _ (fun t _ => hdetOnly_data (t + 1))
  have hextR_slot0 : gathered (fun i => extR (i + 1)) (100*S.e - 1) = [[S.pA], [S.qA]] := by
    have hpre : gathered (fun i => extR (i + 1)) (50*S.e - 1) = [] :=
      gathered_nil_l _ _ (fun j hj => by
        dsimp only [extR]; rw [if_neg (by omega), if_neg (by have := S.he; omega)])
    have hmid : gathered (fun i => extR (i + 1)) (50*S.e) = [[S.pA], [S.qA]] := by
      have hstep : 50*S.e = (50*S.e - 1) + 1 := by have := S.he; omega
      rw [hstep, gathered, hpre, List.nil_append]
      dsimp only [extR]
      rw [if_neg (by have := S.he; omega), if_pos (by have := S.he; omega)]
    have hpost : gathered (fun j => extR (50*S.e + j + 1)) (50*S.e - 1) = [] :=
      gathered_nil_l _ _ (fun j hj => by
        dsimp only [extR]; rw [if_neg (by omega), if_neg (by have := S.he; omega)])
    have hadd := gathered_add (fun i => extR (i + 1)) (50*S.e) (50*S.e - 1)
    have hfun : (fun j => extR (50*S.e + j + 1)) = (fun j => extR (50*S.e + j + 1)) := rfl
    rw [show 50*S.e + (50*S.e - 1) = 100*S.e - 1 by have := S.he; omega, hmid, hpost,
      List.append_nil] at hadd
    exact hadd
  have hctrl : (gathered (fun i => aRecv (i + 1)) (100*S.e - 1)).Perm ([S.pA] :: [S.qA] :: d) := by
    have hfun1 : (fun i => aRecv (i + 1)) = (fun i => aRecv (1 + i)) := by
      funext i; congr 1; omega
    have hfun2 : (fun i => detOnly (i + 1)) = (fun i => detOnly (1 + i)) := by
      funext i; congr 1; omega
    have hfun3 : (fun i => extR (i + 1)) = (fun i => extR (1 + i)) := by
      funext i; congr 1; omega
    have hp := haRecv_perm_shift 1 (100*S.e - 1)
    rw [← hfun1, ← hfun2, ← hfun3, hextR_slot0] at hp
    exact hp.trans List.perm_append_comm
  -- At least one H arrives from `detB` strictly before `800*S.e` (even when `b = 0`).
  have hOneEarly : 1 ≤ (gathered aRecv (800*S.e)).count [S.hA] := by
    have hcB : N.service S.cB < S.e := by have := hProbes.clearB 0; omega
    let idx := 700 - 100*qMode + dPrev + 1
    let t1 := S.e * idx + N.service S.cB
    have hlt800 : t1 < 800*S.e := by
      have hidx : idx ≤ 602 := by dsimp only [idx]; omega
      have hmul : S.e * idx ≤ 602 * S.e := by
        rw [Nat.mul_comm]; exact Nat.mul_le_mul_right S.e hidx
      dsimp only [t1]; omega
    have hsend1 : completed S.send (fSend (S.e * idx)).2 = some [S.cB, S.hA] := by
      have hle900 : S.e * idx ≤ 900*S.e := by omega
      have hsig := later_sender_completion_signal (p := S.pB) (qClass := S.qB) (l := S.lB)
        (lt := [S.cB, S.hA]) o aSend b (S.e * idx) S.he hq hd S.hstationB.1 S.hsvcB.1 hpBlB
        S.hstationB.2.1 S.hstationB.2.2.2 hqBlB S.hsvcB.2.1 S.hsvcB.2.2.2 (by simp)
        haS0 hqS1 hQS hqS2 hPS hqS3 hle900
      dsimp only [fSend, zSend]
      rw [hsig]
      rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ S.he]
      rw [if_pos]
      refine ⟨rfl, by dsimp only [idx]; omega, ?_⟩
      dsimp only [idx]; omega
    have hdet1 : completed S.detB (fDetB t1).2 = some [S.hA] := by
      dsimp only [fDetB, aDetB, t1]
      rw [detector_grid_signal hfitB o [S.hA] idx (N.service S.cB) hcB (by simp) (hProbes.probeB_tail _)]
      simp [gB, routedGrid, hsend1]
    have hhit : [S.hA] ∈ aRecv t1 := by
      dsimp only [aRecv, detOnly]; rw [if_pos hdet1]; simp
    have h1 : 1 ≤ (gathered aRecv (t1 + 1)).count [S.hA] := by
      rw [gathered, List.count_append]
      have := List.count_pos_iff.mpr hhit
      omega
    exact h1.trans (gathered_count_mono aRecv [S.hA] (by omega))
  -- Link `gathered aRecv (800*S.e)` and `gathered aRecv (900*S.e)` to `receiver_later_frame`'s lists.
  obtain ⟨hsp8, hsp9⟩ := gathered_split_later aRecv (100*S.e) (by have := S.he; omega)
  have h800_eq : 8 * (100 * S.e) = 800 * S.e := by omega
  have h900_eq : 9 * (100 * S.e) = 900 * S.e := by omega
  let pref8 := aRecv 0 ++ d ++ aRecv (100*S.e) ++
    gathered (fun i => aRecv (100*S.e + i + 1)) (5*(100*S.e) - 1) ++ aRecv (6*(100*S.e)) ++
    gathered (fun i => aRecv (6*(100*S.e) + i + 1)) (2*(100*S.e) - 1)
  have hPerm8 : (gathered aRecv (800*S.e)).Perm ([S.pA] :: [S.qA] :: pref8) := by
    rw [← h800_eq, hsp8]
    have h1 := (((((hctrl.append_left (aRecv 0)).append_right (aRecv (100*S.e))).append_right
      (gathered (fun i => aRecv (100*S.e + i + 1)) (5*(100*S.e) - 1))).append_right
      (aRecv (6*(100*S.e)))).append_right
      (gathered (fun i => aRecv (6*(100*S.e) + i + 1)) (2*(100*S.e) - 1)))
    refine h1.trans ?_
    dsimp only [pref8]
    have hsw : (aRecv 0 ++ ([S.pA] :: [S.qA] :: d)).Perm ([S.pA] :: [S.qA] :: (aRecv 0 ++ d)) :=
      List.perm_append_comm_assoc (aRecv 0) [[S.pA], [S.qA]] d
    simpa only [List.cons_append] using
      ((((hsw.append_right _).append_right _).append_right _).append_right _)
  have hEnough : 1 < (w ++ pref8).count [S.hA] := by
    have hneP : [S.pA] ≠ [S.hA] := by
      intro h; have := (List.cons.inj h).1; have := S.horderA.1; have := S.horderA.2.1; omega
    have hneQ : [S.qA] ≠ [S.hA] := by
      intro h; have := (List.cons.inj h).1; have := S.horderA.2.1; omega
    have hc8 := hPerm8.count_eq [S.hA]
    simp only [List.count_cons, beq_iff_eq, hneP, hneQ, ↓reduceIte, Nat.add_zero] at hc8
    rw [List.count_append, ← hc8]
    omega
  -- Apply `receiver_later_frame`!
  have hOld : [S.hA] ∈ w := List.count_pos_iff.mp (by omega)
  have hsvcR : N.service S.pA = 5*(100*S.e) ∧ N.service S.qA = 2*(100*S.e) ∧
      N.service S.hA = 100*S.e :=
    ⟨by rw [S.hsvcA.1]; omega, by rw [S.hsvcA.2.1]; omega, S.hsvcA.2.2.1⟩
  obtain ⟨w0, w1, w6, w8, wf, at0, at1, at6, at8, atEnd, hwfData, hwfH, hwfL⟩ :=
    receiver_later_frame (p := S.pA) (q := S.qA) (h := S.hA) (l := S.lA)
      (pt := []) (qt := []) (ht := []) (lt := [S.cA, S.hB])
      o aRecv w d [⟨S.recv, [S.hA], 1⟩] (by have := S.he; omega) rfl S.horderA
      ⟨S.hstationA.1, S.hstationA.2.1, S.hstationA.2.2.1⟩ hsvcR hOld hwData hzero_data hctrl
      hd_data (haRecv_data_after _ le_rfl)
      (gathered_all _ (fun i _ => haRecv_data_after _ (by omega)))
      (haRecv_data_after _ (by omega))
      (gathered_all _ (fun i _ => haRecv_data_after _ (by omega)))
      (haRecv_data_after _ (by omega))
      (gathered_all _ (fun i _ => haRecv_data_after _ (by omega)))
      (by simpa only [pref8, List.append_assoc] using hEnough)
  have hRecvEnd : fRecv (900*S.e) = (wf, [⟨S.recv, [S.hA], 1⟩]) := by
    rw [frameAt_eq_feed, show 9*(100*S.e) - 1 + 1 = 900*S.e by have := S.he; omega] at atEnd
    exact atEnd
  have hRecvNone : ∀ t ≤ 900*S.e, completed S.recv (fRecv t).2 = none := fun t ht =>
    receiver_later_no_completion o aRecv w w0 w1 w6 w8 [⟨S.recv, [S.hA], 1⟩]
      (by simp [completed]) at0 at1 at6 at8 t (by omega)
  -- Exact counts of `wf` via `later_detector_total_highs`.
  have hPerm9 : (gathered aRecv (900*S.e)).Perm
      ([S.pA] :: [S.qA] :: (pref8 ++ aRecv (8*(100*S.e)) ++
        gathered (fun i => aRecv (8*(100*S.e) + i + 1)) (100*S.e - 1))) := by
    rw [← h900_eq, hsp9]
    have hP8' : (gathered aRecv (8*(100*S.e))).Perm ([S.pA] :: [S.qA] :: pref8) := by
      rwa [h800_eq]
    simpa only [List.cons_append, List.append_assoc] using
      ((hP8'.append_right (aRecv (8*(100*S.e)))).append_right
        (gathered (fun i => aRecv (8*(100*S.e) + i + 1)) (100*S.e - 1)))
  have hPerm9_det : (gathered aRecv (900*S.e)).Perm
      ([S.pA] :: [S.qA] :: (gathered detOnly (900*S.e) ++ [[S.lA, S.cA, S.hB]])) := by
    have hext900 : gathered extR (900*S.e) = [[S.lA, S.cA, S.hB], [S.pA], [S.qA]] := by
      have hg0 : gathered extR 1 = [[S.lA, S.cA, S.hB]] := by simp [gathered, extR]
      have htail : gathered (fun j => extR (100*S.e + j)) (800*S.e) = [] :=
        gathered_nil_l _ _ (fun j _ => by
          dsimp only [extR]; rw [if_neg (by have := S.he; omega), if_neg (by have := S.he; omega)])
      have h100 : gathered extR (100*S.e) = [[S.lA, S.cA, S.hB], [S.pA], [S.qA]] := by
        have hadd := gathered_add extR 1 (100*S.e - 1)
        have hfun : (fun i => extR (1 + i)) = (fun i => extR (i + 1)) := by
          funext i; congr 1; omega
        rw [show 1 + (100*S.e - 1) = 100*S.e by have := S.he; omega, hg0, hfun, hextR_slot0] at hadd
        exact hadd
      have hadd := gathered_add extR (100*S.e) (800*S.e)
      rw [show 100*S.e + 800*S.e = 900*S.e by omega, h100, htail, List.append_nil] at hadd
      exact hadd
    have hp := haRecv_perm_shift 0 (900*S.e)
    simp only [Nat.zero_add] at hp
    rw [hext900] at hp
    refine hp.trans ?_
    have h1 : (gathered detOnly (900*S.e) ++ [[S.lA, S.cA, S.hB], [S.pA], [S.qA]]).Perm
        ((gathered detOnly (900*S.e) ++ [[S.lA, S.cA, S.hB]]) ++ [[S.pA], [S.qA]]) := by
      rw [List.append_assoc]; exact List.Perm.refl _
    exact h1.trans List.perm_append_comm
  have hTailPerm : (pref8 ++ aRecv (8*(100*S.e)) ++
      gathered (fun i => aRecv (8*(100*S.e) + i + 1)) (100*S.e - 1)).Perm
      (gathered detOnly (900*S.e) ++ [[S.lA, S.cA, S.hB]]) :=
    List.Perm.cons_inv (List.Perm.cons_inv (hPerm9.symm.trans hPerm9_det))
  have hDetTotal : (gathered detOnly (900*S.e)).count [S.hA] =
      min (b + 1) (200 - dPrev + laterPExtra o dPrev b) := by
    apply later_detector_total_highs (src := S.send) (det := S.detB) (p := S.pB) (qClass := S.qB)
      (l := S.lB) (c := S.cB) (h := S.hA) (e := S.e) (q := qMode) (dPrev := dPrev) (x := S.xB)
      o aSend detOnly b (fun t s => if s = S.send then (fSend t).2 else []) probesB
      hfitB hProbes.probeB_tail hprobeB_ne S.he hq hd S.hstationB.1 S.hsvcB.1 hpBlB
      S.hstationB.2.1 S.hstationB.2.2.2 hqBlB S.hsvcB.2.1 S.hsvcB.2.2.2
      haS0 hqS1 hQS hqS2 hPS hqS3
    · intro t _; simp [fSend, zSend]
    · intro t _; dsimp only [detOnly, fDetB, aDetB, gB]; split <;> simp
  have hDetNoL : (gathered detOnly (900*S.e)).count [S.lA, S.cA, S.hB] = 0 := by
    rw [List.count_eq_zero]
    intro hm
    have hmem : [S.lA, S.cA, S.hB] = [S.hA] := gathered_all (900*S.e) (fun t _ => by
      intro x hx; dsimp only [detOnly] at hx; split at hx
      · exact List.mem_singleton.mp hx
      · simp at hx) [S.lA, S.cA, S.hB] hm
    simp at hmem
  have hwfH_exact : wf.count [S.hA] =
      w.count [S.hA] + min (b + 1) (200 - dPrev + laterPExtra o dPrev b) - 2 := by
    have heq : (w ++ aRecv 0 ++ d ++ aRecv (100*S.e) ++
        gathered (fun i => aRecv (100*S.e + i + 1)) (5*(100*S.e) - 1) ++ aRecv (6*(100*S.e)) ++
        gathered (fun i => aRecv (6*(100*S.e) + i + 1)) (2*(100*S.e) - 1) ++ aRecv (8*(100*S.e)) ++
        gathered (fun i => aRecv (8*(100*S.e) + i + 1)) (100*S.e - 1)) =
        w ++ (pref8 ++ aRecv (8*(100*S.e)) ++
        gathered (fun i => aRecv (8*(100*S.e) + i + 1)) (100*S.e - 1)) := by
      simp only [pref8, List.append_assoc]
    rw [hwfH, heq, List.count_append, hTailPerm.count_eq [S.hA], List.count_append, hDetTotal]
    simp
  have hwfL_exact : wf.count [S.lA, S.cA, S.hB] = w.count [S.lA, S.cA, S.hB] + 1 := by
    have heq : (w ++ aRecv 0 ++ d ++ aRecv (100*S.e) ++
        gathered (fun i => aRecv (100*S.e + i + 1)) (5*(100*S.e) - 1) ++ aRecv (6*(100*S.e)) ++
        gathered (fun i => aRecv (6*(100*S.e) + i + 1)) (2*(100*S.e) - 1) ++ aRecv (8*(100*S.e)) ++
        gathered (fun i => aRecv (8*(100*S.e) + i + 1)) (100*S.e - 1)) =
        w ++ (pref8 ++ aRecv (8*(100*S.e)) ++
        gathered (fun i => aRecv (8*(100*S.e) + i + 1)) (100*S.e - 1)) := by
      simp only [pref8, List.append_assoc]
    rw [hwfL, heq, List.count_append, hTailPerm.count_eq [S.lA, S.cA, S.hB],
      List.count_append, hDetNoL]
    simp
  -- Verify `hroute` for all 4 stations and all `i < 900*S.e`, then apply `close_frame`!
  have hfeed_recv (i : ℕ) : feed N S.recv o (a S.recv) (project N S.recv (z.waiting, z.serving)) i =
      fRecv i := by simp [a, hz_recv, fRecv]
  have hfeed_send (i : ℕ) : feed N S.send o (a S.send) (project N S.send (z.waiting, z.serving)) i =
      fSend i := by simp [a, Ne.symm hrs, hz_send, fSend, zSend]
  have hfeed_detA (i : ℕ) : feed N S.detA o (a S.detA) (project N S.detA (z.waiting, z.serving)) i =
      fDetA i := by simp [a, Ne.symm hrA, Ne.symm hsA, hz_detA, fDetA]
  have hfeed_detB (i : ℕ) : feed N S.detB o (a S.detB) (project N S.detB (z.waiting, z.serving)) i =
      fDetB i := by simp [a, Ne.symm hrB, Ne.symm hsB, Ne.symm hAB, hz_detB, fDetB]
  have hroute : ∀ i < 900*S.e, ∀ s ∈ N.stations,
      a s i = waitingAt N s (arrivalsFrom N (phaseFrom N.period z.phase i)
        (fun t => (feed N t o (a t) (project N t (z.waiting, z.serving)) i).2)) := by
    intro i hi s hs
    rw [ext_waiting_split_l]
    have hRecNone : completed S.recv (fRecv i).2 = none := hRecvNone i (by omega)
    have hDetA_out := zero_transit_detector_no_high (ct := [S.hB]) o hfitA (by simp)
      hProbes.probeA_tail (fun _ => rfl) i
    have hDetB_sig : completed S.detB (fDetB i).2 = none ∨
        completed S.detB (fDetB i).2 = some [S.hA] ∨
        completed S.detB (fDetB i).2 = some (probesB (i / S.e)).probeTail := by
      have hmod : i % S.e < S.e := Nat.mod_lt i S.he
      have hdiv : S.e * (i / S.e) + i % S.e = i := Nat.div_add_mod i S.e
      have hrew : completed S.detB (fDetB i).2 =
          completed S.detB (fDetB (S.e * (i / S.e) + i % S.e)).2 :=
        congrArg (fun u => completed S.detB (fDetB u).2) hdiv.symm
      rw [hrew]
      dsimp only [fDetB, aDetB]
      rw [detector_grid_signal hfitB o [S.hA] (i / S.e) (i % S.e) hmod (by simp) (hProbes.probeB_tail _)]
      split_ifs <;> simp [gB, routedGrid]
    have hSend_sig : completed S.send (fSend i).2 = none ∨
        completed S.send (fSend i).2 = some [S.cB, S.hA] := by
      have hsig := later_sender_completion_signal (p := S.pB) (qClass := S.qB) (l := S.lB)
        (lt := [S.cB, S.hA]) o aSend b i S.he hq hd S.hstationB.1 S.hsvcB.1 hpBlB
        S.hstationB.2.1 S.hstationB.2.2.2 hqBlB S.hsvcB.2.1 S.hsvcB.2.2.2 (by simp)
        haS0 hqS1 hQS hqS2 hPS hqS3 (by omega)
      dsimp only [fSend, zSend]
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
    rw [hfm, waitingAt_filterMap4_l, hRecNone]
    have hA_nil (hs' : s ∈ [S.recv, S.send, S.detA, S.detB]) :
        (match completed S.detA (fDetA i).2 with
          | none => [] | some j => if belongs N s j then [j] else []) = [] := by
      rcases hDetA_out with h | h
      · rw [h]
      · rw [h]; simp [gA, hProbes.probeA_out (i / S.e) s hs']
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
      · rw [h]; simp [hProbes.probeB_out (i / S.e) s hs']
    rw [S.stations] at hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl
    · rw [hext_recv i hi, hS_nil (by simp [belongs, S.hdetB_c, Ne.symm hrB]), hA_nil (by simp)]
      have hB_recv : (match completed S.detB (fDetB i).2 with
          | none => [] | some j => if belongs N S.recv j then [j] else []) =
          if completed S.detB (fDetB i).2 = some [S.hA] then [[S.hA]] else [] := by
        rcases hDetB_sig with h | h | h
        · rw [h]; rfl
        · rw [h]; simp [belongs, S.hstationA.2.2.1]
        · rw [h]; simp [hProbes.probeB_out (i / S.e) S.recv (by simp), hprobeB_ne (i / S.e)]
      rw [hB_recv]
      simp [a, aRecv, detOnly, extR]
    · rw [hext_send i hi, hS_nil (by simp [belongs, S.hdetB_c, Ne.symm hsB]), hA_nil (by simp),
        hB_nil (by simp [belongs, S.hstationA.2.2.1, hrs]) (by simp)]
      simp [a, Ne.symm hrs, aSend]
    · rw [hext_detA i hi, hS_nil (by simp [belongs, S.hdetB_c, Ne.symm hAB]), hA_nil (by simp),
        hB_nil (by simp [belongs, S.hstationA.2.2.1, hrA]) (by simp)]
      simp [a, Ne.symm hrA, Ne.symm hsA, aDetA, detectorGridTape, DetectorBlock.tape, detectorTape, gA]
    · rw [hext_detB i hi, hA_nil (by simp),
        hB_nil (by simp [belongs, S.hstationA.2.2.1, hrB]) (by simp)]
      have hcomp_iff : (completed S.send (fSend i).2 = some [S.cB, S.hA]) ↔
          (completed S.send (fSend (S.e * (i / S.e))).2 = some [S.cB, S.hA] ∧ i % S.e = 0) := by
        constructor
        · intro hc
          have hdvd := (later_sender_completion_grid (p := S.pB) (qClass := S.qB) (l := S.lB)
            (lt := [S.cB, S.hA]) o aSend b i S.he hq hd S.hstationB.1 S.hsvcB.1 hpBlB
            S.hstationB.2.1 S.hstationB.2.2.2 hqBlB S.hsvcB.2.1 S.hsvcB.2.2.2 (by simp)
            haS0 hqS1 hQS hqS2 hPS hqS3 (by omega) hc).2.1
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
          simp [belongs, S.hdetB_c, h1, h2]
      rw [hS_detB]
      simp [a, Ne.symm hrB, Ne.symm hsB, Ne.symm hAB, aDetB, detectorGridTape,
        DetectorBlock.tape, detectorTape, gB, routedGrid]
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
  refine ⟨?_, ⟨wf, ?_, hwfData, hwfH_exact, hwfL_exact⟩, ?_, ?_, ?_⟩
  · rw [hSendGlobal]
    exact later_sender_frame_end (p := S.pB) (qClass := S.qB) (l := S.lB) (lt := [S.cB, S.hA])
      o aSend b S.he hq hd S.hstationB.1 S.hsvcB.1 hpBlB
      S.hstationB.2.1 S.hstationB.2.2.2 hqBlB S.hsvcB.2.1 S.hsvcB.2.2.2
      haS0 hqS1 hQS hqS2 hPS hqS3
  · rw [hRecvGlobal]; exact hRecvEnd
  · rw [hDetAGlobal]
    simpa only [Nat.mul_comm S.e 900] using detector_grid_empty_cut hfitA o [S.hB] 900
  · rw [hDetBGlobal]
    simpa only [Nat.mul_comm S.e 900] using detector_grid_empty_cut hfitB o [S.hA] 900
  · exact (later_sender_completion_count (p := S.pB) (qClass := S.qB) (l := S.lB)
      (lt := [S.cB, S.hA]) o aSend b S.he hq hd S.hstationB.1 S.hsvcB.1 hpBlB
      S.hstationB.2.1 S.hstationB.2.2.2 hqBlB S.hsvcB.2.1 S.hsvcB.2.2.2 (by simp)
      haS0 hqS1 hQS hqS2 hPS hqS3).2

#print axioms frameAt_eq_feed
#print axioms receiver_later_no_completion
#print axioms later_detector_total_highs
#print axioms later_frame_concrete_closed

end QueueLocal
