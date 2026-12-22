import FirstFrame

namespace QueueLocal

open Challenge

private theorem gathered_nil_later (a : ℕ → List Job) (k : ℕ) (h : ∀ i < k, a i = []) :
    gathered a k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gathered, ih (fun i hi => h i (by omega)), h k (by omega), List.nil_append]

private theorem mul_bound_later (e q dPrev : ℕ) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1) :
    (500 - 100*q)*e + 100*q*e = 500*e ∧
    (700 - 100*q)*e = (500 - 100*q)*e + 200*e ∧
    (900 - 100*q)*e = (700 - 100*q)*e + 200*e ∧
    (900 - 100*q)*e + 100*q*e = 900*e ∧
    (901 - 100*q)*e = (900 - 100*q)*e + e ∧
    200*e ≤ (500 - 100*q)*e ∧
    (900 - 100*q)*e ≤ 800*e ∧
    dPrev * e ≤ e ∧
    (700 - 100*q + dPrev)*e = (700 - 100*q)*e + dPrev*e ∧
    (700 - 100*q)*e + dPrev*e + (200 - dPrev)*e = (900 - 100*q)*e := by
  obtain ⟨hq1, hq3⟩ := hq
  rcases (show dPrev = 0 ∨ dPrev = 1 by omega) with rfl | rfl <;>
    (interval_cases q <;> simp <;> omega)

/-- Extra low slot at the final P release in a later frame. Used only
under old-waiters-first when at least one low waits when P arrives. -/
def laterPExtra (o : EventOrder) (dPrev b : ℕ) : ℕ :=
  if o = .oldWaitersFirst ∧ 200 - dPrev ≤ b then 1 else 0

private theorem laterPExtra_le_one (o : EventOrder) (dPrev b : ℕ) :
    laterPExtra o dPrev b ≤ 1 := by
  simp only [laterPExtra]; split <;> decide

private theorem tie_slot_later {N : Network} {s p l e : ℕ} {pt lt : Job}
    (o : EventOrder) (a : ℕ → List Job) (z : Queues) (t0 m j : ℕ)
    (hls : N.station l = s) (hlS : N.service l = e)
    (hps : N.station p = s) (hpl : p < l) (hlt : lt ≠ [])
    (hcut : feed N s o a z t0 = (List.replicate (m + 1) (l::lt), [⟨s, l::lt, 1⟩]))
    (hP : a t0 = [p::pt]) (ho : o = .oldWaitersFirst)
    (hsilent : ∀ i < j, a (t0 + 1 + i) = []) (hj : j < e) :
    completed s (feed N s o a z (t0 + 1 + j)).2 =
      if j + 1 = e then some lt else none := by
  have h1 : feed N s o a z (t0 + 1) =
      (List.replicate m (l::lt) ++ [p::pt], [⟨s, l::lt, e⟩]) := by
    rw [feed, hcut, hP, ho,
      tick_release_at_low_completion N s p l pt lt .oldWaitersFirst (m + 1) hls hps hpl, hlS]
  rw [feed_add, h1, feed_eq_silent _ _ _ _ _ _ hsilent, silent_busy _ _ _ _ _ _ _ hj]
  by_cases h : j + 1 = e
  · simp [completed, hlt, h, show e - j = 1 by omega]
  · simp [completed, h, show e - j ≠ 1 by omega]

section LaterSenderEnd

variable {N : Network} {s p qClass l e q dPrev : ℕ} {lt : Job}

/-- Handoff from the pre-tick boundary cut of a later sender frame:
tick 0 enqueues the fresh low behind carried P, Q arrives at `50*e`,
Q runs after carried P finishes, and the first low starts at `tL + 1`. -/
theorem later_sender_handoff_cut (o : EventOrder) (a : ℕ → List Job) (b : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e)
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = []) :
    let r := (500 - 100*q)*e + dPrev*e
    let tL := (700 - 100*q)*e + dPrev*e
    let z : Queues := (List.replicate b (l::lt), [⟨s, [p], r + 1⟩])
    feed N s o a z 1 = (List.replicate (b + 1) (l::lt), [⟨s, [p], r⟩]) ∧
    feed N s o a z (r + 1) = (List.replicate (b + 1) (l::lt), [⟨s, [qClass], 200*e⟩]) ∧
    feed N s o a z (tL + 1) = (List.replicate b (l::lt), [⟨s, l::lt, e⟩]) := by
  dsimp only
  let r := (500 - 100*q)*e + dPrev*e
  let tL := (700 - 100*q)*e + dPrev*e
  let z : Queues := (List.replicate b (l::lt), [⟨s, [p], r + 1⟩])
  obtain ⟨_, h700, h900, _, _, h200, _, hdE, _, _⟩ := mul_bound_later e q dPrev hq hd
  have h1 : feed N s o a z 1 = (List.replicate (b + 1) (l::lt), [⟨s, [p], r⟩]) := by
    dsimp only [z]
    rw [feed, feed, ha0, tick_busy _ _ _ _ _ _ _ (by dsimp only [r]; omega)]
    rw [show r + 1 - 1 = r by omega]
    congr 1
    exact List.replicate_append_replicate (m := 1)
  have hcongr (k : ℕ) (hk : k < (900 - 100*q)*e) :
      feed N s o (fun i => a (1 + i)) (List.replicate (b + 1) (l::lt), [⟨s, [p], r⟩]) k =
      feed N s o (senderTape e q [p] [qClass]) (List.replicate (b + 1) (l::lt), [⟨s, [p], r⟩]) k := by
    apply feed_congr_prefix
    intro i hi
    unfold senderTape
    by_cases h50 : i + 1 = 50*e
    · rw [if_pos h50, show 1 + i = 50*e by omega, hQ]
    · rw [if_neg h50, if_neg (by omega)]
      by_cases hlt50 : 1 + i < 50*e
      · exact hquiet1 (1 + i) (by omega) hlt50
      · exact hquiet2 (1 + i) (by omega) (by omega)
  have hhand := sender_later_handoff (N := N) (s := s) (p := p) (q := qClass) (l := l)
    (pt := []) (qt := []) (lt := lt) o b e q (dPrev*e) he hq hdE hqs hls hql hqS hlS
  dsimp only at hhand
  refine ⟨h1, ?_, ?_⟩
  · have hstep : feed N s o a z (r + 1) = feed N s o (fun i => a (1 + i)) (feed N s o a z 1) r := by
      have := feed_add N s o a z 1 r
      rwa [show 1 + r = r + 1 by omega] at this
    rw [hstep, h1, hcongr r (by dsimp only [r]; omega)]
    exact hhand.2.1
  · have hstep : feed N s o a z (tL + 1) = feed N s o (fun i => a (1 + i)) (feed N s o a z 1) tL := by
      have := feed_add N s o a z 1 tL
      rwa [show 1 + tL = tL + 1 by omega] at this
    rw [hstep, h1, hcongr tL (by dsimp only [tL]; omega)]
    exact hhand.2.2

/-- No completion with a non-empty tail occurs at the later sender up to
and including `tL = (700 - 100*q)*e + dPrev*e` (both P and Q exit). -/
theorem later_sender_early_none (o : EventOrder) (a : ℕ → List Job) (b t : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e)
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (ht : t ≤ (700 - 100*q)*e + dPrev*e) :
    let r := (500 - 100*q)*e + dPrev*e
    completed s (feed N s o a (List.replicate b (l::lt), [⟨s, [p], r + 1⟩]) t).2 = none := by
  dsimp only
  let r := (500 - 100*q)*e + dPrev*e
  obtain ⟨_, h700, _, _, _, h200, _, hdE, _, _⟩ := mul_bound_later e q dPrev hq hd
  by_cases htr : t ≤ r
  · rw [feed_busy _ _ _ _ _ _ _ _ (by omega)]
    simp [completed]
  · have hR := (later_sender_handoff_cut (p := p) (qClass := qClass) (l := l) (lt := lt)
      o a b he hq hd hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2).2.1
    have hsplit : t = (r + 1) + (t - (r + 1)) := by omega
    rw [hsplit, feed_add, hR, feed_busy _ _ _ _ _ _ _ _ (by dsimp only [r]; omega)]
    simp [completed]

/-- Exact state of the later sender at the final P release cut `(900 - 100*q)*e`. -/
theorem later_sender_final_P_cut (o : EventOrder) (a : ℕ → List Job) (b : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e)
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = []) :
    let r := (500 - 100*q)*e + dPrev*e
    feed N s o a (List.replicate b (l::lt), [⟨s, [p], r + 1⟩]) ((900 - 100*q)*e) =
      if b < 199 - dPrev then ([], [])
      else (List.replicate (b - (199 - dPrev)) (l::lt), [⟨s, l::lt, 1⟩]) := by
  dsimp only
  let r := (500 - 100*q)*e + dPrev*e
  let tL := (700 - 100*q)*e + dPrev*e
  let slots := 200 - dPrev
  obtain ⟨_, h700, h900, _, _, h200, _, hdE, _, hsum⟩ := mul_bound_later e q dPrev hq hd
  have hslots : 199 ≤ slots ∧ tL + 1 + (slots*e - 1) = (900 - 100*q)*e := by
    dsimp only [slots, tL]
    have hpos : 0 < (200 - dPrev)*e := Nat.mul_pos (by omega) he
    omega
  have hL := (later_sender_handoff_cut (p := p) (qClass := qClass) (l := l) (lt := lt)
    o a b he hq hd hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2).2.2
  have hsil : ∀ i < slots*e - 1, a (tL + 1 + i) = [] := fun i hi =>
    hquiet2 _ (by dsimp only [tL]; omega) (by omega)
  conv_lhs => rw [← hslots.2]
  rw [feed_add, feed_eq_silent _ _ _ _ _ _ hsil, hL]
  by_cases hb : b < 199 - dPrev
  · rw [if_pos hb]
    have hfit : e + b * e ≤ slots * e - 1 := by
      have h1 : (b + 1) * e ≤ (slots - 1) * e := Nat.mul_le_mul_right e (by dsimp only [slots]; omega)
      rw [Nat.add_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul] at h1
      omega
    rw [← Nat.add_sub_of_le hfit, silent_add]
    have hdrain : silent N s o (e + b * e) (List.replicate b (l::lt), [⟨s, l::lt, e⟩]) = ([], []) := by
      simpa only [hlS] using drain_low N s l lt o b (N.service l) (hlS ▸ he) (hlS ▸ he) hls
    rw [hdrain, silent_idle]
  · rw [if_neg hb]
    have hle : slots - 1 ≤ b := by dsimp only [slots]; omega
    have hdiff : b - (slots - 1) = b - (199 - dPrev) := by dsimp only [slots]; omega
    have hsplit : slots * e - 1 = (slots - 1) * e + (e - 1) := by
      have hsub : (slots - 1) * e = slots * e - e := by rw [Nat.sub_mul, Nat.one_mul]
      have hge : e ≤ slots * e := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right e (show 1 ≤ slots by omega)
      omega
    have hat : silent N s o ((slots - 1) * e + (e - 1))
        (List.replicate b (l::lt), [⟨s, l::lt, e⟩]) =
        (List.replicate (b - (slots - 1)) (l::lt), [⟨s, l::lt, 1⟩]) := by
      have h := silent_low_at (N := N) (s := s) (l := l) (tail := lt)
        o b (slots - 1) (e - 1) hle (by rw [hlS]; omega) hls
      rw [hlS, show e - (e - 1) = 1 by omega] at h
      exact h
    rw [hsplit, hat, hdiff]

/-- Start of the final P in a later frame. Only old-waiters-first with a
remaining waiting low delays P by one low-service duration `e`. -/
theorem later_sender_final_P_start (o : EventOrder) (a : ℕ → List Job) (b : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e)
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    let r := (500 - 100*q)*e + dPrev*e
    feed N s o a (List.replicate b (l::lt), [⟨s, [p], r + 1⟩])
      ((900 - 100*q)*e + laterPExtra o dPrev b * e + 1) =
      (List.replicate (b - (199 - dPrev) - laterPExtra o dPrev b) (l::lt),
        [⟨s, [p], 500*e⟩]) := by
  dsimp only
  let r := (500 - 100*q)*e + dPrev*e
  let z : Queues := (List.replicate b (l::lt), [⟨s, [p], r + 1⟩])
  let tF := (900 - 100*q)*e
  let k := laterPExtra o dPrev b
  have hk : k ≤ 1 := laterPExtra_le_one o dPrev b
  have hkE : k * e ≤ e := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right e hk
  obtain ⟨_, _, _, _, _, _, hq800, _, _, _⟩ := mul_bound_later e q dPrev hq hd
  have hcut := later_sender_final_P_cut (p := p) (qClass := qClass) (l := l) (lt := lt)
    o a b he hq hd hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2
  dsimp only at hcut
  have hsplit := feed_add N s o a z (tF + 1) (k*e)
  have hpost (i) (hi : i < k*e) : a (tF + 1 + i) = [] :=
    hquiet3 _ (by dsimp only [tF]; omega) (by dsimp only [tF]; omega)
  rw [feed_eq_silent N s o _ _ (k*e) hpost, feed] at hsplit
  change feed N s o a z (tF + k*e + 1) = _
  rw [Nat.add_right_comm tF (k*e) 1, hsplit]
  dsimp only [z, tF]
  rw [hcut, hP]
  by_cases hb : b < 199 - dPrev
  · have hrest : b - (199 - dPrev) = 0 := by omega
    have hzero : k = 0 := by simp [k, laterPExtra, show ¬ (200 - dPrev ≤ b) by omega]
    rw [if_pos hb, hzero, hrest, ← hpS]
    simpa only [Nat.zero_mul, silent, Nat.zero_sub, List.replicate_zero] using
      tick_release_idle N s p [] o hps
  · rw [if_neg hb]
    have hdelay := (release_tie_delay N s p l [] lt o (b - (199 - dPrev))
      (hlS ▸ he) hls hps hpl).2
    rw [hpS] at hdelay
    cases o with
    | arrivalsFirst =>
      simpa [k, laterPExtra, hlS] using hdelay
    | oldWaitersFirst =>
      cases hrest : b - (199 - dPrev) with
      | zero =>
        have hlt : ¬ (200 - dPrev ≤ b) := by omega
        simpa [k, laterPExtra, hrest, hlt] using hdelay
      | succ j =>
        have hge : 200 - dPrev ≤ b := by omega
        simpa [k, laterPExtra, hrest, hlS, Nat.ne_of_gt he, hge] using hdelay

/-- Exact sender state at the pre-tick cut `900*e` ending a later frame. -/
theorem later_sender_frame_end (o : EventOrder) (a : ℕ → List Job) (b : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e)
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    let r := (500 - 100*q)*e + dPrev*e
    feed N s o a (List.replicate b (l::lt), [⟨s, [p], r + 1⟩]) (900*e) =
      (List.replicate (b - (199 - dPrev) - laterPExtra o dPrev b) (l::lt),
        [⟨s, [p], (500 - 100*q)*e + laterPExtra o dPrev b * e + 1⟩]) := by
  dsimp only
  let k := laterPExtra o dPrev b
  let tStart := (900 - 100*q)*e + k*e + 1
  let len := 900*e - tStart
  have hk : k ≤ 1 := laterPExtra_le_one o dPrev b
  have hkE : k * e ≤ e := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right e hk
  obtain ⟨hsum500, h700, h900, hsum900, _, h200, hq800, _, _, _⟩ := mul_bound_later e q dPrev hq hd
  have hlen : tStart + len = 900*e ∧ len < 500*e ∧
      500*e - len = (500 - 100*q)*e + k*e + 1 := by
    dsimp only [len, tStart]; omega
  have hStart := later_sender_final_P_start (p := p) (qClass := qClass) (l := l) (lt := lt)
    o a b he hq hd hps hpS hpl hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2 hP hquiet3
  dsimp only at hStart
  have hnil : gathered (fun i => a (tStart + i)) len = [] :=
    gathered_nil_later _ _ (fun i hi => hquiet3 _ (by dsimp only [tStart]; omega) (by omega))
  conv_lhs => rw [← hlen.1]
  rw [feed_add, hStart, feed_busy _ _ _ _ _ _ _ _ hlen.2.1, hnil, List.append_nil, hlen.2.2]

/-- Terminal later-frame reset for the sender. Whenever `b < 200 - dPrev`
(in particular `b = 0` at the final frame of a run), the waiting queue is
empty at `900*e` and the final P has exact residual `(500 - 100*q)*e + 1`
under both event rules. -/
theorem later_sender_terminal_reset (o : EventOrder) (a : ℕ → List Job) (b : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1) (hb : b < 200 - dPrev)
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e)
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    let r := (500 - 100*q)*e + dPrev*e
    feed N s o a (List.replicate b (l::lt), [⟨s, [p], r + 1⟩]) (900*e) =
      ([], [⟨s, [p], (500 - 100*q)*e + 1⟩]) := by
  have hk : laterPExtra o dPrev b = 0 := by simp [laterPExtra, show ¬ (200 - dPrev ≤ b) by omega]
  have hrem : b - (199 - dPrev) - 0 = 0 := by omega
  have hEnd := later_sender_frame_end (p := p) (qClass := qClass) (l := l) (lt := lt)
    o a b he hq hd hps hpS hpl hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2 hP hquiet3
  dsimp only at hEnd ⊢
  rw [hk, hrem, Nat.zero_mul, Nat.add_zero, List.replicate_zero] at hEnd
  exact hEnd

/-- Exact completion signal of a later sender across the entire frame
`0 ≤ t ≤ 900*e`. All completions are low jobs in a single contiguous
`e`-grid block `(700 - 100*q + dPrev, 700 - 100*q + dPrev + delivered]`. -/
theorem later_sender_completion_signal (o : EventOrder) (a : ℕ → List Job) (b t : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e) (hlt : lt ≠ [])
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = [])
    (ht900 : t ≤ 900*e) :
    let r := (500 - 100*q)*e + dPrev*e
    let k := laterPExtra o dPrev b
    let delivered := min (b + 1) (200 - dPrev + k)
    completed s (feed N s o a (List.replicate b (l::lt), [⟨s, [p], r + 1⟩]) t).2 =
      if t % e = 0 ∧ (700 - 100*q + dPrev < t / e ∧
        t / e ≤ 700 - 100*q + dPrev + delivered)
      then some lt else none := by
  dsimp only
  let r := (500 - 100*q)*e + dPrev*e
  let tL := (700 - 100*q)*e + dPrev*e
  let k := laterPExtra o dPrev b
  let delivered := min (b + 1) (200 - dPrev + k)
  have hk : k ≤ 1 := laterPExtra_le_one o dPrev b
  have hkE : k * e ≤ e := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right e hk
  have hq3 : 1 ≤ q ∧ q ≤ 3 := hq
  obtain ⟨_, h700, h900, hsum900, hq901, h200, hq800, hdE, htL_eq, hsum⟩ :=
    mul_bound_later e q dPrev hq hd
  by_cases h1 : t ≤ tL
  · rw [later_sender_early_none (p := p) (qClass := qClass) (l := l) (lt := lt)
      o a b t he hq hd hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2 h1]
    have hdiv : t / e ≤ 700 - 100*q + dPrev := by
      have := Nat.div_le_div_right (c := e) (show t ≤ (700 - 100*q + dPrev)*e by dsimp only [tL] at h1; omega)
      simpa [Nat.mul_div_cancel _ he] using this
    rw [if_neg (by omega)]
  · by_cases h2 : t ≤ (900 - 100*q)*e
    · have hL := (later_sender_handoff_cut (p := p) (qClass := qClass) (l := l) (lt := lt)
        o a b he hq hd hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2).2.2
      have hsil : ∀ i < t - tL - 1, a (tL + 1 + i) = [] := fun i hi =>
        hquiet2 _ (by dsimp only [tL]; omega) (by omega)
      conv_lhs => rw [show t = (tL + 1) + (t - tL - 1) by omega]
      rw [feed_add, feed_eq_silent _ _ _ _ _ _ hsil, hL]
      have hsig := silent_low_completion_signal (N := N) (s := s) (l := l) (tail := lt)
        o b (t - tL - 1) (hlS ▸ he) hls hlt
      rw [hlS] at hsig
      rw [hsig]
      have hiff : ((t - tL - 1) / e ≤ b ∧ (t - tL - 1) % e + 1 = e) ↔
          (t % e = 0 ∧ (700 - 100*q + dPrev < t / e ∧
            t / e ≤ 700 - 100*q + dPrev + delivered)) := by
        constructor
        · rintro ⟨hdb, hm⟩
          have hte : t = (700 - 100*q + dPrev + (t - tL - 1) / e + 1) * e := by
            have hdm := Nat.div_add_mod (t - tL - 1) e
            rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm ((t - tL - 1) / e) e, htL_eq]
            omega
          rw [hte, Nat.mul_mod_left, Nat.mul_div_cancel _ he]
          refine ⟨rfl, Nat.lt_succ_of_le (Nat.le_add_right _ _), ?_⟩
          have hle : 700 - 100*q + dPrev + (t - tL - 1) / e + 1 ≤ 900 - 100*q := by
            have : (700 - 100*q + dPrev + (t - tL - 1) / e + 1) * e ≤ (900 - 100*q)*e := hte ▸ h2
            exact Nat.le_of_mul_le_mul_right this he
          have hpart : (t - tL - 1) / e + 1 ≤ delivered := by
            dsimp only [delivered]
            exact Nat.le_min.mpr ⟨by omega, by omega⟩
          omega
        · rintro ⟨hm, hgt, hup⟩
          have hte : (t / e) * e = t := by
            have hdm := Nat.div_add_mod t e
            rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
            exact hdm
          have hsub : t - tL - 1 = (t / e - (700 - 100*q + dPrev) - 1) * e + (e - 1) := by
            have h1' : (t / e - (700 - 100*q + dPrev) - 1) * e + e =
                (t / e - (700 - 100*q + dPrev)) * e := by
              rw [Nat.sub_mul, Nat.one_mul]
              have := Nat.mul_le_mul_right e (show 1 ≤ t / e - (700 - 100*q + dPrev) by omega)
              omega
            have h2' : (t / e - (700 - 100*q + dPrev)) * e + (700 - 100*q + dPrev) * e =
                (t / e) * e := by
              rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
            rw [htL_eq] at h2'
            dsimp only [tL]; omega
          rw [hsub, Nat.mul_comm _ e, Nat.mul_add_div he, Nat.mul_add_mod,
            Nat.div_eq_of_lt (by omega : e - 1 < e), Nat.mod_eq_of_lt (by omega : e - 1 < e)]
          have hleB : t / e - (700 - 100*q + dPrev) - 1 ≤ b := by
            dsimp only [delivered] at hup; omega
          omega
      by_cases hp : (t - tL - 1) / e ≤ b ∧ (t - tL - 1) % e + 1 = e
      · rw [if_pos hp, if_pos (hiff.mp hp)]
      · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
    · by_cases h3 : t ≤ (900 - 100*q)*e + k*e
      · have hk_eq : k = 1 := by
          by_contra hne
          have h0 : k = 0 := by omega
          rw [h0, Nat.zero_mul, Nat.add_zero] at h3; omega
        have ho : o = .oldWaitersFirst ∧ 200 - dPrev ≤ b := by
          dsimp only [k, laterPExtra] at hk_eq
          split at hk_eq <;> simp_all
        have htMax : t ≤ (901 - 100*q)*e := by rw [hk_eq, Nat.one_mul] at h3; omega
        have hcut := later_sender_final_P_cut (p := p) (qClass := qClass) (l := l) (lt := lt)
          o a b he hq hd hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2
        dsimp only at hcut
        rw [if_neg (by omega : ¬ b < 199 - dPrev),
          show b - (199 - dPrev) = (b - (200 - dPrev)) + 1 by omega] at hcut
        have hsig := tie_slot_later o a (List.replicate b (l::lt), [⟨s, [p], r + 1⟩])
          ((900 - 100*q)*e) (b - (200 - dPrev)) (t - (900 - 100*q)*e - 1)
          hls hlS hps hpl hlt hcut hP ho.1
          (fun i hi => hquiet3 _ (by omega) (by omega)) (by omega)
        rw [show (900 - 100*q)*e + 1 + (t - (900 - 100*q)*e - 1) = t by omega] at hsig
        rw [hsig]
        have hiff : (t - (900 - 100*q)*e - 1 + 1 = e) ↔
            (t % e = 0 ∧ (700 - 100*q + dPrev < t / e ∧
              t / e ≤ 700 - 100*q + dPrev + delivered)) := by
          constructor
          · intro heq
            have htEq : t = (901 - 100*q)*e := by omega
            rw [htEq, Nat.mul_mod_left, Nat.mul_div_cancel _ he]
            refine ⟨rfl, by omega, ?_⟩
            dsimp only [delivered]; rw [hk_eq]; omega
          · rintro ⟨hm, _⟩
            have hte : (t / e) * e = t := by
              have hdm := Nat.div_add_mod t e
              rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
              exact hdm
            have hgt : 900 - 100*q < t / e := by
              by_contra hle
              have := Nat.mul_le_mul_right e (show t / e ≤ 900 - 100*q by omega)
              omega
            have hle : t / e ≤ 901 - 100*q := by
              have := Nat.div_le_div_right (c := e) htMax
              simpa [Nat.mul_div_cancel _ he] using this
            have hdiv : t / e = 901 - 100*q := by omega
            rw [hdiv] at hte; omega
        by_cases hp : t - (900 - 100*q)*e - 1 + 1 = e
        · rw [if_pos hp, if_pos (hiff.mp hp)]
        · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
      · let tStart := (900 - 100*q)*e + k*e + 1
        have hStart := later_sender_final_P_start (p := p) (qClass := qClass) (l := l) (lt := lt)
          o a b he hq hd hps hpS hpl hqs hls hql hqS hlS ha0 hquiet1 hQ hquiet2 hP hquiet3
        dsimp only at hStart
        have hlt500 : t - tStart < 500*e := by dsimp only [tStart]; omega
        conv_lhs => rw [show t = tStart + (t - tStart) by dsimp only [tStart]; omega]
        rw [feed_add, hStart, feed_busy _ _ _ _ _ _ _ _ hlt500]
        have hfalse : ¬ (t % e = 0 ∧ (700 - 100*q + dPrev < t / e ∧
            t / e ≤ 700 - 100*q + dPrev + delivered)) := by
          rintro ⟨hm, _, hup⟩
          have hte : (t / e) * e = t := by
            have hdm := Nat.div_add_mod t e
            rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
            exact hdm
          have hgt : 900 - 100*q + k < t / e := by
            by_contra hle
            have := Nat.mul_le_mul_right e (show t / e ≤ 900 - 100*q + k by omega)
            rw [Nat.add_mul] at this
            omega
          dsimp only [delivered] at hup; omega
        rw [if_neg hfalse]
        simp [completed]

/-- Every later-sender completion lies on the `e`-grid at or before `(901 - 100*q)*e`. -/
theorem later_sender_completion_grid (o : EventOrder) (a : ℕ → List Job) (b t : ℕ) {j : Job}
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e) (hlt : lt ≠ [])
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = [])
    (ht900 : t ≤ 900*e)
    (hcomp : completed s (feed N s o a (List.replicate b (l::lt),
      [⟨s, [p], (500 - 100*q)*e + dPrev*e + 1⟩]) t).2 = some j) :
    j = lt ∧ e ∣ t ∧ t ≤ (901 - 100*q)*e := by
  have hsig := later_sender_completion_signal (p := p) (qClass := qClass) (l := l) (lt := lt)
    o a b t he hq hd hps hpS hpl hqs hls hql hqS hlS hlt ha0 hquiet1 hQ hquiet2 hP hquiet3 ht900
  dsimp only at hsig
  rw [hsig] at hcomp
  split at hcomp
  · rename_i hc
    cases hcomp
    obtain ⟨hm, _, hup⟩ := hc
    have hk := laterPExtra_le_one o dPrev b
    have hdiv : t / e ≤ 901 - 100*q := by omega
    have hte : (t / e) * e = t := by
      have hdm := Nat.div_add_mod t e
      rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
      exact hdm
    exact ⟨rfl, Nat.dvd_iff_mod_eq_zero.mpr hm, hte ▸ Nat.mul_le_mul_right e hdiv⟩
  · cases hcomp

private theorem countP_range_interval_later (a b M : ℕ) (hab : a ≤ b) :
    (List.range M).countP (fun i => decide (a < i ∧ i ≤ b)) = min b (M - 1) - min a (M - 1) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [List.range_succ, List.countP_append, ih]
    simp only [List.countP_cons, List.countP_nil, Nat.zero_add]
    cases M with
    | zero =>
      simp only [Nat.zero_sub, Nat.add_zero, Nat.not_lt_zero, false_and, decide_false,
        Bool.false_eq_true, ↓reduceIte, Nat.min_zero, Nat.sub_self]
    | succ M' =>
      by_cases h : a < M' + 1 ∧ M' + 1 ≤ b
      · rw [if_pos (by simpa only [decide_eq_true_eq] using h)]; omega
      · rw [if_neg (by simpa only [decide_eq_true_eq] using h)]; omega

/-- Exact count of low completions in `[0, 900*e)` during a later frame,
and exact conservation with the waiting lows at the pre-tick cut `900*e`. -/
theorem later_sender_completion_count (o : EventOrder) (a : ℕ → List Job) (b : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hd : dPrev ≤ 1)
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hqs : N.station qClass = s) (hls : N.station l = s) (hql : qClass < l)
    (hqS : N.service qClass = 200*e) (hlS : N.service l = e) (hlt : lt ≠ [])
    (ha0 : a 0 = [l::lt])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = [])
    (hQ : a (50*e) = [[qClass]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    let r := (500 - 100*q)*e + dPrev*e
    let delivered := min (b + 1) (200 - dPrev + laterPExtra o dPrev b)
    (List.range (900*e)).countP
      (fun t => decide (completed s (feed N s o a (List.replicate b (l::lt),
        [⟨s, [p], r + 1⟩]) t).2 = some lt)) = delivered ∧
    (b - (199 - dPrev) - laterPExtra o dPrev b) + delivered = b + 1 := by
  dsimp only
  let k := laterPExtra o dPrev b
  let delivered := min (b + 1) (200 - dPrev + k)
  let lo := 700 - 100*q + dPrev
  have hk : k ≤ 1 := laterPExtra_le_one o dPrev b
  have hq3 : 1 ≤ q ∧ q ≤ 3 := hq
  let Q : ℕ → Bool := fun i => decide (lo < i ∧ i ≤ lo + delivered)
  have hgrid : ∀ t < 900*e,
      decide (completed s (feed N s o a (List.replicate b (l::lt),
        [⟨s, [p], (500 - 100*q)*e + dPrev*e + 1⟩]) t).2 = some lt) =
      (decide (t % e = 0) && Q (t / e)) := by
    intro t ht
    rw [later_sender_completion_signal (p := p) (qClass := qClass) (l := l) (lt := lt)
      o a b t he hq hd hps hpS hpl hqs hls hql hqS hlS hlt ha0 hquiet1 hQ hquiet2 hP hquiet3
      (by omega)]
    dsimp only [Q, lo, delivered, k]
    by_cases hm : t % e = 0
    · by_cases hr : 700 - 100*q + dPrev < t / e ∧
          t / e ≤ 700 - 100*q + dPrev + min (b + 1) (200 - dPrev + laterPExtra o dPrev b)
      · rw [if_pos ⟨hm, hr⟩]; simp [hm, hr]
      · rw [if_neg (fun h => hr h.2)]; simp [hm, hr]
    · rw [if_neg (fun h => hm h.1)]; simp [hm]
  have hsum : (List.range (900*e)).countP
      (fun t => decide (completed s (feed N s o a (List.replicate b (l::lt),
        [⟨s, [p], (500 - 100*q)*e + dPrev*e + 1⟩]) t).2 = some lt)) = delivered := by
    rw [countP_range_mul_offset e 0 he _ Q 900 hgrid]
    dsimp only [Q]
    rw [countP_range_interval_later lo (lo + delivered) 900 (by omega)]
    have hhi : lo + delivered ≤ 899 := by dsimp only [lo, delivered]; omega
    omega
  have hcons : (b - (199 - dPrev) - k) + delivered = b + 1 := by
    have hk_impl : k = 1 → 200 - dPrev ≤ b := by
      intro h; dsimp only [k, laterPExtra] at h; split at h <;> simp_all
    dsimp only [delivered]
    by_cases h : k = 1
    · have := hk_impl h; omega
    · have : k = 0 := by omega
      omega
  exact ⟨hsum, hcons⟩

end LaterSenderEnd

-- Fast kernel controls for later-frame reset (b = 0) and shifted tie boundary.
private def laterResetNet : Network := (50, [(0, 500), (0, 200), (0, 1), (1, 1)], [])
private def laterResetTape (t : ℕ) : List Job :=
  if t = 0 then [[2, 3]] else if t = 50 then [[1]] else if t = 600 then [[0]] else []

-- Terminal later frame (b = 0, q = 3, dPrev = 1 -> carried P residual 202 at pre-tick cut).
-- Under either event order, the single fresh low clears by 402 and final P has residual 201 at 900.
example (o : EventOrder) :
    feed laterResetNet 0 o laterResetTape ([], [⟨0, [0], 202⟩]) 900 =
      ([], [⟨0, [0], 201⟩]) := by cases o <;> decide +kernel

-- Nonterminal later frame (b = 1, q = 3, dPrev = 0): both lows complete at 401 and 402.
example (o : EventOrder) :
    completed 0 (feed laterResetNet 0 o laterResetTape ([[2, 3]], [⟨0, [0], 201⟩]) 401).2 = some [3] ∧
    completed 0 (feed laterResetNet 0 o laterResetTape ([[2, 3]], [⟨0, [0], 201⟩]) 402).2 = some [3] ∧
    feed laterResetNet 0 o laterResetTape ([[2, 3]], [⟨0, [0], 201⟩]) 900 =
      ([], [⟨0, [0], 201⟩]) := by cases o <;> decide +kernel

-- Direct tie boundary at final P release: 0 vs 1 waiting low when P arrives.
example (o : EventOrder) :
    tickLocal laterResetNet 0 o ([], [⟨0, [2, 3], 1⟩]) [[0]] = ([], [⟨0, [0], 500⟩]) := by
  cases o <;> decide +kernel

example :
    tickLocal laterResetNet 0 .arrivalsFirst ([[2, 3]], [⟨0, [2, 3], 1⟩]) [[0]] =
      ([[2, 3]], [⟨0, [0], 500⟩]) ∧
    tickLocal laterResetNet 0 .oldWaitersFirst ([[2, 3]], [⟨0, [2, 3], 1⟩]) [[0]] =
      ([[0]], [⟨0, [2, 3], 1⟩]) := by decide +kernel

#print axioms later_sender_handoff_cut
#print axioms later_sender_early_none
#print axioms later_sender_final_P_cut
#print axioms later_sender_final_P_start
#print axioms later_sender_frame_end
#print axioms later_sender_terminal_reset
#print axioms later_sender_completion_signal
#print axioms later_sender_completion_grid
#print axioms later_sender_completion_count

end QueueLocal
