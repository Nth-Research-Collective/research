import SenderFirst

namespace QueueLocal

open Challenge

private theorem gathered_eq_nil (a : ℕ → List Job) (k : ℕ) (h : ∀ i < k, a i = []) :
    gathered a k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gathered, ih (fun i hi => h i (by omega)), h k (by omega), List.nil_append]

private theorem noBetter_low_rep {N : Network} {s l : ℕ} {lt : Job} (n : ℕ) :
    NoBetter N s l (l :: lt) (List.replicate n (l :: lt)) := by
  intro u hu c ct hc _
  rw [(List.mem_replicate.mp hu).2] at hc ⊢
  cases hc
  exact ⟨le_rfl, fun _ => rfl⟩

/-- The extra low slot at the final P release is used only under
old-waiters-first, and only if at least one low waits when P arrives. -/
def finalPExtra (o : EventOrder) (q n : ℕ) : ℕ :=
  if o = .oldWaitersFirst ∧ 400 - 100*q ≤ n then 1 else 0

private theorem firstPExtra_le_one (o : EventOrder) (n : ℕ) : firstPExtra o n ≤ 1 := by
  simp only [firstPExtra]; split <;> decide

private theorem finalPExtra_le_one (o : EventOrder) (q n : ℕ) : finalPExtra o q n ≤ 1 := by
  simp only [finalPExtra]; split <;> decide

private theorem mul_bound_q (e q : ℕ) (hq : 1 ≤ q ∧ q ≤ 3) :
    (900 - 100*q)*e + 100*q*e = 900*e ∧
    600*e ≤ (900 - 100*q)*e ∧ (900 - 100*q)*e ≤ 800*e ∧
    (500 - 100*q)*e + 100*q*e = 500*e ∧
    (901 - 100*q)*e = (900 - 100*q)*e + e := by
  obtain ⟨hq1, hq3⟩ := hq
  interval_cases q <;> simp <;> omega

private theorem tie_slot_signal {N : Network} {s p l e : ℕ} {pt lt : Job}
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

section FirstSenderEnd

variable {N : Network} {s p l e q : ℕ} {pt lt : Job} {v : List Service}

/-- At the completion cut of the first P, P has residual one and the
exact remaining low stock waits behind it. -/
theorem first_sender_P_end (o : EventOrder) (a : ℕ → List Job) (n : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [p::pt])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = []) :
    feed N s o a (List.replicate n (l::lt), v) (550*e + firstPExtra o n * e) =
      (List.replicate (n - 49 - firstPExtra o n) (l::lt), [⟨s, p::pt, 1⟩]) := by
  have hk := firstPExtra_le_one o n
  have hkE := Nat.mul_le_mul_right e hk
  obtain ⟨_, hq600, _, _, _⟩ := mul_bound_q e q hq
  have hafter : ∀ i, 50*e < i → i ≤ 51*e → a i = [] := fun i h1 h2 =>
    hquiet2 i h1 (by omega)
  have hw := first_sender_P_window o a n he hls hlS hv ha hps hpl hquiet1 hP1 hafter
    (500*e - 1) (by rw [hpS]; omega)
  dsimp only at hw
  have ht : 50*e + firstPExtra o n * e + 1 + (500*e - 1) = 550*e + firstPExtra o n * e := by
    omega
  rw [ht, hpS, show 500*e - (500*e - 1) = 1 by omega] at hw
  have hnil : gathered (fun i => a (50*e + firstPExtra o n * e + 1 + i)) (500*e - 1) = [] := by
    apply gathered_eq_nil
    intro i hi
    exact hquiet2 _ (by omega) (by omega)
  rw [hnil, List.append_nil] at hw
  exact hw

/-- Immediately after the first P clears, the sender is either idle or
serving the next waiting low job with full service duration `e`. -/
theorem first_sender_after_P (o : EventOrder) (a : ℕ → List Job) (n : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [p::pt])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = []) :
    feed N s o a (List.replicate n (l::lt), v) (550*e + firstPExtra o n * e + 1) =
      match n - 49 - firstPExtra o n with
      | 0 => ([], [])
      | m + 1 => (List.replicate m (l::lt), [⟨s, l::lt, e⟩]) := by
  have hk := firstPExtra_le_one o n
  have hkE := Nat.mul_le_mul_right e hk
  obtain ⟨_, hq600, _, _, _⟩ := mul_bound_q e q hq
  have hEnd := first_sender_P_end o a n he hq hls hlS hv ha hps hpS hpl hquiet1 hP1 hquiet2
  have ha0 : a (550*e + firstPExtra o n * e) = [] := hquiet2 _ (by omega) (by omega)
  rw [feed, hEnd, ha0]
  cases hrem : n - 49 - firstPExtra o n with
  | zero => cases o <;> rfl
  | succ m =>
    have hmem : (l::lt) ∈ List.replicate (m + 1) (l::lt) := by simp
    rw [tick_start_old_minimum o hls rfl hmem (noBetter_low_rep (m + 1)) (by simp [NoBetter]),
      List.replicate_succ, List.erase_cons_head, List.append_nil, hlS]

/-- During the second quiet window after the first P clears and up to the
final P release, completions follow the exact low grid for the remaining stock. -/
theorem first_sender_second_window_signal (o : EventOrder) (a : ℕ → List Job) (n t : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l) (hlt : lt ≠ [])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [p::pt])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (ht1 : 550*e + firstPExtra o n * e < t) (ht2 : t ≤ (900 - 100*q)*e) :
    completed s (feed N s o a (List.replicate n (l::lt), v) t).2 =
      if (t - (550*e + firstPExtra o n * e) - 1) / e < n - 49 - firstPExtra o n ∧
         (t - (550*e + firstPExtra o n * e) - 1) % e + 1 = e
      then some lt else none := by
  let t0 := 550*e + firstPExtra o n * e
  have hAfter := first_sender_after_P o a n he hq hls hlS hv ha hps hpS hpl hquiet1 hP1 hquiet2
  have hsplit : t = (t0 + 1) + (t - t0 - 1) := by omega
  have hsil : ∀ i < t - t0 - 1, a (t0 + 1 + i) = [] := fun i hi =>
    hquiet2 _ (by dsimp only [t0]; omega) (by omega)
  conv_lhs => rw [hsplit]
  rw [feed_add, feed_eq_silent _ _ _ _ _ _ hsil]
  rw [hAfter]
  cases hrem : n - 49 - firstPExtra o n with
  | zero =>
    rw [silent_idle]
    simp [completed]
  | succ m =>
    have hsig := silent_low_completion_signal (N := N) (s := s) (l := l) (tail := lt)
      o m (t - t0 - 1) (hlS ▸ he) hls hlt
    rw [hlS] at hsig
    dsimp only
    rw [hsig]
    have hiff : ((t - t0 - 1) / e ≤ m) ↔ ((t - t0 - 1) / e < m + 1) := by omega
    simp only [hiff]
    rfl

/-- At the final P release cut, either all lows have cleared or the last
low of the available window is about to complete. -/
theorem first_sender_final_P_cut (o : EventOrder) (a : ℕ → List Job) (n : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [p::pt])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = []) :
    feed N s o a (List.replicate n (l::lt), v) ((900 - 100*q)*e) =
      if n < 399 - 100*q then ([], [])
      else (List.replicate (n - (399 - 100*q)) (l::lt), [⟨s, l::lt, 1⟩]) := by
  let k := firstPExtra o n
  let t0 := 550*e + k*e
  let slots := 350 - 100*q - k
  have hk := firstPExtra_le_one o n
  have hslots : 49 ≤ slots ∧ t0 + 1 + (slots*e - 1) = (900 - 100*q)*e := by
    obtain ⟨hq1, hq3⟩ := hq
    rcases (show k = 0 ∨ k = 1 by omega) with hk' | hk' <;>
    · dsimp only [slots, t0]
      rw [hk']
      interval_cases q <;> simp <;> omega
  have hAfter := first_sender_after_P o a n he hq hls hlS hv ha hps hpS hpl hquiet1 hP1 hquiet2
  have hsil : ∀ i < slots*e - 1, a (t0 + 1 + i) = [] := fun i hi =>
    hquiet2 _ (by dsimp only [t0]; omega) (by omega)
  conv_lhs => rw [← hslots.2]
  rw [feed_add, feed_eq_silent _ _ _ _ _ _ hsil]
  rw [hAfter]
  cases hrem : n - 49 - k with
  | zero =>
    have hlt : n < 399 - 100*q := by obtain ⟨hq1, hq3⟩ := hq; omega
    dsimp only
    rw [silent_idle, if_pos hlt]
  | succ m =>
    dsimp only
    by_cases hn : n < 399 - 100*q
    · rw [if_pos hn]
      have hmlt : m + 1 < slots := by obtain ⟨hq1, hq3⟩ := hq; dsimp only [slots]; omega
      have hfit : e + m * e ≤ slots * e - 1 := by
        have h1 : (m + 1) * e ≤ (slots - 1) * e := Nat.mul_le_mul_right e (by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.sub_mul, Nat.one_mul] at h1
        omega
      rw [← Nat.add_sub_of_le hfit, silent_add]
      have hdrain : silent N s o (e + m * e) (List.replicate m (l::lt), [⟨s, l::lt, e⟩]) = ([], []) := by
        simpa only [hlS] using drain_low N s l lt o m (N.service l) (hlS ▸ he) (hlS ▸ he) hls
      rw [hdrain, silent_idle]
    · rw [if_neg hn]
      have hle : slots - 1 ≤ m := by obtain ⟨hq1, hq3⟩ := hq; dsimp only [slots]; omega
      have hdiff : m - (slots - 1) = n - (399 - 100*q) := by
        obtain ⟨hq1, hq3⟩ := hq; dsimp only [slots]; omega
      have hsplit : slots * e - 1 = (slots - 1) * e + (e - 1) := by
        have hsub : (slots - 1) * e = slots * e - e := by
          rw [Nat.sub_mul, Nat.one_mul]
        have hge : e ≤ slots * e := by
          simpa only [Nat.one_mul] using Nat.mul_le_mul_right e (show 1 ≤ slots by omega)
        omega
      have hat : silent N s o ((slots - 1) * e + (e - 1))
          (List.replicate m (l::lt), [⟨s, l::lt, e⟩]) =
          (List.replicate (m - (slots - 1)) (l::lt), [⟨s, l::lt, 1⟩]) := by
        have h := silent_low_at (N := N) (s := s) (l := l) (tail := lt)
          o m (slots - 1) (e - 1) hle (by rw [hlS]; omega) hls
        rw [hlS, show e - (e - 1) = 1 by omega] at h
        exact h
      rw [hsplit, hat, hdiff]

/-- Start of the final P in frame zero. Only old-waiters-first with a
remaining waiting low delays P by one low-service duration `e`. -/
theorem first_sender_final_P_start (o : EventOrder) (a : ℕ → List Job) (n : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [p::pt])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP2 : a ((900 - 100*q)*e) = [p::pt])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    feed N s o a (List.replicate n (l::lt), v)
      ((900 - 100*q)*e + finalPExtra o q n * e + 1) =
      (List.replicate (n - (399 - 100*q) - finalPExtra o q n) (l::lt),
        [⟨s, p::pt, 500*e⟩]) := by
  let z : Queues := (List.replicate n (l::lt), v)
  let tF := (900 - 100*q)*e
  let k := finalPExtra o q n
  have hk := finalPExtra_le_one o q n
  have hkE : k * e ≤ e := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right e hk
  obtain ⟨_, _, hq800, _, _⟩ := mul_bound_q e q hq
  have hcut := first_sender_final_P_cut o a n he hq hls hlS hv ha hps hpS hpl hquiet1 hP1 hquiet2
  have hsplit := feed_add N s o a z (tF + 1) (k*e)
  have hpost (i) (hi : i < k*e) : a (tF + 1 + i) = [] := hquiet3 _ (by dsimp only [tF]; omega)
    (by dsimp only [tF]; omega)
  rw [feed_eq_silent N s o _ _ (k*e) hpost, feed] at hsplit
  change feed N s o a z (tF + k*e + 1) = _
  rw [Nat.add_right_comm tF (k*e) 1, hsplit]
  dsimp only [z, tF]
  rw [hcut, hP2]
  by_cases hn : n < 399 - 100*q
  · have hrest : n - (399 - 100*q) = 0 := by omega
    have hzero : k = 0 := by simp [k, finalPExtra, show ¬ (400 - 100*q ≤ n) by omega]
    rw [if_pos hn, hzero, hrest, ← hpS]
    simpa only [Nat.zero_mul, silent, Nat.zero_sub, List.replicate_zero] using
      tick_release_idle N s p pt o hps
  · rw [if_neg hn]
    have hdelay := (release_tie_delay N s p l pt lt o (n - (399 - 100*q))
      (hlS ▸ he) hls hps hpl).2
    rw [hpS] at hdelay
    cases o with
    | arrivalsFirst =>
      simpa [k, finalPExtra, hlS] using hdelay
    | oldWaitersFirst =>
      cases hrest : n - (399 - 100*q) with
      | zero =>
        have hlt : ¬ (400 - 100*q ≤ n) := by omega
        simpa [k, finalPExtra, hrest, hlt] using hdelay
      | succ j =>
        have hge : 400 - 100*q ≤ n := by omega
        simpa [k, finalPExtra, hrest, hlS, Nat.ne_of_gt he, hge] using hdelay

/-- Exact sender state at the pre-tick cut `900*e` ending frame zero.
The final P has residual `(500 - 100*q)*e + finalPExtra o q n * e + 1`. -/
theorem first_sender_frame_end (o : EventOrder) (a : ℕ → List Job) (n : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [p::pt])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP2 : a ((900 - 100*q)*e) = [p::pt])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    feed N s o a (List.replicate n (l::lt), v) (900*e) =
      (List.replicate (n - (399 - 100*q) - finalPExtra o q n) (l::lt),
        [⟨s, p::pt, (500 - 100*q)*e + finalPExtra o q n * e + 1⟩]) := by
  let k := finalPExtra o q n
  let tStart := (900 - 100*q)*e + k*e + 1
  let len := 900*e - tStart
  have hk := finalPExtra_le_one o q n
  have hkE : k * e ≤ e := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right e hk
  obtain ⟨hsum900, hq600, hq800, hsum500, _⟩ := mul_bound_q e q hq
  have hlen : tStart + len = 900*e ∧ len < 500*e ∧
      500*e - len = (500 - 100*q)*e + k*e + 1 := by
    dsimp only [len, tStart]
    omega
  have hStart := first_sender_final_P_start o a n he hq hls hlS hv ha hps hpS hpl
    hquiet1 hP1 hquiet2 hP2 hquiet3
  have hnil : gathered (fun i => a (tStart + i)) len = [] := by
    apply gathered_eq_nil
    intro i hi
    apply hquiet3
    · dsimp only [tStart]; omega
    · omega
  conv_lhs => rw [← hlen.1]
  rw [feed_add, hStart, feed_busy _ _ _ _ _ _ _ _ hlen.2.1, hnil, List.append_nil, hlen.2.2]

/-- One-frame reset for the sender. Whenever `n < 400 - 100*q` (which
includes every one-frame run `n ≤ 2`), the waiting queue is empty at
`900*e` and the final P has exact residual `(500 - 100*q)*e + 1` under
both simultaneous-event rules. -/
theorem first_sender_one_frame_reset (o : EventOrder) (a : ℕ → List Job) (n : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3) (hn : n < 400 - 100*q)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l)
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [p::pt])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP2 : a ((900 - 100*q)*e) = [p::pt])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    feed N s o a (List.replicate n (l::lt), v) (900*e) =
      ([], [⟨s, p::pt, (500 - 100*q)*e + 1⟩]) := by
  have hk : finalPExtra o q n = 0 := by simp [finalPExtra, show ¬ (400 - 100*q ≤ n) by omega]
  have hrem : n - (399 - 100*q) - 0 = 0 := by omega
  have hEnd := first_sender_frame_end o a n he hq hls hlS hv ha hps hpS hpl
    hquiet1 hP1 hquiet2 hP2 hquiet3
  rw [hk, hrem, Nat.zero_mul, Nat.add_zero, List.replicate_zero] at hEnd
  exact hEnd

/-- Exact completion signal of the first sender across the entire frame
`(0, 900*e]` when P exits the network (`pt = []`). All completions are
low jobs on the `e`-grid in two contiguous index blocks. -/
theorem first_sender_completion_signal (o : EventOrder) (a : ℕ → List Job) (n t : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l) (hlt : lt ≠ [])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [[p]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP2 : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = [])
    (ht0 : 0 < t) (ht900 : t ≤ 900*e) :
    let k1 := firstPExtra o n
    let k2 := finalPExtra o q n
    let b1 := min (n + 1) (50 + k1)
    let b2 := min (n - 49 - k1) (350 - 100*q - k1) + k2
    completed s (feed N s o a (List.replicate n (l::lt), v) t).2 =
      if t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ b1) ∨
        (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))
      then some lt else none := by
  dsimp only
  let k1 := firstPExtra o n
  let k2 := finalPExtra o q n
  let b1 := min (n + 1) (50 + k1)
  let b2 := min (n - 49 - k1) (350 - 100*q - k1) + k2
  have hk1 : k1 ≤ 1 := firstPExtra_le_one o n
  have hk2 : k2 ≤ 1 := finalPExtra_le_one o q n
  have hk1E : k1 * e ≤ e := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right e hk1
  have hk2E : k2 * e ≤ e := by simpa only [Nat.one_mul] using Nat.mul_le_mul_right e hk2
  have hq3 : 1 ≤ q ∧ q ≤ 3 := hq
  obtain ⟨hsum900, hq600, hq800, _, hq901⟩ := mul_bound_q e q hq
  have hafter : ∀ i, 50*e < i → i ≤ 51*e → a i = [] := fun i h1 h2 =>
    hquiet2 i h1 (by omega)
  by_cases h1 : t ≤ 50*e
  · rw [first_sender_quiet o a n t ht0 hls hv hlt (hlS ▸ he) ha
      (fun i hi1 hi2 => hquiet1 i hi1 (by omega)), hlS]
    have htDiv : t / e ≤ 50 := by
      have := Nat.div_le_div_right (c := e) h1
      simpa [Nat.mul_div_cancel _ he] using this
    have hiff : ((t - 1) / e ≤ n ∧ (t - 1) % e + 1 = e) ↔
        (t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ b1) ∨
          (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))) := by
      constructor
      · rintro ⟨hd, hm⟩
        have hte : t = ((t - 1) / e + 1) * e := by
          have hdm := Nat.div_add_mod (t - 1) e
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ((t - 1) / e) e]
          omega
        rw [hte, Nat.mul_mod_left, Nat.mul_div_cancel _ he]
        refine ⟨rfl, Or.inl ⟨Nat.succ_pos _, ?_⟩⟩
        have h50' : (t - 1) / e + 1 ≤ 50 := by
          have : ((t - 1) / e + 1) * e ≤ 50 * e := hte ▸ h1
          exact Nat.le_of_mul_le_mul_right this he
        dsimp only [b1]
        exact Nat.le_min.mpr ⟨Nat.succ_le_succ hd, h50'.trans (Nat.le_add_right 50 _)⟩
      · rintro ⟨hm, hrange⟩
        have hte : (t / e) * e = t := by
          have hdm := Nat.div_add_mod t e
          rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
          exact hdm
        have hge : 1 ≤ t / e := by rcases hrange with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
        have hle : t / e ≤ n + 1 := by
          rcases hrange with ⟨_, h⟩ | ⟨h, _⟩
          · dsimp only [b1] at h; omega
          · omega
        have hsub : t - 1 = (t / e - 1) * e + (e - 1) := by
          have : (t / e - 1) * e + e = (t / e) * e := by
            rw [Nat.sub_mul, Nat.one_mul]
            have := Nat.mul_le_mul_right e hge
            omega
          omega
        rw [hsub, Nat.mul_comm (t / e - 1) e, Nat.mul_add_div he, Nat.mul_add_mod,
          Nat.div_eq_of_lt (by omega : e - 1 < e), Nat.mod_eq_of_lt (by omega : e - 1 < e)]
        omega
    by_cases hp : (t - 1) / e ≤ n ∧ (t - 1) % e + 1 = e
    · rw [if_pos hp, if_pos (hiff.mp hp)]
    · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
  · by_cases h2 : t ≤ 50*e + k1*e
    · have hk1_eq : k1 = 1 := by
        by_contra hne
        have h0 : k1 = 0 := by omega
        rw [h0, Nat.zero_mul, Nat.add_zero] at h2
        omega
      have ho : o = .oldWaitersFirst ∧ 50 ≤ n := by
        dsimp only [k1, firstPExtra] at hk1_eq
        split at hk1_eq <;> simp_all
      have ht51 : t ≤ 51*e := by rw [hk1_eq, Nat.one_mul] at h2; omega
      have h50 := first_sender_half_cut o a n he hls hlS hv ha hquiet1
      rw [if_neg (by omega : ¬ n < 49), show n - 49 = (n - 50) + 1 by omega] at h50
      have hsig := tie_slot_signal o a (List.replicate n (l::lt), v) (50*e) (n - 50)
        (t - 50*e - 1) hls hlS hps hpl hlt h50 hP1 ho.1
        (fun i hi => hquiet2 _ (by omega) (by omega)) (by omega)
      rw [show 50*e + 1 + (t - 50*e - 1) = t by omega] at hsig
      rw [hsig]
      have hiff : (t - 50*e - 1 + 1 = e) ↔
          (t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ b1) ∨
            (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))) := by
        constructor
        · intro heq
          have htEq : t = 51*e := by omega
          rw [htEq, Nat.mul_mod_left, Nat.mul_div_cancel _ he]
          refine ⟨rfl, Or.inl ⟨by omega, ?_⟩⟩
          dsimp only [b1]; rw [hk1_eq]; omega
        · rintro ⟨hm, _⟩
          have hte : (t / e) * e = t := by
            have hdm := Nat.div_add_mod t e
            rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
            exact hdm
          have hgt : 50 < t / e := by
            by_contra hle
            have := Nat.mul_le_mul_right e (show t / e ≤ 50 by omega)
            omega
          have hle : t / e ≤ 51 := by
            have := Nat.div_le_div_right (c := e) ht51
            simpa [Nat.mul_div_cancel _ he] using this
          have hdiv51 : t / e = 51 := by omega
          rw [hdiv51] at hte
          omega
      by_cases hp : t - 50*e - 1 + 1 = e
      · rw [if_pos hp, if_pos (hiff.mp hp)]
      · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
    · by_cases h3 : t ≤ 550*e + k1*e
      · have hw := first_sender_P_window o a n he hls hlS hv ha hps hpl hquiet1 hP1 hafter
          (t - (50*e + k1*e + 1)) (by rw [hpS]; omega)
        dsimp only at hw
        rw [show 50*e + firstPExtra o n * e + 1 + (t - (50*e + k1*e + 1)) = t by
          change 50*e + k1*e + 1 + (t - (50*e + k1*e + 1)) = t; omega] at hw
        rw [hw]
        have hfalse : ¬ (t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ b1) ∨
            (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))) := by
          rintro ⟨hm, hrange⟩
          have hte : (t / e) * e = t := by
            have hdm := Nat.div_add_mod t e
            rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
            exact hdm
          have hlow : 50 + k1 < t / e := by
            by_contra hle
            have := Nat.mul_le_mul_right e (show t / e ≤ 50 + k1 by omega)
            rw [Nat.add_mul] at this
            omega
          have hhi : t / e ≤ 550 + k1 := by
            have := Nat.div_le_div_right (c := e) (show t ≤ (550 + k1)*e by rw [Nat.add_mul]; omega)
            simpa [Nat.mul_div_cancel _ he] using this
          rcases hrange with ⟨_, h⟩ | ⟨h, _⟩
          · dsimp only [b1] at h; omega
          · omega
        rw [if_neg hfalse]
        simp [completed]
      · by_cases h4 : t ≤ (900 - 100*q)*e
        · rw [first_sender_second_window_signal o a n t he hq hls hlS hv ha hps hpS hpl hlt
            hquiet1 hP1 hquiet2 (by change 550*e + k1*e < t; omega) h4]
          have hiff :
              ((t - (550*e + k1*e) - 1) / e < n - 49 - k1 ∧
               (t - (550*e + k1*e) - 1) % e + 1 = e) ↔
              (t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ b1) ∨
                (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))) := by
            have hbound : t / e ≤ 900 - 100*q := by
              have := Nat.div_le_div_right (c := e) h4
              simpa [Nat.mul_div_cancel _ he] using this
            constructor
            · rintro ⟨hd, hm⟩
              have hte : t = (550 + k1 + (t - (550*e + k1*e) - 1) / e + 1) * e := by
                have hdm := Nat.div_add_mod (t - (550*e + k1*e) - 1) e
                rw [Nat.add_mul, Nat.add_mul, Nat.add_mul, Nat.one_mul,
                  Nat.mul_comm ((t - (550*e + k1*e) - 1) / e) e]
                omega
              rw [hte, Nat.mul_mod_left, Nat.mul_div_cancel _ he]
              refine ⟨rfl, Or.inr ⟨Nat.lt_succ_of_le (Nat.le_add_right _ _), ?_⟩⟩
              have hle : 550 + k1 + (t - (550*e + k1*e) - 1) / e + 1 ≤ 900 - 100*q := by
                have : (550 + k1 + (t - (550*e + k1*e) - 1) / e + 1) * e ≤ (900 - 100*q)*e :=
                  hte ▸ h4
                exact Nat.le_of_mul_le_mul_right this he
              have hpart : (t - (550*e + k1*e) - 1) / e + 1 ≤
                  min (n - 49 - k1) (350 - 100*q - k1) :=
                Nat.le_min.mpr ⟨hd, by omega⟩
              dsimp only [b2]
              omega
            · rintro ⟨hm, hrange⟩
              have hte : (t / e) * e = t := by
                have hdm := Nat.div_add_mod t e
                rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
                exact hdm
              have hlow : 550 + k1 < t / e := by
                by_contra hle
                have := Nat.mul_le_mul_right e (show t / e ≤ 550 + k1 by omega)
                rw [Nat.add_mul] at this
                omega
              have hup : t / e ≤ 550 + k1 + b2 := by
                rcases hrange with ⟨_, h⟩ | ⟨_, h⟩
                · dsimp only [b1] at h; omega
                · exact h
              have hsub : t - (550*e + k1*e) - 1 = (t / e - (550 + k1) - 1) * e + (e - 1) := by
                have h1' : (t / e - (550 + k1) - 1) * e + e = (t / e - (550 + k1)) * e := by
                  rw [Nat.sub_mul, Nat.one_mul]
                  have := Nat.mul_le_mul_right e (show 1 ≤ t / e - (550 + k1) by omega)
                  omega
                have h2' : (t / e - (550 + k1)) * e + (550 + k1) * e = (t / e) * e := by
                  rw [← Nat.add_mul, Nat.sub_add_cancel (by omega)]
                rw [Nat.add_mul] at h2'
                omega
              rw [hsub, Nat.mul_comm _ e, Nat.mul_add_div he, Nat.mul_add_mod,
                Nat.div_eq_of_lt (by omega : e - 1 < e), Nat.mod_eq_of_lt (by omega : e - 1 < e)]
              have hltRem : t / e - (550 + k1) - 1 < n - 49 - k1 := by
                by_cases hk2_zero : k2 = 0
                · dsimp only [b2] at hup; omega
                · have hk2_one : k2 = 1 := by omega
                  have hge : 400 - 100*q ≤ n := by
                    dsimp only [k2, finalPExtra] at hk2_one
                    split at hk2_one <;> simp_all
                  omega
              omega
          by_cases hp : (t - (550*e + k1*e) - 1) / e < n - 49 - k1 ∧
              (t - (550*e + k1*e) - 1) % e + 1 = e
          · rw [if_pos hp, if_pos (hiff.mp hp)]
          · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
        · by_cases h5 : t ≤ (900 - 100*q)*e + k2*e
          · have hk2_eq : k2 = 1 := by
              by_contra hne
              have h0 : k2 = 0 := by omega
              rw [h0, Nat.zero_mul, Nat.add_zero] at h5
              omega
            have ho : o = .oldWaitersFirst ∧ 400 - 100*q ≤ n := by
              dsimp only [k2, finalPExtra] at hk2_eq
              split at hk2_eq <;> simp_all
            have htMax : t ≤ (901 - 100*q)*e := by rw [hk2_eq, Nat.one_mul] at h5; omega
            have hcut := first_sender_final_P_cut o a n he hq hls hlS hv ha hps hpS hpl
              hquiet1 hP1 hquiet2
            rw [if_neg (by omega : ¬ n < 399 - 100*q),
              show n - (399 - 100*q) = (n - (400 - 100*q)) + 1 by omega] at hcut
            have hsig := tie_slot_signal o a (List.replicate n (l::lt), v)
              ((900 - 100*q)*e) (n - (400 - 100*q)) (t - (900 - 100*q)*e - 1)
              hls hlS hps hpl hlt hcut hP2 ho.1
              (fun i hi => hquiet3 _ (by omega) (by omega)) (by omega)
            rw [show (900 - 100*q)*e + 1 + (t - (900 - 100*q)*e - 1) = t by omega] at hsig
            rw [hsig]
            have hiff : (t - (900 - 100*q)*e - 1 + 1 = e) ↔
                (t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ b1) ∨
                  (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))) := by
              constructor
              · intro heq
                have htEq : t = (901 - 100*q)*e := by omega
                rw [htEq, Nat.mul_mod_left, Nat.mul_div_cancel _ he]
                refine ⟨rfl, Or.inr ⟨by omega, ?_⟩⟩
                dsimp only [b2]; rw [hk2_eq]; omega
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
                rw [hdiv] at hte
                omega
            by_cases hp : t - (900 - 100*q)*e - 1 + 1 = e
            · rw [if_pos hp, if_pos (hiff.mp hp)]
            · rw [if_neg hp, if_neg (fun h => hp (hiff.mpr h))]
          · let tStart := (900 - 100*q)*e + k2*e + 1
            have hStart := first_sender_final_P_start o a n he hq hls hlS hv ha hps hpS hpl
              hquiet1 hP1 hquiet2 hP2 hquiet3
            have hlt500 : t - tStart < 500*e := by
              dsimp only [tStart]; omega
            conv_lhs => rw [show t = tStart + (t - tStart) by dsimp only [tStart]; omega]
            rw [feed_add, hStart, feed_busy _ _ _ _ _ _ _ _ hlt500]
            have hfalse : ¬ (t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ b1) ∨
                (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))) := by
              rintro ⟨hm, hrange⟩
              have hte : (t / e) * e = t := by
                have hdm := Nat.div_add_mod t e
                rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
                exact hdm
              have hgt : 900 - 100*q + k2 < t / e := by
                by_contra hle
                have := Nat.mul_le_mul_right e (show t / e ≤ 900 - 100*q + k2 by omega)
                rw [Nat.add_mul] at this
                omega
              rcases hrange with ⟨_, h⟩ | ⟨_, h⟩
              · dsimp only [b1] at h; omega
              · dsimp only [b2] at h; omega
            rw [if_neg hfalse]
            simp [completed]

/-- Every sender completion in `(0, 900*e]` is a low job on the `e`-grid
at or before `(901 - 100*q)*e`, leaving at least `99*e` ticks before the
frame boundary. -/
theorem first_sender_completion_grid (o : EventOrder) (a : ℕ → List Job) (n t : ℕ) {j : Job}
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l) (hlt : lt ≠ [])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [[p]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP2 : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = [])
    (ht0 : 0 < t) (ht900 : t ≤ 900*e)
    (hcomp : completed s (feed N s o a (List.replicate n (l::lt), v) t).2 = some j) :
    j = lt ∧ e ∣ t ∧ t ≤ (901 - 100*q)*e := by
  have hsig := first_sender_completion_signal o a n t he hq hls hlS hv ha hps hpS hpl hlt
    hquiet1 hP1 hquiet2 hP2 hquiet3 ht0 ht900
  dsimp only at hsig
  rw [hsig] at hcomp
  split at hcomp
  · rename_i hc
    cases hcomp
    obtain ⟨hm, hrange⟩ := hc
    have hk1 := firstPExtra_le_one o n
    have hk2 := finalPExtra_le_one o q n
    have hdiv : t / e ≤ 901 - 100*q := by
      rcases hrange with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hte : (t / e) * e = t := by
      have hdm := Nat.div_add_mod t e
      rw [hm, Nat.add_zero, Nat.mul_comm] at hdm
      exact hdm
    exact ⟨rfl, Nat.dvd_iff_mod_eq_zero.mpr hm, hte ▸ Nat.mul_le_mul_right e hdiv⟩
  · cases hcomp

private theorem countP_range_mul_grid (e : ℕ) (he : 0 < e) (P : ℕ → Bool) (Q : ℕ → Bool)
    (M : ℕ) (h : ∀ t < M * e, P t = (decide (0 < t ∧ t % e = 0) && Q (t / e))) :
    (List.range (M * e)).countP P = (List.range M).countP (fun i => decide (0 < i) && Q i) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hle : M * e ≤ (M + 1) * e := Nat.mul_le_mul_right e (Nat.le_succ M)
    rw [Nat.succ_mul, List.range_add, List.countP_append, List.countP_map,
      ih (fun t ht => h t (by omega)), List.range_succ, List.countP_append]
    congr 1
    have hblock : ((List.range e).countP (P ∘ (M * e + ·))) =
        if (decide (0 < M) && Q M) = true then 1 else 0 := by
      cases e with
      | zero => omega
      | succ e' =>
        rw [List.range_succ_eq_map, List.countP_cons, List.countP_map]
        have htail : (List.range e').countP ((P ∘ (M * (e' + 1) + ·)) ∘ Nat.succ) = 0 := by
          rw [List.countP_eq_zero]
          intro j hj
          have hjlt : j < e' := List.mem_range.mp hj
          simp only [Function.comp_apply]
          have hlt : M * (e' + 1) + (j + 1) < (M + 1) * (e' + 1) := by
            rw [Nat.succ_mul]; omega
          rw [h _ hlt]
          have hmod : (M * (e' + 1) + (j + 1)) % (e' + 1) = j + 1 := by
            rw [Nat.mul_comm M, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
          simp [hmod]
        rw [htail, Nat.zero_add]
        have hlt0 : M * (e' + 1) < (M + 1) * (e' + 1) := by rw [Nat.succ_mul]; omega
        have h0 : (P ∘ (M * (e' + 1) + ·)) 0 = (decide (0 < M) && Q M) := by
          simp only [Function.comp_apply, Nat.add_zero]
          rw [h _ hlt0, Nat.mul_mod_left, Nat.mul_div_cancel _ (by omega)]
          have hpos : (0 < M * (e' + 1)) ↔ (0 < M) := by
            constructor
            · intro hm; by_contra h0; simp [show M = 0 by omega] at hm
            · intro hm; exact Nat.mul_pos hm (by omega)
          simp [hpos]
        simp only [h0]
    rw [hblock]
    simp

private theorem countP_range_interval (a b M : ℕ) (hab : a ≤ b) :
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

private theorem countP_or_disjoint {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x ∈ l, ¬ (p x = true ∧ q x = true)) :
    l.countP (fun x => p x || q x) = l.countP p + l.countP q := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    have hx := h x (by simp)
    have hrest := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    cases hp : p x <;> cases hq : q x <;> simp_all <;> omega

/-- Exact count of low completions in `(0, 900*e)` during frame zero, and
exact conservation with the waiting lows at the pre-tick cut `900*e`. -/
theorem first_sender_completion_count (o : EventOrder) (a : ℕ → List Job) (n : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l) (hlt : lt ≠ [])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [[p]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP2 : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    let delivered := min (n + 1) (400 - 100*q + finalPExtra o q n)
    (List.range (900*e)).countP
      (fun t => decide (0 < t ∧ completed s (feed N s o a (List.replicate n (l::lt), v) t).2 = some lt)) =
      delivered ∧
    (n - (399 - 100*q) - finalPExtra o q n) + delivered = n + 1 := by
  dsimp only
  let k1 := firstPExtra o n
  let k2 := finalPExtra o q n
  let b1 := min (n + 1) (50 + k1)
  let b2 := min (n - 49 - k1) (350 - 100*q - k1) + k2
  have hk1 := firstPExtra_le_one o n
  have hk2 := finalPExtra_le_one o q n
  have hq3 : 1 ≤ q ∧ q ≤ 3 := hq
  let Q : ℕ → Bool := fun i =>
    decide (0 < i ∧ i ≤ b1) || decide (550 + k1 < i ∧ i ≤ 550 + k1 + b2)
  have hgrid : ∀ t < 900*e,
      decide (0 < t ∧ completed s (feed N s o a (List.replicate n (l::lt), v) t).2 = some lt) =
      (decide (0 < t ∧ t % e = 0) && Q (t / e)) := by
    intro t ht
    by_cases ht0 : 0 < t
    · rw [first_sender_completion_signal o a n t he hq hls hlS hv ha hps hpS hpl hlt
        hquiet1 hP1 hquiet2 hP2 hquiet3 ht0 (by omega)]
      dsimp only [Q]
      by_cases hc : t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ b1) ∨
          (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))
      · rw [if_pos hc]
        rcases hc with ⟨hm, hr | hr⟩ <;> simp [ht0, hm, show 0 < t / e by omega, hr.1, hr.2]
      · rw [if_neg hc]
        have hnrhs : (decide (0 < t ∧ t % e = 0) &&
            (decide (0 < t / e ∧ t / e ≤ b1) || decide (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2))) = false := by
          by_cases hm : t % e = 0
          · have h1 : decide (0 < t / e ∧ t / e ≤ b1) = false :=
              decide_eq_false (fun h => hc ⟨hm, Or.inl ⟨by omega, h.2⟩⟩)
            have h2 : decide (550 + k1 < t / e ∧ t / e ≤ 550 + k1 + b2) = false :=
              decide_eq_false (fun h => hc ⟨hm, Or.inr h⟩)
            rw [h1, h2]
            simp
          · have h0 : decide (0 < t ∧ t % e = 0) = false := decide_eq_false (fun h => hm h.2)
            rw [h0]
            rfl
        rw [hnrhs]
        simp
    · simp [ht0]
  have hsum : (List.range (900*e)).countP
      (fun t => decide (0 < t ∧ completed s (feed N s o a (List.replicate n (l::lt), v) t).2 = some lt)) =
      b1 + b2 := by
    rw [countP_range_mul_grid e he _ Q 900 hgrid]
    have hsimp : (fun i => decide (0 < i) && Q i) =
        fun i => decide (0 < i ∧ i ≤ b1) || decide (550 + k1 < i ∧ i ≤ 550 + k1 + b2) := by
      funext i
      dsimp only [Q]
      by_cases hi : 0 < i
      · simp [hi]
      · simp [hi, show ¬ (550 + k1 < i) by omega]
    rw [hsimp, countP_or_disjoint]
    · rw [countP_range_interval 0 b1 900 (by omega),
        countP_range_interval (550 + k1) (550 + k1 + b2) 900 (by omega)]
      have hb1 : b1 ≤ 899 := by dsimp only [b1]; omega
      have hb2 : 550 + k1 + b2 ≤ 899 := by dsimp only [b2]; omega
      omega
    · intro x _ hboth
      simp only [decide_eq_true_eq] at hboth
      dsimp only [b1] at hboth
      omega
  have htot : b1 + b2 = min (n + 1) (400 - 100*q + k2) := by
    have hk2_impl : k2 = 1 → 400 - 100*q ≤ n := by
      intro h; dsimp only [k2, finalPExtra] at h; split at h <;> simp_all
    dsimp only [b1, b2]
    by_cases h : k2 = 1
    · have := hk2_impl h; omega
    · have : k2 = 0 := by omega
      omega
  have hcons : (n - (399 - 100*q) - k2) + min (n + 1) (400 - 100*q + k2) = n + 1 := by
    have hk2_impl : k2 = 1 → 400 - 100*q ≤ n := by
      intro h; dsimp only [k2, finalPExtra] at h; split at h <;> simp_all
    by_cases h : k2 = 1
    · have := hk2_impl h; omega
    · have : k2 = 0 := by omega
      omega
  exact ⟨hsum.trans htot, hcons⟩

/-- Exact count of low completions after the first P clears and up to the
final P release `(550*e + firstPExtra o n * e, (900 - 100*q)*e]`. -/
theorem first_sender_second_window_count (o : EventOrder) (a : ℕ → List Job) (n : ℕ)
    (he : 0 < e) (hq : 1 ≤ q ∧ q ≤ 3)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpS : N.service p = 500*e) (hpl : p < l) (hlt : lt ≠ [])
    (hquiet1 : ∀ i, 0 < i → i < 50*e → a i = []) (hP1 : a (50*e) = [[p]])
    (hquiet2 : ∀ i, 50*e < i → i < (900 - 100*q)*e → a i = [])
    (hP2 : a ((900 - 100*q)*e) = [[p]])
    (hquiet3 : ∀ i, (900 - 100*q)*e < i → i < 900*e → a i = []) :
    let k1 := firstPExtra o n
    (List.range ((900 - 100*q)*e + 1)).countP
      (fun t => decide (550*e + k1*e < t ∧
        completed s (feed N s o a (List.replicate n (l::lt), v) t).2 = some lt)) =
      min (n - 49 - k1) (350 - 100*q - k1) := by
  dsimp only
  let k1 := firstPExtra o n
  let k2 := finalPExtra o q n
  let m2 := min (n - 49 - k1) (350 - 100*q - k1)
  have hk1 := firstPExtra_le_one o n
  have hk2 := finalPExtra_le_one o q n
  have hk1E := Nat.mul_le_mul_right e hk1
  have hq3 : 1 ≤ q ∧ q ≤ 3 := hq
  obtain ⟨_, hq600, hq800, _, _⟩ := mul_bound_q e q hq
  let M := 900 - 100*q + 1
  have hM : (900 - 100*q)*e + 1 ≤ M * e := by
    dsimp only [M]; rw [Nat.add_mul, Nat.one_mul]; omega
  let P : ℕ → Bool := fun t => decide (550*e + k1*e < t ∧ t ≤ (900 - 100*q)*e ∧
    completed s (feed N s o a (List.replicate n (l::lt), v) t).2 = some lt)
  have heq1 : (List.range ((900 - 100*q)*e + 1)).countP
      (fun t => decide (550*e + k1*e < t ∧
        completed s (feed N s o a (List.replicate n (l::lt), v) t).2 = some lt)) =
      (List.range (M * e)).countP P := by
    have hsplit : M * e = ((900 - 100*q)*e + 1) + (M * e - ((900 - 100*q)*e + 1)) := by omega
    conv_rhs => rw [hsplit, List.range_add, List.countP_append]
    have htail : ((List.range (M * e - ((900 - 100*q)*e + 1))).map
        ((900 - 100*q)*e + 1 + ·)).countP P = 0 := by
      rw [List.countP_eq_zero]
      intro t ht
      rcases List.mem_map.mp ht with ⟨j, _, rfl⟩
      simp [P]
      omega
    rw [htail, Nat.add_zero]
    apply List.countP_congr
    intro t ht
    have hle : t ≤ (900 - 100*q)*e := by have := List.mem_range.mp ht; omega
    simp [P, hle]
  rw [heq1]
  let Q : ℕ → Bool := fun i => decide (550 + k1 < i ∧ i ≤ 550 + k1 + m2)
  have hgrid : ∀ t < M * e, P t = (decide (0 < t ∧ t % e = 0) && Q (t / e)) := by
    intro t ht
    by_cases hwin : 550*e + k1*e < t ∧ t ≤ (900 - 100*q)*e
    · rw [show P t = decide (completed s (feed N s o a (List.replicate n (l::lt), v) t).2 = some lt)
        by simp [P, hwin.1, hwin.2]]
      rw [first_sender_completion_signal o a n t he hq hls hlS hv ha hps hpS hpl hlt
        hquiet1 hP1 hquiet2 hP2 hquiet3 (by omega) (by omega)]
      dsimp only [Q]
      have hdivGe : 550 + k1 ≤ t / e := by
        have hmul : (550 + k1)*e ≤ t := by rw [Nat.add_mul]; omega
        have := Nat.div_le_div_right (c := e) hmul
        simpa [Nat.mul_div_cancel _ he] using this
      have hdivLe : t / e ≤ 900 - 100*q := by
        have := Nat.div_le_div_right (c := e) hwin.2
        simpa [Nat.mul_div_cancel _ he] using this
      by_cases hm : t % e = 0
      · have hpos : 0 < t := by omega
        by_cases hr : 550 + k1 < t / e ∧ t / e ≤ 550 + k1 + m2
        · have hcond : t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ min (n + 1) (50 + firstPExtra o n)) ∨
              (550 + firstPExtra o n < t / e ∧
                t / e ≤ 550 + firstPExtra o n +
                  (min (n - 49 - firstPExtra o n) (350 - 100*q - firstPExtra o n) + finalPExtra o q n))) := by
            refine ⟨hm, Or.inr ⟨hr.1, ?_⟩⟩
            dsimp only [m2, k1] at hr; omega
          rw [if_pos hcond]
          simp [hpos, hm, hr.1, hr.2]
        · have hcond : ¬ (t % e = 0 ∧ ((1 ≤ t / e ∧ t / e ≤ min (n + 1) (50 + firstPExtra o n)) ∨
              (550 + firstPExtra o n < t / e ∧
                t / e ≤ 550 + firstPExtra o n +
                  (min (n - 49 - firstPExtra o n) (350 - 100*q - firstPExtra o n) + finalPExtra o q n)))) := by
            rintro ⟨_, h1 | h2⟩
            · dsimp only [k1] at hdivGe; omega
            · apply hr
              dsimp only [m2, k1]
              refine ⟨h2.1, ?_⟩
              by_cases hk2_zero : finalPExtra o q n = 0
              · omega
              · have hk2_one : finalPExtra o q n = 1 := by omega
                have hge : 400 - 100*q ≤ n := by
                  simp only [finalPExtra] at hk2_one
                  split at hk2_one <;> simp_all
                omega
          rw [if_neg hcond]
          simp [hpos, hm, hr]
      · simp [hm]
    · have hPfalse : P t = false := by
        simp only [P, decide_eq_false_iff_not]; tauto
      rw [hPfalse]
      symm
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Q]
      by_cases hm : 0 < t ∧ t % e = 0
      · right
        have hte : (t / e) * e = t := by
          have hdm := Nat.div_add_mod t e
          rw [hm.2, Nat.add_zero, Nat.mul_comm] at hdm
          exact hdm
        rintro ⟨hgt, hle⟩
        have h1 : 550*e + k1*e < t := by
          have := Nat.mul_le_mul_right e (show 550 + k1 + 1 ≤ t / e by omega)
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at this
          omega
        have h2 : t ≤ (900 - 100*q)*e := by
          have := Nat.mul_le_mul_right e (show t / e ≤ 900 - 100*q by dsimp only [m2] at hle; omega)
          omega
        exact hwin ⟨h1, h2⟩
      · left; exact hm
  rw [countP_range_mul_grid e he P Q M hgrid]
  have hsimp : (fun i => decide (0 < i) && Q i) = fun i => decide (550 + k1 < i ∧ i ≤ 550 + k1 + m2) := by
    funext i; dsimp only [Q]; by_cases hi : 0 < i <;> simp [hi]; omega
  rw [hsimp, countP_range_interval (550 + k1) (550 + k1 + m2) M (by omega)]
  dsimp only [M, m2]; omega

end FirstSenderEnd

-- Controls with e = 1, q = 3 (first P at 50, final P at 600, frame end at 900).
private def resetNet : Network := (50, [(0, 500), (0, 1), (1, 1)], [])
private def resetTape (t : ℕ) : List Job :=
  if t = 0 then [[1, 2]] else if t = 50 then [[0]] else if t = 600 then [[0]] else []
private def resetSender (o : EventOrder) (n t : ℕ) : Queues :=
  feed resetNet 0 o resetTape (List.replicate n [1, 2], []) t

-- Stock 49 and 50 at carried P completion (ticks 550..552).
example (o : EventOrder) :
    resetSender o 49 550 = ([], [⟨0, [0], 1⟩]) ∧
    resetSender o 49 551 = ([], []) := by cases o <;> decide +kernel

example :
    resetSender .arrivalsFirst 50 550 = ([[1, 2]], [⟨0, [0], 1⟩]) ∧
    resetSender .arrivalsFirst 50 551 = ([], [⟨0, [1, 2], 1⟩]) ∧
    resetSender .oldWaitersFirst 50 551 = ([], [⟨0, [0], 1⟩]) ∧
    resetSender .oldWaitersFirst 50 552 = ([], []) := by decide +kernel

-- One-frame reset with stock 2 under both event orders (residual 200 + 1 = 201).
example (o : EventOrder) :
    resetSender o 2 900 = ([], [⟨0, [0], 201⟩]) := by cases o <;> decide +kernel

-- Boundary stock 99 vs 100 at final P release (q = 3, cap = 100).
example (o : EventOrder) :
    resetSender o 99 600 = ([], [⟨0, [1, 2], 1⟩]) ∧
    resetSender o 99 900 = ([], [⟨0, [0], 201⟩]) := by cases o <;> decide +kernel

example :
    resetSender .arrivalsFirst 100 900 = ([[1, 2]], [⟨0, [0], 201⟩]) ∧
    resetSender .oldWaitersFirst 100 900 = ([], [⟨0, [0], 202⟩]) := by decide +kernel

#print axioms first_sender_P_end
#print axioms first_sender_after_P
#print axioms first_sender_second_window_signal
#print axioms first_sender_final_P_cut
#print axioms first_sender_final_P_start
#print axioms first_sender_frame_end
#print axioms first_sender_one_frame_reset
#print axioms first_sender_completion_signal
#print axioms first_sender_completion_grid
#print axioms first_sender_completion_count
#print axioms first_sender_second_window_count

end QueueLocal
