import ReceiverLocal

namespace QueueLocal

open Challenge

section Low

variable {N : Network} {s l : ℕ} {tail : Job}
local notation "L" => (l :: tail)
local notation "E" => (N.service l)

private def lowState (n : ℕ) : Queues := (List.replicate n L, [⟨s,L,E⟩])

private theorem silent_one_low (o : EventOrder) (n : ℕ) (he : 0 < E)
    (hs : N.station l = s) :
    silent N s o E (lowState (N := N) (s := s) (l := l) (tail := tail) (n+1)) =
      lowState (N := N) (s := s) (l := l) (tail := tail) n := by
  have hb := silent_busy N s o (List.replicate (n+1) L) L E (E-1) (by omega)
  rw [show E-(E-1) = 1 by omega] at hb
  have step : silent N s o E (lowState (N := N) (s := s) (l := l) (tail := tail) (n+1)) =
    tickLocal N s o (silent N s o (E-1) (lowState (N := N) (s := s) (l := l) (tail := tail) (n+1))) [] :=
    congrArg (fun k => silent N s o k (lowState (N := N) (s := s) (l := l) (tail := tail) (n+1)))
      (show E = (E-1)+1 by omega)
  have hw : NoBetter N s l L (List.replicate (n+1) L) := by
    intro j hj c jt hh _
    have h : j = L := (List.mem_replicate.mp hj).2
    rw [h] at hh ⊢
    cases hh
    exact ⟨le_rfl, fun _ => rfl⟩
  rw [step]
  unfold lowState
  rw [hb, tick_start_old_minimum o hs rfl (by simp) hw (by simp [NoBetter])]
  simp [List.replicate_succ]

private theorem silent_low_blocks (o : EventOrder) (n k : ℕ) (hk : k ≤ n)
    (he : 0 < E) (hs : N.station l = s) :
    silent N s o (k*E) (lowState (N := N) (s := s) (l := l) (tail := tail) n) =
      lowState (N := N) (s := s) (l := l) (tail := tail) (n-k) := by
  induction k with
  | zero => simp [silent]
  | succ k ih =>
    rw [Nat.succ_mul, silent_add, ih (by omega), show n-k = (n-(k+1))+1 by omega]
    exact silent_one_low o _ he hs

/-- State during the next low service after `k` whole services. `n` is
the number waiting at the beginning, in addition to the active job. -/
theorem silent_low_at (o : EventOrder) (n k j : ℕ) (hk : k ≤ n) (hj : j < E)
    (hs : N.station l = s) :
    silent N s o (k*E+j) (List.replicate n L, [⟨s,L,E⟩]) =
      (List.replicate (n-k) L, [⟨s,L,E-j⟩]) := by
  rw [silent_add, show (List.replicate n L, [⟨s,L,E⟩]) = lowState n from rfl,
    silent_low_blocks o n k hk (by omega) hs, lowState]
  exact silent_busy N s o _ _ _ _ hj

/-- `completed` reads the state one tick before the outgoing batch. -/
theorem silent_low_completes (o : EventOrder) (n k : ℕ) (hk : k ≤ n)
    (he : 0 < E) (hs : N.station l = s) (htail : tail ≠ []) :
    completed s (silent N s o ((k+1)*E-1) (List.replicate n L, [⟨s,L,E⟩])).2 =
      some tail := by
  rw [show (k+1)*E-1 = k*E+(E-1) by rw [Nat.add_mul]; omega,
    silent_low_at o n k (E-1) hk (by omega) hs, show E-(E-1) = 1 by omega]
  simp [completed, htail]

/-- The full completion signal of an uninterrupted low block. There is
no completion between grid points or once the initial stock is gone. -/
theorem silent_low_completion_signal (o : EventOrder) (n t : ℕ)
    (he : 0 < E) (hs : N.station l = s) (htail : tail ≠ []) :
    completed s (silent N s o t (List.replicate n L, [⟨s,L,E⟩])).2 =
      if t/E ≤ n ∧ t%E+1 = E then some tail else none := by
  have hmod := Nat.mod_lt t he
  have hdiv : t/E*E + t%E = t := by
    simpa only [Nat.mul_comm] using Nat.div_add_mod t E
  by_cases hk : t/E ≤ n
  · conv_lhs => rw [← hdiv]
    rw [silent_low_at o n (t/E) (t%E) hk hmod hs]
    by_cases h : t%E+1 = E
    · simp [completed, htail, hk, h, show E-t%E = 1 by omega]
    · simp [completed, hk, h, show E-t%E ≠ 1 by omega]
  · have hend : E+n*E ≤ t := by
      have hm := Nat.mul_le_mul_right E (show n+1 ≤ t/E by omega)
      rw [Nat.succ_mul] at hm
      omega
    have h : silent N s o t (List.replicate n L, [⟨s,L,E⟩]) = ([],[]) := by
      conv_lhs => rw [← Nat.add_sub_of_le hend]
      rw [silent_add, drain_low N s l tail o n E he he hs, silent_idle]
    simp [h, completed, hk]

end Low

/-- The first two low completions fit strictly before the final P release.
With a detector delay of at most one low service, their arrivals precede
the receiver's slot at offset eight. `e` is one low-service duration. -/
theorem later_early_deadline (e q d transit k : ℕ) (he : 0 < e)
    (hq : 1 ≤ q ∧ q ≤ 3) (hd : d ≤ e) (ht : transit ≤ e) (hk : k < 2) :
    (700-100*q)*e+d+(k+1)*e < (900-100*q)*e ∧
    (700-100*q)*e+d+(k+1)*e+transit < 800*e := by
  obtain ⟨hq1,hq3⟩ := hq
  interval_cases q <;> interval_cases k <;> simp <;> omega

/-- A low completion no later than the start of the final P block
reaches the receiver before offset nine. The premise allows one extra
low service when old-waiters-first postpones the final P start. -/
theorem later_transport_cut (e q departure transit : ℕ) (he : 0 < e)
    (hq : 1 ≤ q ∧ q ≤ 3) (hd : departure ≤ (900-100*q)*e+e) (ht : transit ≤ e) :
    departure+transit < 900*e := by
  obtain ⟨hq1,hq3⟩ := hq
  interval_cases q <;> simp at hd <;> omega

/-- Start with `b+1` low jobs after the earlier control work has cleared.
Each of the first `min (b+1) 2` completions yields a routed batch before
the next P release. Adding the detector delay gives a strict deadline. -/
theorem later_window_first_deliveries {N : Network} {s l : ℕ} {tail : Job}
    (o : EventOrder) (b e q d transit k : ℕ) (he : 0 < e) (hsvc : N.service l = e)
    (hs : N.station l = s) (htail : tail ≠ [])
    (hq : 1 ≤ q ∧ q ≤ 3) (hd : d ≤ e) (ht : transit ≤ e) (hk : k < min (b+1) 2) :
    completed s (silent N s o ((k+1)*e-1)
      (List.replicate b (l :: tail), [⟨s,l :: tail,e⟩])).2 = some tail ∧
    (700-100*q)*e+d+(k+1)*e < (900-100*q)*e ∧
    (700-100*q)*e+d+(k+1)*e+transit < 800*e := by
  obtain ⟨hb,h2⟩ := lt_min_iff.mp hk
  refine ⟨?_, later_early_deadline e q d transit k he hq hd ht h2⟩
  simpa only [hsvc] using silent_low_completes o b k (by omega) (hsvc ▸ he) hs htail

private def checkLow : Network := (1, [(0,2),(1,1)], [])
private def checkInitial : Queues := ([[0,1]], [⟨0,[0,1],2⟩])

example (o : EventOrder) :
    (List.range 6).map (fun t => completed 0 (silent checkLow 0 o t checkInitial).2) =
      [none, some [1], none, some [1], none, none] := by cases o <;> decide +kernel

#print axioms silent_low_completion_signal
#print axioms later_transport_cut
#print axioms later_window_first_deliveries

end QueueLocal
