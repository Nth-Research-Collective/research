import FirstDelivery

namespace QueueLocal

open Challenge

private theorem first_quiet_silent {N : Network} {s l : ℕ} {lt : Job} {v : List Service}
    (o : EventOrder) (a : ℕ → List Job) (n t : ℕ) (ht : 0 < t)
    (hls : N.station l = s) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hquiet : ∀ i, 0 < i → i < t → a i = []) :
    feed N s o a (List.replicate n (l::lt),v) t =
      silent N s o (t-1) (List.replicate n (l::lt), [⟨s,l::lt,N.service l⟩]) := by
  have hfirst : feed N s o a (List.replicate n (l::lt),v) 1 =
      (List.replicate n (l::lt), [⟨s,l::lt,N.service l⟩]) := by
    rw [feed, feed, ha, tick_first_low o n hls hv]
  have hsplit := feed_add N s o a (List.replicate n (l::lt),v) 1 (t-1)
  rw [show 1+(t-1) = t by omega, hfirst, feed_eq_silent N s o (fun i => a (1+i)) _ (t-1)
    (fun i hi => hquiet (1+i) (by omega) (by omega))] at hsplit
  exact hsplit

/-- Before the first P release, either the low stock has cleared, or
the fiftieth low is about to complete. There were `n` old lows at tick 0. -/
theorem first_sender_half_cut {N : Network} {s l e : ℕ} {lt : Job} {v : List Service}
    (o : EventOrder) (a : ℕ → List Job) (n : ℕ) (he : 0 < e)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hquiet : ∀ i, 0 < i → i < 50*e → a i = []) :
    feed N s o a (List.replicate n (l::lt),v) (50*e) =
      if n < 49 then ([],[]) else (List.replicate (n-49) (l::lt),[⟨s,l::lt,1⟩]) := by
  rw [first_quiet_silent o a n (50*e) (by omega) hls hv ha hquiet]
  by_cases hn : n < 49
  · rw [if_pos hn]
    have hfit : N.service l+n*N.service l ≤ 50*e-1 := by
      rw [hlS]
      have h := Nat.mul_le_mul_right e (show n ≤ 48 by omega)
      omega
    have hpos : 0 < N.service l := by rw [hlS]; exact he
    rw [← Nat.add_sub_of_le hfit, silent_add, drain_low N s l lt o n (N.service l)
      hpos hpos hls, silent_idle]
  · rw [if_neg hn]
    have ha50 : 50*e-1 = 49*N.service l+(e-1) := by rw [hlS]; omega
    rw [ha50, silent_low_at o n 49 (e-1) (by omega) (by omega) hls, hlS,
      show e-(e-1) = 1 by omega]

/-- The extra low slot at the release tie is used only under
old-waiters-first, and only if a low is still waiting. -/
def firstPExtra (o : EventOrder) (n : ℕ) : ℕ :=
  if o = .oldWaitersFirst ∧ 50 ≤ n then 1 else 0

theorem first_sender_P_start {N : Network} {s p l e : ℕ} {pt lt : Job} {v : List Service}
    (o : EventOrder) (a : ℕ → List Job) (n : ℕ) (he : 0 < e)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpl : p < l)
    (hquiet : ∀ i, 0 < i → i < 50*e → a i = []) (hP : a (50*e) = [p::pt])
    (hafter : ∀ i, 50*e < i → i ≤ 51*e → a i = []) :
    feed N s o a (List.replicate n (l::lt),v) (50*e+firstPExtra o n*e+1) =
      (List.replicate (n-49-firstPExtra o n) (l::lt),[⟨s,p::pt,N.service p⟩]) := by
  let z : Queues := (List.replicate n (l::lt),v)
  let k := firstPExtra o n
  have hk : k ≤ 1 := by simp only [k, firstPExtra]; split <;> decide
  have hkE := Nat.mul_le_mul_right e hk
  have h50 := first_sender_half_cut o a n he hls hlS hv ha hquiet
  have hsplit := feed_add N s o a z (50*e+1) (k*e)
  have hpost (i) (hi : i < k*e) : a (50*e+1+i) = [] := by
    exact hafter _ (by omega) (by omega)
  rw [feed_eq_silent N s o _ _ (k*e) hpost, feed] at hsplit
  change feed N s o a z (50*e+k*e+1) = _
  rw [Nat.add_right_comm (50*e) (k*e) 1, hsplit]
  dsimp only [z]
  rw [h50, hP]
  by_cases hn : n < 49
  · have hrest : n-49 = 0 := by omega
    have hzero : k = 0 := by simp [k, firstPExtra, show ¬ 50 ≤ n by omega]
    rw [if_pos hn, hzero, hrest]
    simpa only [Nat.zero_mul, silent, Nat.zero_sub, List.replicate_zero] using
      tick_release_idle N s p pt o hps
  · rw [if_neg hn]
    have hdelay := (release_tie_delay N s p l pt lt o (n-49) (hlS ▸ he) hls hps hpl).2
    cases o with
    | arrivalsFirst =>
      simpa [k, firstPExtra, hlS] using hdelay
    | oldWaitersFirst =>
      cases hrest : n-49 with
      | zero => simpa [k, firstPExtra, hrest, show ¬ 50 ≤ n by omega] using hdelay
      | succ j => simpa [k, firstPExtra, hrest, hlS, Nat.ne_of_gt he, show 50 ≤ n by omega] using hdelay

/-- Once P starts, it stays active through the cut before its completion.
The arrivals during this service only add to its waiting queue. -/
theorem first_sender_P_window {N : Network} {s p l e : ℕ} {pt lt : Job} {v : List Service}
    (o : EventOrder) (a : ℕ → List Job) (n : ℕ) (he : 0 < e)
    (hls : N.station l = s) (hlS : N.service l = e) (hv : advance v = []) (ha : a 0 = [l::lt])
    (hps : N.station p = s) (hpl : p < l)
    (hquiet : ∀ i, 0 < i → i < 50*e → a i = []) (hP : a (50*e) = [p::pt])
    (hafter : ∀ i, 50*e < i → i ≤ 51*e → a i = []) (j : ℕ) (hj : j < N.service p) :
    let t := 50*e+firstPExtra o n*e+1
    feed N s o a (List.replicate n (l::lt),v) (t+j) =
      (List.replicate (n-49-firstPExtra o n) (l::lt) ++ gathered (fun i => a (t+i)) j,
        [⟨s,p::pt,N.service p-j⟩]) := by
  dsimp only
  rw [feed_add, first_sender_P_start o a n he hls hlS hv ha hps hpl hquiet hP hafter]
  exact feed_busy _ _ _ _ _ _ _ _ hj

private def tieNetwork : Network := (1, [(0,5),(0,1),(1,1)], [])
private def tieSender (o : EventOrder) (n t : ℕ) : Queues :=
  feed tieNetwork 0 o (fun i => if i = 0 then [[1,2]] else if i = 50 then [[0]] else [])
    (List.replicate n [1,2],[]) t

example (o : EventOrder) : tieSender o 48 51 = ([],[⟨0,[0],5⟩]) ∧
    tieSender o 49 51 = ([],[⟨0,[0],5⟩]) := by cases o <;> decide +kernel

example : tieSender .arrivalsFirst 50 51 = ([[1,2]],[⟨0,[0],5⟩]) ∧
    tieSender .oldWaitersFirst 50 51 = ([[0]],[⟨0,[1,2],1⟩]) ∧
    tieSender .oldWaitersFirst 50 52 = ([],[⟨0,[0],5⟩]) := by decide +kernel

#print axioms first_sender_half_cut
#print axioms first_sender_P_start
#print axioms first_sender_P_window

end QueueLocal
