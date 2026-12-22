import ReceiverFirst
import FrameClosure

namespace QueueLocal

open Challenge

theorem gathered_count_mono (a : ℕ → List Job) (job : Job) {i j : ℕ} (hij : i ≤ j) :
    (gathered a i).count job ≤ (gathered a j).count job := by
  have h : gathered a j = gathered a i ++ gathered (fun k => a (i+k)) (j-i) := by
    simpa only [Nat.add_sub_of_le hij] using gathered_add a i (j-i)
  rw [h, List.count_append]
  omega

/-- Count actual jobs in batches before the cutoff. Strict increase prevents
one job from witnessing two deliveries. The batch at the cutoff is excluded. -/
theorem gathered_count_of_hits (a : ℕ → List Job) (job : Job) (time : ℕ → ℕ)
    (hmono : StrictMono time) (n cut : ℕ)
    (hcut : ∀ i < n, time i < cut) (hhit : ∀ i < n, job ∈ a (time i)) :
    n ≤ (gathered a cut).count job := by
  induction n generalizing cut with
  | zero => simp
  | succ n ih =>
    have hle := ih (time n) (fun i hi => hmono hi) (fun i hi => hhit i (by omega))
    have hpos := List.count_pos_iff.mpr (hhit n (Nat.lt_succ_self _))
    have hlast : n+1 ≤ (gathered a (time n+1)).count job := by
      rw [gathered, List.count_append]
      omega
    exact hlast.trans (gathered_count_mono a job (hcut n (Nat.lt_succ_self _)))

theorem completed_mem_station_input {N : Network} {src dst phase : ℕ} {job : Job}
    {v : ℕ → List Service} (hsrc : src ∈ N.stations) (hbel : belongs N dst job = true)
    (hcomp : completed src (v src) = some job) : job ∈ waitingAt N dst (arrivalsFrom N phase v) := by
  unfold waitingAt arrivalsFrom
  exact List.mem_filter.mpr ⟨List.mem_append_left _
    (List.mem_filterMap.mpr ⟨src,hsrc,hcomp⟩), hbel⟩

/-- A release at the endpoint of the quiet window cannot change the service
that completes there. The first fifty slots need only earlier silence. -/
theorem first_sender_nth_signal {N : Network} {s l stride : ℕ} {tail : Job} {v : List Service}
    (o : EventOrder) (a : ℕ → List Job) (n i : ℕ) (he : 0 < stride)
    (hls : N.station l = s) (hlS : N.service l = stride) (hv : advance v = [])
    (htail : tail ≠ []) (ha : a 0 = [l::tail]) (hi : i < min (n+1) 50)
    (hquiet : ∀ t, 0 < t → t < 50*stride → a t = []) :
    completed s (feed N s o a (List.replicate n (l::tail),v) (stride*(i+1))).2 = some tail := by
  have hin : i ≤ n := by have h := hi.trans_le (Nat.min_le_left _ _); omega
  have hi50 : i+1 ≤ 50 := hi.trans_le (Nat.min_le_right _ _)
  have htime : stride*(i+1) ≤ 50*stride := by
    simpa only [Nat.mul_comm stride 50] using Nat.mul_le_mul_left stride hi50
  rw [first_sender_quiet o a n (stride*(i+1)) (Nat.mul_pos he (by omega)) hls hv htail
    (by simpa [hlS] using he) ha (fun t hp ht => hquiet t hp (ht.trans_le htime)), hlS]
  have hpos : stride-1 < stride := by omega
  rw [show stride*(i+1)-1 = stride*i+(stride-1) by rw [Nat.mul_add, Nat.mul_one]; omega,
    Nat.mul_add_div he, Nat.mul_add_mod, Nat.div_eq_of_lt hpos, Nat.mod_eq_of_lt hpos, Nat.add_zero]
  simp [hin, show stride-1+1 = stride by omega]

/-- The first quiet window supplies the receiver through the frozen routing
function. The detector reads the sender view, not assigned transit bits.
Exact closure of these views on a concrete frame is a separate obligation. -/
theorem first_routed_high_count {N : Network} {src det recv l c h stride x : ℕ}
    (o : EventOrder) (sender : ℕ → List Job) (v0 : List Service) (n cut : ℕ)
    (phase : ℕ → ℕ) (v : ℕ → ℕ → List Service) (probes : ℕ → DetectorBlock)
    (fit : DetectorGridFits N det c stride x (routedGrid stride src [c,h] v probes))
    (hprobe : ∀ i, (probes i).probeTail ≠ []) (hdet : det ∈ N.stations)
    (hls : N.station l = src) (hlS : N.service l = stride) (hhs : N.station h = recv)
    (hv0 : advance v0 = []) (ha : sender 0 = [[l,c,h]])
    (hquiet : ∀ t, 0 < t → t < 50*stride → sender t = []) (hcut : 51*stride ≤ cut)
    (hsource : ∀ t ≤ 50*stride, v t src = (feed N src o sender (List.replicate n [l,c,h],v0) t).2)
    (hdetector : ∀ t < cut, v t det = (feed N det o
      (detectorGridTape stride x [c,h] (routedGrid stride src [c,h] v probes)) ([],[]) t).2) :
    min (n+1) 50 ≤ (gathered (fun t => waitingAt N recv (arrivalsFrom N (phase t) (v t))) cut).count [h] := by
  have hc : N.service c < stride := by have hclear := fit.clear 0; omega
  have he : 0 < stride := by omega
  let time := fun i => stride*(i+1)+N.service c
  have hbound (i : ℕ) (hi : i < min (n+1) 50) : stride*(i+1) ≤ 50*stride := by
    simpa only [Nat.mul_comm stride 50] using Nat.mul_le_mul_left stride
      (show i+1 ≤ 50 from hi.trans_le (Nat.min_le_right _ _))
  have hlt (i : ℕ) (hi : i < min (n+1) 50) : time i < cut := by
    have hb := hbound i hi
    dsimp [time]
    omega
  apply gathered_count_of_hits _ _ time (fun i j hij => Nat.add_lt_add_right
    (Nat.mul_lt_mul_of_pos_left (by omega) he) _) _ _ hlt
  intro i hi
  apply completed_mem_station_input hdet (by simp [belongs, hhs])
  rw [hdetector _ (hlt i hi)]
  have hs : completed src (v (stride*(i+1)) src) = some [c,h] := by
    rw [hsource _ (hbound i hi)]
    exact first_sender_nth_signal o sender n i he hls hlS hv0 (by simp) ha hi hquiet
  unfold time
  rw [detector_grid_signal fit o [h] (i+1) (N.service c) hc (by simp) (hprobe _)]
  simp [routedGrid, hs]

/-- The two queued Qs do not contribute to the old H stock. Use this link
with the count before the first H dispatch in `receiver_first_frame`. -/
theorem first_receiver_old_stock {a : ℕ → List Job} {q h r e mode : ℕ} {d : List Job}
    (hne : q ≠ h) (hctrl : (gathered a r).Perm ([q]::[q]::d))
    (hh : mode ≤ (gathered a (r+4*e)).count [h]) :
    mode ≤ (d ++ gathered (fun i => a (r+i)) (4*e)).count [h] := by
  rw [gathered_add, List.count_append, hctrl.count_eq [h]] at hh
  simpa [hne, Ne.symm hne] using hh

theorem first_receiver_cut_fits (stride mode : ℕ) :
    51*stride ≤ (5-mode)*(100*stride) + 4*(100*stride) := by omega

private def deliveryControl : Network := (1, [(0,4),(1,2),(2,1),(1,1),(3,1)], [])

private def controlSender (o : EventOrder) (t _ : ℕ) : List Service :=
  (feed deliveryControl 0 o (fun k => if k = 0 then [[0,1,2]] else [])
    ([[0,1,2],[0,1,2]],[]) t).2

private def controlArrival (o : EventOrder) (t : ℕ) : List Job :=
  let grid := routedGrid 4 0 [1,2] (controlSender o) (fun i => ⟨false,i == 1,3,[4]⟩)
  let d := (feed deliveryControl 1 o (detectorGridTape 4 1 [1,2] grid) ([],[]) t).2
  waitingAt deliveryControl 2 (arrivalsFrom deliveryControl 0 (fun s => if s = 1 then d else []))

example (o : EventOrder) : (gathered (controlArrival o) 15).count [2] = 3 ∧
    (gathered (controlArrival o) 14).count [2] = 2 := by cases o <;> decide +kernel

example : (gathered (fun t => if t = 3 then [[0]] else []) 4).count [0] = 1 := by decide +kernel

#print axioms gathered_count_of_hits
#print axioms first_routed_high_count
#print axioms first_receiver_old_stock

end QueueLocal
