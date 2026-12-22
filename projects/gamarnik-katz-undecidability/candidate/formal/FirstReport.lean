import DetectorRouting

namespace QueueLocal

open Challenge

private theorem identical_noBetter {N : Network} {s l : ℕ} {tail : Job} {w : List Job}
    (hw : ∀ j ∈ w, j = l :: tail) : NoBetter N s l (l :: tail) w := by
  intro j hj c jt he _
  rw [hw j hj] at he ⊢
  cases he
  exact ⟨le_rfl, fun _ => rfl⟩

/-- At the boundary, an expired service has no effect on dispatch. When
there is old low stock, either rule starts an identical copy of the job. -/
theorem tick_first_low {N : Network} {s l : ℕ} {tail : Job} {v : List Service}
    (o : EventOrder) (n : ℕ) (hls : N.station l = s) (hv : advance v = []) :
    tickLocal N s o (List.replicate n (l::tail),v) [l::tail] =
      (List.replicate n (l::tail),[⟨s,l::tail,N.service l⟩]) := by
  cases n with
  | zero =>
    cases o <;> simp [tickLocal, hv, fireLocal, admit, hls]
  | succ k =>
    have h := tick_start_old_minimum o hls hv (w := List.replicate (k+1) (l::tail))
      (a := [l::tail]) (by simp [List.replicate_succ])
      (identical_noBetter (fun _ hj => (List.mem_replicate.mp hj).2))
      (identical_noBetter (by simp))
    have ha : List.replicate k (l::tail) ++ [l::tail] = List.replicate (k+1) (l::tail) :=
      List.replicate_append_replicate (m := 1)
    have he : (List.replicate (k+1) (l::tail)).erase (l::tail) = List.replicate k (l::tail) := by
      rw [List.replicate_succ, List.erase_cons_head]
    rw [h, he, ha]

/-- Before the first control release, sender completions are precisely the
low grid events allowed by the stock, including the fresh low at tick 0.
Arrivals on the completion tick itself do not affect that completion. -/
theorem first_sender_quiet {N : Network} {s l : ℕ} {tail : Job} {v : List Service}
    (o : EventOrder) (a : ℕ → List Job) (n t : ℕ) (ht : 0 < t)
    (hls : N.station l = s) (hv : advance v = []) (htail : tail ≠ [])
    (he : 0 < N.service l) (ha : a 0 = [l::tail])
    (hquiet : ∀ i, 0 < i → i < t → a i = []) :
    completed s (feed N s o a (List.replicate n (l::tail),v) t).2 =
      if (t-1)/N.service l ≤ n ∧ (t-1)%N.service l+1 = N.service l then some tail else none := by
  have hbase : feed N s o a (List.replicate n (l::tail),v) 1 =
      (List.replicate n (l::tail),[⟨s,l::tail,N.service l⟩]) := by
    rw [feed, feed, ha, tick_first_low o n hls hv]
  have hsplit := feed_add N s o a (List.replicate n (l::tail),v) 1 (t-1)
  have hshift : ∀ i < t-1, a (1+i) = [] := by
    intro i hi
    exact hquiet (1+i) (by omega) (by omega)
  rw [show 1+(t-1) = t by omega, hbase, feed_eq_silent N s o (fun i => a (1+i)) _ (t-1)
    hshift] at hsplit
  rw [hsplit, silent_low_completion_signal o n (t-1) he hls htail]

theorem first_sender_signal {N : Network} {s l : ℕ} {tail : Job} {v : List Service}
    (o : EventOrder) (a : ℕ → List Job) (n e : ℕ) (he : 0 < e)
    (hls : N.station l = s) (hv : advance v = []) (htail : tail ≠ [])
    (hlS : N.service l = e) (ha : a 0 = [l::tail])
    (hquiet : ∀ i, 0 < i → i < e → a i = []) :
    completed s (feed N s o a (List.replicate n (l::tail),v) e).2 = some tail := by
  rw [first_sender_quiet o a n e he hls hv htail (by simpa [hlS] using he) ha hquiet, hlS]
  have hlt : e-1 < e := by omega
  simp [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, show e-1+1 = e by omega]

/-- The receiver's carried service cannot emit a completion at offset e,
regardless of the arrivals held behind it. -/
theorem first_receiver_no_signal {N : Network} {s : ℕ}
    (o : EventOrder) (a : ℕ → List Job) (w : List Job) (p : Job) (e r : ℕ)
    (hr : e+1 < r) : completed s (feed N s o a (w,[⟨s,p,r⟩]) e).2 = none := by
  rw [feed_busy N s o a w p r e (by omega)]
  simp [completed, show r-e ≠ 1 by omega]

/-- The report for the first-frame probe leaves at its late tick exactly
when the source emits the specified transit at offset e. With no transit
the probe leaves at its early tick. The detector tape uses routedGrid. -/
theorem detector_first_report {N : Network} {src det c e x : ℕ} {ct : Job}
    {v : ℕ → ℕ → List Service} {probes : ℕ → DetectorBlock}
    (o : EventOrder) (fit : DetectorGridFits N det c e x (routedGrid e src (c::ct) v probes))
    (hprobe : (probes 1).hasProbe = true) (hct : ct ≠ []) (hpt : (probes 1).probeTail ≠ []) :
    let g := routedGrid e src (c::ct) v probes
    let a := detectorGridTape e x (c::ct) g
    let d := N.service (probes 1).probeClass
    let hasTransit := completed src (v e src) = some (c::ct)
    completed det (feed N det o a ([],[]) (e+N.service c+d)).2 =
      (if hasTransit then some (probes 1).probeTail else none) ∧
    (¬ hasTransit → completed det (feed N det o a ([],[]) (e+x+d)).2 = some (probes 1).probeTail) := by
  have hclear : N.service c + N.service (probes 1).probeClass < e := fit.clear 1
  have hd : 0 < N.service (probes 1).probeClass := fit.probePos 1
  have hbefore := fit.xBefore
  dsimp only
  constructor
  · have hlt : N.service c + N.service (probes 1).probeClass < e := hclear
    conv_lhs => rw [show e+N.service c+N.service (probes 1).probeClass =
      e*1+(N.service c+N.service (probes 1).probeClass) by omega]
    rw [detector_grid_signal fit o ct 1 _ hlt hct hpt]
    by_cases h : completed src (v e src) = some (c::ct)
    · simp [routedGrid, h, hprobe, Nat.ne_of_gt hd]
    · simp [routedGrid, h, hprobe, Nat.ne_of_gt hbefore]
  · intro h
    have hlt : x + N.service (probes 1).probeClass < e := by omega
    conv_lhs => rw [show e+x+N.service (probes 1).probeClass =
      e*1+(x+N.service (probes 1).probeClass) by omega]
    rw [detector_grid_signal fit o ct 1 _ hlt hct hpt]
    simp [routedGrid, h, hprobe]

private def reportControl : Network := (1, [(0,4),(1,2),(1,1),(2,1),(3,1)], [])
private def reportView (o : EventOrder) (stock : ℕ) (fresh : Bool) (t _ : ℕ) : List Service :=
  (feed reportControl 0 o (fun k => if k == 0 && fresh then [[0,1,3]] else [])
    (List.replicate stock [0,1,3], [⟨0,[0],1⟩]) t).2
private def probeControl (i : ℕ) : DetectorBlock := ⟨false,i == 1,2,[4]⟩

example (o : EventOrder) :
    (List.range 8).map (fun t => completed 1 (feed reportControl 1 o
      (detectorGridTape 4 1 [1,3] (routedGrid 4 0 [1,3] (reportView o 0 true) probeControl))
      ([],[]) t).2) = [none,none,none,none,none,none,some [3],some [4]] ∧
    (List.range 8).map (fun t => completed 1 (feed reportControl 1 o
      (detectorGridTape 4 1 [1,3] (routedGrid 4 0 [1,3] (reportView o 0 false) probeControl))
      ([],[]) t).2) = [none,none,none,none,none,none,some [4],none] := by
  cases o <;> decide +kernel

#print axioms first_sender_signal
#print axioms first_receiver_no_signal
#print axioms detector_first_report

end QueueLocal
