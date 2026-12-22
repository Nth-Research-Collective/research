import DetectorLocal

namespace QueueLocal

open Challenge

structure DetectorBlock where
  hasTransit : Bool
  hasProbe : Bool
  probeClass : ℕ
  probeTail : Job

def DetectorBlock.tape (b : DetectorBlock) (x : ℕ) (transit : Job) : ℕ → List Job :=
  detectorTape x transit (b.probeClass :: b.probeTail) b.hasTransit b.hasProbe

def detectorGridTape (stride x : ℕ) (transit : Job) (g : ℕ → DetectorBlock) (t : ℕ) : List Job :=
  (g (t/stride)).tape x transit (t%stride)

structure DetectorGridFits (N : Network) (s c stride x : ℕ) (g : ℕ → DetectorBlock) : Prop where
  transitStation : N.station c = s
  xPos : 0 < x
  xBefore : x < N.service c
  probeStation : ∀ i, N.station (g i).probeClass = s
  probePos : ∀ i, 0 < N.service (g i).probeClass
  clear : ∀ i, N.service c + N.service (g i).probeClass < stride

theorem feed_congr_prefix (N : Network) (s : ℕ) (o : EventOrder) (a b : ℕ → List Job)
    (z : Queues) (k : ℕ) (h : ∀ j < k, a j = b j) : feed N s o a z k = feed N s o b z k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [feed, feed, ih (fun i hi => h i (by omega)), h k (by omega)]

private theorem detector_block_feed (N : Network) (s : ℕ) (o : EventOrder)
    (stride x i k : ℕ) (job : Job) (g : ℕ → DetectorBlock) (z : Queues)
    (hstride : 0 < stride) (hk : k ≤ stride) :
    feed N s o (detectorGridTape stride x job g) z (stride*i+k) =
      feed N s o ((g i).tape x job) (feed N s o (detectorGridTape stride x job g) z (stride*i)) k := by
  rw [feed_add]
  apply feed_congr_prefix
  intro j hj
  have h : j < stride := by omega
  rw [detectorGridTape, Nat.mul_add_div hstride, Nat.mul_add_mod,
    Nat.div_eq_of_lt h, Nat.add_zero, Nat.mod_eq_of_lt h]

/-- The detector is empty before every grid tick, for any sequence of
allowed transit blocks and probe classes. -/
theorem detector_grid_empty_cut {N : Network} {s c stride x : ℕ} {g : ℕ → DetectorBlock}
    (fit : DetectorGridFits N s c stride x g) (o : EventOrder) (ct : Job) (i : ℕ) :
    feed N s o (detectorGridTape stride x (c::ct) g) ([],[]) (stride*i) = ([],[]) := by
  have hstride : 0 < stride := Nat.zero_lt_of_lt (fit.clear 0)
  induction i with
  | zero => simp only [Nat.mul_zero, feed]
  | succ i ih =>
    rw [Nat.mul_succ, detector_block_feed N s o stride x i stride (c::ct) g ([],[]) hstride le_rfl, ih]
    exact detector_block_empty_cut o x stride (g i).hasTransit (g i).hasProbe fit.transitStation
      (fit.probeStation i) fit.xPos fit.xBefore (fit.probePos i) (fit.clear i)

/-- The routed batches on the grid are exact. A transit exits at its
arrival plus its service duration, with or without a probe. -/
theorem detector_grid_signal {N : Network} {s c stride x : ℕ} {g : ℕ → DetectorBlock}
    (fit : DetectorGridFits N s c stride x g) (o : EventOrder) (ct : Job) (i k : ℕ)
    (hk : k < stride) (hct : ct ≠ []) (hpt : (g i).probeTail ≠ []) :
    completed s (feed N s o (detectorGridTape stride x (c::ct) g) ([],[]) (stride*i+k)).2 =
      if (g i).hasTransit && k == N.service c then some ct
      else if (g i).hasProbe && k == ((if (g i).hasTransit then N.service c else x) +
        N.service (g i).probeClass) then some (g i).probeTail else none := by
  have hstride : 0 < stride := Nat.zero_lt_of_lt (fit.clear 0)
  rw [detector_block_feed N s o stride x i k (c::ct) g ([],[]) hstride hk.le,
    detector_grid_empty_cut fit o ct i]
  exact detector_block_signal o x k (g i).hasTransit (g i).hasProbe fit.transitStation
    (fit.probeStation i) fit.xPos fit.xBefore (fit.probePos i) hct hpt

/-- A sender completion that reaches a detector grid tick gives the
receiver-bound batch on time. The link premise matches the incoming
transit bit to the actual sender completion function. -/
theorem sender_later_via_detector {N : Network} {s det p q l c x : ℕ}
    {pt qt ct : Job} {g : ℕ → DetectorBlock} (o : EventOrder) (n e mode d k : ℕ)
    (fit : DetectorGridFits N det c e x g) (hct : ct ≠ [])
    (hpt : ∀ i, (g i).probeTail ≠ [])
    (hm : 1 ≤ mode ∧ mode ≤ 3) (hd : d ≤ e) (hgrid : e ∣ d)
    (hqs : N.station q = s) (hls : N.station l = s) (hql : q < l)
    (hqS : N.service q = 200*e) (hlS : N.service l = e) (hk : k < min (n+1) 2)
    (hlink : ∀ i, completed s (feed N s o (senderTape e mode (p::pt) (q::qt))
      (List.replicate (n+1) (l::c::ct), [⟨s,p::pt,(500-100*mode)*e+d⟩]) (e*i-1)).2 =
      some (c::ct) → (g i).hasTransit = true) :
    let t := (700-100*mode)*e+d+(k+1)*e
    t+N.service c < 800*e ∧
    completed det (feed N det o (detectorGridTape e x (c::ct) g) ([],[]) (t+N.service c)).2 =
      some ct := by
  dsimp only
  have he : 0 < e := Nat.zero_lt_of_lt (fit.clear 0)
  have hc : N.service c < e := by have h := fit.clear 0; omega
  obtain ⟨hout,hdeadline⟩ := sender_later_early (p := p) (pt := pt) (qt := qt) (lt := c::ct)
    o n e mode d (N.service c) k he hm hd hc.le hqs hls hql hqS hlS (by simp) hk
  obtain ⟨j,hj⟩ := hgrid
  let i := (700-100*mode)+j+(k+1)
  have ht : (700-100*mode)*e+d+(k+1)*e = e*i := by
    dsimp only [i]
    rw [hj, Nat.mul_add, Nat.mul_add, Nat.mul_comm e (700-100*mode), Nat.mul_comm e (k+1)]
  have hbit := hlink i (by rw [ht] at hout; exact hout)
  refine ⟨hdeadline, ?_⟩
  rw [ht, detector_grid_signal fit o ct i _ hc hct (hpt i)]
  simp [hbit]

private def checkNetwork : Network := (1, [(0,2),(0,1),(0,1),(1,1),(2,1),(3,1)], [])
private def checkGrid (i : ℕ) : DetectorBlock :=
  if i = 0 then ⟨true,true,1,[4]⟩ else ⟨false,true,2,[5]⟩

example (o : EventOrder) :
    (List.range 8).map (fun t => completed 0
      (feed checkNetwork 0 o (detectorGridTape 4 1 [0,3] checkGrid) ([],[]) t).2) =
      [none,none,some [3],some [4],none,none,some [5],none] := by cases o <;> decide +kernel

#print axioms detector_grid_empty_cut
#print axioms detector_grid_signal
#print axioms sender_later_via_detector

end QueueLocal
