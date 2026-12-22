import MainGrid

namespace QueueLocal

open Challenge

private theorem eraseDups_nodup (l : List ℕ) : l.eraseDups.Nodup := by
  cases l with
  | nil => simp
  | cons q l =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, eraseDups_nodup _⟩
termination_by l.length
decreasing_by simp_wf; exact List.length_filter_le _ _

private theorem filterMap_one_source {α β : Type} {l : List α} {src : α}
    (hn : l.Nodup) (f : α → Option β) (hs : src ∈ l)
    (hother : ∀ q ∈ l, q ≠ src → f q = none) :
    l.filterMap f = (f src).toList := by
  induction l with
  | nil => simp at hs
  | cons q l ih =>
    obtain ⟨hq,hl⟩ := List.nodup_cons.mp hn
    by_cases he : q = src
    · subst q
      have hnone : l.filterMap f = [] := by
        apply List.filterMap_eq_nil_iff.mpr
        exact fun j hj => hother j (by simp [hj]) (fun e => hq (e ▸ hj))
      cases hf : f src <;> simp [hf, hnone]
    · have hqs : src ∈ l := by simpa [Ne.symm he] using hs
      rw [List.filterMap_cons, hother q (by simp) he,
        ih hl hqs (fun j hj => hother j (by simp [hj]))]

/-- The detector receives at most one job by routing from its unique source.
The exogenous jobs follow it in the frozen station and stream order. -/
theorem detector_input_from_source {N : Network} {src det : ℕ} {job : Job}
    (phase : ℕ) (v : ℕ → List Service) (hsrc : src ∈ N.stations)
    (hjob : belongs N det job = true)
    (hroutes : ∀ s ∈ N.stations, ∀ j, completed s (v s) = some j →
      belongs N det j = true → s = src ∧ j = job) :
    waitingAt N det (arrivalsFrom N phase v) =
      (if completed src (v src) = some job then [job] else []) ++
        waitingAt N det ((N.2.2.filter (fun (t, _) => t == phase)).map Prod.snd) := by
  have hnd : N.stations.Nodup := eraseDups_nodup _
  let f := fun s => (completed s (v s)).filter (belongs N det)
  have hf (s) (hs : s ∈ N.stations) (hne : s ≠ src) : f s = none := by
    cases hc : completed s (v s) with
    | none => simp [f, hc]
    | some j =>
      have hb : belongs N det j = false := by
        cases h : belongs N det j with
        | false => rfl
        | true => exact (hne (hroutes s hs j hc h).1).elim
      simp [f, hc, Option.filter, hb]
  unfold waitingAt arrivalsFrom
  rw [List.filter_append, List.filter_filterMap]
  change N.stations.filterMap f ++ _ = _
  rw [filterMap_one_source hnd f hsrc hf]
  cases hc : completed src (v src) with
  | none => simp [f, hc]
  | some j =>
    cases hb : belongs N det j
    · have hne : j ≠ job := fun h => by rw [h, hjob] at hb; contradiction
      simp [f, hc, hb, hne]
    · have he := (hroutes src hsrc j hc hb).2
      subst j
      simp [f, hc, Option.filter, hjob]

/-- The transit bits are observations of the sender, not free inputs. -/
def routedGrid (stride src : ℕ) (job : Job) (v : ℕ → ℕ → List Service)
    (probes : ℕ → DetectorBlock) (i : ℕ) : DetectorBlock :=
  {probes i with hasTransit := decide (completed src (v (stride*i) src) = some job)}

theorem detector_input_is_grid {N : Network} {src det stride x : ℕ} {job : Job}
    (phase : ℕ → ℕ) (v : ℕ → ℕ → List Service) (probes : ℕ → DetectorBlock) (t : ℕ)
    (hsrc : src ∈ N.stations) (hjob : belongs N det job = true)
    (hroutes : ∀ s ∈ N.stations, ∀ j, completed s (v t s) = some j →
      belongs N det j = true → s = src ∧ j = job)
    (hgrid : completed src (v t src) = some job → stride ∣ t)
    (hprobe : waitingAt N det ((N.2.2.filter (fun (k, _) => k == phase t)).map Prod.snd) =
      (if (probes (t/stride)).hasProbe && t%stride == x then
        [(probes (t/stride)).probeClass :: (probes (t/stride)).probeTail] else [])) :
    waitingAt N det (arrivalsFrom N (phase t) (v t)) =
      detectorGridTape stride x job (routedGrid stride src job v probes) t := by
  rw [detector_input_from_source (phase t) (v t) hsrc hjob hroutes, hprobe]
  simp only [detectorGridTape, DetectorBlock.tape, detectorTape, routedGrid]
  by_cases ht : stride ∣ t
  · have hm := Nat.dvd_iff_mod_eq_zero.mp ht
    have he : stride*(t/stride) = t := by simpa [hm] using Nat.mod_add_div t stride
    simp [hm, he]
  · have hm : t % stride ≠ 0 := fun h => ht (Nat.dvd_iff_mod_eq_zero.mpr h)
    have hn : completed src (v t src) ≠ some job := fun h => ht (hgrid h)
    simp [hm, hn]

/-- Pre-tick projection of the actual frozen execution. -/
def frozenView (N : Network) (o : EventOrder) (t s : ℕ) : Queues :=
  let z := (step N o)^[t] empty
  project N s (z.waiting, z.serving)

theorem frozen_detector_feed {N : Network} {src det stride x : ℕ} {job : Job}
    (o : EventOrder) (probes : ℕ → DetectorBlock) (k : ℕ)
    (hsrc : src ∈ N.stations) (hdet : det ∈ N.stations)
    (hjob : belongs N det job = true)
    (hroutes : ∀ t < k, ∀ s ∈ N.stations, ∀ j,
      completed s (frozenView N o t s).2 = some j →
      belongs N det j = true → s = src ∧ j = job)
    (hgrid : ∀ t < k, MainGrid N src stride t (frozenView N o t src))
    (hprobe : ∀ t < k, let phase := ((step N o)^[t] empty).phase
      waitingAt N det ((N.2.2.filter (fun (i, _) => i == phase)).map Prod.snd) =
        (if (probes (t/stride)).hasProbe && t%stride == x then
          [(probes (t/stride)).probeClass :: (probes (t/stride)).probeTail] else [])) :
    frozenView N o k det = feed N det o (detectorGridTape stride x job
      (routedGrid stride src job (fun t s => (frozenView N o t s).2) probes)) ([],[]) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < k+1 := Nat.lt_succ_self _
    have hprev := ih (fun t ht => hroutes t (by omega))
      (fun t ht => hgrid t (by omega)) (fun t ht => hprobe t (by omega))
    let z := (step N o)^[k] empty
    have hstep : frozenView N o (k+1) det = tickLocal N det o (frozenView N o k det)
        (waitingAt N det (arrivalsFrom N z.phase (fun s => (frozenView N o k s).2))) := by
      unfold frozenView
      rw [Function.iterate_succ_apply']
      exact tick_of_projections N o z det hdet
    have ha := detector_input_is_grid (fun t => ((step N o)^[t] empty).phase)
      (fun t s => (frozenView N o t s).2) probes k hsrc hjob (hroutes k hlt)
      (MainGrid.on_completion (hgrid k hlt)) (hprobe k hlt)
    rw [hstep, hprev, ha, feed]

private def routeControl : Network := (1, [(0,3),(1,1),(0,3),(2,3),(1,1)], [(0,[4])])

/-- Repeated station IDs among classes do not duplicate a routed completion.
One additional source does add a second arrival, ahead of the probe. -/
example :
    waitingAt routeControl 1 (incoming routeControl ⟨0,[],[⟨0,[0,1,3],1⟩]⟩) = [[1,3],[4]] ∧
    waitingAt routeControl 1 (incoming routeControl ⟨0,[],[⟨0,[0,1,3],1⟩,⟨2,[3,1,2],1⟩]⟩) =
      [[1,3],[1,2],[4]] := by decide +kernel

#print axioms detector_input_from_source
#print axioms detector_input_is_grid
#print axioms frozen_detector_feed

end QueueLocal
