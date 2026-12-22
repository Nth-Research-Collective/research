import StationLocal

namespace QueueLocal

open Challenge

abbrev Queues := List Job × List Service

def servingAt (s : ℕ) (a : List Service) : List Service :=
  a.filter fun x => x.station == s

def project (N : Network) (s : ℕ) (z : Queues) : Queues :=
  (waitingAt N s z.1, servingAt s z.2)

def fire (N : Network) (z : Queues) (s : ℕ) : Queues :=
  if z.2.any (fun a => a.station == s) then z
  else match admit N s z.1 with
    | none => z
    | some (c,j) => (z.1.erase j, z.2 ++ [⟨s, j, N.service c⟩])

def fireLocal (N : Network) (s : ℕ) (z : Queues) : Queues :=
  if !z.2.isEmpty then z
  else match admit N s z.1 with
    | none => z
    | some (c,j) => (z.1.erase j, [⟨s, j, N.service c⟩])

private theorem any_eq_nonempty_filter {α : Type} (p : α → Bool) (a : List α) :
    a.any p = !(a.filter p).isEmpty := by
  induction a with
  | nil => rfl
  | cons b a ih => cases h : p b <;> simp [h, ih]

private theorem servingAt_empty {s : ℕ} {a : List Service}
    (h : ((servingAt s a).isEmpty = true)) : servingAt s a = [] := by
  exact List.isEmpty_iff.mp h

private theorem belongs_false_of_other (N : Network) (s t : ℕ) (j : Job)
    (hne : t ≠ s) (hj : belongs N t j = true) : belongs N s j = false := by
  cases j with
  | nil => rfl
  | cons c u =>
    have hc : N.station c = t := by simpa [belongs] using hj
    simp [belongs, hc, hne]

theorem project_fire_same (N : Network) (s : ℕ) (z : Queues) :
    project N s (fire N z s) = fireLocal N s (project N s z) := by
  unfold fire fireLocal
  change (project N s (if z.2.any _ = true then z else _)) =
    if (!(servingAt s z.2).isEmpty) = true then project N s z else _
  rw [any_eq_nonempty_filter]
  change (project N s (if (!(servingAt s z.2).isEmpty) = true then z else _)) = _
  by_cases h : (servingAt s z.2).isEmpty = true
  · simp only [h, Bool.not_true, Bool.false_eq_true, if_false]
    rw [admit_projection N s z.1]
    change (project N s (match admit N s (waitingAt N s z.1) with
      | none => z
      | some (c,j) => (z.1.erase j, z.2 ++ [⟨s,j,N.service c⟩]))) = _
    cases hh : admit N s (waitingAt N s z.1) with
    | none => simp [project, hh]
    | some b =>
      rcases b with ⟨c,j⟩
      simp [project, hh, waitingAt_erase_local, servingAt, List.filter_append,
        show z.2.filter (fun a => a.station == s) = [] from servingAt_empty h]
  · have h' : (servingAt s z.2).isEmpty = false := Bool.eq_false_of_not_eq_true h
    simp [h']

theorem project_fire_other (N : Network) (s t : ℕ) (z : Queues) (hne : t ≠ s) :
    project N s (fire N z t) = project N s z := by
  unfold fire
  split
  · rfl
  split
  · rfl
  next c j hj =>
    have hl := admit_local N t z.1 (c,j) hj
    have h := belongs_false_of_other N s t j hne hl
    simp [project, waitingAt_erase_other N s z.1 j h, servingAt, List.filter_append, hne]

private theorem fireLocal_idem (N : Network) (s : ℕ) (z : Queues) :
    fireLocal N s (fireLocal N s z) = fireLocal N s z := by
  unfold fireLocal at ⊢
  by_cases h : (!z.2.isEmpty) = true
  · simp only [h, if_true]
  · simp only [h]
    cases he : admit N s z.1 with
    | none => simp [h, he]
    | some b => rcases b with ⟨c,j⟩; rfl

private theorem project_fold (N : Network) (s : ℕ) (l : List ℕ) (z : Queues) :
    project N s (l.foldl (fire N) z) =
      if s ∈ l then fireLocal N s (project N s z) else project N s z := by
  induction l generalizing z with
  | nil => simp
  | cons t l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    by_cases ht : t = s
    · subst t
      rw [project_fire_same]
      by_cases hm : s ∈ l <;> simp [hm, fireLocal_idem]
    · rw [project_fire_other N s t z ht]
      simp [Ne.symm ht]

theorem project_dispatch (N : Network) (s : ℕ) (z : Queues) (hs : s ∈ N.stations) :
    project N s (dispatch N z.1 z.2) = fireLocal N s (project N s z) := by
  change project N s (N.stations.foldl (fire N) z) = _
  simpa [hs] using project_fold N s N.stations z

def advance (a : List Service) : List Service :=
  (a.filter (fun x => 1 < x.remaining)).map (fun x => { x with remaining := x.remaining - 1 })

def incoming (N : Network) (x : State) : List Job :=
  (N.stations.filterMap fun s => do
    let a ← x.serving.find? (fun a => a.station == s && a.remaining == 1)
    if a.job.tail.isEmpty then none else some a.job.tail) ++
  (N.2.2.filter (fun (t, _) => t == x.phase)).map Prod.snd

def tickLocal (N : Network) (s : ℕ) (o : EventOrder) (z : Queues) (newJobs : List Job) : Queues :=
  let live := (z.1, advance z.2)
  let q := match o with
    | .arrivalsFirst => live
    | .oldWaitersFirst => fireLocal N s live
  fireLocal N s (q.1 ++ newJobs, q.2)

private theorem servingAt_advance (s : ℕ) (a : List Service) :
    servingAt s (advance a) = advance (servingAt s a) := by
  induction a with
  | nil => rfl
  | cons b a ih =>
    by_cases hb : 1 < b.remaining <;> cases hs : (b.station == s) <;>
      simp [advance, servingAt, hb, hs] at ih ⊢ <;> simp [ih]

theorem project_enqueue (N : Network) (s : ℕ) (z : Queues) (arrivals : List Job) :
    project N s (z.1 ++ arrivals, z.2) =
      ((project N s z).1 ++ waitingAt N s arrivals, (project N s z).2) := by
  simp [project, waitingAt, List.filter_append]

/-- The station's tick is local once its arrivals are specified in their
    original order. Routing supplies that list from the global pre-tick state. -/
theorem project_step (N : Network) (s : ℕ) (o : EventOrder) (x : State) (hs : s ∈ N.stations) :
    let y := step N o x
    project N s (y.waiting, y.serving) =
      tickLocal N s o (project N s (x.waiting, x.serving)) (waitingAt N s (incoming N x)) := by
  have hav : project N s (x.waiting, advance x.serving) =
      (waitingAt N s x.waiting, advance (servingAt s x.serving)) := by
    simp [project, servingAt_advance]
  let live := (x.waiting, advance x.serving)
  let q := match o with
    | .arrivalsFirst => live
    | .oldWaitersFirst => dispatch N live.1 live.2
  have heq : ((step N o x).waiting, (step N o x).serving) =
      dispatch N (q.1 ++ incoming N x) q.2 := by
    cases o <;> simp only [step, q, live, advance, incoming, List.append_assoc]
  dsimp only
  rw [heq]
  rw [project_dispatch N s (q.1 ++ incoming N x, q.2) hs, project_enqueue]
  unfold tickLocal
  cases o
  · change fireLocal N s ((project N s live).1 ++ _, (project N s live).2) = _
    rw [hav]
    rfl
  · change fireLocal N s ((project N s (dispatch N live.1 live.2)).1 ++ _,
        (project N s (dispatch N live.1 live.2)).2) = _
    rw [project_dispatch N s live hs]
    rw [hav]
    rfl

def completed (s : ℕ) (a : List Service) : Option Job := do
  let task ← a.find? (fun x => x.station == s && x.remaining == 1)
  if task.job.tail.isEmpty then none else some task.job.tail

private theorem completed_projection (s : ℕ) (a : List Service) :
    completed s a = completed s (servingAt s a) := by
  have heq : a.find? (fun x => x.station == s && x.remaining == 1) =
      (servingAt s a).find? (fun x => x.station == s && x.remaining == 1) := by
    induction a with
    | nil => rfl
    | cons b a ih =>
      cases hb : (b.station == s) <;> simp [servingAt, hb, List.find?_cons, ih]
  unfold completed
  rw [heq]

/-- Reconstruct all arrivals from local service lists in the original
    station order. This does not assume one active job per station. -/
def arrivalsFrom (N : Network) (phase : ℕ) (readServing : ℕ → List Service) : List Job :=
  (N.stations.filterMap fun s => completed s (readServing s)) ++
  (N.2.2.filter (fun (t, _) => t == phase)).map Prod.snd

theorem incoming_of_projections (N : Network) (x : State) :
    incoming N x = arrivalsFrom N x.phase (fun s => servingAt s x.serving) := by
  have hc : ∀ s, completed s x.serving = completed s (servingAt s x.serving) :=
    fun s => completed_projection s x.serving
  change arrivalsFrom N x.phase (fun _ => x.serving) = _
  simp only [arrivalsFrom, hc]

theorem tick_of_projections (N : Network) (o : EventOrder) (x : State) (s : ℕ)
    (hs : s ∈ N.stations) :
    let y := step N o x
    project N s (y.waiting, y.serving) =
      tickLocal N s o (project N s (x.waiting, x.serving))
        (waitingAt N s (arrivalsFrom N x.phase (fun t => servingAt t x.serving))) := by
  rw [← incoming_of_projections]
  exact project_step N s o x hs

/-- A trace specified station by station is also a trace of the frozen
    network. Index zero is before the first tick. -/
theorem compose_trace (N : Network) (o : EventOrder)
    (view : ℕ → ℕ → Queues)
    (h0 : ∀ s ∈ N.stations, view 0 s = ([], []))
    (hnext : ∀ k s, s ∈ N.stations →
      view (k+1) s = tickLocal N s o (view k s)
        (waitingAt N s (arrivalsFrom N (k % N.period) (fun t => (view k t).2)))) :
    ∀ k s, s ∈ N.stations →
      let x := (step N o)^[k] empty
      view k s = project N s (x.waiting, x.serving) := by
  have hphase : ∀ k, ((step N o)^[k] empty).phase = k % N.period := by
    intro k
    induction k with
    | zero => simp [empty]
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      change ((((step N o)^[k] empty).phase + 1) % N.period) = _
      rw [ih, Nat.mod_add_mod]
  intro k
  induction k with
  | zero =>
    intro s hs
    simpa [empty, project, waitingAt, servingAt] using h0 s hs
  | succ k ih =>
    intro s hs
    let x := (step N o)^[k] empty
    have hloc (t : ℕ) (ht : t ∈ N.stations) : view k t = project N t (x.waiting, x.serving) :=
      ih t ht
    have hcomp (l : List ℕ) (hl : ∀ t ∈ l, t ∈ N.stations) :
        (l.filterMap fun t => completed t (view k t).2) =
        (l.filterMap fun t => completed t (servingAt t x.serving)) := by
      induction l with
      | nil => rfl
      | cons t l ihl =>
        have hhead : (view k t).2 = servingAt t x.serving :=
          congrArg Prod.snd (hloc t (hl t (by simp)))
        simp only [List.filterMap_cons, hhead, ihl (fun u hu => hl u (List.mem_cons_of_mem _ hu))]
    have ha : arrivalsFrom N (k % N.period) (fun t => (view k t).2) =
        arrivalsFrom N x.phase (fun t => servingAt t x.serving) := by
      rw [show k % N.period = x.phase from (hphase k).symm]
      simp only [arrivalsFrom, hcomp N.stations (fun _ ht => ht)]
    change view (k+1) s = project N s
      (((step N o)^[k+1] empty).waiting, ((step N o)^[k+1] empty).serving)
    rw [Function.iterate_succ_apply', hnext k s hs, hloc s hs, ha]
    exact (tick_of_projections N o x s hs).symm

-- At phase 1 a low-priority local job waits while a fresh high-priority
-- job arrives. The unrelated station's completion does not change the tie.
private def tieNetwork : Network := (1, [(0,1),(0,1),(1,1)], [(1,[0])])
private def tieState : State := ⟨1, [[1]], [⟨0,[1],1⟩, ⟨1,[2],1⟩]⟩

example : servingAt 0 (step tieNetwork .arrivalsFirst tieState).serving = [⟨0,[0],1⟩] := by decide
example : servingAt 0 (step tieNetwork .oldWaitersFirst tieState).serving = [⟨0,[1],1⟩] := by decide

#print axioms project_dispatch
#print axioms tick_of_projections
#print axioms compose_trace

end QueueLocal
