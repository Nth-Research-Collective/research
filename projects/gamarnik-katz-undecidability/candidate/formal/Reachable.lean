import Semidecision

namespace Semidecision

open Challenge

def RouteOK (N : Network) (j : Job) : Prop := ∃ stream ∈ N.2.2, j <:+ stream.2

def ServiceOK (N : Network) (a : Service) : Prop :=
  a.station ∈ N.stations ∧ RouteOK N a.job ∧ a.remaining ≤ maxService N

def QueuesOK (N : Network) (q : List Job × List Service) : Prop :=
  (∀ j ∈ q.1, RouteOK N j) ∧ ∀ a ∈ q.2, ServiceOK N a

theorem admit_mem (N : Network) (s : ℕ) (w : List Job) (v : ℕ × Job)
    (h : admit N s w = some v) : v.2 ∈ w := by
  unfold admit at h
  let take (b : Option (ℕ × Job)) (j : Job) := match j with
    | [] => b
    | c :: _ => if N.station c = s then
        match b with
        | none => some (c, j)
        | some (d, _) => if c < d then some (c, j) else b
      else b
  change w.foldl take none = some v at h
  suffices ∀ b, w.foldl take b = some v → v.2 ∈ w ∨ b = some v by
    simpa using this none h
  clear h
  induction w with
  | nil => simp
  | cons j w ih =>
    intro b H
    rw [List.foldl_cons] at H
    rcases ih (take b j) H with hmem | ht
    · exact Or.inl (List.mem_cons_of_mem _ hmem)
    cases j with
    | nil => exact Or.inr ht
    | cons c tail =>
      simp only [take] at ht
      split at ht
      · cases b with
        | none =>
          cases ht
          simp
        | some p =>
          rcases p with ⟨d, k⟩
          change (if c < d then some (c, c :: tail) else some (d, k)) = some v at ht
          by_cases hlt : c < d
          · rw [if_pos hlt] at ht
            cases ht
            simp
          · exact Or.inr (by simpa [hlt] using ht)
      · exact Or.inr ht

theorem dispatch_preserves (N : Network) (q : List Job × List Service)
    (h : QueuesOK N q) : QueuesOK N (dispatch N q.1 q.2) := by
  let f (x : List Job × List Service) (s : ℕ) :=
    if x.2.any (fun a => a.station == s) then x
    else match admit N s x.1 with
    | none => x
    | some (c, job) => (x.1.erase job, x.2 ++ [⟨s, job, N.service c⟩])
  change QueuesOK N (N.stations.foldl f q)
  suffices ∀ l : List ℕ, (∀ s ∈ l, s ∈ N.stations) → ∀ x,
      QueuesOK N x → QueuesOK N (l.foldl f x) from this _ (fun _ h => h) _ h
  intro l
  induction l with
  | nil => exact fun _ _ hx => hx
  | cons s l ih =>
    intro hs x hx
    rw [List.foldl_cons]
    apply ih (fun b hb => hs b (List.mem_cons_of_mem _ hb))
    unfold f
    split
    · exact hx
    split
    · exact hx
    next c j hj =>
      constructor
      · intro a ha
        exact hx.1 a (List.erase_subset ha)
      · intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · exact hx.2 a ha
        · simp only [List.mem_singleton] at ha
          subst a
          exact ⟨hs _ (by simp), hx.1 _ (admit_mem _ _ _ _ hj), service_le_maxService _ _⟩

theorem step_preserves (N : Network) (order : EventOrder) (x : State)
    (h : QueuesOK N (x.waiting, x.serving)) :
    QueuesOK N ((step N order x).waiting, (step N order x).serving) := by
  let ongoing := (x.serving.filter (fun a => 1 < a.remaining)).map
    (fun a => { a with remaining := a.remaining - 1 })
  let routed := N.stations.filterMap fun s => do
    let a ← x.serving.find? (fun a => a.station == s && a.remaining == 1)
    if a.job.tail.isEmpty then none else some a.job.tail
  let external := (N.2.2.filter (fun (t, _) => t == x.phase)).map Prod.snd
  have ha : QueuesOK N (x.waiting, ongoing) := by
    refine ⟨h.1, ?_⟩
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    obtain ⟨hs, hj, hr⟩ := h.2 b (List.mem_of_mem_filter hb)
    exact ⟨hs, hj, le_trans (Nat.sub_le _ _) hr⟩
  have hr : ∀ j ∈ routed, RouteOK N j := by
    intro j hj
    obtain ⟨s, _, hs⟩ := List.mem_filterMap.mp hj
    cases hf : x.serving.find? (fun a => a.station == s && a.remaining == 1) with
    | none => simp [hf] at hs
    | some b =>
      have hb := List.mem_of_find?_eq_some hf
      rw [hf] at hs
      change (if b.job.tail.isEmpty then none else some b.job.tail) = some j at hs
      split at hs
      · contradiction
      · cases hs
        exact route_suffix_tail N b.job (h.2 b hb).2.1
  have he : ∀ j ∈ external, RouteOK N j := by
    intro j hj
    obtain ⟨stream, hm, rfl⟩ := List.mem_map.mp hj
    exact external_route_suffix N stream (List.mem_of_mem_filter hm)
  let q := match order with
    | .arrivalsFirst => (x.waiting, ongoing)
    | .oldWaitersFirst => dispatch N x.waiting ongoing
  have hq : QueuesOK N q := by
    cases order
    · exact ha
    · exact dispatch_preserves N _ ha
  have happ : QueuesOK N (q.1 ++ routed ++ external, q.2) := by
    refine ⟨?_, hq.2⟩
    intro j hj
    simp only [List.mem_append] at hj
    exact hj.elim (fun hj => hj.elim (hq.1 j) (hr j)) (he j)
  exact dispatch_preserves N _ happ

theorem trajectory_queues_ok (N : Network) (o : EventOrder) (t : ℕ) :
    let x := trajectory N o t
    QueuesOK N (x.waiting, x.serving) := by
  induction t with
  | zero =>
    exact step_preserves N o empty (by simp [QueuesOK, empty])
  | succ t ih =>
    change let x := (step N o)^[t + 1 + 1] empty; QueuesOK N (x.waiting, x.serving)
    rw [show t + 1 + 1 = 1 + (t + 1) by omega, Function.iterate_add_apply, Function.iterate_one]
    exact step_preserves N o _ ih

theorem bounded_iff_repeat (N : Network) (o : EventOrder) (h : N.admissible = true) :
    bounded N o ↔ ∃ i j, i < j ∧ trajectory N o i = trajectory N o j := by
  have hf := finite_route_suffixes N
  have hs := finite_service_alphabet {s | s ∈ N.stations} {j | RouteOK N j}
    (maxService N) N.stations.finite_toSet hf
  exact bounded_iff_repeat_of_alphabets N o N.period {j | RouteOK N j}
    {a | ServiceOK N a} hf hs (fun t =>
      ⟨trajectory_phase_lt N o (admissible_period_pos N h) t, trajectory_queues_ok N o t⟩)

#print axioms bounded_iff_repeat

end Semidecision
