import CircuitNetwork
import CircuitGadgets
import FrameClosure

namespace QueueCircuit

open Challenge QueueLocal

/-! ### 1. Generic execution, population bounds, and `bounded` reduction helpers -/

/-- Shifting a local feed by `k` ticks matches running from the state at tick `k`. -/
theorem feed_shift (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job)
    (z : Queues) (k t : ℕ) :
    feed N s o (fun i => a (k + i)) (feed N s o a z k) t = feed N s o a z (k + t) := by
  induction t with
  | zero => simp [feed]
  | succ t ih =>
    rw [show k + (t + 1) = (k + t) + 1 by omega, feed, feed, ih]

private theorem admit_foldl_mem (N : Network) (s : ℕ) (w : List Job) :
    ∀ b c job,
      w.foldl (fun best j => match j with
        | [] => best
        | c' :: _ =>
          if N.station c' = s then
            match best with
            | none => some (c', j)
            | some (d, _) => if c' < d then some (c', j) else best
          else best) b = some (c, job) →
      (b = some (c, job) ∨ job ∈ w) := by
  induction w with
  | nil => intro b c job h; exact Or.inl h
  | cons j w ih =>
    intro b c job h
    simp only [List.foldl_cons] at h
    rcases ih _ c job h with hb | hw
    · cases j with
      | nil => exact Or.inl hb
      | cons c' tail =>
        by_cases hs : N.station c' = s
        · simp only [hs, ite_true] at hb
          cases b with
          | none =>
            injection hb with hpair
            exact Or.inr (List.mem_cons.mpr (Or.inl (Prod.mk.inj hpair).2.symm))
          | some bd =>
            by_cases hlt : c' < bd.1
            · simp only [hlt, ite_true] at hb
              injection hb with hpair
              exact Or.inr (List.mem_cons.mpr (Or.inl (Prod.mk.inj hpair).2.symm))
            · simp only [hlt, ite_false] at hb
              exact Or.inl hb
        · simp only [hs, ite_false] at hb
          exact Or.inl hb
    · exact Or.inr (List.mem_cons_of_mem _ hw)

theorem admit_mem {N : Network} {s c : ℕ} {w : List Job} {job : Job}
    (h : admit N s w = some (c, job)) : job ∈ w := by
  rcases admit_foldl_mem N s w none c job h with hnone | hmem
  · cases hnone
  · exact hmem

private theorem dispatch_foldl_len (N : Network) (ss : List ℕ) (w : List Job) (a : List Service) :
    let r := ss.foldl (fun (wa : List Job × List Service) s =>
      if wa.2.any (fun x => x.station == s) then wa
      else match admit N s wa.1 with
      | none => wa
      | some (c, job) => (wa.1.erase job, wa.2 ++ [⟨s, job, N.service c⟩])) (w, a)
    r.1.length + r.2.length = w.length + a.length := by
  induction ss generalizing w a with
  | nil => rfl
  | cons s ss ih =>
    dsimp only [List.foldl_cons]
    cases hbusy : a.any (fun x => x.station == s) with
    | true => simp only [ite_true]; exact ih w a
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hadm : admit N s w with
      | none => exact ih w a
      | some cj =>
        rcases cj with ⟨c, job⟩
        dsimp only
        have hmem : job ∈ w := admit_mem hadm
        have hpos : 0 < w.length := List.length_pos_of_mem hmem
        have herase : (w.erase job).length = w.length - 1 := List.length_erase_of_mem hmem
        rw [ih (w.erase job) (a ++ [(⟨s, job, N.service c⟩ : Service)]), herase, List.length_append]
        simp only [List.length_cons, List.length_nil]
        omega

theorem dispatch_len (N : Network) (w : List Job) (a : List Service) :
    (dispatch N w a).1.length + (dispatch N w a).2.length = w.length + a.length :=
  dispatch_foldl_len N N.stations w a

private theorem length_filterMap_le {α β : Type} (l : List α) (f : α → Option β) :
    (l.filterMap f).length ≤ l.length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.filterMap_cons]
    cases f a <;> simp <;> omega

/-- Each global `Challenge.step` increases total population by at most
`|N.stations| + |N.streams|`. -/
theorem step_population_le (N : Network) (o : EventOrder) (x : State) :
    (step N o x).population ≤ x.population + N.stations.length + N.2.2.length := by
  unfold step State.population
  dsimp only
  have hong : ((x.serving.filter fun a => 1 < a.remaining).map
      fun a => { a with remaining := a.remaining - 1 }).length ≤ x.serving.length := by
    rw [List.length_map]; exact List.length_filter_le _ _
  have hrt : (N.stations.filterMap fun s => do
      let a ← x.serving.find? (fun a => a.station == s && a.remaining == 1)
      if a.job.tail.isEmpty then none else some a.job.tail).length ≤ N.stations.length :=
    length_filterMap_le _ _
  have hext : ((N.2.2.filter fun (p : ℕ × List ℕ) => p.1 == x.phase).map Prod.snd).length ≤ N.2.2.length := by
    rw [List.length_map]; exact List.length_filter_le _ _
  cases o with
  | arrivalsFirst =>
    dsimp only
    rw [dispatch_len, List.length_append, List.length_append]
    omega
  | oldWaitersFirst =>
    dsimp only
    rw [dispatch_len, List.length_append, List.length_append]
    have h1 := dispatch_len N x.waiting ((x.serving.filter fun a => 1 < a.remaining).map
      fun a => { a with remaining := a.remaining - 1 })
    omega

theorem iterate_step_population_le (N : Network) (o : EventOrder) (x : State) (k : ℕ) :
    ((step N o)^[k] x).population ≤ x.population + k * (N.stations.length + N.2.2.length) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep := step_population_le N o ((step N o)^[k] x)
    have hmul : (k + 1) * (N.stations.length + N.2.2.length) =
        k * (N.stations.length + N.2.2.length) + (N.stations.length + N.2.2.length) :=
      Nat.succ_mul _ _
    omega

theorem qPop_project_le_population (N : Network) (s : ℕ) (x : State) :
    qPop (project N s (x.waiting, x.serving)) ≤ x.population := by
  unfold qPop project waitingAt servingAt State.population
  dsimp only
  have h1 := List.length_filter_le (belongs N s) x.waiting
  have h2 := List.length_filter_le (fun a : Service => a.station == s) x.serving
  omega

/-- Every waiting job and active service in `x` uses valid class indices `< N.2.1.length`
and stations in `N.stations`. Preserved by `Challenge.step` on any admissible network. -/
def AllClassesValid (N : Network) (x : State) : Prop :=
  (∀ j ∈ x.waiting, j ≠ [] ∧ ∀ c ∈ j, c < N.2.1.length) ∧
  (∀ a ∈ x.serving, a.station ∈ N.stations ∧ ∀ c ∈ a.job, c < N.2.1.length)

theorem allClassesValid_empty (N : Network) : AllClassesValid N Challenge.empty :=
  ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩

private theorem dispatch_foldl_valid (N : Network) (ss : List ℕ) (hss : ∀ s ∈ ss, s ∈ N.stations)
    (w : List Job) (a : List Service)
    (hw : ∀ j ∈ w, j ≠ [] ∧ ∀ c ∈ j, c < N.2.1.length)
    (ha : ∀ x ∈ a, x.station ∈ N.stations ∧ ∀ c ∈ x.job, c < N.2.1.length) :
    let r := ss.foldl (fun (wa : List Job × List Service) s =>
      if wa.2.any (fun x => x.station == s) then wa
      else match admit N s wa.1 with
      | none => wa
      | some (c, job) => (wa.1.erase job, wa.2 ++ [⟨s, job, N.service c⟩])) (w, a)
    (∀ j ∈ r.1, j ≠ [] ∧ ∀ c ∈ j, c < N.2.1.length) ∧
    (∀ x ∈ r.2, x.station ∈ N.stations ∧ ∀ c ∈ x.job, c < N.2.1.length) := by
  induction ss generalizing w a with
  | nil => exact ⟨hw, ha⟩
  | cons s ss ih =>
    dsimp only [List.foldl_cons]
    have hsMem : s ∈ N.stations := hss s List.mem_cons_self
    have hss' : ∀ s' ∈ ss, s' ∈ N.stations := fun s' h => hss s' (List.mem_cons_of_mem _ h)
    cases hbusy : a.any (fun x => x.station == s) with
    | true => simp only [ite_true]; exact ih hss' w a hw ha
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      cases hadm : admit N s w with
      | none => exact ih hss' w a hw ha
      | some cj =>
        rcases cj with ⟨c, job⟩
        dsimp only
        have hmem : job ∈ w := admit_mem hadm
        apply ih hss' (w.erase job) (a ++ [(⟨s, job, N.service c⟩ : Service)])
        · intro j hj; exact hw j (List.mem_of_mem_erase hj)
        · intro x hx
          rcases List.mem_append.mp hx with hxa | hxs
          · exact ha x hxa
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hxs
            subst hxs
            exact ⟨hsMem, (hw job hmem).2⟩

theorem step_allClassesValid {N : Network} (hadm : N.admissible = true)
    (o : EventOrder) {x : State} (hx : AllClassesValid N x) :
    AllClassesValid N (step N o x) := by
  have hstreams : ∀ sr ∈ N.2.2, sr.2 ≠ [] ∧ ∀ c ∈ sr.2, c < N.2.1.length := by
    unfold Network.admissible at hadm
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hadm
    intro sr hsr
    have h := hadm.1.2 sr hsr
    simp only [Bool.not_eq_true'] at h
    exact ⟨List.isEmpty_eq_false_iff.mp h.1.2, h.2⟩
  have hong : ∀ a ∈ (x.serving.filter fun a => 1 < a.remaining).map
      (fun a => { a with remaining := a.remaining - 1 }),
      a.station ∈ N.stations ∧ ∀ c ∈ a.job, c < N.2.1.length := by
    intro a ha
    rw [List.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact hx.2 b (List.mem_filter.mp hb).1
  have hrt : ∀ j ∈ N.stations.filterMap (fun s => do
      let a ← x.serving.find? (fun a => a.station == s && a.remaining == 1)
      if a.job.tail.isEmpty then none else some a.job.tail),
      j ≠ [] ∧ ∀ c ∈ j, c < N.2.1.length := by
    intro j hj
    rw [List.mem_filterMap] at hj
    obtain ⟨s, _, hbind⟩ := hj
    cases hfind : x.serving.find? (fun a => a.station == s && a.remaining == 1) with
    | none => simp [hfind] at hbind
    | some a =>
      rw [hfind] at hbind
      simp at hbind
      obtain ⟨hne, rfl⟩ := hbind
      have haMem : a ∈ x.serving := List.mem_of_find?_eq_some hfind
      refine ⟨hne, fun c hc => ?_⟩
      cases hjob : a.job with
      | nil => simp [hjob] at hc
      | cons hd tl =>
        simp only [hjob, List.tail_cons] at hc
        exact (hx.2 a haMem).2 c (by rw [hjob]; exact List.mem_cons_of_mem _ hc)
  have hext : ∀ j ∈ (N.2.2.filter fun (t, _) => t == x.phase).map Prod.snd,
      j ≠ [] ∧ ∀ c ∈ j, c < N.2.1.length := by
    intro j hj
    rw [List.mem_map] at hj
    obtain ⟨sr, hsr, rfl⟩ := hj
    exact hstreams sr (List.mem_filter.mp hsr).1
  unfold step AllClassesValid
  cases o with
  | arrivalsFirst =>
    dsimp only
    apply dispatch_foldl_valid N N.stations (fun _ h => h) _ _ _ hong
    intro j hj
    rcases List.mem_append.mp hj with hj1 | hj2
    · rcases List.mem_append.mp hj1 with hja | hjb
      · exact hx.1 j hja
      · exact hrt j hjb
    · exact hext j hj2
  | oldWaitersFirst =>
    dsimp only
    have hmid := dispatch_foldl_valid N N.stations (fun _ h => h) x.waiting _ hx.1 hong
    apply dispatch_foldl_valid N N.stations (fun _ h => h) _ _ _ hmid.2
    intro j hj
    rcases List.mem_append.mp hj with hj1 | hj2
    · rcases List.mem_append.mp hj1 with hja | hjb
      · exact hmid.1 j hja
      · exact hrt j hjb
    · exact hext j hj2

theorem iterate_step_allClassesValid {N : Network} (hadm : N.admissible = true)
    (o : EventOrder) (k : ℕ) :
    AllClassesValid N ((step N o)^[k] Challenge.empty) := by
  induction k with
  | zero => exact allClassesValid_empty N
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact step_allClassesValid hadm o ih

private theorem length_le_sum_filter {α β : Type} (xs : List α) (ys : List β)
    (p : β → α → Bool) (hcov : ∀ x ∈ xs, ∃ y ∈ ys, p y x = true) :
    xs.length ≤ (ys.map fun y => (xs.filter (p y)).length).sum := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    have hcovT : ∀ x ∈ t, ∃ y ∈ ys, p y x = true := fun x hx => hcov x (List.mem_cons_of_mem _ hx)
    have hih := ih hcovT
    obtain ⟨y0, hy0, hpy0⟩ := hcov a List.mem_cons_self
    have hinc : ∀ l : List β,
        (l.map fun y => ((a :: t).filter (p y)).length).sum =
          (l.map fun y => (t.filter (p y)).length).sum +
          (l.map fun y => if p y a then 1 else 0).sum := by
      intro l
      induction l with
      | nil => simp
      | cons y l' ihl =>
        rw [List.map_cons, List.sum_cons, ihl]
        simp only [List.map_cons, List.sum_cons, List.filter_cons]
        cases p y a <;> simp <;> omega
    have hpos : 1 ≤ (ys.map fun y => if p y a then 1 else 0).sum := by
      obtain ⟨u, v, rfl⟩ := List.append_of_mem hy0
      simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons, hpy0, ite_true]
      omega
    rw [hinc ys]
    simp only [List.length_cons]
    omega

theorem population_le_sum_projects {N : Network} {x : State} (hx : AllClassesValid N x) :
    x.population ≤ (N.stations.map fun s => qPop (project N s (x.waiting, x.serving))).sum := by
  have hcovW : ∀ j ∈ x.waiting, ∃ s ∈ N.stations, belongs N s j = true := by
    intro j hj
    obtain ⟨hne, hall⟩ := hx.1 j hj
    cases j with
    | nil => exact absurd rfl hne
    | cons c tl =>
      have hc : c < N.2.1.length := hall c List.mem_cons_self
      refine ⟨N.station c, ?_, by simp [belongs]⟩
      unfold Network.stations
      rw [List.mem_eraseDups, List.mem_map]
      refine ⟨N.2.1[c], List.getElem_mem hc, ?_⟩
      unfold Network.station
      rw [List.getElem?_eq_getElem hc]
      rfl
  have hcovS : ∀ a ∈ x.serving, ∃ s ∈ N.stations, (a.station == s) = true := by
    intro a ha
    exact ⟨a.station, (hx.2 a ha).1, beq_self_eq_true _⟩
  have hW := length_le_sum_filter x.waiting N.stations (belongs N) hcovW
  have hS := length_le_sum_filter x.serving N.stations (fun s a => a.station == s) hcovS
  have hsplit : (N.stations.map fun s => qPop (project N s (x.waiting, x.serving))).sum =
      (N.stations.map fun s => (waitingAt N s x.waiting).length).sum +
      (N.stations.map fun s => (servingAt s x.serving).length).sum := by
    have h : ∀ l : List ℕ,
        (l.map fun s => qPop (project N s (x.waiting, x.serving))).sum =
        (l.map fun s => (waitingAt N s x.waiting).length).sum +
        (l.map fun s => (servingAt s x.serving).length).sum := by
      intro l
      induction l with
      | nil => simp
      | cons s t ih =>
        rw [List.map_cons, List.sum_cons, ih]
        simp only [List.map_cons, List.sum_cons, qPop, project]
        omega
    exact h _
  unfold State.population
  rw [hsplit]
  unfold waitingAt servingAt
  omega

/-- If every station projection at frame cuts `f * frameLen` is uniformly bounded by `B`,
then `Challenge.bounded N o` holds for all ticks. -/
theorem bounded_of_frame_cut_bound {N : Network} (hadm : N.admissible = true) (o : EventOrder)
    (frameLen B : ℕ) (hF : 0 < frameLen)
    (hcut : ∀ f : ℕ, ∀ s ∈ N.stations,
      let z := (step N o)^[f * frameLen] Challenge.empty
      qPop (project N s (z.waiting, z.serving)) ≤ B) :
    Challenge.bounded N o := by
  refine ⟨N.stations.length * B + frameLen * (N.stations.length + N.2.2.length), fun t => ?_⟩
  set k := t + 1
  set f := k / frameLen
  set r := k % frameLen
  have hkr : f * frameLen + r = k := by have := Nat.div_add_mod k frameLen; rw [Nat.mul_comm] at this; exact this
  have hr : r < frameLen := Nat.mod_lt k hF
  have htraj : trajectory N o t = (step N o)^[r] ((step N o)^[f * frameLen] Challenge.empty) := by
    unfold trajectory
    rw [← Function.iterate_add_apply, Nat.add_comm r, hkr]
  rw [htraj]
  have hmid := iterate_step_population_le N o ((step N o)^[f * frameLen] Challenge.empty) r
  have hval := iterate_step_allClassesValid hadm o (f * frameLen)
  have hsum := population_le_sum_projects hval
  have hsumB : (N.stations.map fun s =>
      qPop (project N s (((step N o)^[f * frameLen] Challenge.empty).waiting,
        ((step N o)^[f * frameLen] Challenge.empty).serving))).sum ≤ N.stations.length * B := by
    have h : ∀ l : List ℕ, (∀ s ∈ l, qPop (project N s (((step N o)^[f * frameLen] Challenge.empty).waiting,
        ((step N o)^[f * frameLen] Challenge.empty).serving)) ≤ B) →
        (l.map fun s => qPop (project N s (((step N o)^[f * frameLen] Challenge.empty).waiting,
          ((step N o)^[f * frameLen] Challenge.empty).serving))).sum ≤ l.length * B := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons s tl ih =>
        intro hl
        have h1 := hl s List.mem_cons_self
        have h2 := ih (fun s' hs' => hl s' (List.mem_cons_of_mem _ hs'))
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
        omega
    exact h N.stations (hcut f)
  have hrmul : r * (N.stations.length + N.2.2.length) ≤
      frameLen * (N.stations.length + N.2.2.length) :=
    Nat.mul_le_mul_right _ (Nat.le_of_lt hr)
  omega

/-- If some station projection grows arbitrarily large at positive ticks,
`Challenge.bounded N o` fails. -/
theorem not_bounded_of_unbounded_station {N : Network} (o : EventOrder)
    (hunb : ∀ M : ℕ, ∃ k s : ℕ, 0 < k ∧
      let z := (step N o)^[k] Challenge.empty
      M < qPop (project N s (z.waiting, z.serving))) :
    ¬ Challenge.bounded N o := by
  rintro ⟨B, hB⟩
  obtain ⟨k, s, hk, hgt⟩ := hunb B
  have hle := hB (k - 1)
  have htraj : trajectory N o (k - 1) = (step N o)^[k] Challenge.empty := by
    unfold trajectory; rw [show k - 1 + 1 = k by omega]
  rw [htraj] at hle
  have hproj := qPop_project_le_population N s ((step N o)^[k] Challenge.empty)
  omega

/-! ### 2. Multi-source ordered routing over sorted station lists -/

theorem filterMap_subset_sorted {α : Type} {l srcs : List ℕ}
    (hl : l.Pairwise (· < ·)) (hs : srcs.Pairwise (· < ·))
    (hsub : ∀ s ∈ srcs, s ∈ l) (f : ℕ → Option α)
    (hother : ∀ q ∈ l, q ∉ srcs → f q = none) :
    l.filterMap f = srcs.filterMap f := by
  induction l generalizing srcs with
  | nil =>
    cases srcs with
    | nil => rfl
    | cons s _ => exfalso; exact List.not_mem_nil (hsub s List.mem_cons_self)
  | cons a t ih =>
    rw [List.pairwise_cons] at hl
    cases srcs with
    | nil =>
      rw [List.filterMap_cons, hother a List.mem_cons_self (by simp)]
      exact ih hl.2 List.Pairwise.nil (fun _ h => by cases h)
        (fun q hq _ => hother q (List.mem_cons_of_mem _ hq) (by simp))
    | cons s srcs' =>
      rw [List.pairwise_cons] at hs
      have hsa : s = a ∨ s ∈ t := List.mem_cons.mp (hsub s List.mem_cons_self)
      rcases hsa with rfl | hst
      · rw [List.filterMap_cons, List.filterMap_cons]
        have hsub' : ∀ x ∈ srcs', x ∈ t := by
          intro x hx
          rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem _ hx)) with rfl | hxt
          · have := hs.1 x hx; omega
          · exact hxt
        have hother' : ∀ q ∈ t, q ∉ srcs' → f q = none := by
          intro q hqt hqns
          apply hother q (List.mem_cons_of_mem _ hqt)
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | h'
          · have := hl.1 q hqt; omega
          · exact hqns h'
        have hrec := ih hl.2 hs.2 hsub' hother'
        cases f s <;> simp [hrec]
      · have han : a ∉ s :: srcs' := by
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | h'
          · have := hl.1 a hst; omega
          · have hlt1 := hl.1 s hst
            have hlt2 := hs.1 a h'
            omega
        rw [List.filterMap_cons, hother a List.mem_cons_self han]
        have hsub' : ∀ x ∈ s :: srcs', x ∈ t := by
          intro x hx
          rcases List.mem_cons.mp (hsub x hx) with rfl | hxt
          · exact absurd hx han
          · exact hxt
        exact ih hl.2 (List.pairwise_cons.mpr hs) hsub'
          (fun q hq hqn => hother q (List.mem_cons_of_mem _ hq) hqn)

/-- Exact ordered arrivals at `dst` for `compileNetwork C` when only stations in
a strictly increasing list `srcs` can route jobs belonging to `dst`. -/
theorem waitingAt_arrivalsFrom_sorted (C : GateCircuit) (dst phase : ℕ)
    (v : ℕ → List Service) (srcs : List ℕ)
    (hs : srcs.Pairwise (· < ·)) (hsub : ∀ s ∈ srcs, s < numStations C)
    (hother : ∀ s < numStations C, s ∉ srcs →
      ∀ j, completed s (v s) = some j → belongs (compileNetwork C) dst j = false) :
    let N := compileNetwork C
    waitingAt N dst (arrivalsFrom N phase v) =
      (srcs.filterMap fun s => (completed s (v s)).filter (belongs N dst)) ++
      waitingAt N dst ((N.2.2.filter fun (t, _) => t == phase).map Prod.snd) := by
  dsimp only
  set N := compileNetwork C
  unfold waitingAt arrivalsFrom
  rw [List.filter_append, List.filter_filterMap]
  congr 1
  rw [compileNetwork_stations C]
  apply filterMap_subset_sorted List.pairwise_lt_range hs
  · intro s hsm; exact List.mem_range.mpr (hsub s hsm)
  · intro q hq hqns
    cases hc : completed q (v q) with
    | none => simp
    | some j =>
      have hf := hother q (List.mem_range.mp hq) hqns j hc
      simp [Option.filter, hf]

/-! ### 3. Exact external arrivals `extAt` for every station family of `compileNetwork C` -/

def extAt (N : Network) (s phase : ℕ) : List Job :=
  waitingAt N s ((N.2.2.filter fun (t, _) => t == phase).map Prod.snd)

private theorem extAt_from_streams (N : Network) (s phase : ℕ) (streams : List (ℕ × List ℕ)) :
    waitingAt N s ((streams.filter fun (t, _) => t == phase).map Prod.snd) =
      streams.filterMap fun (t, r) =>
        if t == phase && belongs N s r then some r else none := by
  unfold waitingAt
  induction streams with
  | nil => rfl
  | cons sr rest ih =>
    rcases sr with ⟨t, r⟩
    simp only [List.filter_cons, List.filterMap_cons]
    cases ht : (t == phase) with
    | true =>
      simp only [ite_true, Bool.true_and, List.map_cons, List.filter_cons]
      cases hb : belongs N s r with
      | true => simp only [ite_true, ih]
      | false => simp only [Bool.false_eq_true, ite_false, ih]
    | false =>
      simp only [Bool.false_eq_true, ite_false, Bool.false_and, ih]

private theorem extAt_split (C : GateCircuit) (s phase : ℕ) :
    let N := compileNetwork C
    let filt : List (ℕ × List ℕ) → List Job := fun st =>
      st.filterMap fun (t, r) => if t == phase && belongs N s r then some r else none
    extAt N s phase =
      filt (dataStreams C) ++ filt (relPProbeStreams C) ++
      filt (relQProbeStreams C) ++ filt (detProbeStreams C) ++
      filt (gateProbeStreams C) := by
  dsimp only
  rw [extAt, extAt_from_streams]
  simp only [compileNetwork, compileStreams, List.filterMap_append]

private theorem filterMap_eq_nil_of_none {α β : Type} {l : List α} {f : α → Option β}
    (h : ∀ x ∈ l, f x = none) : l.filterMap f = [] :=
  List.filterMap_eq_nil_iff.mpr h

private theorem filterMap_range_single {α : Type} (n k : ℕ) (hk : k < n)
    (f : ℕ → Option α) (hzero : ∀ i < n, i ≠ k → f i = none) :
    (List.range n).filterMap f = (f k).toList := by
  have h : ∀ l : List ℕ, l.Nodup → (∀ x ∈ l, x < n) →
      l.filterMap f = if k ∈ l then (f k).toList else [] := by
    intro l
    induction l with
    | nil => intros; simp
    | cons a t ih =>
      intro hnd hlt
      rw [List.nodup_cons] at hnd
      have ht := ih hnd.2 (fun x hx => hlt x (List.mem_cons_of_mem _ hx))
      rw [List.filterMap_cons]
      by_cases hak : a = k
      · subst hak
        rw [ht, if_neg hnd.1, if_pos List.mem_cons_self]
        cases f a <;> simp
      · rw [hzero a (hlt a List.mem_cons_self) hak, ht]
        by_cases hkt : k ∈ t <;> simp [Ne.symm hak, hkt]
  rw [h (List.range n) List.nodup_range (fun _ hx => List.mem_range.mp hx),
    if_pos (List.mem_range.mpr hk)]

private theorem belongs_cons_iff (N : Network) (s c : ℕ) (tl : Job) :
    belongs N s (c :: tl) = (N.station c == s) := rfl

private theorem filt_dataStreams (C : GateCircuit) (s phase : ℕ) :
    let N := compileNetwork C
    ((dataStreams C).filterMap fun (t, r) =>
      if t == phase && belongs N s r then some r else none) =
      if s < 2 * C.nRegs then
        if phase = 0 ∨ phase = 900 * netE C then
          [[clsL C s, clsDetC C s, clsH C (otherSide s)]]
        else []
      else [] := by
  have he := netE_ge C
  dsimp only
  set N := compileNetwork C
  set g : ℕ × List ℕ → Option Job :=
    fun (t, r) => if t == phase && belongs N s r then some r else none
  have hflat : (dataStreams C).filterMap g =
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (0, [clsL C k, clsDetC C k, clsH C (otherSide k)])) ++
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (900 * netE C, [clsL C k, clsDetC C k, clsH C (otherSide k)])) := by
    unfold dataStreams
    rw [show List.range 2 = [0, 1] from rfl]
    simp [List.filterMap_append, List.filterMap_map]
  rw [hflat]
  by_cases hs : s < 2 * C.nRegs
  · rw [if_pos hs]
    have hsingle : ∀ ph0 : ℕ,
        ((List.range (2 * C.nRegs)).filterMap fun k =>
          g (ph0, [clsL C k, clsDetC C k, clsH C (otherSide k)])) =
        if phase = ph0 then [[clsL C s, clsDetC C s, clsH C (otherSide s)]] else [] := by
      intro ph0
      rw [filterMap_range_single (2 * C.nRegs) s hs]
      · have hi := clsL_info C hs
        simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stMain,
          beq_self_eq_true, Bool.and_true]
        by_cases hp : phase = ph0
        · subst hp; simp
        · simp [hp, Ne.symm hp]
      · intro k hk hne
        have hi := clsL_info C hk
        simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stMain]
        have hbeq : (k == s) = false := beq_false_of_ne hne
        simp [hbeq]
    rw [hsingle 0, hsingle (900 * netE C)]
    by_cases h0 : phase = 0
    · subst h0; simp [show (0 : ℕ) ≠ 900 * netE C by omega]
    · by_cases h9 : phase = 900 * netE C
      · subst h9; simp [h0]
      · simp [h0, h9]
  · rw [if_neg hs]
    have hnil : ∀ ph0 : ℕ,
        ((List.range (2 * C.nRegs)).filterMap fun k =>
          g (ph0, [clsL C k, clsDetC C k, clsH C (otherSide k)])) = [] := by
      intro ph0
      apply filterMap_eq_nil_of_none
      intro k hk
      have hi := clsL_info C (List.mem_range.mp hk)
      have hlt := List.mem_range.mp hk
      simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stMain]
      have hbeq : (k == s) = false := beq_false_of_ne (by omega)
      simp [hbeq]
    rw [hnil 0, hnil (900 * netE C)]; rfl

private theorem filt_relPProbeStreams (C : GateCircuit) (s phase : ℕ) :
    let N := compileNetwork C
    ((relPProbeStreams C).filterMap fun (t, r) =>
      if t == phase && belongs N s r then some r else none) =
      if 4 * C.nRegs ≤ s ∧ s < 8 * C.nRegs then
        let pk := s - 4 * C.nRegs
        let p := pk / (2 * C.nRegs)
        let k := pk % (2 * C.nRegs)
        if phase = p * 900 * netE C + 600 * netE C - 1 then
          [[clsRelPProbe C p k, clsP C k]]
        else []
      else [] := by
  dsimp only
  set N := compileNetwork C
  set g : ℕ × List ℕ → Option Job :=
    fun (t, r) => if t == phase && belongs N s r then some r else none
  have hflat : (relPProbeStreams C).filterMap g =
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (600 * netE C - 1, [clsRelPProbe C 0 k, clsP C k])) ++
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (900 * netE C + 600 * netE C - 1, [clsRelPProbe C 1 k, clsP C k])) := by
    unfold relPProbeStreams
    rw [show List.range 2 = [0, 1] from rfl]
    simp [List.filterMap_append, List.filterMap_map]
  rw [hflat]
  have hpart : ∀ p < 2,
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (p * 900 * netE C + 600 * netE C - 1, [clsRelPProbe C p k, clsP C k])) =
      if 4 * C.nRegs + p * (2 * C.nRegs) ≤ s ∧ s < 4 * C.nRegs + (p + 1) * (2 * C.nRegs) then
        let k := s - (4 * C.nRegs + p * (2 * C.nRegs))
        if phase = p * 900 * netE C + 600 * netE C - 1 then
          [[clsRelPProbe C p k, clsP C k]]
        else []
      else [] := by
    intro p hp
    have hmul : (p + 1) * (2 * C.nRegs) = p * (2 * C.nRegs) + 2 * C.nRegs := Nat.succ_mul _ _
    by_cases hs : 4 * C.nRegs + p * (2 * C.nRegs) ≤ s ∧ s < 4 * C.nRegs + (p + 1) * (2 * C.nRegs)
    · rw [if_pos hs]
      set k := s - (4 * C.nRegs + p * (2 * C.nRegs))
      have hk : k < 2 * C.nRegs := by omega
      rw [filterMap_range_single (2 * C.nRegs) k hk]
      · have hi := clsRelPProbe_info C hp hk
        simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stRelP,
          show 4 * C.nRegs + p * (2 * C.nRegs) + k = s by omega, beq_self_eq_true, Bool.and_true]
        by_cases hph : phase = p * 900 * netE C + 600 * netE C - 1
        · subst hph; simp
        · simp [hph, Ne.symm hph]
      · intro k' hk' hne
        have hi := clsRelPProbe_info C hp hk'
        simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stRelP]
        have hbeq : (4 * C.nRegs + p * (2 * C.nRegs) + k' == s) = false := beq_false_of_ne (by omega)
        simp [hbeq]
    · rw [if_neg hs]
      apply filterMap_eq_nil_of_none
      intro k' hk'
      have hkLt := List.mem_range.mp hk'
      have hi := clsRelPProbe_info C hp hkLt
      simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stRelP]
      have hbeq : (4 * C.nRegs + p * (2 * C.nRegs) + k' == s) = false := beq_false_of_ne (by omega)
      simp [hbeq]
  have h0 := hpart 0 (by omega)
  have h1 := hpart 1 (by omega)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
  rw [h0, h1]
  by_cases hs : 4 * C.nRegs ≤ s ∧ s < 8 * C.nRegs
  · rw [if_pos hs]
    set pk := s - 4 * C.nRegs
    have hK : 0 < 2 * C.nRegs := by omega
    have h2K : (1 + 1) * (2 * C.nRegs) = 4 * C.nRegs := by omega
    by_cases hlt : s < 6 * C.nRegs
    · have hp0 : pk / (2 * C.nRegs) = 0 := Nat.div_eq_of_lt (by omega)
      have hk0 : pk % (2 * C.nRegs) = pk := Nat.mod_eq_of_lt (by omega)
      rw [if_pos (by omega : 4 * C.nRegs + 0 ≤ s ∧ s < 4 * C.nRegs + 2 * C.nRegs),
        if_neg (by omega : ¬ (4 * C.nRegs + 2 * C.nRegs ≤ s ∧ s < 4 * C.nRegs + (1 + 1) * (2 * C.nRegs))),
        List.append_nil]
      simp only [hp0, hk0, Nat.zero_mul, Nat.zero_add, Nat.add_zero, pk]
    · have hp1 : pk / (2 * C.nRegs) = 1 := by
        have hge : 1 ≤ pk / (2 * C.nRegs) := Nat.div_pos (by omega) hK
        have hlt2 : pk / (2 * C.nRegs) < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hk1 : pk % (2 * C.nRegs) = s - 6 * C.nRegs := by
        have := Nat.div_add_mod pk (2 * C.nRegs); rw [hp1] at this; omega
      rw [if_neg (by omega : ¬ (4 * C.nRegs + 0 ≤ s ∧ s < 4 * C.nRegs + 2 * C.nRegs)),
        if_pos (by omega : 4 * C.nRegs + 2 * C.nRegs ≤ s ∧ s < 4 * C.nRegs + (1 + 1) * (2 * C.nRegs)),
        List.nil_append]
      simp only [hp1, hk1, Nat.one_mul, show s - (4 * C.nRegs + 2 * C.nRegs) = s - 6 * C.nRegs by omega]
  · rw [if_neg hs,
      if_neg (by omega : ¬ (4 * C.nRegs + 0 ≤ s ∧ s < 4 * C.nRegs + 2 * C.nRegs)),
      if_neg (by omega : ¬ (4 * C.nRegs + 2 * C.nRegs ≤ s ∧ s < 4 * C.nRegs + (1 + 1) * (2 * C.nRegs)))]; rfl

private theorem filt_relQProbeStreams (C : GateCircuit) (s phase : ℕ) :
    let N := compileNetwork C
    ((relQProbeStreams C).filterMap fun (t, r) =>
      if t == phase && belongs N s r then some r else none) =
      if 8 * C.nRegs ≤ s ∧ s < 12 * C.nRegs then
        let pk := s - 8 * C.nRegs
        let p := pk / (2 * C.nRegs)
        let k := pk % (2 * C.nRegs)
        if phase = p * 900 * netE C + 50 * netE C - 1 then
          [[clsRelQProbe C p k, clsQ C k]]
        else []
      else [] := by
  dsimp only
  set N := compileNetwork C
  set g : ℕ × List ℕ → Option Job :=
    fun (t, r) => if t == phase && belongs N s r then some r else none
  have hflat : (relQProbeStreams C).filterMap g =
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (50 * netE C - 1, [clsRelQProbe C 0 k, clsQ C k])) ++
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (900 * netE C + 50 * netE C - 1, [clsRelQProbe C 1 k, clsQ C k])) := by
    unfold relQProbeStreams
    rw [show List.range 2 = [0, 1] from rfl]
    simp [List.filterMap_append, List.filterMap_map]
  rw [hflat]
  have hpart : ∀ p < 2,
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (p * 900 * netE C + 50 * netE C - 1, [clsRelQProbe C p k, clsQ C k])) =
      if 8 * C.nRegs + p * (2 * C.nRegs) ≤ s ∧ s < 8 * C.nRegs + (p + 1) * (2 * C.nRegs) then
        let k := s - (8 * C.nRegs + p * (2 * C.nRegs))
        if phase = p * 900 * netE C + 50 * netE C - 1 then
          [[clsRelQProbe C p k, clsQ C k]]
        else []
      else [] := by
    intro p hp
    have hmul : (p + 1) * (2 * C.nRegs) = p * (2 * C.nRegs) + 2 * C.nRegs := Nat.succ_mul _ _
    by_cases hs : 8 * C.nRegs + p * (2 * C.nRegs) ≤ s ∧ s < 8 * C.nRegs + (p + 1) * (2 * C.nRegs)
    · rw [if_pos hs]
      set k := s - (8 * C.nRegs + p * (2 * C.nRegs))
      have hk : k < 2 * C.nRegs := by omega
      rw [filterMap_range_single (2 * C.nRegs) k hk]
      · have hi := clsRelQProbe_info C hp hk
        simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stRelQ,
          show 8 * C.nRegs + p * (2 * C.nRegs) + k = s by omega, beq_self_eq_true, Bool.and_true]
        by_cases hph : phase = p * 900 * netE C + 50 * netE C - 1
        · subst hph; simp
        · simp [hph, Ne.symm hph]
      · intro k' hk' hne
        have hi := clsRelQProbe_info C hp hk'
        simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stRelQ]
        have hbeq : (8 * C.nRegs + p * (2 * C.nRegs) + k' == s) = false := beq_false_of_ne (by omega)
        simp [hbeq]
    · rw [if_neg hs]
      apply filterMap_eq_nil_of_none
      intro k' hk'
      have hkLt := List.mem_range.mp hk'
      have hi := clsRelQProbe_info C hp hkLt
      simp only [g, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stRelQ]
      have hbeq : (8 * C.nRegs + p * (2 * C.nRegs) + k' == s) = false := beq_false_of_ne (by omega)
      simp [hbeq]
  have h0 := hpart 0 (by omega)
  have h1 := hpart 1 (by omega)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
  rw [h0, h1]
  by_cases hs : 8 * C.nRegs ≤ s ∧ s < 12 * C.nRegs
  · rw [if_pos hs]
    set pk := s - 8 * C.nRegs
    have hK : 0 < 2 * C.nRegs := by omega
    have h2K : (1 + 1) * (2 * C.nRegs) = 4 * C.nRegs := by omega
    by_cases hlt : s < 10 * C.nRegs
    · have hp0 : pk / (2 * C.nRegs) = 0 := Nat.div_eq_of_lt (by omega)
      have hk0 : pk % (2 * C.nRegs) = pk := Nat.mod_eq_of_lt (by omega)
      rw [if_pos (by omega : 8 * C.nRegs + 0 ≤ s ∧ s < 8 * C.nRegs + 2 * C.nRegs),
        if_neg (by omega : ¬ (8 * C.nRegs + 2 * C.nRegs ≤ s ∧ s < 8 * C.nRegs + (1 + 1) * (2 * C.nRegs))),
        List.append_nil]
      simp only [hp0, hk0, Nat.zero_mul, Nat.zero_add, Nat.add_zero, pk]
    · have hp1 : pk / (2 * C.nRegs) = 1 := by
        have hge : 1 ≤ pk / (2 * C.nRegs) := Nat.div_pos (by omega) hK
        have hlt2 : pk / (2 * C.nRegs) < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hk1 : pk % (2 * C.nRegs) = s - 10 * C.nRegs := by
        have := Nat.div_add_mod pk (2 * C.nRegs); rw [hp1] at this; omega
      rw [if_neg (by omega : ¬ (8 * C.nRegs + 0 ≤ s ∧ s < 8 * C.nRegs + 2 * C.nRegs)),
        if_pos (by omega : 8 * C.nRegs + 2 * C.nRegs ≤ s ∧ s < 8 * C.nRegs + (1 + 1) * (2 * C.nRegs)),
        List.nil_append]
      simp only [hp1, hk1, Nat.one_mul, show s - (8 * C.nRegs + 2 * C.nRegs) = s - 10 * C.nRegs by omega]
  · rw [if_neg hs,
      if_neg (by omega : ¬ (8 * C.nRegs + 0 ≤ s ∧ s < 8 * C.nRegs + 2 * C.nRegs)),
      if_neg (by omega : ¬ (8 * C.nRegs + 2 * C.nRegs ≤ s ∧ s < 8 * C.nRegs + (1 + 1) * (2 * C.nRegs)))]; rfl

private theorem filt_detProbeStreams (C : GateCircuit) (s phase : ℕ) :
    let N := compileNetwork C
    ((detProbeStreams C).filterMap fun (t, r) =>
      if t == phase && belongs N s r then some r else none) =
      if 2 * C.nRegs ≤ s ∧ s < 4 * C.nRegs then
        let k := s - 2 * C.nRegs
        if phase = netE C + 10 then [detProbeRoute C 0 k]
        else if phase = 900 * netE C + netE C + 10 then [detProbeRoute C 1 k]
        else []
      else [] := by
  have he := netE_ge C
  dsimp only
  set N := compileNetwork C
  set g : ℕ × List ℕ → Option Job :=
    fun (t, r) => if t == phase && belongs N s r then some r else none
  have hflat : (detProbeStreams C).filterMap g =
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (netE C + 10, detProbeRoute C 0 k)) ++
      ((List.range (2 * C.nRegs)).filterMap fun k =>
        g (900 * netE C + netE C + 10, detProbeRoute C 1 k)) := by
    unfold detProbeStreams
    rw [show List.range 2 = [0, 1] from rfl]
    simp [List.filterMap_append, List.filterMap_map]
  rw [hflat]
  by_cases hs : 2 * C.nRegs ≤ s ∧ s < 4 * C.nRegs
  · rw [if_pos hs]
    set k := s - 2 * C.nRegs
    have hk : k < 2 * C.nRegs := by omega
    have hpart : ∀ p < 2,
        ((List.range (2 * C.nRegs)).filterMap fun k' =>
          g (p * 900 * netE C + netE C + 10, detProbeRoute C p k')) =
        if phase = p * 900 * netE C + netE C + 10 then [detProbeRoute C p k] else [] := by
      intro p hp
      rw [filterMap_range_single (2 * C.nRegs) k hk]
      · have hi := clsDetProbe_info C hp hk
        simp only [g, detProbeRoute, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stDet,
          show 2 * C.nRegs + k = s by omega, beq_self_eq_true, Bool.and_true]
        by_cases hph : phase = p * 900 * netE C + netE C + 10
        · subst hph; simp
        · simp [hph, Ne.symm hph]
      · intro k' hk' hne
        have hi := clsDetProbe_info C hp hk'
        simp only [g, detProbeRoute, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stDet]
        have hbeq : (2 * C.nRegs + k' == s) = false := beq_false_of_ne (by omega)
        simp [hbeq]
    have h0 := hpart 0 (by omega)
    have h1 := hpart 1 (by omega)
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
    rw [h0, h1]
    by_cases hph0 : phase = netE C + 10
    · subst hph0; simp [show netE C ≠ 0 by omega]
    · by_cases hph1 : phase = 900 * netE C + netE C + 10
      · subst hph1; simp [show netE C ≠ 0 by omega]
      · simp [hph0, hph1]
  · rw [if_neg hs]
    have hnil : ∀ p < 2,
        ((List.range (2 * C.nRegs)).filterMap fun k' =>
          g (p * 900 * netE C + netE C + 10, detProbeRoute C p k')) = [] := by
      intro p hp
      apply filterMap_eq_nil_of_none
      intro k' hk'
      have hkLt := List.mem_range.mp hk'
      have hi := clsDetProbe_info C hp hkLt
      simp only [g, detProbeRoute, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stDet]
      have hbeq : (2 * C.nRegs + k' == s) = false := beq_false_of_ne (by omega)
      simp [hbeq]
    have h0 := hnil 0 (by omega); have h1 := hnil 1 (by omega)
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
    rw [h0, h1]; rfl

private theorem filt_gateProbeStreams (C : GateCircuit) (s phase : ℕ) :
    let N := compileNetwork C
    ((gateProbeStreams C).filterMap fun (t, r) =>
      if t == phase && belongs N s r then some r else none) =
      if 12 * C.nRegs ≤ s ∧ s < 12 * C.nRegs + 2 * C.gates.length then
        let pg := s - 12 * C.nRegs
        let p := pg / C.gates.length
        let gIdx := pg % C.gates.length
        if phase = p * 900 * netE C + gateBase C gIdx + 5 then
          [gateProbeRoute C p gIdx]
        else []
      else [] := by
  dsimp only
  set N := compileNetwork C
  set fn : ℕ × List ℕ → Option Job :=
    fun (t, r) => if t == phase && belongs N s r then some r else none
  have hflat : (gateProbeStreams C).filterMap fn =
      ((List.range C.gates.length).filterMap fun g =>
        fn (gateBase C g + 5, gateProbeRoute C 0 g)) ++
      ((List.range C.gates.length).filterMap fun g =>
        fn (900 * netE C + gateBase C g + 5, gateProbeRoute C 1 g)) := by
    unfold gateProbeStreams
    rw [show List.range 2 = [0, 1] from rfl]
    simp [List.filterMap_append, List.filterMap_map]
  rw [hflat]
  have hpart : ∀ p < 2,
      ((List.range C.gates.length).filterMap fun g =>
        fn (p * 900 * netE C + gateBase C g + 5, gateProbeRoute C p g)) =
      if 12 * C.nRegs + p * C.gates.length ≤ s ∧ s < 12 * C.nRegs + (p + 1) * C.gates.length then
        let gIdx := s - (12 * C.nRegs + p * C.gates.length)
        if phase = p * 900 * netE C + gateBase C gIdx + 5 then
          [gateProbeRoute C p gIdx]
        else []
      else [] := by
    intro p hp
    have hmul : (p + 1) * C.gates.length = p * C.gates.length + C.gates.length := Nat.succ_mul _ _
    by_cases hs : 12 * C.nRegs + p * C.gates.length ≤ s ∧ s < 12 * C.nRegs + (p + 1) * C.gates.length
    · rw [if_pos hs]
      set gIdx := s - (12 * C.nRegs + p * C.gates.length)
      have hg : gIdx < C.gates.length := by omega
      rw [filterMap_range_single C.gates.length gIdx hg]
      · have hi := clsGateProbe_info C hp hg
        simp only [fn, gateProbeRoute, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stGate,
          show 12 * C.nRegs + p * C.gates.length + gIdx = s by omega, beq_self_eq_true, Bool.and_true]
        by_cases hph : phase = p * 900 * netE C + gateBase C gIdx + 5
        · subst hph; simp
        · simp [hph, Ne.symm hph]
      · intro g' hg' hne
        have hi := clsGateProbe_info C hp hg'
        simp only [fn, gateProbeRoute, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stGate]
        have hbeq : (12 * C.nRegs + p * C.gates.length + g' == s) = false := beq_false_of_ne (by omega)
        simp [hbeq]
    · rw [if_neg hs]
      apply filterMap_eq_nil_of_none
      intro g' hg'
      have hgLt := List.mem_range.mp hg'
      have hi := clsGateProbe_info C hp hgLt
      simp only [fn, gateProbeRoute, belongs_cons_iff, N, compileNetwork_station C hi.1, hi.2, stGate]
      have hbeq : (12 * C.nRegs + p * C.gates.length + g' == s) = false := beq_false_of_ne (by omega)
      simp [hbeq]
  have h0 := hpart 0 (by omega)
  have h1 := hpart 1 (by omega)
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul] at h0 h1
  rw [h0, h1]
  by_cases hs : 12 * C.nRegs ≤ s ∧ s < 12 * C.nRegs + 2 * C.gates.length
  · rw [if_pos hs]
    set pg := s - 12 * C.nRegs
    have hG : 0 < C.gates.length := by omega
    have h2G : (1 + 1) * C.gates.length = 2 * C.gates.length := by omega
    by_cases hlt : s < 12 * C.nRegs + C.gates.length
    · have hp0 : pg / C.gates.length = 0 := Nat.div_eq_of_lt (by omega)
      have hg0 : pg % C.gates.length = pg := Nat.mod_eq_of_lt (by omega)
      rw [if_pos (by omega : 12 * C.nRegs + 0 ≤ s ∧ s < 12 * C.nRegs + C.gates.length),
        if_neg (by omega : ¬ (12 * C.nRegs + C.gates.length ≤ s ∧ s < 12 * C.nRegs + (1 + 1) * C.gates.length)),
        List.append_nil]
      simp only [hp0, hg0, Nat.zero_mul, Nat.zero_add, Nat.add_zero, pg]
    · have hp1 : pg / C.gates.length = 1 := by
        have hge : 1 ≤ pg / C.gates.length := Nat.div_pos (by omega) hG
        have hlt2 : pg / C.gates.length < 2 := Nat.div_lt_of_lt_mul (by omega)
        omega
      have hg1 : pg % C.gates.length = s - (12 * C.nRegs + C.gates.length) := by
        have := Nat.div_add_mod pg C.gates.length; rw [hp1] at this; omega
      rw [if_neg (by omega : ¬ (12 * C.nRegs + 0 ≤ s ∧ s < 12 * C.nRegs + C.gates.length)),
        if_pos (by omega : 12 * C.nRegs + C.gates.length ≤ s ∧ s < 12 * C.nRegs + (1 + 1) * C.gates.length),
        List.nil_append]
      simp only [hp1, hg1, Nat.one_mul]
  · rw [if_neg hs,
      if_neg (by omega : ¬ (12 * C.nRegs + 0 ≤ s ∧ s < 12 * C.nRegs + C.gates.length)),
      if_neg (by omega : ¬ (12 * C.nRegs + C.gates.length ≤ s ∧ s < 12 * C.nRegs + (1 + 1) * C.gates.length))]; rfl

theorem extAt_main (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) (phase : ℕ) :
    extAt (compileNetwork C) (stMain C k) phase =
      if phase = 0 ∨ phase = 900 * netE C then
        [[clsL C k, clsDetC C k, clsH C (otherSide k)]]
      else [] := by
  rw [extAt_split]; dsimp only
  rw [filt_dataStreams, filt_relPProbeStreams, filt_relQProbeStreams,
    filt_detProbeStreams, filt_gateProbeStreams]
  simp only [stMain, if_pos hk, if_neg (by omega : ¬ (4 * C.nRegs ≤ k ∧ k < 8 * C.nRegs)),
    if_neg (by omega : ¬ (8 * C.nRegs ≤ k ∧ k < 12 * C.nRegs)),
    if_neg (by omega : ¬ (2 * C.nRegs ≤ k ∧ k < 4 * C.nRegs)),
    if_neg (by omega : ¬ (12 * C.nRegs ≤ k ∧ k < 12 * C.nRegs + 2 * C.gates.length)),
    List.append_nil]

theorem extAt_det (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) (phase : ℕ) :
    extAt (compileNetwork C) (stDet C k) phase =
      if phase = netE C + 10 then [detProbeRoute C 0 k]
      else if phase = 900 * netE C + netE C + 10 then [detProbeRoute C 1 k]
      else [] := by
  rw [extAt_split]; dsimp only
  rw [filt_dataStreams, filt_relPProbeStreams, filt_relQProbeStreams,
    filt_detProbeStreams, filt_gateProbeStreams]
  simp only [stDet,
    if_neg (by omega : ¬ (2 * C.nRegs + k < 2 * C.nRegs)),
    if_neg (by omega : ¬ (4 * C.nRegs ≤ 2 * C.nRegs + k ∧ 2 * C.nRegs + k < 8 * C.nRegs)),
    if_neg (by omega : ¬ (8 * C.nRegs ≤ 2 * C.nRegs + k ∧ 2 * C.nRegs + k < 12 * C.nRegs)),
    if_pos (by omega : 2 * C.nRegs ≤ 2 * C.nRegs + k ∧ 2 * C.nRegs + k < 4 * C.nRegs),
    if_neg (by omega : ¬ (12 * C.nRegs ≤ 2 * C.nRegs + k ∧ 2 * C.nRegs + k < 12 * C.nRegs + 2 * C.gates.length)),
    List.nil_append, List.append_nil, show 2 * C.nRegs + k - 2 * C.nRegs = k by omega]

theorem extAt_relP (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) (phase : ℕ) :
    extAt (compileNetwork C) (stRelP C p k) phase =
      if phase = p * 900 * netE C + 600 * netE C - 1 then
        [[clsRelPProbe C p k, clsP C k]]
      else [] := by
  have hpkLt : p * (2 * C.nRegs) + k < 4 * C.nRegs := by
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega
  have hdiv : (p * (2 * C.nRegs) + k) / (2 * C.nRegs) = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : (p * (2 * C.nRegs) + k) % (2 * C.nRegs) = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [extAt_split]; dsimp only
  rw [filt_dataStreams, filt_relPProbeStreams, filt_relQProbeStreams,
    filt_detProbeStreams, filt_gateProbeStreams]
  simp only [stRelP,
    if_neg (by omega : ¬ (4 * C.nRegs + p * (2 * C.nRegs) + k < 2 * C.nRegs)),
    if_pos (by omega : 4 * C.nRegs ≤ 4 * C.nRegs + p * (2 * C.nRegs) + k ∧
      4 * C.nRegs + p * (2 * C.nRegs) + k < 8 * C.nRegs),
    if_neg (by omega : ¬ (8 * C.nRegs ≤ 4 * C.nRegs + p * (2 * C.nRegs) + k ∧
      4 * C.nRegs + p * (2 * C.nRegs) + k < 12 * C.nRegs)),
    if_neg (by omega : ¬ (2 * C.nRegs ≤ 4 * C.nRegs + p * (2 * C.nRegs) + k ∧
      4 * C.nRegs + p * (2 * C.nRegs) + k < 4 * C.nRegs)),
    if_neg (by omega : ¬ (12 * C.nRegs ≤ 4 * C.nRegs + p * (2 * C.nRegs) + k ∧
      4 * C.nRegs + p * (2 * C.nRegs) + k < 12 * C.nRegs + 2 * C.gates.length)),
    List.nil_append, List.append_nil,
    show 4 * C.nRegs + p * (2 * C.nRegs) + k - 4 * C.nRegs = p * (2 * C.nRegs) + k by omega,
    hdiv, hmod]

theorem extAt_relQ (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) (phase : ℕ) :
    extAt (compileNetwork C) (stRelQ C p k) phase =
      if phase = p * 900 * netE C + 50 * netE C - 1 then
        [[clsRelQProbe C p k, clsQ C k]]
      else [] := by
  have hpkLt : p * (2 * C.nRegs) + k < 4 * C.nRegs := by
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega
  have hdiv : (p * (2 * C.nRegs) + k) / (2 * C.nRegs) = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hk, Nat.add_zero]
  have hmod : (p * (2 * C.nRegs) + k) % (2 * C.nRegs) = k := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [extAt_split]; dsimp only
  rw [filt_dataStreams, filt_relPProbeStreams, filt_relQProbeStreams,
    filt_detProbeStreams, filt_gateProbeStreams]
  simp only [stRelQ,
    if_neg (by omega : ¬ (8 * C.nRegs + p * (2 * C.nRegs) + k < 2 * C.nRegs)),
    if_neg (by omega : ¬ (4 * C.nRegs ≤ 8 * C.nRegs + p * (2 * C.nRegs) + k ∧
      8 * C.nRegs + p * (2 * C.nRegs) + k < 8 * C.nRegs)),
    if_pos (by omega : 8 * C.nRegs ≤ 8 * C.nRegs + p * (2 * C.nRegs) + k ∧
      8 * C.nRegs + p * (2 * C.nRegs) + k < 12 * C.nRegs),
    if_neg (by omega : ¬ (2 * C.nRegs ≤ 8 * C.nRegs + p * (2 * C.nRegs) + k ∧
      8 * C.nRegs + p * (2 * C.nRegs) + k < 4 * C.nRegs)),
    if_neg (by omega : ¬ (12 * C.nRegs ≤ 8 * C.nRegs + p * (2 * C.nRegs) + k ∧
      8 * C.nRegs + p * (2 * C.nRegs) + k < 12 * C.nRegs + 2 * C.gates.length)),
    List.nil_append, List.append_nil,
    show 8 * C.nRegs + p * (2 * C.nRegs) + k - 8 * C.nRegs = p * (2 * C.nRegs) + k by omega,
    hdiv, hmod]

theorem extAt_gate (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) (phase : ℕ) :
    extAt (compileNetwork C) (stGate C p g) phase =
      if phase = p * 900 * netE C + gateBase C g + 5 then
        [gateProbeRoute C p g]
      else [] := by
  have hpgLt : p * C.gates.length + g < 2 * C.gates.length := by
    rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega
  have hdiv : (p * C.gates.length + g) / C.gates.length = p := by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hg, Nat.add_zero]
  have hmod : (p * C.gates.length + g) % C.gates.length = g := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hg]
  rw [extAt_split]; dsimp only
  rw [filt_dataStreams, filt_relPProbeStreams, filt_relQProbeStreams,
    filt_detProbeStreams, filt_gateProbeStreams]
  simp only [stGate,
    if_neg (by omega : ¬ (12 * C.nRegs + p * C.gates.length + g < 2 * C.nRegs)),
    if_neg (by omega : ¬ (4 * C.nRegs ≤ 12 * C.nRegs + p * C.gates.length + g ∧
      12 * C.nRegs + p * C.gates.length + g < 8 * C.nRegs)),
    if_neg (by omega : ¬ (8 * C.nRegs ≤ 12 * C.nRegs + p * C.gates.length + g ∧
      12 * C.nRegs + p * C.gates.length + g < 12 * C.nRegs)),
    if_neg (by omega : ¬ (2 * C.nRegs ≤ 12 * C.nRegs + p * C.gates.length + g ∧
      12 * C.nRegs + p * C.gates.length + g < 4 * C.nRegs)),
    if_pos (by omega : 12 * C.nRegs ≤ 12 * C.nRegs + p * C.gates.length + g ∧
      12 * C.nRegs + p * C.gates.length + g < 12 * C.nRegs + 2 * C.gates.length),
    List.nil_append, List.append_nil,
    show 12 * C.nRegs + p * C.gates.length + g - 12 * C.nRegs = p * C.gates.length + g by omega,
    hdiv, hmod]

theorem extAt_delay (C : GateCircuit) {s : ℕ}
    (hs : 12 * C.nRegs + 2 * C.gates.length ≤ s) (phase : ℕ) :
    extAt (compileNetwork C) s phase = [] := by
  rw [extAt_split]; dsimp only
  rw [filt_dataStreams, filt_relPProbeStreams, filt_relQProbeStreams,
    filt_detProbeStreams, filt_gateProbeStreams]
  simp only [
    if_neg (by omega : ¬ (s < 2 * C.nRegs)),
    if_neg (by omega : ¬ (4 * C.nRegs ≤ s ∧ s < 8 * C.nRegs)),
    if_neg (by omega : ¬ (8 * C.nRegs ≤ s ∧ s < 12 * C.nRegs)),
    if_neg (by omega : ¬ (2 * C.nRegs ≤ s ∧ s < 4 * C.nRegs)),
    if_neg (by omega : ¬ (12 * C.nRegs ≤ s ∧ s < 12 * C.nRegs + 2 * C.gates.length)),
    List.append_nil]

/-! ### 4. Consumer lookup completeness and exact route tails from `C.WF` -/

private theorem nodup_flatMap_unique {α β : Type} {l : List α} {f : α → List β}
    (hnd : (l.flatMap f).Nodup) {i j : ℕ} (hi : i < l.length) (hj : j < l.length)
    {x : β} (hxi : x ∈ f l[i]) (hxj : x ∈ f l[j]) : i = j := by
  induction l generalizing i j with
  | nil => simp at hi
  | cons a t ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        exfalso
        have hj' : j' < t.length := by simp at hj; omega
        have hmem : x ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[j'], List.getElem_mem hj', hxj⟩
        exact hnd.2.2 x hxi x hmem rfl
    | succ i' =>
      cases j with
      | zero =>
        exfalso
        have hi' : i' < t.length := by simp at hi; omega
        have hmem : x ∈ t.flatMap f := List.mem_flatMap.mpr ⟨t[i'], List.getElem_mem hi', hxi⟩
        exact hnd.2.2 x hxj x hmem rfl
      | succ j' =>
        exact congrArg Nat.succ (ih hnd.2.1 (by simp at hi; omega) (by simp at hj; omega) hxi hxj)

private theorem find?_range_eq_of_unique (n k : ℕ) (hk : k < n) (p : ℕ → Bool)
    (hpk : p k = true) (huniq : ∀ i < n, p i = true → i = k) :
    (List.range n).find? p = some k := by
  cases hf : (List.range n).find? p with
  | none =>
    have hfalse := List.find?_eq_none.mp hf k (List.mem_range.mpr hk)
    exact absurd hpk hfalse
  | some j =>
    have hjMem := List.mem_range.mp (List.mem_of_find?_eq_some hf)
    have hjp := List.find?_some hf
    rw [huniq j hjMem hjp]

private theorem allConsumed_parts {C : GateCircuit} (hC : C.WF) :
    let a := C.gates.flatMap gateInputs
    let b := C.memOut.map Origin.gateProbe
    let c := C.relPOut.flatMap fun t => [.gateProbe t.1, .gateProbe t.2.1, .gateProbe t.2.2]
    let d := C.relQOut.map Origin.gateProbe
    a.Nodup ∧ b.Nodup ∧ c.Nodup ∧ d.Nodup ∧
    (∀ x ∈ a, x ∉ b ∧ x ∉ c ∧ x ∉ d) ∧
    (∀ x ∈ b, x ∉ c ∧ x ∉ d) ∧
    (∀ x ∈ c, x ∉ d) := by
  have hnd := hC.2.2.2.1
  unfold GateCircuit.allConsumed at hnd
  rw [List.nodup_append, List.nodup_append, List.nodup_append] at hnd
  rcases hnd with ⟨⟨⟨ha, hb, hab⟩, hc, habc⟩, hd, habcd⟩
  refine ⟨ha, hb, hc, hd, ?_, ?_, ?_⟩
  · intro x hxa
    refine ⟨fun hxb => hab x hxa x hxb rfl,
      fun hxc => habc x (List.mem_append_left _ hxa) x hxc rfl,
      fun hxd => habcd x (List.mem_append_left _ (List.mem_append_left _ hxa)) x hxd rfl⟩
  · intro x hxb
    refine ⟨fun hxc => habc x (List.mem_append_right _ hxb) x hxc rfl,
      fun hxd => habcd x (List.mem_append_left _ (List.mem_append_right _ hxb)) x hxd rfl⟩
  · intro x hxc hxd
    exact habcd x (List.mem_append_right _ hxc) x hxd rfl

private theorem gateInputs_unique {C : GateCircuit} (hC : C.WF)
    {g1 g2 : ℕ} (hg1 : g1 < C.gates.length) (hg2 : g2 < C.gates.length)
    {o : Origin} (h1 : o ∈ gateInputs C.gates[g1]) (h2 : o ∈ gateInputs C.gates[g2]) :
    g1 = g2 :=
  nodup_flatMap_unique (allConsumed_parts hC).1 hg1 hg2 h1 h2

private theorem gateInputs_nor_ne {C : GateCircuit} (hC : C.WF)
    {g : ℕ} (hg : g < C.gates.length) {s0 s1 : Origin}
    (hsp : C.gates[g]? = some (GateSpec.nor s0 s1)) : s0 ≠ s1 := by
  have hnd := (allConsumed_parts hC).1
  have hmem : C.gates[g] ∈ C.gates := List.getElem_mem hg
  obtain ⟨u, v, huv⟩ := List.append_of_mem hmem
  rw [huv, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hnd
  have hgi := hnd.2.1.1
  have hEq : C.gates[g] = GateSpec.nor s0 s1 := by
    rw [List.getElem?_eq_getElem hg] at hsp; exact Option.some.inj hsp
  rw [hEq] at hgi
  simp [gateInputs] at hgi
  exact hgi

private theorem mem_gateInputs_of_getElem? {C : GateCircuit} {g : ℕ} {sp : GateSpec} {o : Origin}
    (hg : g < C.gates.length) (hsp : C.gates[g]? = some sp) (ho : o ∈ gateInputs sp) :
    o ∈ C.gates.flatMap gateInputs := by
  rw [List.getElem?_eq_getElem hg] at hsp
  have hEq : C.gates[g] = sp := Option.some.inj hsp
  exact List.mem_flatMap.mpr ⟨C.gates[g], List.getElem_mem hg, hEq ▸ ho⟩

theorem findGateContConsumer_eq_some {C : GateCircuit} (hC : C.WF) {g g' : ℕ}
    (hg' : g' < C.gates.length) (hsp : C.gates[g']? = some (GateSpec.unary (.gateCont g))) :
    findGateContConsumer C g = some g' := by
  unfold findGateContConsumer
  apply find?_range_eq_of_unique C.gates.length g' hg'
  · simp [hsp]
  · intro i hi hpi
    have hisp : C.gates[i]? = some (GateSpec.unary (.gateCont g)) := by simpa using hpi
    have h1 : Origin.gateCont g ∈ gateInputs C.gates[i] := by
      rw [List.getElem?_eq_getElem hi] at hisp; rw [Option.some.inj hisp]; simp [gateInputs]
    have h2 : Origin.gateCont g ∈ gateInputs C.gates[g'] := by
      rw [List.getElem?_eq_getElem hg'] at hsp; rw [Option.some.inj hsp]; simp [gateInputs]
    exact gateInputs_unique hC hi hg' h1 h2

private theorem findGate0_none_of_not_in_gates {C : GateCircuit} {g : ℕ}
    (h : Origin.gateProbe g ∉ C.gates.flatMap gateInputs) :
    ((List.range C.gates.length).find? fun g' =>
      match C.gates[g']? with
      | some (GateSpec.unary s) => s == .gateProbe g
      | some (GateSpec.nor s0 _) => s0 == .gateProbe g
      | _ => false) = none := by
  rw [List.find?_eq_none]
  intro g' hg' htrue
  have hgLt := List.mem_range.mp hg'
  cases hsp : C.gates[g']? with
  | none => simp [hsp] at htrue
  | some sp =>
    cases sp with
    | const1 => simp [hsp] at htrue
    | unary s =>
      simp [hsp] at htrue; subst htrue
      exact h (mem_gateInputs_of_getElem? hgLt hsp (by simp [gateInputs]))
    | nor s0 s1 =>
      simp [hsp] at htrue; subst htrue
      exact h (mem_gateInputs_of_getElem? hgLt hsp (by simp [gateInputs]))

private theorem findGate1_none_of_not_in_gates {C : GateCircuit} {g : ℕ}
    (h : Origin.gateProbe g ∉ C.gates.flatMap gateInputs) :
    ((List.range C.gates.length).find? fun g' =>
      match C.gates[g']? with
      | some (GateSpec.nor _ s1) => s1 == .gateProbe g
      | _ => false) = none := by
  rw [List.find?_eq_none]
  intro g' hg' htrue
  have hgLt := List.mem_range.mp hg'
  cases hsp : C.gates[g']? with
  | none => simp [hsp] at htrue
  | some sp =>
    cases sp with
    | const1 => simp [hsp] at htrue
    | unary _ => simp [hsp] at htrue
    | nor s0 s1 =>
      simp [hsp] at htrue; subst htrue
      exact h (mem_gateInputs_of_getElem? hgLt hsp (by simp [gateInputs]))

private theorem findMem_none_of_not_in_memOut {C : GateCircuit} {g : ℕ}
    (h : Origin.gateProbe g ∉ C.memOut.map Origin.gateProbe) :
    ((List.range C.memOut.length).find? fun i => C.memOut[i]? == some g) = none := by
  rw [List.find?_eq_none]
  intro i hi htrue
  have hiLt := List.mem_range.mp hi
  have heq : C.memOut[i]? = some g := by simpa using htrue
  rw [List.getElem?_eq_getElem hiLt] at heq
  exact h (List.mem_map.mpr ⟨C.memOut[i], List.getElem_mem hiLt, congrArg Origin.gateProbe (Option.some.inj heq)⟩)

private theorem findRelP_none_of_not_in_relPOut {C : GateCircuit} {g : ℕ}
    (h : Origin.gateProbe g ∉ C.relPOut.flatMap fun t =>
      [.gateProbe t.1, .gateProbe t.2.1, .gateProbe t.2.2]) :
    ((List.range (3 * C.relPOut.length)).find? fun idx =>
      relPGateOf C (idx / 3) (idx % 3) == g) = none := by
  rw [List.find?_eq_none]
  intro idx hidx htrue
  have hidxLt := List.mem_range.mp hidx
  have hkLt : idx / 3 < C.relPOut.length := by omega
  have heq : relPGateOf C (idx / 3) (idx % 3) = g := by simpa using htrue
  unfold relPGateOf at heq
  rw [List.getElem?_eq_getElem hkLt] at heq
  dsimp only [Option.getD_some] at heq
  rcases (show idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 by omega) with h0 | h1 | h2
  · simp only [h0, ite_true] at heq; subst heq
    exact h (List.mem_flatMap.mpr ⟨C.relPOut[idx / 3], List.getElem_mem hkLt, by simp⟩)
  · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true] at heq; subst heq
    exact h (List.mem_flatMap.mpr ⟨C.relPOut[idx / 3], List.getElem_mem hkLt, by simp⟩)
  · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false] at heq; subst heq
    exact h (List.mem_flatMap.mpr ⟨C.relPOut[idx / 3], List.getElem_mem hkLt, by simp⟩)

theorem findGateProbeConsumer_eq_gate0 {C : GateCircuit} (hC : C.WF) {g g' : ℕ}
    (hg' : g' < C.gates.length)
    (hsp : C.gates[g']? = some (GateSpec.unary (.gateProbe g)) ∨
      ∃ s1, C.gates[g']? = some (GateSpec.nor (.gateProbe g) s1)) :
    findGateProbeConsumer C g = some (.gate0 g') := by
  have hmem' : Origin.gateProbe g ∈ gateInputs C.gates[g'] := by
    rcases hsp with h | ⟨s1, h⟩ <;> rw [List.getElem?_eq_getElem hg'] at h <;>
      rw [Option.some.inj h] <;> simp [gateInputs]
  have hf : ((List.range C.gates.length).find? fun i =>
      match C.gates[i]? with
      | some (GateSpec.unary s) => s == .gateProbe g
      | some (GateSpec.nor s0 _) => s0 == .gateProbe g
      | _ => false) = some g' := by
    apply find?_range_eq_of_unique C.gates.length g' hg'
    · rcases hsp with h | ⟨s1, h⟩ <;> simp [h]
    · intro i hi hpi
      cases hspi : C.gates[i]? with
      | none => simp [hspi] at hpi
      | some sp =>
        cases sp with
        | const1 => simp [hspi] at hpi
        | unary s =>
          simp [hspi] at hpi; subst hpi
          rw [List.getElem?_eq_getElem hi] at hspi
          exact gateInputs_unique hC hi hg' (by rw [Option.some.inj hspi]; simp [gateInputs]) hmem'
        | nor s0 s1 =>
          simp [hspi] at hpi; subst hpi
          rw [List.getElem?_eq_getElem hi] at hspi
          exact gateInputs_unique hC hi hg' (by rw [Option.some.inj hspi]; simp [gateInputs]) hmem'
  unfold findGateProbeConsumer; dsimp only
  split
  · rename_i g'' hfind
    have hEq : some g'' = some g' := by rw [← hfind]; convert hf using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
    injection hEq with h; subst h; rfl
  · rename_i hfind
    have hEq : (none : Option ℕ) = some g' := by rw [← hfind]; convert hf using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
    cases hEq

theorem findGateProbeConsumer_eq_gate1 {C : GateCircuit} (hC : C.WF) {g g' : ℕ} {s0 : Origin}
    (hg' : g' < C.gates.length) (hsp : C.gates[g']? = some (GateSpec.nor s0 (.gateProbe g))) :
    findGateProbeConsumer C g = some (.gate1 g') := by
  have hmem' : Origin.gateProbe g ∈ gateInputs C.gates[g'] := by
    rw [List.getElem?_eq_getElem hg'] at hsp; rw [Option.some.inj hsp]; simp [gateInputs]
  have hne : s0 ≠ .gateProbe g := gateInputs_nor_ne hC hg' hsp
  have hf0 : ((List.range C.gates.length).find? fun i =>
      match C.gates[i]? with
      | some (GateSpec.unary s) => s == .gateProbe g
      | some (GateSpec.nor a _) => a == .gateProbe g
      | _ => false) = none := by
    rw [List.find?_eq_none]
    intro i hi hpi
    have hiLt := List.mem_range.mp hi
    cases hspi : C.gates[i]? with
    | none => simp [hspi] at hpi
    | some sp =>
      cases sp with
      | const1 => simp [hspi] at hpi
      | unary s =>
        simp [hspi] at hpi; subst hpi
        have heq := gateInputs_unique hC hiLt hg'
          (by rw [List.getElem?_eq_getElem hiLt] at hspi; rw [Option.some.inj hspi]; simp [gateInputs])
          hmem'
        subst heq; rw [hsp] at hspi; cases hspi
      | nor a b =>
        simp [hspi] at hpi; subst hpi
        have heq := gateInputs_unique hC hiLt hg'
          (by rw [List.getElem?_eq_getElem hiLt] at hspi; rw [Option.some.inj hspi]; simp [gateInputs])
          hmem'
        subst heq; rw [hsp] at hspi; injection hspi with h1; injection h1 with h2 _
        exact hne h2
  have hf1 : ((List.range C.gates.length).find? fun i =>
      match C.gates[i]? with
      | some (GateSpec.nor _ s1) => s1 == .gateProbe g
      | _ => false) = some g' := by
    apply find?_range_eq_of_unique C.gates.length g' hg'
    · simp [hsp]
    · intro i hi hpi
      cases hspi : C.gates[i]? with
      | none => simp [hspi] at hpi
      | some sp =>
        cases sp with
        | const1 => simp [hspi] at hpi
        | unary _ => simp [hspi] at hpi
        | nor a b =>
          simp [hspi] at hpi; subst hpi
          rw [List.getElem?_eq_getElem hi] at hspi
          exact gateInputs_unique hC hi hg' (by rw [Option.some.inj hspi]; simp [gateInputs]) hmem'
  unfold findGateProbeConsumer; dsimp only
  split
  · rename_i g'' hfind
    have hEq : some g'' = none := by rw [← hfind]; convert hf0 using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
    cases hEq
  · split
    · rename_i g'' hfind
      have hEq : some g'' = some g' := by rw [← hfind]; convert hf1 using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
      injection hEq with h; subst h; rfl
    · rename_i hfind
      have hEq : (none : Option ℕ) = some g' := by rw [← hfind]; convert hf1 using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
      cases hEq

theorem findGateProbeConsumer_eq_mem {C : GateCircuit} (hC : C.WF) {g i : ℕ}
    (hi : i < C.nMem) (hm : C.memOut[i]? = some g) :
    findGateProbeConsumer C g = some (.mem i) := by
  have hiLen : i < C.memOut.length := by rw [hC.1]; exact hi
  have hmemB : Origin.gateProbe g ∈ C.memOut.map Origin.gateProbe := by
    rw [List.getElem?_eq_getElem hiLen] at hm
    exact List.mem_map.mpr ⟨C.memOut[i], List.getElem_mem hiLen, congrArg Origin.gateProbe (Option.some.inj hm)⟩
  have hparts := allConsumed_parts hC
  have hnotA : Origin.gateProbe g ∉ C.gates.flatMap gateInputs := fun h => (hparts.2.2.2.2.1 _ h).1 hmemB
  have hfm : ((List.range C.memOut.length).find? fun i' => C.memOut[i']? == some g) = some i := by
    apply find?_range_eq_of_unique C.memOut.length i hiLen
    · simp [hm]
    · intro i' hi' hpi'
      have hm' : C.memOut[i']? = some g := by simpa using hpi'
      have hndB : C.memOut.Nodup := List.Nodup.of_map Origin.gateProbe hparts.2.1
      rw [List.getElem?_eq_getElem hiLen] at hm
      rw [List.getElem?_eq_getElem hi'] at hm'
      have hEq : C.memOut[i'] = C.memOut[i] := by rw [Option.some.inj hm', Option.some.inj hm]
      exact (List.Nodup.getElem_inj_iff hndB).mp hEq
  unfold findGateProbeConsumer; dsimp only
  split
  · rename_i g'' hfind
    have hEq : some g'' = none := by rw [← hfind]; convert findGate0_none_of_not_in_gates hnotA using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
    cases hEq
  · split
    · rename_i g'' hfind
      have hEq : some g'' = none := by rw [← hfind]; convert findGate1_none_of_not_in_gates hnotA using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
      cases hEq
    · rw [hfm]

theorem findGateProbeConsumer_eq_relP {C : GateCircuit} (hC : C.WF) {g k j : ℕ}
    (hk : k < 2 * C.nRegs) (hj : j < 3) (hrel : relPGateOf C k j = g) :
    findGateProbeConsumer C g = some (.relP k j) := by
  have hkLen : k < C.relPOut.length := by rw [hC.2.1]; exact hk
  have hmemC : Origin.gateProbe g ∈ C.relPOut.flatMap fun t =>
      [.gateProbe t.1, .gateProbe t.2.1, .gateProbe t.2.2] := by
    unfold relPGateOf at hrel
    rw [List.getElem?_eq_getElem hkLen] at hrel; dsimp only [Option.getD_some] at hrel
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp only [ite_true] at hrel; subst hrel
      exact List.mem_flatMap.mpr ⟨C.relPOut[k], List.getElem_mem hkLen, by simp⟩
    · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true] at hrel; subst hrel
      exact List.mem_flatMap.mpr ⟨C.relPOut[k], List.getElem_mem hkLen, by simp⟩
    · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false] at hrel; subst hrel
      exact List.mem_flatMap.mpr ⟨C.relPOut[k], List.getElem_mem hkLen, by simp⟩
  have hparts := allConsumed_parts hC
  have hnotA : Origin.gateProbe g ∉ C.gates.flatMap gateInputs := fun h => (hparts.2.2.2.2.1 _ h).2.1 hmemC
  have hnotB : Origin.gateProbe g ∉ C.memOut.map Origin.gateProbe := fun h => (hparts.2.2.2.2.2.1 _ h).1 hmemC
  have hidxLt : 3 * k + j < 3 * C.relPOut.length := by omega
  have hdiv : (3 * k + j) / 3 = k := by omega
  have hmod : (3 * k + j) % 3 = j := by omega
  have hfp : ((List.range (3 * C.relPOut.length)).find? fun idx =>
      relPGateOf C (idx / 3) (idx % 3) == g) = some (3 * k + j) := by
    apply find?_range_eq_of_unique (3 * C.relPOut.length) (3 * k + j) hidxLt
    · simp [hdiv, hmod, hrel]
    · intro idx hidx hpidx
      have hk' : idx / 3 < C.relPOut.length := by omega
      have hrel' : relPGateOf C (idx / 3) (idx % 3) = g := by simpa using hpidx
      have hmem1 : Origin.gateProbe g ∈
          [Origin.gateProbe C.relPOut[idx / 3].1, .gateProbe C.relPOut[idx / 3].2.1, .gateProbe C.relPOut[idx / 3].2.2] := by
        unfold relPGateOf at hrel'; rw [List.getElem?_eq_getElem hk'] at hrel'; dsimp only [Option.getD_some] at hrel'
        rcases (show idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 by omega) with h0 | h1 | h2
        · simp only [h0, ite_true] at hrel'; subst hrel'; simp
        · simp only [h1, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true] at hrel'; subst hrel'; simp
        · simp only [h2, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false] at hrel'; subst hrel'; simp
      have hmem2 : Origin.gateProbe g ∈
          [Origin.gateProbe C.relPOut[k].1, .gateProbe C.relPOut[k].2.1, .gateProbe C.relPOut[k].2.2] := by
        unfold relPGateOf at hrel; rw [List.getElem?_eq_getElem hkLen] at hrel; dsimp only [Option.getD_some] at hrel
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
        · simp only [ite_true] at hrel; subst hrel; simp
        · simp only [show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true] at hrel; subst hrel; simp
        · simp only [show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide, ite_false] at hrel; subst hrel; simp
      have hkEq : idx / 3 = k := nodup_flatMap_unique hparts.2.2.1 hk' hkLen hmem1 hmem2
      have hndTrip : ([Origin.gateProbe C.relPOut[k].1, .gateProbe C.relPOut[k].2.1, .gateProbe C.relPOut[k].2.2]).Nodup := by
        obtain ⟨u, v, huv⟩ := List.append_of_mem (List.getElem_mem hkLen)
        have hndC := hparts.2.2.1
        rw [huv, List.flatMap_append, List.flatMap_cons, List.nodup_append, List.nodup_append] at hndC
        exact hndC.2.1.1
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, and_true] at hndTrip
      have hne01 : C.relPOut[k].1 ≠ C.relPOut[k].2.1 := fun h => hndTrip.1.1 (congrArg Origin.gateProbe h)
      have hne02 : C.relPOut[k].1 ≠ C.relPOut[k].2.2 := fun h => hndTrip.1.2 (congrArg Origin.gateProbe h)
      have hne12 : C.relPOut[k].2.1 ≠ C.relPOut[k].2.2 := fun h => hndTrip.2.1 (congrArg Origin.gateProbe h)
      rw [hkEq] at hrel'
      unfold relPGateOf at hrel hrel'
      rw [List.getElem?_eq_getElem hkLen] at hrel hrel'
      dsimp only [Option.getD_some] at hrel hrel'
      have hjEq : idx % 3 = j := by
        rcases (show idx % 3 = 0 ∨ idx % 3 = 1 ∨ idx % 3 = 2 by omega) with hm | hm | hm <;>
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl <;>
        simp [hm] at hrel hrel' ⊢ <;> omega
      omega
  unfold findGateProbeConsumer; dsimp only
  split
  · rename_i g'' hfind
    have hEq : some g'' = none := by rw [← hfind]; convert findGate0_none_of_not_in_gates hnotA using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
    cases hEq
  · split
    · rename_i g'' hfind
      have hEq : some g'' = none := by rw [← hfind]; convert findGate1_none_of_not_in_gates hnotA using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
      cases hEq
    · rw [findMem_none_of_not_in_memOut hnotB, hfp]
      simp [hdiv, hmod]

theorem findGateProbeConsumer_eq_relQ {C : GateCircuit} (hC : C.WF) {g k : ℕ}
    (hk : k < 2 * C.nRegs) (hrel : C.relQOut[k]? = some g) :
    findGateProbeConsumer C g = some (.relQ k) := by
  have hkLen : k < C.relQOut.length := by rw [hC.2.2.1]; exact hk
  have hmemD : Origin.gateProbe g ∈ C.relQOut.map Origin.gateProbe := by
    rw [List.getElem?_eq_getElem hkLen] at hrel
    exact List.mem_map.mpr ⟨C.relQOut[k], List.getElem_mem hkLen, congrArg Origin.gateProbe (Option.some.inj hrel)⟩
  have hparts := allConsumed_parts hC
  have hnotA : Origin.gateProbe g ∉ C.gates.flatMap gateInputs := fun h => (hparts.2.2.2.2.1 _ h).2.2 hmemD
  have hnotB : Origin.gateProbe g ∉ C.memOut.map Origin.gateProbe := fun h => (hparts.2.2.2.2.2.1 _ h).2 hmemD
  have hnotC : Origin.gateProbe g ∉ C.relPOut.flatMap (fun t => [.gateProbe t.1, .gateProbe t.2.1, .gateProbe t.2.2]) :=
    fun h => hparts.2.2.2.2.2.2 _ h hmemD
  have hfq : ((List.range C.relQOut.length).find? fun k' => C.relQOut[k']? == some g) = some k := by
    apply find?_range_eq_of_unique C.relQOut.length k hkLen
    · simp [hrel]
    · intro k' hk' hpk'
      have hrel' : C.relQOut[k']? = some g := by simpa using hpk'
      have hndD : C.relQOut.Nodup := List.Nodup.of_map Origin.gateProbe hparts.2.2.2.1
      rw [List.getElem?_eq_getElem hkLen] at hrel
      rw [List.getElem?_eq_getElem hk'] at hrel'
      have hEq : C.relQOut[k'] = C.relQOut[k] := by rw [Option.some.inj hrel', Option.some.inj hrel]
      exact (List.Nodup.getElem_inj_iff hndD).mp hEq
  unfold findGateProbeConsumer; dsimp only
  split
  · rename_i g'' hfind
    have hEq : some g'' = none := by rw [← hfind]; convert findGate0_none_of_not_in_gates hnotA using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
    cases hEq
  · split
    · rename_i g'' hfind
      have hEq : some g'' = none := by rw [← hfind]; convert findGate1_none_of_not_in_gates hnotA using 2; rename_i x _; cases C.gates[x]? with | none => rfl | some sp => cases sp <;> rfl
      cases hEq
    · rw [findMem_none_of_not_in_memOut hnotB, findRelP_none_of_not_in_relPOut hnotC, hfq]

/-! ### 5. Exact canonical route suffixes for gates and delays -/

theorem followCont_fuel_indep {C : GateCircuit} (hC : C.WF) (p : ℕ) :
    ∀ f1 f2 g, C.gates.length - g ≤ f1 → C.gates.length - g ≤ f2 →
      followCont C p f1 g = followCont C p f2 g := by
  intro f1
  induction f1 with
  | zero =>
    intro f2 g h1 _
    cases f2 with
    | zero => rfl
    | succ f2' =>
      unfold followCont
      cases hf : findGateContConsumer C g with
      | none => rfl
      | some g' =>
        obtain ⟨hgt, hg', _⟩ := findGateContConsumer_gt hC hf
        omega
  | succ f1' ih =>
    intro f2 g h1 h2
    cases f2 with
    | zero =>
      unfold followCont
      cases hf : findGateContConsumer C g with
      | none => rfl
      | some g' =>
        obtain ⟨hgt, hg', _⟩ := findGateContConsumer_gt hC hf
        omega
    | succ f2' =>
      unfold followCont
      cases hf : findGateContConsumer C g with
      | none => rfl
      | some g' =>
        dsimp only
        obtain ⟨hgt, hg', _⟩ := findGateContConsumer_gt hC hf
        rw [ih f2' g' (by omega) (by omega)]

/-- Canonical continuation route tail leaving a unary gate `g` at parity `p`. -/
def gateContTail (C : GateCircuit) (p g : ℕ) : List ℕ :=
  followCont C p (C.gates.length - g) g

/-- Canonical route starting at `clsGateIn0 C p g`. -/
def gateIn0Route (C : GateCircuit) (p g : ℕ) : List ℕ :=
  clsGateIn0 C p g ::
    match C.gates[g]? with
    | some (GateSpec.unary _) => gateContTail C p g
    | _ => []

/-- Canonical route starting at `clsDelGate0 C p g`. -/
def delGate0Route (C : GateCircuit) (p g : ℕ) : List ℕ :=
  clsDelGate0 C p g :: gateIn0Route C p g

theorem detProbeRoute_eq {C : GateCircuit} (hC : C.WF) (p : ℕ) {k : ℕ} (hk : k < 2 * C.nRegs) :
    detProbeRoute C p k = clsDetProbe C p k :: delGate0Route C p (C.nMem + k) := by
  have hg := (hC.2.2.2.2.2.2.2.2.2.2 k hk).2
  simp [detProbeRoute, delGate0Route, gateIn0Route, gateContTail, hg]

theorem gateContTail_eq_some {C : GateCircuit} (hC : C.WF) (p : ℕ) {g g' : ℕ}
    (hg' : g' < C.gates.length) (hsp : C.gates[g']? = some (GateSpec.unary (.gateCont g))) :
    gateContTail C p g = delGate0Route C p g' := by
  have hf := findGateContConsumer_eq_some hC hg' hsp
  have hgt := (findGateContConsumer_gt hC hf).1
  have hpos : 0 < C.gates.length - g := by omega
  unfold gateContTail
  rw [show C.gates.length - g = (C.gates.length - g - 1) + 1 by omega]
  unfold followCont
  rw [hf]
  simp only [delGate0Route, gateIn0Route, hsp, gateContTail]
  rw [followCont_fuel_indep hC p (C.gates.length - g - 1) (C.gates.length - g') g' (by omega) (le_refl _)]

theorem followProbe_eq_gate0 {C : GateCircuit} (hC : C.WF) (p : ℕ) {g g' : ℕ}
    (hg' : g' < C.gates.length)
    (hsp : C.gates[g']? = some (GateSpec.unary (.gateProbe g)) ∨
      ∃ s1, C.gates[g']? = some (GateSpec.nor (.gateProbe g) s1)) :
    followProbe C p g = delGate0Route C p g' := by
  have hf := findGateProbeConsumer_eq_gate0 hC hg' hsp
  unfold followProbe
  rw [hf]
  rcases hsp with h | ⟨s1, h⟩ <;> simp [h, delGate0Route, gateIn0Route, gateContTail]

theorem followProbe_eq_gate1 {C : GateCircuit} (hC : C.WF) (p : ℕ) {g g' : ℕ} {s0 : Origin}
    (hg' : g' < C.gates.length) (hsp : C.gates[g']? = some (GateSpec.nor s0 (.gateProbe g))) :
    followProbe C p g = [clsDelGate1 C p g', clsGateIn1 C p g'] := by
  unfold followProbe
  rw [findGateProbeConsumer_eq_gate1 hC hg' hsp]

theorem followProbe_eq_mem {C : GateCircuit} (hC : C.WF) (p : ℕ) {g i : ℕ}
    (hi : i < C.nMem) (hm : C.memOut[i]? = some g) :
    followProbe C p g = delGate0Route C (1 - p) i := by
  have hiSp := (hC.2.2.2.2.2.2.2.2.2.1 i hi).2
  unfold followProbe
  rw [findGateProbeConsumer_eq_mem hC hi hm]
  simp [delGate0Route, gateIn0Route, gateContTail, hiSp]

theorem followProbe_eq_relP {C : GateCircuit} (hC : C.WF) (p : ℕ) {g k j : ℕ}
    (hk : k < 2 * C.nRegs) (hj : j < 3) (hrel : relPGateOf C k j = g) :
    followProbe C p g = [clsDelRelP C p k j, clsRelPIn C p k j] := by
  unfold followProbe
  rw [findGateProbeConsumer_eq_relP hC hk hj hrel]

theorem followProbe_eq_relQ {C : GateCircuit} (hC : C.WF) (p : ℕ) {g k : ℕ}
    (hk : k < 2 * C.nRegs) (hrel : C.relQOut[k]? = some g) :
    followProbe C p g = [clsDelRelQ C p k, clsRelQIn C p k] := by
  unfold followProbe
  rw [findGateProbeConsumer_eq_relQ hC hk hrel]

/-- Exact destination station of `gateContTail C p g` when nonempty. -/
theorem gateContTail_belongs_iff {C : GateCircuit} (hC : C.WF) {p g s : ℕ} (hp : p < 2) :
    belongs (compileNetwork C) s (gateContTail C p g) = true ↔
      ∃ g', findGateContConsumer C g = some g' ∧ s = stDelGate0 C p g' := by
  unfold gateContTail
  cases hlen : C.gates.length - g with
  | zero =>
    simp only [followCont, belongs, List.head?_nil, Option.any_none, Bool.false_eq_true, false_iff]
    rintro ⟨g', hf, _⟩
    obtain ⟨hgt, hg', _⟩ := findGateContConsumer_gt hC hf
    omega
  | succ f' =>
    unfold followCont
    cases hf : findGateContConsumer C g with
    | none => simp [belongs]
    | some g' =>
      obtain ⟨_, hg', _⟩ := findGateContConsumer_gt hC hf
      have hi := clsDelGate0_info C hp hg'
      simp only [belongs_cons_iff, compileNetwork_station C hi.1, hi.2, beq_iff_eq]
      exact ⟨fun h => ⟨g', rfl, h.symm⟩, fun ⟨_, heq, hs⟩ => by injection heq with h; subst h; exact hs.symm⟩

/-- Exact destination station of `followProbe C p g` when nonempty. -/
theorem followProbe_belongs_iff {C : GateCircuit} (hC : C.WF) {p g s : ℕ} (hp : p < 2) :
    belongs (compileNetwork C) s (followProbe C p g) = true ↔
      match findGateProbeConsumer C g with
      | none => False
      | some (.gate0 g') => s = stDelGate0 C p g'
      | some (.gate1 g') => s = stDelGate1 C p g'
      | some (.mem i) => s = stDelGate0 C (1 - p) i
      | some (.relP k j) => s = stDelRelP C p k j
      | some (.relQ k) => s = stDelRelQ C p k := by
  unfold followProbe
  cases hf : findGateProbeConsumer C g with
  | none => simp [belongs]
  | some con =>
    have hspec := findGateProbeConsumer_spec hC hf
    cases con with
    | gate0 g' =>
      obtain ⟨hg', hsp⟩ := hspec
      have hi := clsDelGate0_info C hp hg'
      rcases hsp with hsp | ⟨s1, hsp⟩ <;>
        (simp only [hsp, belongs_cons_iff, compileNetwork_station C hi.1, hi.2, beq_iff_eq]; exact eq_comm)
    | gate1 g' =>
      obtain ⟨hg', _⟩ := hspec
      have hi := clsDelGate1_info C hp hg'
      simp only [belongs_cons_iff, compileNetwork_station C hi.1, hi.2, beq_iff_eq]; exact eq_comm
    | mem i =>
      obtain ⟨hiLt, _⟩ := hspec
      have hiG := (hC.2.2.2.2.2.2.2.2.2.1 i hiLt).1
      have hp' : 1 - p < 2 := by omega
      have hi := clsDelGate0_info C hp' hiG
      simp only [belongs_cons_iff, compileNetwork_station C hi.1, hi.2, beq_iff_eq]; exact eq_comm
    | relP k j =>
      obtain ⟨hk, hj, _⟩ := hspec
      have hi := clsDelRelP_info C hp hk hj
      simp only [belongs_cons_iff, compileNetwork_station C hi.1, hi.2, beq_iff_eq]; exact eq_comm
    | relQ k =>
      obtain ⟨hk, _⟩ := hspec
      have hi := clsDelRelQ_info C hp hk
      simp only [belongs_cons_iff, compileNetwork_station C hi.1, hi.2, beq_iff_eq]; exact eq_comm

#print axioms bounded_of_frame_cut_bound
#print axioms not_bounded_of_unbounded_station
#print axioms waitingAt_arrivalsFrom_sorted
#print axioms extAt_main
#print axioms findGateProbeConsumer_eq_relP
#print axioms followProbe_belongs_iff

end QueueCircuit
