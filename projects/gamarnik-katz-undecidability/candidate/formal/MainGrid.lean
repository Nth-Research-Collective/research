import DetectorGrid

namespace QueueLocal

open Challenge

private theorem admit_station {N : Network} {s c : ℕ} {w : List Job} {j : Job}
    (h : admit N s w = some (c,j)) : N.station c = s := by
  unfold admit at h
  let offer (b : Option (ℕ × Job)) (j : Job) := match j with
    | [] => b
    | d :: _ => if N.station d = s then
        match b with
        | none => some (d,j)
        | some (r,_) => if d < r then some (d,j) else b
      else b
  change w.foldl offer none = some (c,j) at h
  suffices ∀ b, (∀ v, b = some v → N.station v.1 = s) →
      w.foldl offer b = some (c,j) → N.station c = s by
    exact this none (by simp) h
  clear h
  induction w with
  | nil => exact fun b hb h => hb (c,j) h
  | cons k w ih =>
    intro b hb h
    apply ih (offer b k) _ h
    intro v hv
    cases k with
    | nil => exact hb v hv
    | cons d tail =>
      by_cases hd : N.station d = s
      · cases b with
        | none =>
          have e : (d,d::tail) = v := by simpa [offer, hd] using hv
          exact e ▸ hd
        | some p =>
          rcases p with ⟨r,l⟩
          by_cases hr : d < r
          · have e : (d,d::tail) = v := by simpa [offer, hd, hr] using hv
            exact e ▸ hd
          · exact hb v (by simpa [offer, hd, hr] using hv)
      · exact hb v (by simpa [offer, hd] using hv)

/-- The index is the tick about to be processed. A residual of one
completes at that tick. An idle station has no eligible old waiter. -/
def MainGrid (N : Network) (s stride t : ℕ) (z : Queues) : Prop :=
  (∀ b ∈ z.2, 0 < b.remaining ∧ stride ∣ t + (b.remaining-1)) ∧
  (z.2 = [] → admit N s z.1 = none)

private theorem fireLocal_grid {N : Network} {s stride t : ℕ} {z : Queues}
    (hsvc : ∀ c, N.station c = s → 0 < N.service c ∧ stride ∣ N.service c)
    (ht : stride ∣ t)
    (hlive : ∀ b ∈ z.2, 0 < b.remaining ∧ stride ∣ (t+1) + (b.remaining-1)) :
    MainGrid N s stride (t+1) (fireLocal N s z) := by
  by_cases hz : z.2 = []
  · cases ha : admit N s z.1 with
    | none => simp [fireLocal, hz, ha, MainGrid]
    | some v =>
      rcases v with ⟨c,j⟩
      obtain ⟨hp, hs⟩ := hsvc c (admit_station ha)
      have he : (t+1) + (N.service c-1) = t + N.service c := by omega
      simpa [fireLocal, hz, ha, MainGrid, he, hp] using Nat.dvd_add ht hs
  · have he : fireLocal N s z = z := by rcases z with ⟨w, a⟩; cases a <;> simp_all [fireLocal]
    rw [he]
    exact ⟨hlive, fun h => (hz h).elim⟩

/-- Arrivals between grid ticks are harmless while service is active.
An idle station must receive no jobs between grid ticks. -/
theorem tick_main_grid {N : Network} {s stride t : ℕ} {z : Queues} {a : List Job}
    (o : EventOrder)
    (hsvc : ∀ c, N.station c = s → 0 < N.service c ∧ stride ∣ N.service c)
    (hz : MainGrid N s stride t z)
    (hoff : ¬ stride ∣ t → z.2 = [] → a = []) :
    MainGrid N s stride (t+1) (tickLocal N s o z a) := by
  have hl (b) (hb : b ∈ advance z.2) :
      0 < b.remaining ∧ stride ∣ (t+1)+(b.remaining-1) := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hb
    have hp : 1 < c.remaining := by simpa using (List.mem_filter.mp hc).2
    have he : (t+1)+(c.remaining-1-1) = t+(c.remaining-1) := by omega
    change 0 < c.remaining-1 ∧ stride ∣ (t+1)+(c.remaining-1-1)
    exact ⟨by omega, he.symm ▸ (hz.1 c (List.mem_filter.mp hc).1).2⟩
  by_cases ht : stride ∣ t
  · cases o
    · exact fireLocal_grid hsvc ht hl
    · have h := fireLocal_grid (z := (z.1, advance z.2)) hsvc ht hl
      exact fireLocal_grid hsvc ht h.1
  · rcases z with ⟨w, services⟩
    cases services with
    | nil =>
      have ha := hoff ht rfl
      have hw := hz.2 rfl
      cases o <;> simp [tickLocal, advance, fireLocal, ha, hw, MainGrid]
    | cons b bs =>
      have hp : 1 < b.remaining := by
        obtain ⟨hpos,hdvd⟩ := hz.1 b (by simp)
        by_contra h
        have he : b.remaining = 1 := by omega
        exact ht (by simpa [he] using hdvd)
      have he : tickLocal N s o (w, b::bs) a = (w ++ a, advance (b::bs)) := by
        cases o <;> simp [tickLocal, advance, hp, fireLocal]
      rw [he]
      exact ⟨hl, by simp [advance, hp]⟩

theorem feed_main_grid {N : Network} {s stride : ℕ} {z : Queues}
    (o : EventOrder) (a : ℕ → List Job)
    (hsvc : ∀ c, N.station c = s → 0 < N.service c ∧ stride ∣ N.service c)
    (h0 : MainGrid N s stride 0 z)
    (hoff : ∀ t, ¬ stride ∣ t → (feed N s o a z t).2 = [] → a t = []) (t : ℕ) :
    MainGrid N s stride t (feed N s o a z t) := by
  induction t with
  | zero => exact h0
  | succ t ih => exact tick_main_grid o hsvc ih (hoff t)

theorem MainGrid.on_completion {N : Network} {s stride t : ℕ} {z : Queues} {j : Job}
    (h : MainGrid N s stride t z) (hc : completed s z.2 = some j) : stride ∣ t := by
  unfold completed at hc
  cases hf : z.2.find? (fun x => x.station == s && x.remaining == 1) with
  | none => simp [hf] at hc
  | some b =>
    have hm := List.mem_of_find?_eq_some hf
    have htest := List.find?_some hf
    simp at htest
    have hr : b.remaining = 1 := htest.2
    simpa [hr] using (h.1 b hm).2

private def gridControl : Network := (1, [(0,2),(1,1)], [])

/-- The same service duration gives an on-grid completion at tick 2
and an off-grid completion at tick 3 if an idle station starts at 1. -/
example (o : EventOrder) :
    (List.range 4).map (fun t => completed 0
      (feed gridControl 0 o (fun k => if k = 0 then [[0,1]] else []) ([],[]) t).2) =
      [none,none,some [1],none] ∧
    (List.range 4).map (fun t => completed 0
      (feed gridControl 0 o (fun k => if k = 1 then [[0,1]] else []) ([],[]) t).2) =
      [none,none,none,some [1]] := by cases o <;> decide +kernel

#print axioms feed_main_grid
#print axioms MainGrid.on_completion

end QueueLocal
