import FirstReport

namespace QueueLocal

open Challenge

/-- The phase at the tick about to be processed. The initial phase need not
be zero, so a certificate can start at either parity of a frame. -/
def phaseFrom (period phase : ℕ) : ℕ → ℕ
  | 0 => phase
  | k+1 => (phaseFrom period phase k + 1) % period

theorem iterated_phase (N : Network) (o : EventOrder) (z : State) (k : ℕ) :
    ((step N o)^[k] z).phase = phaseFrom N.period z.phase k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; change (_ + 1) % N.period = _; rw [ih, phaseFrom]

private theorem arrivalsFrom_congr {N : Network} {phase : ℕ} {v u : ℕ → List Service}
    (h : ∀ s ∈ N.stations, v s = u s) : arrivalsFrom N phase v = arrivalsFrom N phase u := by
  suffices ∀ l : List ℕ, (∀ s ∈ l, s ∈ N.stations) →
      (l.filterMap fun s => completed s (v s)) = (l.filterMap fun s => completed s (u s)) by
    unfold arrivalsFrom
    rw [this _ (fun _ hm => hm)]
  intro l
  induction l with
  | nil => simp
  | cons s l ih =>
    intro hl
    rw [List.filterMap_cons, List.filterMap_cons, h s (hl s (by simp)),
      ih (fun t hm => hl t (List.mem_cons_of_mem _ hm))]

/-- Each station runs its own input tape from the projected cut state. If
these tapes close under ordered routing, all local states match the frozen
execution up to the cut, without any assumption on later ticks. -/
theorem close_frame {N : Network} (o : EventOrder) (z : State) (len : ℕ)
    (a : ℕ → ℕ → List Job)
    (hroute : ∀ i < len, ∀ s ∈ N.stations,
      a s i = waitingAt N s (arrivalsFrom N (phaseFrom N.period z.phase i)
        (fun t => (feed N t o (a t) (project N t (z.waiting,z.serving)) i).2))) :
    ∀ i ≤ len, ∀ s ∈ N.stations,
      let u := (step N o)^[i] z
      feed N s o (a s) (project N s (z.waiting,z.serving)) i = project N s (u.waiting,u.serving) := by
  intro i
  induction i with
  | zero => intros; rfl
  | succ i ih =>
    intro hi s hs
    let u := (step N o)^[i] z
    have hp (t : ℕ) (ht : t ∈ N.stations) :
        feed N t o (a t) (project N t (z.waiting,z.serving)) i = project N t (u.waiting,u.serving) :=
      ih (by omega) t ht
    have ha := hroute i (by omega) s hs
    rw [← iterated_phase N o z i, arrivalsFrom_congr (fun t ht => congrArg Prod.snd (hp t ht))] at ha
    dsimp only
    rw [Function.iterate_succ_apply', feed, hp s hs, ha]
    exact (tick_of_projections N o u s hs).symm

private def closureControl : Network := (1, [(0,1),(1,1),(2,1),(3,1)], [(9,[1,3])])
private def closureCut : State := ⟨9,[],[⟨0,[0,1,2],1⟩]⟩

/-- At a nonzero phase, the routed job precedes the external job of the
same class. Reversing that batch changes the route suffix in service. -/
example (o : EventOrder) :
    let u := step closureControl o closureCut
    project closureControl 1 (u.waiting,u.serving) =
      tickLocal closureControl 1 o ([],[]) [[1,2],[1,3]] ∧
    project closureControl 1 (u.waiting,u.serving) ≠
      tickLocal closureControl 1 o ([],[]) [[1,3],[1,2]] := by
  cases o <;> decide +kernel

#print axioms close_frame

end QueueLocal
