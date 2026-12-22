import SixGroups

namespace SixChecked

open SixUpdates SixBlocks SixGroups SixTrialSound

def Allowed (draining : Bool) (c : Change) : Prop :=
  if draining then c = .drain else ∃ j p, c = .body j p

/-- The control tests emptiness of the latest field, not the register.
    After the drain starts, no event can test or change logical counter 1. -/
inductive Flags : Bool → Counter.Cfg Bool → List Event → Prop
  | nil (d f) : Flags d f []
  | block {d f b es} : Allowed d b.change →
      Flags d (Function.update f b.change.j b.field) es → Flags d f (.block b :: es)
  | test {d f j es} : (d = false ∨ j = false) → f j = 0 →
      Flags d f es → Flags d f (.test j :: es)
  | enter {f es} : Flags true f es → Flags false f (.startDrain :: es)

def aligned (d : Bool) (f : Counter.Cfg Bool) (v : SixUpdates.Store) : Prop :=
  v scratch = 0 ∧ ∀ j, d = false ∨ j = false → v (x j) = (f j : ℤ)

def ops : List Event → List (Counter.Op Bool)
  | [] => []
  | .block b :: es => op b.change.j b.change.plus :: ops es
  | .test j :: es => .zero j :: ops es
  | _ :: es => ops es

def budget : List Event → ℕ
  | [] => 0
  | .block b :: es => b.slack + budget es
  | _ :: es => budget es

def net : List Event → ℤ
  | [] => 0
  | .block b :: es => delta b.change.plus + net es
  | _ :: es => net es

theorem budget_eq (es : List Event) : (budget es : ℤ) = slacks es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [slacks] at ih
    cases e <;> simp [budget, slacks, Event.slack, ih]

theorem allowed_slot {d : Bool} {c : Change} (h : Allowed d c) :
    d = false ∨ c.j = false := by
  cases d with
  | false => exact Or.inl rfl
  | true =>
    change c = .drain at h
    exact Or.inr (by rw [h]; rfl)

private theorem keep_other {d i : Bool} {c : Change} (h : Allowed d c)
    (hi : d = false ∨ i = false) (hn : i ≠ c.j) : c.drainCount = 0 := by
  cases d with
  | false =>
    obtain ⟨j, p, rfl⟩ := h
    rfl
  | true =>
    change c = .drain at h
    subst c
    have h₀ : i = false := hi.resolve_left (by decide)
    exact False.elim (hn h₀)

theorem aligned_block {d : Bool} {f : Counter.Cfg Bool} {v : SixUpdates.Store}
    {b : Block} (a : Bool) (ha : aligned d f v) (hc : Allowed d b.change) :
    aligned d (Function.update f b.change.j b.field) (run v (b.actions a)) := by
  obtain ⟨h₁, h₂, h₃, _, _⟩ := block_values v b.change a b.field b.slack
  refine ⟨h₃, fun i hi => ?_⟩
  unfold Block.actions
  by_cases h : i = b.change.j
  · subst i
    simp [h₁, ha.1]
  · have flip (i j : Bool) : i ≠ j → i = !j := by cases i <;> cases j <;> decide
    have hi' := flip i b.change.j h
    have hz := keep_other hc hi h
    rw [Function.update_of_ne h, hi', h₂, hz, add_zero, ← hi']
    exact ha.2 i hi

theorem aligned_enter {f : Counter.Cfg Bool} {v : SixUpdates.Store}
    (h : aligned false f v) : aligned true f (stepInt v .startDrain) := by
  refine ⟨?_, fun i hi => ?_⟩
  · have hne : scratch ≠ x true := by decide
    simp [hne, h.1]
  · have h₀ := hi.resolve_left (by decide)
    subst i
    have hne : x false ≠ x true := by decide
    simp [hne, h.2 false (Or.inl rfl)]

private theorem bump_mass (p : State) (b : Block) :
    let q := bump p b.change.j (delta b.change.plus) b.field
    q.1 false + q.1 true = p.1 false + p.1 true + delta b.change.plus := by
  cases b.change.j <;> simp [bump] <;> omega

/-- Extract a checked counter trace from the local inequalities and the empty
    field tests. The formal terminal mass is the initial mass plus signed updates. -/
theorem fits {U K : ℤ} {d : Bool} {es : List Event} {f : Counter.Cfg Bool}
    {c : SixTrialSound.Store} {v : SixUpdates.Store} {a : Bool}
    (hg : Flags d f es) (hK : 0 ≤ K) (ha : aligned d f v) (hc : Checks U K v a es) :
    ∃ q, Fits U (c, f) (ops es) q (budget es) ∧
      q.1 false + q.1 true = c false + c true + net es := by
  induction hg generalizing c v a with
  | nil => exact ⟨(c, _), .nil _, by simp [net]⟩
  | @block d f b es hab _ ih =>
    obtain ⟨he, ht⟩ := hc
    have hloc := local_weak (U := U) (show 0 ≤ K + 2 * slacks es by
      have := slacks_nonneg es; omega) he
    rw [ha.2 _ (allowed_slot hab)] at hloc
    let mid := bump (c, f) b.change.j (delta b.change.plus) b.field
    obtain ⟨q, hq, hmass⟩ := ih (c := mid.1) (aligned_block a ha hab) ht
    refine ⟨q, .change hloc hq, ?_⟩
    have hmid := bump_mass (c, f) b
    change mid.1 false + mid.1 true = c false + c true + delta b.change.plus at hmid
    change q.1 false + q.1 true = c false + c true + (delta b.change.plus + net es)
    change q.1 false + q.1 true = mid.1 false + mid.1 true + net es at hmass
    omega
  | @test d f j es _ hj _ ih =>
    have hs : run v (Event.actions (.test j) a) = v := by
      funext i
      simp [Event.actions, run, stepInt, Action.plan, Assignment.int]
    obtain ⟨q, hq, hmass⟩ := ih (c := c) ha (by simpa [hs] using hc.2)
    exact ⟨q, .zero hj hq, hmass⟩
  | enter _ ih =>
    exact ih (c := c) (aligned_enter ha) hc.2

theorem checked_trial {U K : ℤ} {es : List Event} {v : SixUpdates.Store} {a : Bool}
    (hg : Flags false start.2 es) (hK : 0 ≤ K) (ha : aligned false start.2 v)
    (hc : Checks U K v a es) (hU : slacks es < U) :
    0 ≤ net es ∧
    (net es = 0 → Counter.run (ops es) (fun _ => 0) = some (fun _ => 0)) := by
  obtain ⟨q, hq, hmass⟩ := fits (c := start.1) hg hK ha hc
  simpa [start, hmass] using trial_sound hq (by rwa [budget_eq])

/-- A trial that begins in the initial registers cannot have negative signed
    mass if the scaled groups pass. Zero mass gives a legal run. -/
theorem trial_of_good {U : ℤ} {es : List Event} (hg : Flags false start.2 es)
    (h : Good U 0 (run origin (tape es false)) (activeAfter es false)) :
    0 ≤ net es ∧
    (net es = 0 → Counter.run (ops es) (fun _ => 0) = some (fun _ => 0)) := by
  obtain ⟨hb, hc⟩ := (good_origin_iff es U 0).mp h
  have hs := slacks_nonneg es
  exact checked_trial hg le_rfl (by simp [aligned, origin, start]) hc (by omega)

private def falseZero : List Event := [.block ⟨.body true true, 0, 0⟩, .test true]

theorem trace_controls :
    Good 1 0 (run origin (tape falseZero false)) (activeAfter falseZero false) ∧
    net falseZero = 1 ∧ Counter.run (ops falseZero) (fun _ => 0) = none ∧
    let caught := falseZero ++ [.block ⟨.body true false, 0, 0⟩]
    net caught = 0 ∧ ¬Good 1 0 (run origin (tape caught false)) (activeAfter caught false) := by
  refine ⟨?_, rfl, rfl, rfl, ?_⟩
  · unfold Good
    decide
  · unfold Good
    decide

end SixChecked

#print axioms SixChecked.checked_trial
#print axioms SixChecked.trial_of_good
#print axioms SixChecked.trace_controls
