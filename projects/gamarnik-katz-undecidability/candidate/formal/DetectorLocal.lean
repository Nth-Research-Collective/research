import SenderHandoff

namespace QueueLocal

open Challenge

private def zero : Queues := ([], [])

/-- The input at index t is processed by the step from t to t+1. -/
def detectorTape (probeAt : ℕ) (transit probe : Job) (hasTransit hasProbe : Bool)
    (t : ℕ) : List Job :=
  (if hasTransit && t == 0 then [transit] else []) ++
  (if hasProbe && t == probeAt then [probe] else [])

private def one (s : ℕ) (j : Job) (start dur t : ℕ) : Queues :=
  if start < t ∧ t ≤ start+dur then ([], [⟨s,j,start+dur+1-t⟩]) else zero

private theorem one_step {N : Network} {s c : ℕ} {tail : Job} (o : EventOrder)
    (start t : ℕ) (hs : N.station c = s) (hd : 0 < N.service c) :
    tickLocal N s o (one s (c::tail) start (N.service c) t) (if t = start then [c::tail] else []) =
      one s (c::tail) start (N.service c) (t+1) := by
  let d := N.service c
  by_cases hlt : t < start
  · have h₀ : ¬ (start < t ∧ t ≤ start+d) := by omega
    have h₁ : ¬ (start < t+1 ∧ t+1 ≤ start+d) := by omega
    have he : t ≠ start := by omega
    change tickLocal N s o (one s (c::tail) start d t) (if t = start then [c::tail] else []) = _
    rw [one, if_neg h₀, if_neg he, one, if_neg h₁]
    cases o <;> rfl
  by_cases he : t = start
  · subst t
    have h₀ : ¬ (start < start ∧ start ≤ start+d) := by omega
    have h₁ : start < start+1 ∧ start+1 ≤ start+d := by omega
    have hr : start+d+1-(start+1) = d := by omega
    change tickLocal N s o (one s (c::tail) start d start) _ = one s (c::tail) start d (start+1)
    rw [one, if_neg h₀, if_pos rfl, one, if_pos h₁, hr]
    exact tick_release_idle N s c tail o hs
  change tickLocal N s o (one s (c::tail) start d t) (if t = start then [c::tail] else []) = _
  rw [if_neg he]
  by_cases hb : t < start+d
  · have h₀ : start < t ∧ t ≤ start+d := by omega
    have h₁ : start < t+1 ∧ t+1 ≤ start+d := by omega
    rw [one, if_pos h₀, one, if_pos h₁, tick_busy _ _ _ _ _ _ _ (by omega), List.append_nil]
    rw [show start+d+1-t-1 = start+d+1-(t+1) by omega]
  by_cases hf : t = start+d
  · have h₀ : start < t ∧ t ≤ start+d := by omega
    have h₁ : ¬ (start < t+1 ∧ t+1 ≤ start+d) := by omega
    rw [one, if_pos h₀, one, if_neg h₁, show start+d+1-t = 1 by omega]
    cases o <;> rfl
  · have h₀ : ¬ (start < t ∧ t ≤ start+d) := by omega
    have h₁ : ¬ (start < t+1 ∧ t+1 ≤ start+d) := by omega
    rw [one, if_neg h₀, one, if_neg h₁]
    cases o <;> rfl

private def two (s : ℕ) (transit probe : Job) (x D B t : ℕ) : Queues :=
  if t = 0 then zero else if t ≤ D then
    (if x < t then [probe] else [], [⟨s,transit,D+1-t⟩])
  else one s probe D B t

private theorem two_step {N : Network} {s c p : ℕ} {ct pt : Job} (o : EventOrder)
    (x t : ℕ) (hc : N.station c = s) (hp : N.station p = s)
    (hx : 0 < x) (hbefore : x < N.service c) (hpS : 0 < N.service p) :
    tickLocal N s o (two s (c::ct) (p::pt) x (N.service c) (N.service p) t)
      (detectorTape x (c::ct) (p::pt) true true t) =
      two s (c::ct) (p::pt) x (N.service c) (N.service p) (t+1) := by
  let D := N.service c
  let B := N.service p
  change tickLocal N s o (two s (c::ct) (p::pt) x D B t) _ = two s (c::ct) (p::pt) x D B (t+1)
  have pulse : detectorTape x (c::ct) (p::pt) true true t =
      (if t = 0 then [c::ct] else []) ++ (if t = x then [p::pt] else []) := by
    simp [detectorTape]
  rw [pulse]
  by_cases ht0 : t = 0
  · subst t
    have hd1 : 0+1 ≤ D := by omega
    have hx1 : ¬ x < 0+1 := by omega
    have h0x : 0 ≠ x := by omega
    rw [two, if_pos (show (0:ℕ) = 0 from rfl), two, if_neg (by omega : 0+1 ≠ 0),
      if_pos hd1, if_neg hx1, if_pos (show (0:ℕ) = 0 from rfl), if_neg h0x,
      List.append_nil, show D+1-(0+1) = D by omega]
    exact tick_release_idle N s c ct o hc
  by_cases htD : t < D
  · have htD₁ : t+1 ≤ D := by omega
    have hD : t ≤ D := by omega
    have ht1 : t+1 ≠ 0 := by omega
    rw [two, if_neg ht0, if_pos hD, two, if_neg ht1, if_pos htD₁, if_neg ht0, List.nil_append,
      tick_busy _ _ _ _ _ _ _ (by omega), show D+1-t-1 = D+1-(t+1) by omega]
    by_cases htx : t = x
    · subst t
      simp
    · by_cases hxt : x < t
      · rw [if_neg htx, if_pos hxt, if_pos (by omega : x < t+1), List.append_nil]
      · rw [if_neg htx, if_neg hxt, if_neg (by omega : ¬ x < t+1), List.append_nil]
  by_cases he : t = D
  · have hxT : x < t := by omega
    have htx : t ≠ x := by omega
    have ht1 : t+1 ≠ 0 := by omega
    have hafter : ¬ t+1 ≤ D := by omega
    have hold : NoBetter N s p (p::pt) [p::pt] := by
      intro j hj k kt hh _
      rw [List.mem_singleton.mp hj] at hh ⊢
      cases hh
      exact ⟨le_rfl, fun _ => rfl⟩
    rw [two, if_neg ht0, if_pos (by omega : t ≤ D), if_pos hxT,
      two, if_neg ht1, if_neg hafter, if_neg ht0, if_neg htx, List.nil_append,
      show D+1-t = 1 by omega]
    rw [tick_start_old_minimum o hp rfl (by simp) hold (by simp [NoBetter])]
    have ha : D < t+1 ∧ t+1 ≤ D+B := by omega
    rw [one, if_pos ha, show D+B+1-(t+1) = B by omega,
      List.erase_cons_head, List.nil_append]
  · have h₀ : ¬ t ≤ D := by omega
    have h₁ : ¬ t+1 ≤ D := by omega
    have htx : t ≠ x := by omega
    have ht1 : t+1 ≠ 0 := by omega
    rw [two, if_neg ht0, if_neg h₀, two, if_neg ht1, if_neg h₁, if_neg ht0, if_neg htx, List.nil_append]
    simpa only [if_neg (by omega : t ≠ D)] using one_step o D t hp hpS

private def detectorState (s : ℕ) (transit probe : Job) (x D B : ℕ)
    (hasTransit hasProbe : Bool) (t : ℕ) : Queues :=
  match hasTransit, hasProbe with
  | false, false => zero
  | true, false => one s transit 0 D t
  | false, true => one s probe x B t
  | true, true => two s transit probe x D B t

private theorem detector_state {N : Network} {s c p : ℕ} {ct pt : Job} (o : EventOrder)
    (x t : ℕ) (a b : Bool) (hc : N.station c = s) (hp : N.station p = s)
    (hx : 0 < x) (hbefore : x < N.service c) (hpS : 0 < N.service p) :
    feed N s o (detectorTape x (c::ct) (p::pt) a b) ([],[]) t =
      detectorState s (c::ct) (p::pt) x (N.service c) (N.service p) a b t := by
  induction t with
  | zero => cases a <;> cases b <;> simp [feed, detectorState, zero, one, two]
  | succ t ih =>
    rw [feed, ih]
    cases a <;> cases b
    · cases o <;> rfl
    · simpa [detectorState, detectorTape] using one_step o x t hp hpS
    · simpa [detectorState, detectorTape] using one_step o 0 t hc (by omega)
    · exact two_step o x t hc hp hx hbefore hpS

private theorem one_completed (s : ℕ) (j : Job) (h : j.tail ≠ [])
    (start d t : ℕ) (hd : 0 < d) :
    completed s (one s j start d t).2 = if t = start+d then some j.tail else none := by
  by_cases hh : start < t ∧ t ≤ start+d
  · rw [one, if_pos hh]
    by_cases hf : t = start+d
    · simp [completed, h, hf]
    · simp [completed, hf, show start+d+1-t ≠ 1 by omega]
  · simp [one, completed, zero, hh, show t ≠ start+d by omega]

/-- Exact routed batches for one grid block. The probe leaves at its own
completion unless it must wait for the transit. No other job leaves. -/
theorem detector_block_signal {N : Network} {s c p : ℕ} {ct pt : Job} (o : EventOrder)
    (x t : ℕ) (a b : Bool) (hc : N.station c = s) (hp : N.station p = s)
    (hx : 0 < x) (hbefore : x < N.service c) (hpS : 0 < N.service p)
    (hct : ct ≠ []) (hpt : pt ≠ []) :
    completed s (feed N s o (detectorTape x (c::ct) (p::pt) a b) ([],[]) t).2 =
      if a && t == N.service c then some ct
      else if b && t == ((if a then N.service c else x)+N.service p) then some pt else none := by
  rw [detector_state o x t a b hc hp hx hbefore hpS]
  cases a <;> cases b
  · rfl
  · simpa [detectorState] using one_completed s (p::pt) hpt x (N.service p) t hpS
  · simpa [detectorState] using one_completed s (c::ct) hct 0 (N.service c) t (by omega)
  · let D := N.service c
    let B := N.service p
    simp only [Bool.true_and, beq_iff_eq, if_true]
    change completed s (two s (c::ct) (p::pt) x D B t).2 =
      if t = D then some ct else if t = D+B then some pt else none
    by_cases ht : t = 0
    · subst t
      rw [two, if_pos (show (0:ℕ) = 0 from rfl), if_neg (by omega : 0 ≠ D),
        if_neg (by omega : 0 ≠ D+B)]
      rfl
    by_cases htD : t ≤ D
    · rw [two, if_neg ht, if_pos htD]
      by_cases he : t = D
      · rw [if_pos he, show D+1-t = 1 by omega]
        simp [completed, hct]
      · rw [if_neg he, if_neg (by omega : t ≠ D+B)]
        have hh : D+1-t ≠ 1 := by omega
        simp [completed, hh]
    · rw [two, if_neg ht, if_neg htD, if_neg (by omega : t ≠ D)]
      exact one_completed s (p::pt) hpt D B t hpS

/-- The block has no job before the next grid tick. Here `stride` is the
number of ticks from one possible transit arrival to the next. -/
theorem detector_block_empty_cut {N : Network} {s c p : ℕ} {ct pt : Job} (o : EventOrder)
    (x stride : ℕ) (a b : Bool) (hc : N.station c = s) (hp : N.station p = s)
    (hx : 0 < x) (hbefore : x < N.service c) (hpS : 0 < N.service p)
    (hcut : N.service c + N.service p < stride) :
    feed N s o (detectorTape x (c::ct) (p::pt) a b) ([],[]) stride = ([],[]) := by
  rw [detector_state o x stride a b hc hp hx hbefore hpS]
  cases a <;> cases b
  · rfl
  · change one s (p::pt) x (N.service p) stride = _
    rw [one, if_neg (by omega)]
    rfl
  · change one s (c::ct) 0 (N.service c) stride = _
    rw [one, if_neg (by omega)]
    rfl
  · change two s (c::ct) (p::pt) x (N.service c) (N.service p) stride = _
    rw [two, if_neg (by omega), if_neg (by omega), one, if_neg (by omega)]
    rfl

private def checkRelay : Network := (1, [(0,2),(0,1),(1,1),(2,1)], [])

example (o : EventOrder) :
    (List.range 5).map (fun t => completed 0
      (feed checkRelay 0 o (detectorTape 1 [0,2] [1,3] true true) ([],[]) t).2) =
      [none,none,some [2],some [3],none] := by cases o <;> decide +kernel

-- With the probe too early, positive residual service delays the transit.
example (o : EventOrder) :
    tickLocal checkRelay 0 o ([],[⟨0,[1,3],2⟩]) [[0,2]] =
      ([[0,2]], [⟨0,[1,3],1⟩]) := by cases o <;> decide +kernel

#print axioms detector_block_signal
#print axioms detector_block_empty_cut

end QueueLocal
