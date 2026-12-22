import ReceiverLocal

namespace QueueLocal

open Challenge

/-! Local single-station timing lemmas for the queue-circuit controller
gadgets under both simultaneous-event rules (`arrivalsFirst` and
`oldWaitersFirst`):
- `single_feed`: delay lines (within-frame or cross-frame) and constant-1 gates
- `gate1_feed`: unary NOT/copy gates (and `Q` offset selectors for `d > 10`)
- `gate2_feed`: binary NOR gates
- `releaseP_feed`: 3-indicator `P` offset selectors
-/

def qPop (q : Queues) : ℕ := q.1.length + q.2.length

private theorem noBetter_singleton {N : Network} {s c : ℕ} {j : Job} (hj : j = c :: j.tail) :
    NoBetter N s c j [j] := by
  intro x hx d t hxt _
  rw [List.mem_singleton.mp hx] at hxt ⊢
  rw [hj] at hxt
  cases hxt
  exact ⟨le_rfl, fun _ => rfl⟩

private theorem noBetter_cons_of_lt {N : Network} {s c d : ℕ} {j k : Job} {w : List Job}
    (h1 : NoBetter N s c j w) (hk : k = d :: k.tail) (hlt : c < d) :
    NoBetter N s c j (k :: w) := by
  intro x hx e t hxt hes
  rcases List.mem_cons.mp hx with rfl | hxw
  · rw [hk] at hxt
    cases hxt
    exact ⟨Nat.le_of_lt hlt, fun h => absurd h.symm (Nat.ne_of_lt hlt)⟩
  · exact h1 x hxw e t hxt hes

private theorem noBetter_cons_head {N : Network} {s c : ℕ} {j : Job} {w : List Job}
    (hj : j = c :: j.tail) (hw : NoBetter N s c j w) :
    NoBetter N s c j (j :: w) := by
  intro x hx e t hxt hes
  rcases List.mem_cons.mp hx with rfl | hxw
  · rw [hj] at hxt
    cases hxt
    exact ⟨le_rfl, fun _ => rfl⟩
  · exact hw x hxw e t hxt hes

private theorem tick_idle_empty (N : Network) (s : ℕ) (o : EventOrder) :
    tickLocal N s o ([], []) [] = ([], []) := by
  cases o <;> rfl

private theorem tick_finish_idle (N : Network) (s : ℕ) (o : EventOrder) (j : Job) :
    tickLocal N s o ([], [⟨s, j, 1⟩]) [] = ([], []) := by
  cases o <;> rfl

private theorem tick_idle_two {N : Network} {s c0 c1 : ℕ} {t0 t1 : Job} (o : EventOrder)
    (hc0 : N.station c0 = s) (hc1 : N.station c1 = s) (hlt : c0 < c1) :
    tickLocal N s o ([], []) [c0 :: t0, c1 :: t1] =
      ([c1 :: t1], [⟨s, c0 :: t0, N.service c0⟩]) := by
  have hnot : ¬ c1 < c0 := Nat.not_lt.mpr (Nat.le_of_lt hlt)
  cases o <;> simp [tickLocal, advance, fireLocal, admit, hc0, hc1, hnot, List.erase_cons_head]

private theorem tick_idle_three {N : Network} {s c0 c1 c2 : ℕ} {t0 t1 t2 : Job} (o : EventOrder)
    (hc0 : N.station c0 = s) (hc1 : N.station c1 = s) (hc2 : N.station c2 = s)
    (h01 : c0 < c1) (h12 : c1 < c2) :
    tickLocal N s o ([], []) [c0 :: t0, c1 :: t1, c2 :: t2] =
      ([c1 :: t1, c2 :: t2], [⟨s, c0 :: t0, N.service c0⟩]) := by
  have h10 : ¬ c1 < c0 := Nat.not_lt.mpr (Nat.le_of_lt h01)
  have h20 : ¬ c2 < c0 := Nat.not_lt.mpr (Nat.le_of_lt (Nat.lt_trans h01 h12))
  cases o <;> simp [tickLocal, advance, fireLocal, admit, hc0, hc1, hc2, h10, h20, List.erase_cons_head]

private theorem tick_busy_eq {N : Network} {s : ℕ} (o : EventOrder) (w newcomers : List Job)
    (j : Job) {r r' : ℕ} (hr : 1 < r) (hrr : r - 1 = r') :
    tickLocal N s o (w, [⟨s, j, r⟩]) newcomers = (w ++ newcomers, [⟨s, j, r'⟩]) := by
  rw [tick_busy N s o w newcomers j r hr, hrr]

private theorem completed_single_ne (s : ℕ) (j : Job) {r : ℕ} (hr : r ≠ 1) :
    completed s [⟨s, j, r⟩] = none := by
  simp [completed, beq_false_of_ne hr]

private theorem completed_single_nil (s c r : ℕ) :
    completed s [⟨s, [c], r⟩] = none := by
  by_cases hr : r = 1 <;> simp [completed, hr]

/-! ### 1. Single optional job (delay lines and constant-1 gates) -/

def singleTape (start : ℕ) (j : Job) (present : Bool) (t : ℕ) : List Job :=
  if present = true ∧ t = start then [j] else []

def singleState (s : ℕ) (j : Job) (start dur : ℕ) (present : Bool) (t : ℕ) : Queues :=
  if present = true ∧ start < t ∧ t ≤ start + dur then
    ([], [⟨s, j, start + dur + 1 - t⟩])
  else ([], [])

theorem single_feed {N : Network} {s c : ℕ} {ct : Job} (o : EventOrder)
    (start : ℕ) (present : Bool) (t : ℕ)
    (hc : N.station c = s) (hd : 0 < N.service c) :
    feed N s o (singleTape start (c :: ct) present) ([], []) t =
      singleState s (c :: ct) start (N.service c) present t := by
  set d := N.service c with hdEq
  cases present with
  | false =>
    induction t with
    | zero => simp [feed, singleState]
    | succ t ih =>
      rw [feed, ih]
      change tickLocal N s o ([], []) [] = ([], [])
      exact tick_idle_empty N s o
  | true =>
    induction t with
    | zero => simp [feed, singleState]
    | succ t ih =>
      rw [feed, ih]
      simp only [singleTape, singleState, true_and]
      split_ifs <;> try omega
      · exact tick_busy_eq o [] [] (c :: ct) (by omega) (by omega)
      · rw [show start + d + 1 - t = 1 by omega]; exact tick_finish_idle N s o (c :: ct)
      · rw [show start + d + 1 - (t + 1) = d by omega, hdEq]
        exact tick_release_idle N s c ct o hc
      · exact tick_idle_empty N s o

theorem single_completed (s c : ℕ) (ct : Job) (start d : ℕ) (present : Bool) (t : ℕ) (hd : 0 < d) :
    completed s (singleState s (c :: ct) start d present t).2 =
      if present = true ∧ t = start + d ∧ !ct.isEmpty then some ct else none := by
  cases present with
  | false => simp [singleState, completed]
  | true =>
    cases ct with
    | nil =>
      simp only [singleState, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, and_false,
        ite_false, true_and]
      split_ifs
      · exact completed_single_nil s c _
      · rfl
    | cons x xs =>
      simp only [singleState, List.isEmpty_cons, Bool.not_false, and_true, true_and]
      split_ifs with h1 h2 h3
      · simp [completed, show start + d + 1 - t = 1 by omega]
      · exact completed_single_ne s (c :: x :: xs) (by omega)
      · exfalso; exact h1 ⟨by omega, by omega⟩
      · rfl

theorem single_empty (s : ℕ) (j : Job) (start d : ℕ) (present : Bool) {t : ℕ}
    (ht : start + d < t) : singleState s j start d present t = ([], []) := by
  cases present with
  | false => simp [singleState]
  | true => simp only [singleState, true_and]; rw [if_neg (by omega)]

theorem single_pop_le (s : ℕ) (j : Job) (start d : ℕ) (present : Bool) (t : ℕ) :
    qPop (singleState s j start d present t) ≤ 1 := by
  unfold singleState qPop; split_ifs <;> simp

/-! ### 2. Unary NOT / Copy gate (also covers `Q` offset selector for `d > 10`) -/

def gate1Tape (a : ℕ) (probe inp : Job) (present val : Bool) (t : ℕ) : List Job :=
  (if present = true ∧ t = (if val then a else a + 10) then [inp] else []) ++
  (if t = a + 5 then [probe] else [])

def gate1State (s : ℕ) (probe inp : Job) (a d : ℕ) (present val : Bool) (t : ℕ) : Queues :=
  match present, val with
  | false, _ => singleState s probe (a + 5) 1 true t
  | true, false =>
      if t = a + 6 then ([], [⟨s, probe, 1⟩])
      else singleState s inp (a + 10) d true t
  | true, true =>
      if t ≤ a then ([], [])
      else if t ≤ a + 5 then ([], [⟨s, inp, a + d + 1 - t⟩])
      else if t ≤ a + d then ([probe], [⟨s, inp, a + d + 1 - t⟩])
      else if t = a + d + 1 then ([], [⟨s, probe, 1⟩])
      else ([], [])

theorem gate1_feed {N : Network} {s p c : ℕ} {pt ct : Job} (o : EventOrder)
    (a : ℕ) (present val : Bool) (t : ℕ)
    (hp : N.station p = s) (hc : N.station c = s)
    (hpS : N.service p = 1) (hcS : 10 < N.service c) :
    feed N s o (gate1Tape a (p :: pt) (c :: ct) present val) ([], []) t =
      gate1State s (p :: pt) (c :: ct) a (N.service c) present val t := by
  set d := N.service c with hdEq
  cases present with
  | false =>
    have htape : gate1Tape a (p :: pt) (c :: ct) false val =
        singleTape (a + 5) (p :: pt) true := by
      funext k; simp [gate1Tape, singleTape]
    rw [htape, single_feed o (a + 5) true t hp (by omega), hpS]; rfl
  | true =>
    cases val with
    | false =>
      induction t with
      | zero => simp [feed, gate1State, singleState]
      | succ t ih =>
        rw [feed, ih]
        change tickLocal N s o (gate1State s (p :: pt) (c :: ct) a d true false t)
          ((if true = true ∧ t = a + 10 then [c :: ct] else []) ++
           (if t = a + 5 then [p :: pt] else [])) =
          gate1State s (p :: pt) (c :: ct) a d true false (t + 1)
        rcases (show t = a + 5 ∨ t = a + 6 ∨ (t ≠ a + 5 ∧ t ≠ a + 6) by omega) with
          rfl | rfl | ⟨h5, h6⟩
        · rw [if_neg (by omega), if_pos rfl, List.nil_append]
          rw [gate1State, if_neg (by omega), singleState, if_neg (by omega),
            gate1State, if_pos rfl]
          simpa only [hpS] using tick_release_idle N s p pt o hp
        · rw [if_neg (by omega), if_neg (by omega), List.append_nil]
          rw [gate1State, if_pos rfl, gate1State, if_neg (by omega), singleState, if_neg (by omega)]
          exact tick_finish_idle N s o (p :: pt)
        · rw [show (if t = a + 5 then [p :: pt] else []) = [] from if_neg h5, List.append_nil]
          conv_lhs => rw [gate1State, if_neg h6]
          conv_rhs => rw [gate1State, if_neg (by omega : t + 1 ≠ a + 6)]
          have hstep := single_feed (N := N) (s := s) (c := c) (ct := ct) o (a + 10) true (t + 1)
            hc (by omega)
          rw [feed, single_feed o (a + 10) true t hc (by omega)] at hstep
          simpa [singleTape, hdEq] using hstep
    | true =>
      induction t with
      | zero => simp [feed, gate1State]
      | succ t ih =>
        rw [feed, ih]
        change tickLocal N s o (gate1State s (p :: pt) (c :: ct) a d true true t)
          ((if true = true ∧ t = a then [c :: ct] else []) ++
           (if t = a + 5 then [p :: pt] else [])) =
          gate1State s (p :: pt) (c :: ct) a d true true (t + 1)
        rcases (show t < a ∨ t = a ∨ (a < t ∧ t < a + 5) ∨ t = a + 5 ∨
            (a + 5 < t ∧ t < a + d) ∨ t = a + d ∨ t = a + d + 1 ∨ a + d + 1 < t by omega) with
          h | ht | h | ht | h | ht | ht | h
        · rw [if_neg (by omega), if_neg (by omega), List.append_nil,
            gate1State, if_pos (by omega), gate1State, if_pos (by omega)]
          exact tick_idle_empty N s o
        · subst t
          rw [if_pos ⟨rfl, rfl⟩, if_neg (by omega), List.append_nil,
            gate1State, if_pos (le_refl a),
            gate1State, if_neg (by omega), if_pos (by omega),
            show a + d + 1 - (a + 1) = d by omega, hdEq]
          exact tick_release_idle N s c ct o hc
        · rw [if_neg (by omega), if_neg (by omega), List.append_nil,
            gate1State, if_neg (by omega), if_pos (by omega),
            gate1State, if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [] [] (c :: ct) (by omega) (by omega)
        · subst t
          rw [if_neg (by omega), if_pos rfl, List.nil_append,
            gate1State, if_neg (by omega), if_pos (le_refl (a + 5)),
            gate1State, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [] [p :: pt] (c :: ct) (by omega) (by omega)
        · rw [if_neg (by omega), if_neg (by omega), List.append_nil,
            gate1State, if_neg (by omega), if_neg (by omega), if_pos (by omega),
            gate1State, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [p :: pt] [] (c :: ct) (by omega) (by omega)
        · subst t
          rw [if_neg (by omega), if_neg (by omega), List.append_nil,
            gate1State, if_neg (by omega), if_neg (by omega), if_pos (le_refl (a + d)),
            gate1State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
            show a + d + 1 - (a + d) = 1 by omega]
          have hstep := tick_start_old_minimum (N := N) (s := s) (c := p) (tail := pt)
            (w := [p :: pt]) (v := [⟨s, c :: ct, 1⟩]) (a := []) o hp rfl (by simp)
            (noBetter_singleton rfl) (by simp [NoBetter])
          rw [hpS, List.erase_cons_head, List.append_nil] at hstep
          exact hstep
        · subst t
          rw [if_neg (by omega), if_neg (by omega), List.append_nil,
            gate1State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
            gate1State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact tick_finish_idle N s o (p :: pt)
        · rw [if_neg (by omega), if_neg (by omega), List.append_nil,
            gate1State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            gate1State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact tick_idle_empty N s o

theorem gate1_completed (s p c : ℕ) (pt ct : Job) (a d : ℕ) (present val : Bool) (t : ℕ)
    (hd : 10 < d) :
    completed s (gate1State s (p :: pt) (c :: ct) a d present val t).2 =
      if t = (if present && val then a + d + 1 else a + 6) ∧ !pt.isEmpty then some pt
      else if present = true ∧ t = (if val then a + d else a + 10 + d) ∧ !ct.isEmpty then some ct
      else none := by
  cases present with
  | false =>
    simp only [gate1State, Bool.false_and]
    simpa [show a + 5 + 1 = a + 6 by omega] using single_completed s p pt (a + 5) 1 true t (by omega)
  | true =>
    cases val with
    | false =>
      simp only [gate1State, Bool.true_and, true_and]
      by_cases h6 : t = a + 6
      · subst h6
        rw [if_pos rfl]
        cases pt with
        | nil => simp [completed, show a + 6 ≠ a + 10 + d by omega]
        | cons x xs => simp [completed]
      · rw [if_neg h6]
        conv_rhs => rw [if_neg (by tauto)]
        simpa using single_completed s c ct (a + 10) d true t (by omega)
    | true =>
      simp only [gate1State, Bool.true_and, ite_true, true_and]
      by_cases h1 : t = a + d + 1
      · subst h1
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        cases pt with
        | nil => simp [completed]
        | cons x xs => simp [completed]
      by_cases h2 : t = a + d
      · subst h2
        rw [if_neg (by omega), if_neg (by omega), if_pos (le_refl (a + d)),
          show a + d + 1 - (a + d) = 1 by omega]
        conv_rhs => rw [if_neg (by tauto)]
        cases ct <;> simp [completed]
      · conv_rhs => rw [if_neg (by tauto), if_neg (by tauto)]
        by_cases hle0 : t ≤ a
        · rw [if_pos hle0]; rfl
        by_cases hle5 : t ≤ a + 5
        · rw [if_neg hle0, if_pos hle5]; exact completed_single_ne s (c :: ct) (by omega)
        by_cases hled : t ≤ a + d
        · rw [if_neg hle0, if_neg hle5, if_pos hled]; exact completed_single_ne s (c :: ct) (by omega)
        · rw [if_neg hle0, if_neg hle5, if_neg hled, if_neg h1]; rfl

theorem gate1_empty (s : ℕ) (probe inp : Job) (a d : ℕ) (present val : Bool) {t : ℕ}
    (hd : 10 < d) (ht : a + 10 + d < t) :
    gate1State s probe inp a d present val t = ([], []) := by
  cases present with
  | false => exact single_empty s probe (a + 5) 1 true (by omega)
  | true =>
    cases val with
    | false =>
      simp only [gate1State, if_neg (by omega : t ≠ a + 6)]
      exact single_empty s inp (a + 10) d true ht
    | true =>
      rw [gate1State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem gate1_pop_le (s : ℕ) (probe inp : Job) (a d : ℕ) (present val : Bool) (t : ℕ) :
    qPop (gate1State s probe inp a d present val t) ≤ 2 := by
  cases present with
  | false => exact Nat.le_trans (single_pop_le s probe (a + 5) 1 true t) (by omega)
  | true =>
    cases val with
    | false =>
      unfold gate1State
      by_cases h6 : t = a + 6
      · rw [if_pos h6]; simp [qPop]
      · rw [if_neg h6]; exact Nat.le_trans (single_pop_le s inp (a + 10) d true t) (by omega)
    | true =>
      unfold gate1State qPop; split_ifs <;> simp

/-! ### 3. Binary NOR gate -/

def gate2Tape (a : ℕ) (probe in0 in1 : Job) (b0 b1 : Bool) (t : ℕ) : List Job :=
  (if t = (if b0 then a else a + 10) then [in0] else []) ++
  (if t = (if b1 then a else a + 10) then [in1] else []) ++
  (if t = a + 5 then [probe] else [])

private def gate2OneEarly (s : ℕ) (probe early late : Job) (a : ℕ) (t : ℕ) : Queues :=
  if t ≤ a then ([], [])
  else if t ≤ a + 5 then ([], [⟨s, early, a + 16 - t⟩])
  else if t ≤ a + 10 then ([probe], [⟨s, early, a + 16 - t⟩])
  else if t ≤ a + 15 then ([probe, late], [⟨s, early, a + 16 - t⟩])
  else if t = a + 16 then ([late], [⟨s, probe, 1⟩])
  else if t ≤ a + 31 then ([], [⟨s, late, a + 32 - t⟩])
  else ([], [])

def gate2State (s : ℕ) (probe in0 in1 : Job) (a : ℕ) (b0 b1 : Bool) (t : ℕ) : Queues :=
  match b0, b1 with
  | false, false =>
      if t = a + 6 then ([], [⟨s, probe, 1⟩])
      else if a + 10 < t ∧ t ≤ a + 25 then ([in1], [⟨s, in0, a + 26 - t⟩])
      else if a + 25 < t ∧ t ≤ a + 40 then ([], [⟨s, in1, a + 41 - t⟩])
      else ([], [])
  | true, false => gate2OneEarly s probe in0 in1 a t
  | false, true => gate2OneEarly s probe in1 in0 a t
  | true, true =>
      if t ≤ a then ([], [])
      else if t ≤ a + 5 then ([in1], [⟨s, in0, a + 16 - t⟩])
      else if t ≤ a + 15 then ([in1, probe], [⟨s, in0, a + 16 - t⟩])
      else if t = a + 16 then ([in1], [⟨s, probe, 1⟩])
      else if t ≤ a + 31 then ([], [⟨s, in1, a + 32 - t⟩])
      else ([], [])

private theorem gate2_one_early_feed {N : Network} {s p cE cL : ℕ} {pt : Job} (o : EventOrder)
    (a t : ℕ) (hp : N.station p = s) (hcE : N.station cE = s) (hcL : N.station cL = s)
    (hpS : N.service p = 1) (hcES : N.service cE = 15) (hcLS : N.service cL = 15)
    (hpL : p < cL) :
    feed N s o
      (fun k => (if k = a then [[cE]] else []) ++
                (if k = a + 10 then [[cL]] else []) ++
                (if k = a + 5 then [p :: pt] else []))
      ([], []) t = gate2OneEarly s (p :: pt) [cE] [cL] a t := by
  induction t with
  | zero => simp [feed, gate2OneEarly]
  | succ t ih =>
    rw [feed, ih]
    rcases (show t < a ∨ t = a ∨ (a < t ∧ t < a + 5) ∨ t = a + 5 ∨ (a + 5 < t ∧ t < a + 10) ∨
        t = a + 10 ∨ (a + 10 < t ∧ t < a + 15) ∨ t = a + 15 ∨ t = a + 16 ∨
        (a + 16 < t ∧ t < a + 31) ∨ t = a + 31 ∨ a + 31 < t by omega) with
      h | ht | h | ht | h | ht | h | ht | ht | h | ht | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_pos (by omega), gate2OneEarly, if_pos (by omega)]
      exact tick_idle_empty N s o
    · subst t
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_pos (le_refl a), gate2OneEarly, if_neg (by omega), if_pos (by omega),
        show a + 16 - (a + 1) = 15 by omega]
      simpa only [hcES] using tick_release_idle N s cE [] o hcE
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_pos (by omega),
        gate2OneEarly, if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [] [] [cE] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, List.nil_append, List.nil_append,
        gate2OneEarly, if_neg (by omega), if_pos (le_refl (a + 5)),
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [] [p :: pt] [cE] (by omega) (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [p :: pt] [] [cE] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), List.nil_append, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_pos (le_refl (a + 10)),
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [p :: pt] [[cL]] [cE] (by omega) (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [p :: pt, [cL]] [] [cE] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (le_refl (a + 15)), gate2OneEarly, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos rfl, show a + 16 - (a + 15) = 1 by omega]
      have hnb : NoBetter N s p (p :: pt) [p :: pt, [cL]] :=
        noBetter_cons_head rfl (noBetter_cons_of_lt (by simp [NoBetter]) rfl hpL)
      have hstep := tick_start_old_minimum (N := N) (s := s) (c := p) (tail := pt)
        (w := [p :: pt, [cL]]) (v := [⟨s, [cE], 1⟩]) (a := []) o hp rfl (by simp)
        hnb (by simp [NoBetter])
      rw [hpS, List.erase_cons_head, List.append_nil] at hstep
      exact hstep
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl, gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show a + 32 - (a + 16 + 1) = 15 by omega]
      have hstep := tick_start_old_minimum (N := N) (s := s) (c := cL) (tail := [])
        (w := [[cL]]) (v := [⟨s, p :: pt, 1⟩]) (a := []) o hcL rfl (by simp)
        (noBetter_singleton rfl) (by simp [NoBetter])
      rw [hcLS, List.erase_cons_head, List.append_nil] at hstep
      exact hstep
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), gate2OneEarly, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [] [] [cL] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (le_refl (a + 31)), gate2OneEarly, if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), show a + 32 - (a + 31) = 1 by omega]
      exact tick_finish_idle N s o [cL]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), gate2OneEarly, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact tick_idle_empty N s o

theorem gate2_feed {N : Network} {s p c0 c1 : ℕ} {pt : Job} (o : EventOrder)
    (a : ℕ) (b0 b1 : Bool) (t : ℕ)
    (hp : N.station p = s) (hc0 : N.station c0 = s) (hc1 : N.station c1 = s)
    (hpS : N.service p = 1) (hc0S : N.service c0 = 15) (hc1S : N.service c1 = 15)
    (hp0 : p < c0) (h01 : c0 < c1) :
    feed N s o (gate2Tape a (p :: pt) [c0] [c1] b0 b1) ([], []) t =
      gate2State s (p :: pt) [c0] [c1] a b0 b1 t := by
  cases b0 with
  | false =>
    cases b1 with
    | false =>
      induction t with
      | zero => simp [feed, gate2State]
      | succ t ih =>
        rw [feed, ih]
        change tickLocal N s o (gate2State s (p :: pt) [c0] [c1] a false false t)
          ((if t = a + 10 then [[c0]] else []) ++ (if t = a + 10 then [[c1]] else []) ++
            (if t = a + 5 then [p :: pt] else [])) =
          gate2State s (p :: pt) [c0] [c1] a false false (t + 1)
        rcases (show t = a + 5 ∨ t = a + 6 ∨ t = a + 10 ∨ (a + 10 < t ∧ t < a + 25) ∨
            t = a + 25 ∨ (a + 25 < t ∧ t < a + 40) ∨ t = a + 40 ∨
            (t < a + 5 ∨ (a + 6 < t ∧ t < a + 10) ∨ a + 40 < t) by omega) with
          ht | ht | ht | h | ht | h | ht | h
        · subst t
          rw [if_neg (by omega), if_neg (by omega), if_pos rfl, List.nil_append, List.nil_append,
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            gate2State, if_pos rfl]
          simpa only [hpS] using tick_release_idle N s p pt o hp
        · subst t
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_pos rfl, gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact tick_finish_idle N s o (p :: pt)
        · subst t
          rw [if_pos rfl, if_pos rfl, if_neg (by omega), List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            gate2State, if_neg (by omega), if_pos (by omega),
            show a + 26 - (a + 10 + 1) = 15 by omega]
          simpa only [hc0S, List.singleton_append] using tick_idle_two (t0 := []) (t1 := []) o hc0 hc1 h01
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_pos (by omega),
            gate2State, if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [[c1]] [] [c0] (by omega) (by omega)
        · subst t
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_pos (by omega),
            gate2State, if_neg (by omega), if_neg (by omega), if_pos (by omega),
            show a + 26 - (a + 25) = 1 by omega, show a + 41 - (a + 25 + 1) = 15 by omega]
          have hstep := tick_start_old_minimum (N := N) (s := s) (c := c1) (tail := [])
            (w := [[c1]]) (v := [⟨s, [c0], 1⟩]) (a := []) o hc1 rfl (by simp)
            (noBetter_singleton rfl) (by simp [NoBetter])
          rw [hc1S, List.erase_cons_head, List.append_nil] at hstep
          exact hstep
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_pos (by omega),
            gate2State, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [] [] [c1] (by omega) (by omega)
        · subst t
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_pos (by omega),
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show a + 41 - (a + 40) = 1 by omega]
          exact tick_finish_idle N s o [c1]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact tick_idle_empty N s o
    | true =>
      have htape : gate2Tape a (p :: pt) [c0] [c1] false true =
          fun k => (if k = a then [[c1]] else []) ++
                   (if k = a + 10 then [[c0]] else []) ++
                   (if k = a + 5 then [p :: pt] else []) := by
        funext k
        change (if k = a + 10 then [[c0]] else []) ++ (if k = a then [[c1]] else []) ++ _ = _
        by_cases h1 : k = a
        · subst k; simp
        by_cases h2 : k = a + 10
        · subst k; simp
        · simp [h1, h2]
      rw [htape]
      exact gate2_one_early_feed o a t hp hc1 hc0 hpS hc1S hc0S hp0
  | true =>
    cases b1 with
    | false =>
      exact gate2_one_early_feed o a t hp hc0 hc1 hpS hc0S hc1S (Nat.lt_trans hp0 h01)
    | true =>
      induction t with
      | zero => simp [feed, gate2State]
      | succ t ih =>
        rw [feed, ih]
        change tickLocal N s o (gate2State s (p :: pt) [c0] [c1] a true true t)
          ((if t = a then [[c0]] else []) ++ (if t = a then [[c1]] else []) ++
            (if t = a + 5 then [p :: pt] else [])) =
          gate2State s (p :: pt) [c0] [c1] a true true (t + 1)
        rcases (show t < a ∨ t = a ∨ (a < t ∧ t < a + 5) ∨ t = a + 5 ∨ (a + 5 < t ∧ t < a + 15) ∨
            t = a + 15 ∨ t = a + 16 ∨ (a + 16 < t ∧ t < a + 31) ∨ t = a + 31 ∨ a + 31 < t by omega) with
          h | ht | h | ht | h | ht | ht | h | ht | h
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_pos (by omega), gate2State, if_pos (by omega)]
          exact tick_idle_empty N s o
        · subst t
          rw [if_pos rfl, if_pos rfl, if_neg (by omega), List.append_nil,
            gate2State, if_pos (le_refl a), gate2State, if_neg (by omega), if_pos (by omega),
            show a + 16 - (a + 1) = 15 by omega]
          simpa only [hc0S, List.singleton_append] using tick_idle_two (t0 := []) (t1 := []) o hc0 hc1 h01
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_pos (by omega),
            gate2State, if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [[c1]] [] [c0] (by omega) (by omega)
        · subst t
          rw [if_neg (by omega), if_neg (by omega), if_pos rfl, List.nil_append, List.nil_append,
            gate2State, if_neg (by omega), if_pos (le_refl (a + 5)),
            gate2State, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [[c1]] [p :: pt] [c0] (by omega) (by omega)
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_pos (by omega),
            gate2State, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [[c1], p :: pt] [] [c0] (by omega) (by omega)
        · subst t
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_pos (le_refl (a + 15)),
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
            show a + 16 - (a + 15) = 1 by omega]
          have hnb : NoBetter N s p (p :: pt) [[c1], p :: pt] :=
            noBetter_cons_of_lt (noBetter_singleton rfl) rfl (Nat.lt_trans hp0 h01)
          have hne : ([c1] : Job) ≠ p :: pt := by intro h; cases h; omega
          have hstep := tick_start_old_minimum (N := N) (s := s) (c := p) (tail := pt)
            (w := [[c1], p :: pt]) (v := [⟨s, [c0], 1⟩]) (a := []) o hp rfl (by simp)
            hnb (by simp [NoBetter])
          rw [hpS, List.erase_cons_tail (by simpa using hne), List.erase_cons_head,
            List.append_nil] at hstep
          exact hstep
        · subst t
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_pos (by omega), show a + 32 - (a + 16 + 1) = 15 by omega]
          have hstep := tick_start_old_minimum (N := N) (s := s) (c := c1) (tail := [])
            (w := [[c1]]) (v := [⟨s, p :: pt, 1⟩]) (a := []) o hc1 rfl (by simp)
            (noBetter_singleton rfl) (by simp [NoBetter])
          rw [hc1S, List.erase_cons_head, List.append_nil] at hstep
          exact hstep
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_pos (by omega), gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_pos (by omega)]
          exact tick_busy_eq o [] [] [c1] (by omega) (by omega)
        · subst t
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_pos (le_refl (a + 31)), gate2State, if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega), if_neg (by omega),
            show a + 32 - (a + 31) = 1 by omega]
          exact tick_finish_idle N s o [c1]
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
            gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega),
            if_neg (by omega), if_neg (by omega)]
          exact tick_idle_empty N s o

private theorem gate2_one_early_completed (s p cE cL : ℕ) (pt : Job) (a t : ℕ) :
    completed s (gate2OneEarly s (p :: pt) [cE] [cL] a t).2 =
      if t = a + 16 ∧ !pt.isEmpty then some pt else none := by
  unfold gate2OneEarly
  by_cases h16 : t = a + 16
  · subst h16
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    cases pt <;> simp [completed]
  · conv_rhs => rw [if_neg (by tauto)]
    by_cases h1 : t ≤ a
    · rw [if_pos h1]; rfl
    by_cases h2 : t ≤ a + 5
    · rw [if_neg h1, if_pos h2]; exact completed_single_nil s cE _
    by_cases h3 : t ≤ a + 10
    · rw [if_neg h1, if_neg h2, if_pos h3]; exact completed_single_nil s cE _
    by_cases h4 : t ≤ a + 15
    · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; exact completed_single_nil s cE _
    by_cases h5 : t ≤ a + 31
    · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h16, if_pos h5]
      exact completed_single_nil s cL _
    · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h16, if_neg h5]; rfl

theorem gate2_completed (s p c0 c1 : ℕ) (pt : Job) (a : ℕ) (b0 b1 : Bool) (t : ℕ) :
    completed s (gate2State s (p :: pt) [c0] [c1] a b0 b1 t).2 =
      if t = (if b0 || b1 then a + 16 else a + 6) ∧ !pt.isEmpty then some pt else none := by
  cases b0 with
  | false =>
    cases b1 with
    | false =>
      simp only [gate2State, Bool.or_self]
      by_cases h6 : t = a + 6
      · subst h6; rw [if_pos rfl]; cases pt <;> simp [completed]
      · rw [if_neg h6]
        conv_rhs => rw [if_neg (by tauto)]
        by_cases h1 : a + 10 < t ∧ t ≤ a + 25
        · rw [if_pos h1]; exact completed_single_nil s c0 _
        by_cases h2 : a + 25 < t ∧ t ≤ a + 40
        · rw [if_neg h1, if_pos h2]; exact completed_single_nil s c1 _
        · rw [if_neg h1, if_neg h2]; rfl
    | true => exact gate2_one_early_completed s p c1 c0 pt a t
  | true =>
    cases b1 with
    | false => exact gate2_one_early_completed s p c0 c1 pt a t
    | true =>
      simp only [gate2State, Bool.or_self, ite_true]
      by_cases h16 : t = a + 16
      · subst h16
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
        cases pt <;> simp [completed]
      · conv_rhs => rw [if_neg (by tauto)]
        by_cases h1 : t ≤ a
        · rw [if_pos h1]; rfl
        by_cases h2 : t ≤ a + 5
        · rw [if_neg h1, if_pos h2]; exact completed_single_nil s c0 _
        by_cases h3 : t ≤ a + 15
        · rw [if_neg h1, if_neg h2, if_pos h3]; exact completed_single_nil s c0 _
        by_cases h4 : t ≤ a + 31
        · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h16, if_pos h4]
          exact completed_single_nil s c1 _
        · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h16, if_neg h4]; rfl

theorem gate2_empty (s : ℕ) (probe in0 in1 : Job) (a : ℕ) (b0 b1 : Bool) {t : ℕ}
    (ht : a + 40 < t) : gate2State s probe in0 in1 a b0 b1 t = ([], []) := by
  cases b0 <;> cases b1
  · rw [gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [gate2State, gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [gate2State, gate2OneEarly, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  · rw [gate2State, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]

private theorem gate2_one_early_pop (s : ℕ) (probe early late : Job) (a t : ℕ) :
    qPop (gate2OneEarly s probe early late a t) ≤ 3 := by
  unfold gate2OneEarly qPop; split_ifs <;> simp

theorem gate2_pop_le (s : ℕ) (probe in0 in1 : Job) (a : ℕ) (b0 b1 : Bool) (t : ℕ) :
    qPop (gate2State s probe in0 in1 a b0 b1 t) ≤ 3 := by
  cases b0 <;> cases b1
  · unfold gate2State qPop; split_ifs <;> simp
  · exact gate2_one_early_pop s probe in1 in0 a t
  · exact gate2_one_early_pop s probe in0 in1 a t
  · unfold gate2State qPop; split_ifs <;> simp

/-! ### 4. Three-indicator `P` offset selector -/

def releasePTape (r0 : ℕ) (probe in0 in1 in2 : Job) (sel : Option (Fin 3)) (t : ℕ) : List Job :=
  (if t = (if sel = some 0 then r0 - 6 else r0 + 4) then [in0] else []) ++
  (if t = (if sel = some 1 then r0 - 6 else r0 + 4) then [in1] else []) ++
  (if t = (if sel = some 2 then r0 - 6 else r0 + 4) then [in2] else []) ++
  (if t = r0 - 1 then [probe] else [])

private def relPNone (s : ℕ) (probe in0 in1 in2 : Job) (r0 d0 d1 d2 : ℕ) (t : ℕ) : Queues :=
  if t = r0 then ([], [⟨s, probe, 1⟩])
  else if r0 + 4 < t ∧ t ≤ r0 + 4 + d0 then ([in1, in2], [⟨s, in0, r0 + 5 + d0 - t⟩])
  else if r0 + 4 + d0 < t ∧ t ≤ r0 + 4 + d0 + d1 then ([in2], [⟨s, in1, r0 + 5 + d0 + d1 - t⟩])
  else if r0 + 4 + d0 + d1 < t ∧ t ≤ r0 + 4 + d0 + d1 + d2 then
    ([], [⟨s, in2, r0 + 5 + d0 + d1 + d2 - t⟩])
  else ([], [])

private def relPOne (s : ℕ) (probe early late1 late2 : Job) (r0 dE d1 d2 : ℕ) (t : ℕ) : Queues :=
  if t ≤ r0 - 6 then ([], [])
  else if t ≤ r0 - 1 then ([], [⟨s, early, r0 - 5 + dE - t⟩])
  else if t ≤ r0 + 4 then ([probe], [⟨s, early, r0 - 5 + dE - t⟩])
  else if t ≤ r0 - 6 + dE then ([probe, late1, late2], [⟨s, early, r0 - 5 + dE - t⟩])
  else if t = r0 - 5 + dE then ([late1, late2], [⟨s, probe, 1⟩])
  else if t ≤ r0 - 5 + dE + d1 then ([late2], [⟨s, late1, r0 - 4 + dE + d1 - t⟩])
  else if t ≤ r0 - 5 + dE + d1 + d2 then ([], [⟨s, late2, r0 - 4 + dE + d1 + d2 - t⟩])
  else ([], [])

def releasePState (s : ℕ) (probe in0 in1 in2 : Job) (r0 d0 d1 d2 : ℕ)
    (sel : Option (Fin 3)) (t : ℕ) : Queues :=
  match sel with
  | none => relPNone s probe in0 in1 in2 r0 d0 d1 d2 t
  | some ⟨0, _⟩ => relPOne s probe in0 in1 in2 r0 d0 d1 d2 t
  | some ⟨1, _⟩ => relPOne s probe in1 in0 in2 r0 d1 d0 d2 t
  | some ⟨2, _⟩ => relPOne s probe in2 in0 in1 r0 d2 d0 d1 t

private theorem relP_none_feed {N : Network} {s p c0 c1 c2 : ℕ} {pt : Job} (o : EventOrder)
    (r0 t : ℕ) (hr0 : 6 ≤ r0)
    (hp : N.station p = s) (hc0 : N.station c0 = s) (hc1 : N.station c1 = s) (hc2 : N.station c2 = s)
    (hpS : N.service p = 1) (hd0 : 0 < N.service c0) (hd1 : 0 < N.service c1) (hd2 : 0 < N.service c2)
    (h01 : c0 < c1) (h12 : c1 < c2) :
    feed N s o (releasePTape r0 (p :: pt) [c0] [c1] [c2] none) ([], []) t =
      relPNone s (p :: pt) [c0] [c1] [c2] r0 (N.service c0) (N.service c1) (N.service c2) t := by
  set d0 := N.service c0 with hd0Eq
  set d1 := N.service c1 with hd1Eq
  set d2 := N.service c2 with hd2Eq
  induction t with
  | zero => simp [feed, relPNone]; omega
  | succ t ih =>
    rw [feed, ih]
    change tickLocal N s o (relPNone s (p :: pt) [c0] [c1] [c2] r0 d0 d1 d2 t)
      ((if t = r0 + 4 then [[c0]] else []) ++ (if t = r0 + 4 then [[c1]] else []) ++
       (if t = r0 + 4 then [[c2]] else []) ++ (if t = r0 - 1 then [p :: pt] else [])) =
      relPNone s (p :: pt) [c0] [c1] [c2] r0 d0 d1 d2 (t + 1)
    rcases (show t = r0 - 1 ∨ t = r0 ∨ t = r0 + 4 ∨ (r0 + 4 < t ∧ t < r0 + 4 + d0) ∨
        t = r0 + 4 + d0 ∨ (r0 + 4 + d0 < t ∧ t < r0 + 4 + d0 + d1) ∨ t = r0 + 4 + d0 + d1 ∨
        (r0 + 4 + d0 + d1 < t ∧ t < r0 + 4 + d0 + d1 + d2) ∨ t = r0 + 4 + d0 + d1 + d2 ∨
        (t < r0 - 1 ∨ (r0 < t ∧ t < r0 + 4) ∨ r0 + 4 + d0 + d1 + d2 < t) by omega) with
      ht | ht | ht | h | ht | h | ht | h | ht | h
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl,
        List.nil_append, List.nil_append, List.nil_append,
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        relPNone, if_pos (by omega)]
      simpa only [hpS] using tick_release_idle N s p pt o hp
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.append_nil, List.append_nil, List.append_nil,
        relPNone, if_pos rfl, relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega)]
      exact tick_finish_idle N s o (p :: pt)
    · subst t
      rw [if_pos rfl, if_pos rfl, if_pos rfl, if_neg (by omega), List.append_nil,
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        relPNone, if_neg (by omega), if_pos (by omega),
        show r0 + 5 + d0 - (r0 + 4 + 1) = d0 by omega, hd0Eq]
      exact tick_idle_three (t0 := []) (t1 := []) (t2 := []) o hc0 hc1 hc2 h01 h12
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.append_nil, List.append_nil, List.append_nil,
        relPNone, if_neg (by omega), if_pos (by omega),
        relPNone, if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [[c1], [c2]] [] [c0] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.append_nil, List.append_nil, List.append_nil,
        relPNone, if_neg (by omega), if_pos (by omega),
        relPNone, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show r0 + 5 + d0 - (r0 + 4 + d0) = 1 by omega,
        show r0 + 5 + d0 + d1 - (r0 + 4 + d0 + 1) = d1 by omega]
      have hnb : NoBetter N s c1 [c1] [[c1], [c2]] :=
        noBetter_cons_head rfl (noBetter_cons_of_lt (by simp [NoBetter]) rfl h12)
      have hstep := tick_start_old_minimum (N := N) (s := s) (c := c1) (tail := [])
        (w := [[c1], [c2]]) (v := [⟨s, [c0], 1⟩]) (a := []) o hc1 rfl (by simp)
        hnb (by simp [NoBetter])
      rw [← hd1Eq, List.erase_cons_head, List.append_nil] at hstep
      exact hstep
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.append_nil, List.append_nil, List.append_nil,
        relPNone, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        relPNone, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [[c2]] [] [c1] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.append_nil, List.append_nil, List.append_nil,
        relPNone, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show r0 + 5 + d0 + d1 - (r0 + 4 + d0 + d1) = 1 by omega,
        show r0 + 5 + d0 + d1 + d2 - (r0 + 4 + d0 + d1 + 1) = d2 by omega]
      have hstep := tick_start_old_minimum (N := N) (s := s) (c := c2) (tail := [])
        (w := [[c2]]) (v := [⟨s, [c1], 1⟩]) (a := []) o hc2 rfl (by simp)
        (noBetter_singleton rfl) (by simp [NoBetter])
      rw [← hd2Eq, List.erase_cons_head, List.append_nil] at hstep
      exact hstep
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.append_nil, List.append_nil, List.append_nil,
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [] [] [c2] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.append_nil, List.append_nil, List.append_nil,
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show r0 + 5 + d0 + d1 + d2 - (r0 + 4 + d0 + d1 + d2) = 1 by omega]
      exact tick_finish_idle N s o [c2]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        List.append_nil, List.append_nil, List.append_nil,
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        relPNone, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact tick_idle_empty N s o

private theorem relP_one_feed {N : Network} {s p cE c1 c2 : ℕ} {pt : Job} (o : EventOrder)
    (r0 t : ℕ) (hr0 : 6 ≤ r0)
    (hp : N.station p = s) (hcE : N.station cE = s) (hc1 : N.station c1 = s) (hc2 : N.station c2 = s)
    (hpS : N.service p = 1) (hdE : 10 < N.service cE) (hd1 : 0 < N.service c1) (hd2 : 0 < N.service c2)
    (hp1 : p < c1) (h12 : c1 < c2) :
    feed N s o
      (fun k => (if k = r0 - 6 then [[cE]] else []) ++
                (if k = r0 + 4 then [[c1], [c2]] else []) ++
                (if k = r0 - 1 then [p :: pt] else []))
      ([], []) t =
      relPOne s (p :: pt) [cE] [c1] [c2] r0 (N.service cE) (N.service c1) (N.service c2) t := by
  set dE := N.service cE with hdEEq
  set d1 := N.service c1 with hd1Eq
  set d2 := N.service c2 with hd2Eq
  induction t with
  | zero => simp [feed, relPOne]
  | succ t ih =>
    rw [feed, ih]
    rcases (show t < r0 - 6 ∨ t = r0 - 6 ∨ (r0 - 6 < t ∧ t < r0 - 1) ∨ t = r0 - 1 ∨
        (r0 - 1 < t ∧ t < r0 + 4) ∨ t = r0 + 4 ∨ (r0 + 4 < t ∧ t < r0 - 6 + dE) ∨
        t = r0 - 6 + dE ∨ t = r0 - 5 + dE ∨ (r0 - 5 + dE < t ∧ t < r0 - 5 + dE + d1) ∨
        t = r0 - 5 + dE + d1 ∨ (r0 - 5 + dE + d1 < t ∧ t < r0 - 5 + dE + d1 + d2) ∨
        t = r0 - 5 + dE + d1 + d2 ∨ r0 - 5 + dE + d1 + d2 < t by omega) with
      h | ht | h | ht | h | ht | h | ht | ht | h | ht | h | ht | h
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_pos (by omega), relPOne, if_pos (by omega)]
      exact tick_idle_empty N s o
    · subst t
      rw [if_pos rfl, if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_pos (le_refl (r0 - 6)), relPOne, if_neg (by omega), if_pos (by omega),
        show r0 - 5 + dE - (r0 - 6 + 1) = dE by omega, hdEEq]
      exact tick_release_idle N s cE [] o hcE
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_pos (by omega),
        relPOne, if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [] [] [cE] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_pos rfl, List.nil_append, List.nil_append,
        relPOne, if_neg (by omega), if_pos (le_refl (r0 - 1)),
        relPOne, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [] [p :: pt] [cE] (by omega) (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_pos (by omega),
        relPOne, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [p :: pt] [] [cE] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_pos rfl, if_neg (by omega), List.nil_append, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_pos (le_refl (r0 + 4)),
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [p :: pt] [[c1], [c2]] [cE] (by omega) (by omega)
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [p :: pt, [c1], [c2]] [] [cE] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos (le_refl (r0 - 6 + dE)), relPOne, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show r0 - 5 + dE - (r0 - 6 + dE) = 1 by omega]
      have hnb : NoBetter N s p (p :: pt) [p :: pt, [c1], [c2]] :=
        noBetter_cons_head rfl
          (noBetter_cons_of_lt (noBetter_cons_of_lt (by simp [NoBetter]) rfl (Nat.lt_trans hp1 h12))
            rfl hp1)
      have hstep := tick_start_old_minimum (N := N) (s := s) (c := p) (tail := pt)
        (w := [p :: pt, [c1], [c2]]) (v := [⟨s, [cE], 1⟩]) (a := []) o hp rfl (by simp)
        hnb (by simp [NoBetter])
      rw [hpS, List.erase_cons_head, List.append_nil] at hstep
      exact hstep
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_pos rfl, relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show r0 - 4 + dE + d1 - (r0 - 5 + dE + 1) = d1 by omega]
      have hnb : NoBetter N s c1 [c1] [[c1], [c2]] :=
        noBetter_cons_head rfl (noBetter_cons_of_lt (by simp [NoBetter]) rfl h12)
      have hstep := tick_start_old_minimum (N := N) (s := s) (c := c1) (tail := [])
        (w := [[c1], [c2]]) (v := [⟨s, p :: pt, 1⟩]) (a := []) o hc1 rfl (by simp)
        hnb (by simp [NoBetter])
      rw [← hd1Eq, List.erase_cons_head, List.append_nil] at hstep
      exact hstep
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega), relPOne, if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [[c2]] [] [c1] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (le_refl (r0 - 5 + dE + d1)), relPOne, if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega),
        show r0 - 4 + dE + d1 - (r0 - 5 + dE + d1) = 1 by omega,
        show r0 - 4 + dE + d1 + d2 - (r0 - 5 + dE + d1 + 1) = d2 by omega]
      have hstep := tick_start_old_minimum (N := N) (s := s) (c := c2) (tail := [])
        (w := [[c2]]) (v := [⟨s, [c1], 1⟩]) (a := []) o hc2 rfl (by simp)
        (noBetter_singleton rfl) (by simp [NoBetter])
      rw [← hd2Eq, List.erase_cons_head, List.append_nil] at hstep
      exact hstep
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (by omega), relPOne, if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega)]
      exact tick_busy_eq o [] [] [c2] (by omega) (by omega)
    · subst t
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_pos (le_refl (r0 - 5 + dE + d1 + d2)),
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega),
        show r0 - 4 + dE + d1 + d2 - (r0 - 5 + dE + d1 + d2) = 1 by omega]
      exact tick_finish_idle N s o [c2]
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), List.append_nil, List.append_nil,
        relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), relPOne, if_neg (by omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega)]
      exact tick_idle_empty N s o

theorem releaseP_feed {N : Network} {s p c0 c1 c2 : ℕ} {pt : Job} (o : EventOrder)
    (r0 : ℕ) (sel : Option (Fin 3)) (t : ℕ) (hr0 : 6 ≤ r0)
    (hp : N.station p = s) (hc0 : N.station c0 = s) (hc1 : N.station c1 = s) (hc2 : N.station c2 = s)
    (hpS : N.service p = 1)
    (hd0 : 10 < N.service c0) (hd1 : 10 < N.service c1) (hd2 : 10 < N.service c2)
    (hp0 : p < c0) (h01 : c0 < c1) (h12 : c1 < c2) :
    feed N s o (releasePTape r0 (p :: pt) [c0] [c1] [c2] sel) ([], []) t =
      releasePState s (p :: pt) [c0] [c1] [c2] r0 (N.service c0) (N.service c1) (N.service c2) sel t := by
  cases sel with
  | none =>
    exact relP_none_feed o r0 t hr0 hp hc0 hc1 hc2 hpS (by omega) (by omega) (by omega) h01 h12
  | some i =>
    fin_cases i <;> dsimp only
    · have htape : releasePTape r0 (p :: pt) [c0] [c1] [c2] (some 0) =
          fun k => (if k = r0 - 6 then [[c0]] else []) ++
                   (if k = r0 + 4 then [[c1], [c2]] else []) ++
                   (if k = r0 - 1 then [p :: pt] else []) := by
        funext k
        change (if k = r0 - 6 then [[c0]] else []) ++ (if k = r0 + 4 then [[c1]] else []) ++
          (if k = r0 + 4 then [[c2]] else []) ++ _ = _
        by_cases h1 : k = r0 - 6
        · subst h1; simp [show r0 - 6 ≠ r0 + 4 by omega]
        by_cases h2 : k = r0 + 4
        · subst h2; simp [show r0 + 4 ≠ r0 - 6 by omega]
        · simp [h1, h2]
      change feed N s o (releasePTape r0 (p :: pt) [c0] [c1] [c2] (some 0)) ([], []) t = _
      rw [htape]
      exact relP_one_feed o r0 t hr0 hp hc0 hc1 hc2 hpS hd0 (by omega) (by omega)
        (Nat.lt_trans hp0 h01) h12
    · have htape : releasePTape r0 (p :: pt) [c0] [c1] [c2] (some 1) =
          fun k => (if k = r0 - 6 then [[c1]] else []) ++
                   (if k = r0 + 4 then [[c0], [c2]] else []) ++
                   (if k = r0 - 1 then [p :: pt] else []) := by
        funext k
        change (if k = r0 + 4 then [[c0]] else []) ++ (if k = r0 - 6 then [[c1]] else []) ++
          (if k = r0 + 4 then [[c2]] else []) ++ _ = _
        by_cases h1 : k = r0 - 6
        · subst h1; simp [show r0 - 6 ≠ r0 + 4 by omega]
        by_cases h2 : k = r0 + 4
        · subst h2; simp [show r0 + 4 ≠ r0 - 6 by omega]
        · simp [h1, h2]
      change feed N s o (releasePTape r0 (p :: pt) [c0] [c1] [c2] (some 1)) ([], []) t = _
      rw [htape]
      exact relP_one_feed o r0 t hr0 hp hc1 hc0 hc2 hpS hd1 (by omega) (by omega)
        hp0 (Nat.lt_trans h01 h12)
    · have htape : releasePTape r0 (p :: pt) [c0] [c1] [c2] (some 2) =
          fun k => (if k = r0 - 6 then [[c2]] else []) ++
                   (if k = r0 + 4 then [[c0], [c1]] else []) ++
                   (if k = r0 - 1 then [p :: pt] else []) := by
        funext k
        change (if k = r0 + 4 then [[c0]] else []) ++ (if k = r0 + 4 then [[c1]] else []) ++
          (if k = r0 - 6 then [[c2]] else []) ++ _ = _
        by_cases h1 : k = r0 - 6
        · subst h1; simp [show r0 - 6 ≠ r0 + 4 by omega]
        by_cases h2 : k = r0 + 4
        · subst h2; simp [show r0 + 4 ≠ r0 - 6 by omega]
        · simp [h1, h2]
      change feed N s o (releasePTape r0 (p :: pt) [c0] [c1] [c2] (some 2)) ([], []) t = _
      rw [htape]
      exact relP_one_feed o r0 t hr0 hp hc2 hc0 hc1 hpS hd2 (by omega) (by omega) hp0 h01

def releasePTick (r0 d0 d1 d2 : ℕ) : Option (Fin 3) → ℕ
  | none => r0
  | some ⟨0, _⟩ => r0 - 5 + d0
  | some ⟨1, _⟩ => r0 - 5 + d1
  | some ⟨2, _⟩ => r0 - 5 + d2

private theorem relP_one_completed (s p cE c1 c2 : ℕ) (pt : Job) (r0 dE d1 d2 t : ℕ)
    (hr0 : 6 ≤ r0) (hdE : 10 < dE) :
    completed s (relPOne s (p :: pt) [cE] [c1] [c2] r0 dE d1 d2 t).2 =
      if t = r0 - 5 + dE ∧ !pt.isEmpty then some pt else none := by
  unfold relPOne
  by_cases hE : t = r0 - 5 + dE
  · subst hE
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    cases pt <;> simp [completed]
  · conv_rhs => rw [if_neg (by tauto)]
    by_cases h1 : t ≤ r0 - 6
    · rw [if_pos h1]; rfl
    by_cases h2 : t ≤ r0 - 1
    · rw [if_neg h1, if_pos h2]; exact completed_single_nil s cE _
    by_cases h3 : t ≤ r0 + 4
    · rw [if_neg h1, if_neg h2, if_pos h3]; exact completed_single_nil s cE _
    by_cases h4 : t ≤ r0 - 6 + dE
    · rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]; exact completed_single_nil s cE _
    by_cases h5 : t ≤ r0 - 5 + dE + d1
    · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg hE, if_pos h5]
      exact completed_single_nil s c1 _
    by_cases h6 : t ≤ r0 - 5 + dE + d1 + d2
    · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg hE, if_neg h5, if_pos h6]
      exact completed_single_nil s c2 _
    · rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg hE, if_neg h5, if_neg h6]; rfl

theorem releaseP_completed (s p c0 c1 c2 : ℕ) (pt : Job) (r0 d0 d1 d2 : ℕ)
    (sel : Option (Fin 3)) (t : ℕ) (hr0 : 6 ≤ r0) (hd0 : 10 < d0) (hd1 : 10 < d1) (hd2 : 10 < d2) :
    completed s (releasePState s (p :: pt) [c0] [c1] [c2] r0 d0 d1 d2 sel t).2 =
      if t = releasePTick r0 d0 d1 d2 sel ∧ !pt.isEmpty then some pt else none := by
  match sel with
  | none =>
    simp only [releasePState, releasePTick, relPNone]
    by_cases hr : t = r0
    · subst hr; rw [if_pos rfl]; cases pt <;> simp [completed]
    · rw [if_neg hr]
      conv_rhs => rw [if_neg (by tauto)]
      by_cases h1 : r0 + 4 < t ∧ t ≤ r0 + 4 + d0
      · rw [if_pos h1]; exact completed_single_nil s c0 _
      by_cases h2 : r0 + 4 + d0 < t ∧ t ≤ r0 + 4 + d0 + d1
      · rw [if_neg h1, if_pos h2]; exact completed_single_nil s c1 _
      by_cases h3 : r0 + 4 + d0 + d1 < t ∧ t ≤ r0 + 4 + d0 + d1 + d2
      · rw [if_neg h1, if_neg h2, if_pos h3]; exact completed_single_nil s c2 _
      · rw [if_neg h1, if_neg h2, if_neg h3]; rfl
  | some ⟨0, _⟩ => exact relP_one_completed s p c0 c1 c2 pt r0 d0 d1 d2 t hr0 hd0
  | some ⟨1, _⟩ => exact relP_one_completed s p c1 c0 c2 pt r0 d1 d0 d2 t hr0 hd1
  | some ⟨2, _⟩ => exact relP_one_completed s p c2 c0 c1 pt r0 d2 d0 d1 t hr0 hd2

theorem releaseP_empty (s : ℕ) (probe in0 in1 in2 : Job) (r0 d0 d1 d2 : ℕ)
    (sel : Option (Fin 3)) {t : ℕ} (hr0 : 6 ≤ r0) (ht : r0 + 4 + d0 + d1 + d2 < t) :
    releasePState s probe in0 in1 in2 r0 d0 d1 d2 sel t = ([], []) := by
  match sel with
  | none =>
    rw [releasePState, relPNone, if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
  | some ⟨0, _⟩ =>
    rw [releasePState, relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  | some ⟨1, _⟩ =>
    rw [releasePState, relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  | some ⟨2, _⟩ =>
    rw [releasePState, relPOne, if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

private theorem relPOne_pop (s : ℕ) (probe early late1 late2 : Job) (r0 dE d1 d2 t : ℕ) :
    qPop (relPOne s probe early late1 late2 r0 dE d1 d2 t) ≤ 4 := by
  unfold relPOne qPop
  by_cases h1 : t ≤ r0 - 6; · rw [if_pos h1]; simp
  rw [if_neg h1]; by_cases h2 : t ≤ r0 - 1; · rw [if_pos h2]; simp
  rw [if_neg h2]; by_cases h3 : t ≤ r0 + 4; · rw [if_pos h3]; simp
  rw [if_neg h3]; by_cases h4 : t ≤ r0 - 6 + dE; · rw [if_pos h4]; simp
  rw [if_neg h4]; by_cases h5 : t = r0 - 5 + dE; · rw [if_pos h5]; simp
  rw [if_neg h5]; by_cases h6 : t ≤ r0 - 5 + dE + d1; · rw [if_pos h6]; simp
  rw [if_neg h6]; by_cases h7 : t ≤ r0 - 5 + dE + d1 + d2; · rw [if_pos h7]; simp
  rw [if_neg h7]; simp

theorem releaseP_pop_le (s : ℕ) (probe in0 in1 in2 : Job) (r0 d0 d1 d2 : ℕ)
    (sel : Option (Fin 3)) (t : ℕ) :
    qPop (releasePState s probe in0 in1 in2 r0 d0 d1 d2 sel t) ≤ 4 := by
  match sel with
  | none =>
    unfold releasePState relPNone qPop
    by_cases h1 : t = r0; · rw [if_pos h1]; simp
    rw [if_neg h1]; by_cases h2 : r0 + 4 < t ∧ t ≤ r0 + 4 + d0; · rw [if_pos h2]; simp
    rw [if_neg h2]; by_cases h3 : r0 + 4 + d0 < t ∧ t ≤ r0 + 4 + d0 + d1; · rw [if_pos h3]; simp
    rw [if_neg h3]; by_cases h4 : r0 + 4 + d0 + d1 < t ∧ t ≤ r0 + 4 + d0 + d1 + d2; · rw [if_pos h4]; simp
    rw [if_neg h4]; simp
  | some ⟨0, _⟩ => exact relPOne_pop s probe in0 in1 in2 r0 d0 d1 d2 t
  | some ⟨1, _⟩ => exact relPOne_pop s probe in1 in0 in2 r0 d1 d0 d2 t
  | some ⟨2, _⟩ => exact relPOne_pop s probe in2 in0 in1 r0 d2 d0 d1 t

/-! ### 5. Fast `decide +kernel` controls under both event rules -/

private def gadgetNet : Network :=
  (10,
    [(0, 1), (0, 15), (0, 15), (1, 1), (1, 12), (1, 14), (1, 16), (2, 1)],
    [])

-- Binary NOR truth table under both event rules: probe emits `[7]` at `a + 6` iff `!(b0 || b1)`.
example (o : EventOrder) (b0 b1 : Bool) :
    completed 0 (feed gadgetNet 0 o (gate2Tape 10 [0, 7] [1] [2] b0 b1) ([], [])
      (if b0 || b1 then 26 else 16)).2 = some [7] ∧
    feed gadgetNet 0 o (gate2Tape 10 [0, 7] [1] [2] b0 b1) ([], []) 51 = ([], []) := by
  cases o <;> cases b0 <;> cases b1 <;> decide +kernel

-- Unary NOT/copy absent-input control (Frame 0 empty-start semantics).
example (o : EventOrder) :
    completed 0 (feed gadgetNet 0 o (gate1Tape 10 [0, 7] [1, 7] false true) ([], []) 16).2 =
      some [7] ∧
    completed 0 (feed gadgetNet 0 o (gate1Tape 10 [0, 7] [1, 7] true false) ([], []) 16).2 =
      some [7] ∧
    completed 0 (feed gadgetNet 0 o (gate1Tape 10 [0, 7] [1, 7] true true) ([], []) 26).2 =
      some [7] ∧
    completed 0 (feed gadgetNet 0 o (gate1Tape 10 [0, 7] [1, 7] true true) ([], []) 25).2 =
      some [7] := by
  cases o <;> decide +kernel

-- 3-indicator `P` offset selector under both event rules across all 4 selections.
example (o : EventOrder) :
    completed 1 (feed gadgetNet 1 o (releasePTape 20 [3, 7] [4] [5] [6] none) ([], []) 20).2 =
      some [7] ∧
    completed 1 (feed gadgetNet 1 o (releasePTape 20 [3, 7] [4] [5] [6] (some 0)) ([], []) 27).2 =
      some [7] ∧
    completed 1 (feed gadgetNet 1 o (releasePTape 20 [3, 7] [4] [5] [6] (some 1)) ([], []) 29).2 =
      some [7] ∧
    completed 1 (feed gadgetNet 1 o (releasePTape 20 [3, 7] [4] [5] [6] (some 2)) ([], []) 31).2 =
      some [7] ∧
    feed gadgetNet 1 o (releasePTape 20 [3, 7] [4] [5] [6] none) ([], []) 67 = ([], []) ∧
    feed gadgetNet 1 o (releasePTape 20 [3, 7] [4] [5] [6] (some 2)) ([], []) 67 = ([], []) := by
  cases o <;> decide +kernel

#print axioms single_feed
#print axioms gate1_feed
#print axioms gate1_completed
#print axioms gate2_feed
#print axioms gate2_completed
#print axioms releaseP_feed
#print axioms releaseP_completed

end QueueLocal
