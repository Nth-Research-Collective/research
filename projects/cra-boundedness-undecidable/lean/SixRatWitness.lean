import SixAmplify
import SixCouple

namespace SixRatWitness

open SixUpdates SixBlocks SixGroups SixTrials SixForward SixAmplify
open SixCouple (count commitCount endCount weight)

theorem count_repeat_zero (f : Action → ℕ) (xs : List Action) (h : count f xs = 0) (n : ℕ) :
    count f (repeatActions n xs) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change count f (xs ++ repeatActions n xs) = 0
    rw [SixCouple.count_append, h, ih]

private theorem count_block (b : Block) (a : Bool) :
    count commitCount (b.actions a) = 1 ∧ count endCount (b.actions a) = 0 := by
  cases b with
  | mk c y s =>
    cases c <;> simp [Block.actions, Change.actions, Change.beforeCommit,
      Change.openAct, Change.j, Change.plus, count, commitCount, endCount, repeatActions]

def blocks : List Event → ℕ
  | [] => 0
  | .block _ :: es => 1 + blocks es
  | _ :: es => blocks es

def ends : List Event → ℕ
  | [] => 0
  | .endTrial :: es => 1 + ends es
  | _ :: es => ends es

@[simp] theorem blocks_append (xs ys : List Event) : blocks (xs ++ ys) = blocks xs + blocks ys := by
  induction xs with
  | nil => simp [blocks]
  | cons x xs ih => cases x <;> simp [blocks, ih, Nat.add_assoc]

@[simp] theorem ends_append (xs ys : List Event) : ends (xs ++ ys) = ends xs + ends ys := by
  induction xs with
  | nil => simp [ends]
  | cons x xs ih => cases x <;> simp [ends, ih, Nat.add_assoc]

theorem tape_counts (es : List Event) (a : Bool) :
    count commitCount (tape es a) = blocks es ∧ count endCount (tape es a) = ends es := by
  induction es generalizing a with
  | nil => exact ⟨rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨h₁, h₂⟩ := ih (e.next a)
    simp only [tape, SixCouple.count_append, h₁, h₂]
    cases e with
    | block b => simp [Event.actions, blocks, ends, (count_block b a).1, (count_block b a).2]
    | _ => simp [Event.actions, blocks, ends, count, commitCount, endCount]

private theorem body_count (bs : List Body) : blocks (bs.map Body.event) ≤ bs.length ∧ ends (bs.map Body.event) = 0 := by
  induction bs with
  | nil => decide
  | cons b bs ih => cases b <;> simp [Body.event, blocks, ends, ih.2] <;> omega

private theorem body_length (U : ℕ) (s : ℕ → ℕ) (o : ℕ) (f : Cfg) (w : List (Counter.Op Bool)) :
    (bodyOf U s o f w).length = w.length := by
  induction w generalizing f with
  | nil => rfl
  | cons op w ih => simp [bodyOf, ih]

private theorem drain_count (ps : List (ℕ × ℕ)) :
    blocks (ps.map fun p => .block (drainBlock p)) = ps.length ∧
    ends (ps.map fun p => .block (drainBlock p)) = 0 := by
  induction ps with
  | nil => exact ⟨rfl, rfl⟩
  | cons p ps ih => simp [blocks, ends, ih.1, ih.2, Nat.add_comm]

theorem trial_counts (U : ℕ) (s : ℕ → ℕ) (o : ℕ) (w : List (Counter.Op Bool)) (m : ℕ) :
    let t := trialOf U s o w m
    blocks t.events ≤ m + w.length ∧ ends t.events = 1 := by
  let bs := bodyOf U s (o + m) zeroCfg w
  let ds := drainOf U s o m
  have h1 := body_count bs
  have h2 := drain_count ds
  have hbs : bs.length = w.length := body_length ..
  have hds : ds.length = m := drain_length ..
  change blocks ((bs.map Body.event ++ [.startDrain] ++
    ((ds.map fun p => .block (drainBlock p)) ++ [.test false])) ++ [.endTrial]) ≤ m + w.length ∧
    ends ((bs.map Body.event ++ [.startDrain] ++
    ((ds.map fun p => .block (drainBlock p)) ++ [.test false])) ++ [.endTrial]) = 1
  simp [blocks, ends, h2.1, h2.2, h1.2, hds]
  omega

theorem run_counts (U c : ℕ) (w : List (Counter.Op Bool)) (m n : ℕ) (a : Bool) :
    let es := allEvents (trials U c w m n)
    let xs := tape es a ++ repeatActions U [.scale (activeAfter es a)]
    count commitCount xs ≤ n * (m + w.length) ∧ count endCount xs = n := by
  have h : blocks (allEvents (trials U c w m n)) ≤ n * (m + w.length) ∧ ends (allEvents (trials U c w m n)) = n := by
    induction n with
    | zero => simp [trials, allEvents, blocks, ends]
    | succ n ih =>
      let t := trialOf U (payment c) (n * (m + w.length)) w m
      obtain ⟨hb, he⟩ := trial_counts U (payment c) (n * (m + w.length)) w m
      change blocks t.events ≤ _ at hb
      change ends t.events = _ at he
      change blocks (t.events ++ allEvents (trials U c w m n)) ≤ _ ∧
        ends (t.events ++ allEvents (trials U c w m n)) = _
      simp only [blocks_append, ends_append, he, Nat.succ_mul]
      exact ⟨by omega, by omega⟩
  have hc := tape_counts (allEvents (trials U c w m n)) a
  let act := Action.scale (activeAfter (allEvents (trials U c w m n)) a)
  have gc := count_repeat_zero commitCount [act] (by rfl) U
  have sc := count_repeat_zero endCount [act] (by rfl) U
  change count commitCount (tape (allEvents (trials U c w m n)) a ++ repeatActions U [act]) ≤ _ ∧
    count endCount (tape (allEvents (trials U c w m n)) a ++ repeatActions U [act]) = _
  simpa only [SixCouple.count_append, hc.1, hc.2, gc, sc, Nat.add_zero] using h

theorem stay_rat (v : Reg → ℚ) : stepRat v .stay = v := by
  funext i
  simp [stepRat, Action.plan, Assignment.rat]

/-- The groups pay for the number of blocks. The score pays only for the
    number of completed trials, independent of their lengths. -/
theorem witness_bound (D : BinaryCRA.OpDFA) (c m n : ℕ) (hc : 0 < c) (hn : n ≤ m)
    (w : List (Counter.Op Bool)) (hD : D.accepts w)
    (hw : Counter.run w zeroCfg = some (Counter.pairStore m 0)) :
    let N := n * (m + w.length)
    let U := c + 2 * potential c N
    let bits := witness U (trials U c w m n)
    let (q, v) := SixBits.evalBits D stepRat (SixBits.start D, fun _ => 1) bits
    SixChallenge.evalRat v (SixBits.out q).expr ≤
      2 * ((N : ℚ) + 1) * weight c + ((n : ℚ) + 1) * weight n := by
  let N := n * (m + w.length)
  let U := c + 2 * potential c N
  let es := allEvents (trials U c w m n)
  let a := activeAfter es false
  let ts := tape es false
  let ss := repeatActions U [Action.scale a]
  let v := run origin ts
  have hx : SixForward.Exact U false zeroCfg es false zeroCfg :=
    (repeats_forward D U c w m n hD hw false).2
  have hb : Within c N es := repeats_within U c w m n
  have hpay : Funded (c - 1 + 1) es := by simpa [Nat.sub_add_cancel hc] using hb.2
  have hi : SixChecked.aligned false (scaled U zeroCfg) origin := by simp [SixChecked.aligned, origin, scaled, zeroCfg]
  have hcheck := Exact.checks hx hpay origin false hi
  have hK : ((c - 1 : ℕ) : ℤ) = (c : ℤ) - 1 := by omega
  rw [hK] at hcheck
  have hGood : Good U ((c : ℤ) - 1) v a := by
    apply (good_origin_iff es U _).2
    refine ⟨?_, hcheck⟩
    rw [← SixChecked.budget_eq]
    have hz : (SixChecked.budget es : ℤ) ≤ (potential c N : ℤ) := by exact_mod_cast hb.1
    push_cast [U]
    omega
  have hg (b : Bool) (he : b || a) : (c : ℤ) ≤ run v ss (group b) := by
    rw [show ss = repeatActions U [.scale a] from rfl, scale_group U v a b he]
    cases b with
    | false =>
      have ha : a = true := by simpa using he
      have hh := hGood.2 ha
      simp only [SixTrialSound.delta, Bool.false_eq_true, ite_false, mul_neg, mul_one]
      omega
    | true =>
      have hh := hGood.1
      simp only [SixTrialSound.delta, ite_true, mul_one]
      omega
  have hs : (n : ℤ) ≤ run v ss score := by
    rw [show ss = repeatActions U [.scale a] from rfl, scale_score]
    have h := repeats_score D U c w m n hD hw false origin
    have hn' : (n : ℤ) ≤ (m : ℤ) := by exact_mod_cast hn
    simpa [origin, min_eq_left hn'] using h
  have hcounts : count commitCount (ts ++ ss) ≤ N ∧ count endCount (ts ++ ss) = n :=
    run_counts U c w m n false
  have hrel := SixCouple.origin.fold (ts ++ ss)
  simp only [Nat.zero_add, List.foldl_append, hcounts.2] at hrel
  have ht := SixCouple.final_upper hrel a hg hs
  have hcast : (count commitCount (ts ++ ss) : ℚ) ≤ N := by exact_mod_cast hcounts.1
  dsimp only
  rw [witness_eval D stepRat stay_rat (fun _ => 1) U c w m n hD hw]
  change SixChallenge.evalRat (ss.foldl stepRat (ts.foldl stepRat (fun _ => 1))) (finalOutput a) ≤ _
  apply ht.trans
  have hgrp := mul_le_mul_of_nonneg_right hcast (show 0 ≤ 2 * weight c by
    exact mul_nonneg (by norm_num) (SixCouple.weight_pos _).le)
  linarith only [hgrp]

theorem pow_mul_weight (n : ℕ) : (2 : ℚ) ^ n * weight (n : ℤ) = 1 := by
  have h := SixCouple.weight_add (-(n : ℤ)) (n : ℤ)
  simpa only [weight, neg_neg, neg_add_cancel, neg_zero, zpow_zero, zpow_natCast] using h.symm

private theorem succ_le_pow (n : ℕ) : n + 1 ≤ (2 : ℕ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [pow_succ]; omega

theorem cancel_block_count (N n : ℕ) :
    2 * ((N : ℚ) + 1) * weight (↑(N + n) : ℤ) + ((n : ℚ) + 1) * weight n ≤
      ((n : ℚ) + 3) * weight n := by
  have ha : (N : ℚ) + 1 ≤ (2 : ℚ) ^ N := by exact_mod_cast succ_le_pow N
  have hb := mul_le_mul_of_nonneg_right ha (SixCouple.weight_pos (N : ℤ)).le
  rw [pow_mul_weight] at hb
  push_cast
  rw [SixCouple.weight_add]
  have hd := mul_le_mul_of_nonneg_right hb (SixCouple.weight_pos (n : ℤ)).le
  linarith [show 2 * ((N : ℚ) + 1) * (weight N * weight n) =
      2 * (((N : ℚ) + 1) * weight N * weight n) by ring]

theorem beats_weight (r : ℕ) : ((2 * (r : ℚ) + 4) + 3) * weight (2 * (r : ℤ) + 4) < weight r := by
  have hb (i : ℕ) : 2 * i + 7 ≤ 2 ^ (i + 3) := by
    induction i with
    | zero => decide
    | succ i ih =>
      rw [show i + 1 + 3 = (i + 3) + 1 by omega, pow_succ]
      omega
  have hcast : 2 * (r : ℚ) + 7 ≤ (2 : ℚ) ^ (r + 3) := by exact_mod_cast hb r
  have hsplit : (2 * (r : ℤ) + 4) = (↑(r + 3) : ℤ) + (↑(r + 1) : ℤ) := by push_cast; ring
  have h := mul_le_mul_of_nonneg_right hcast (SixCouple.weight_pos (↑(r + 3) : ℤ)).le
  rw [pow_mul_weight] at h
  calc
    _ = (2 * (r : ℚ) + 7) * weight (↑(r + 3) : ℤ) * weight (↑(r + 1) : ℤ) := by
      rw [hsplit, SixCouple.weight_add]; ring
    _ ≤ weight (↑(r + 1) : ℤ) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right h (SixCouple.weight_pos _).le
    _ < weight r := by
      unfold weight
      exact zpow_lt_zpow_right₀ (by norm_num) (by omega)

theorem below (D : BinaryCRA.OpDFA) (m r : ℕ) (hm : 2 * r + 4 ≤ m)
    (hl : SixTrials.LegalLength (SixParse.language D) m) :
    ∃ bits : List Bool,
      let (q, v) := SixBits.evalBits D stepRat (SixBits.start D, fun _ => 1) bits
      SixChallenge.evalRat v (SixBits.out q).expr < weight r := by
  obtain ⟨w, hD, hw⟩ := legal_body D hl
  let n := 2 * r + 4
  let N := n * (m + w.length)
  let c := N + n
  let U := c + 2 * potential c N
  refine ⟨witness U (trials U c w m n), ?_⟩
  have h := witness_bound D c m n (by dsimp [c, n]; omega) hm w hD hw
  apply (h.trans (cancel_block_count N n)).trans_lt
  push_cast [n]
  exact beats_weight r

end SixRatWitness

#print axioms SixRatWitness.run_counts
#print axioms SixRatWitness.witness_bound
#print axioms SixRatWitness.below
