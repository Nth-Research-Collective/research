import SixCompile

namespace SixCouple

open SixUpdates

def weight (z : ℤ) : ℚ := (2 : ℚ) ^ (-z)

@[simp] theorem weight_zero : weight 0 = 1 := by norm_num [weight]

theorem weight_pos (z : ℤ) : 0 < weight z := zpow_pos (by norm_num) _

theorem weight_antitone : Antitone weight := by
  intro a b h
  unfold weight
  exact zpow_le_zpow_right₀ (by norm_num) (neg_le_neg h)

theorem weight_add (a b : ℤ) : weight (a + b) = weight a * weight b := by
  rw [weight, neg_add, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0)]
  rfl

def Within (t : ℕ) (z : ℤ) (q : ℚ) : Prop :=
  weight z ≤ q ∧ q ≤ (t : ℚ) * weight z

theorem Within.weaken {t t' : ℕ} {z : ℤ} {q : ℚ} (h : Within t z q) (ht : t ≤ t') :
    Within t' z q :=
  ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (weight_pos _).le)⟩

private theorem within_shift {t z q} (h : Within t z q) (b : ℤ) :
    Within t (z + b) (q * weight b) := by
  unfold Within
  rw [weight_add, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right h.1 (weight_pos _).le,
    mul_le_mul_of_nonneg_right h.2 (weight_pos _).le⟩

private theorem within_merge {s t x y u v} (hx : Within s x u) (hy : Within t y v) :
    Within (s + t) (min x y) (u + v) := by
  have hu : 0 ≤ u := (weight_pos _).le.trans hx.1
  have hv : 0 ≤ v := (weight_pos _).le.trans hy.1
  constructor
  · by_cases h : x ≤ y
    · rw [min_eq_left h]; linarith [hx.1]
    · rw [min_eq_right (le_of_not_ge h)]; linarith [hy.1]
  · push_cast
    rw [add_mul]
    exact add_le_add
      (hx.2.trans (mul_le_mul_of_nonneg_left (weight_antitone (min_le_left _ _)) (by positivity)))
      (hy.2.trans (mul_le_mul_of_nonneg_left (weight_antitone (min_le_right _ _)) (by positivity)))

def terms (m : Reg → ℕ) : Assignment → ℕ
  | .reset => 1
  | .shift i _ => m i
  | .merge i _ j _ => m i + m j

theorem assignment (m : Reg → ℕ) (v : Store) (q : Reg → ℚ)
    (h : ∀ i, Within (m i) (v i) (q i)) (a : Assignment) :
    Within (terms m a) (a.int v) (a.rat q) := by
  cases a with
  | reset => simp [terms, Assignment.int, Assignment.rat, Within]
  | shift i b => exact within_shift (h i) b
  | merge i b j c => exact within_merge (within_shift (h i) b) (within_shift (h j) c)

def cap (g s : ℕ) (i : Reg) : ℕ :=
  if i = score then s + 1 else if i = group true ∨ i = group false then g + 1 else 1

def commitCount : Action → ℕ
  | .commit .. => 1
  | _ => 0

def endCount : Action → ℕ
  | .endTrial => 1
  | _ => 0

theorem action_cap (g s : ℕ) (a : Action) (i : Reg) :
    terms (cap g s) (a.plan i) ≤ cap (g + commitCount a) (s + endCount a) i := by
  cases a with
  | commit j p active =>
    cases j <;> cases p <;> cases active <;> fin_cases i <;>
      simp [terms, cap, commitCount, endCount, Action.plan, x, scratch, group, score]
  | _ => fin_cases i <;>
      simp [terms, cap, commitCount, endCount, Action.plan, x, scratch, group, score]

def Coupled (g s : ℕ) (v : Store) (q : Reg → ℚ) : Prop :=
  ∀ i, Within (cap g s i) (v i) (q i)

theorem Coupled.action {g s v q} (h : Coupled g s v q) (a : Action) :
    Coupled (g + commitCount a) (s + endCount a) (stepInt v a) (stepRat q a) := by
  intro i
  exact (assignment _ _ _ h (a.plan i)).weaken (action_cap g s a i)

def count (f : Action → ℕ) (xs : List Action) : ℕ := (xs.map f).sum

@[simp] theorem count_append (f : Action → ℕ) (a b : List Action) :
    count f (a ++ b) = count f a + count f b := by simp [count]

theorem Coupled.fold {g s v q} (h : Coupled g s v q) (xs : List Action) :
    Coupled (g + count commitCount xs) (s + count endCount xs)
      (xs.foldl stepInt v) (xs.foldl stepRat q) := by
  induction xs generalizing g s v q with
  | nil => simpa [count] using h
  | cons a as ih => simpa [count, Nat.add_assoc] using ih (h.action a)

theorem origin : Coupled 0 0 (fun _ => 0) (fun _ => 1) := by
  intro i
  simp [Within, cap]

theorem bit_coupled (D : BinaryCRA.OpDFA) (bits : List Bool) :
    let (p, v) := SixBits.evalBits D stepInt (SixBits.start D, fun _ => 0) bits
    let (q, w) := SixBits.evalBits D stepRat (SixBits.start D, fun _ => 1) bits
    p = q ∧ ∃ g s, Coupled g s v w := by
  have h (p : SixBits.Config D.size) (v : Store) (w : Reg → ℚ) (g s : ℕ)
      (h : Coupled g s v w) :
      let (p', v') := SixBits.evalBits D stepInt (p, v) bits
      let (q', w') := SixBits.evalBits D stepRat (p, w) bits
      p' = q' ∧ ∃ g' s', Coupled g' s' v' w' := by
    induction bits generalizing p v w g s with
    | nil => exact ⟨rfl, g, s, h⟩
    | cons b bs ih =>
      rw [SixBits.evalBits_cons, SixBits.evalBits_cons]
      cases SixBits.consume D p b with
      | mk q a => exact ih q _ _ _ _ (h.action a)
  exact h _ _ _ 0 0 origin

def outputInt (v : Store) : SixTable.Output → ℤ
  | .preScale => v (group true)
  | .zero => v scratch
  | .final false => min (v (group true)) (v score)
  | .final true => min (min (v (group true)) (v (group false))) (v score)

theorem output_int (v : Store) (o : SixTable.Output) :
    Challenge.evalExpr (fun i => (v i : Challenge.Value)) o.expr = (outputInt v o : Challenge.Value) := by
  cases o with
  | final b =>
    cases b <;> simp [outputInt, SixTable.Output.expr, finalOutput, Challenge.evalExpr, min_assoc]
  | _ => simp [outputInt, SixTable.Output.expr, preOutput, zeroOutput, Challenge.evalExpr]

theorem output_rat (v : Reg → ℚ) (a : Bool) :
    SixChallenge.evalRat v (finalOutput a) =
      v (group true) + (if a then v (group false) else 0) + v score := by
  cases a <;> simp [finalOutput, SixChallenge.evalRat]

theorem weight_min (x y : ℤ) : weight (min x y) = max (weight x) (weight y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_left (weight_antitone h)]
  · rw [min_eq_right h, max_eq_right (weight_antitone h)]

theorem output_lower {g s v q} (h : Coupled g s v q) (o : SixTable.Output) :
    weight (outputInt v o) ≤ SixChallenge.evalRat q o.expr := by
  have nonneg (i : Reg) : 0 ≤ q i := (weight_pos _).le.trans (h i).1
  cases o with
  | preScale => simpa [outputInt, SixTable.Output.expr, preOutput, SixChallenge.evalRat] using (h (group true)).1
  | zero => simpa [outputInt, SixTable.Output.expr, zeroOutput, SixChallenge.evalRat] using (h scratch).1
  | final a =>
    rw [SixTable.Output.expr, output_rat]
    cases a <;> simp only [outputInt, weight_min, max_le_iff, Bool.false_eq_true, ite_false, ite_true, add_zero]
    · exact ⟨(h _).1.trans (le_add_of_nonneg_right (nonneg _)),
        (h _).1.trans (le_add_of_nonneg_left (nonneg _))⟩
    · exact ⟨⟨(h _).1.trans (by linarith [nonneg (group false), nonneg score]),
        (h _).1.trans (by linarith [nonneg (group true), nonneg score])⟩,
        (h _).1.trans (by linarith [nonneg (group true), nonneg (group false)])⟩

theorem final_upper {g s v q} (h : Coupled g s v q) (a : Bool) {c n : ℤ}
    (hg : ∀ b : Bool, b || a → c ≤ v (group b)) (hs : n ≤ v score) :
    SixChallenge.evalRat q (finalOutput a) ≤
      2 * ((g : ℚ) + 1) * weight c + ((s : ℚ) + 1) * weight n := by
  have group_le (b : Bool) (hb : b || a) : q (group b) ≤ ((g : ℚ) + 1) * weight c := by
    have he : cap g s (group b) = g + 1 := by cases b <;> simp [cap, group, score]
    have hr := (h (group b)).2
    rw [he] at hr
    push_cast at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (weight_antitone (hg b hb)) (by positivity))
  have score_le : q score ≤ ((s : ℚ) + 1) * weight n := by
    have hr := (h score).2
    simp only [cap, ite_true, Nat.cast_add, Nat.cast_one] at hr
    exact hr.trans (mul_le_mul_of_nonneg_left (weight_antitone hs) (by positivity))
  have hplus := group_le true (by simp)
  rw [output_rat, mul_assoc]
  cases a with
  | false =>
    simp only [Bool.false_eq_true, ite_false, add_zero]
    linarith [mul_nonneg (show 0 ≤ (g : ℚ) + 1 by positivity) (weight_pos c).le]
  | true =>
    have hm := group_le false (by decide)
    simp only [ite_true]
    linarith

theorem weight_le_of_cost_le (D : BinaryCRA.OpDFA) (z : ℕ) (w : List Bool) {B : ℤ}
    (h : Challenge.cost (SixCompile.compile D z) w ≤ (B : Challenge.Value)) :
    weight B ≤ SixChallenge.costRat (SixCompile.compile D z) w := by
  let E := RegexDFA.prefixDFA D (2 ^ z) (Nat.two_pow_pos z)
  rw [SixCompile.compile_eq, SixRows.cost_int] at h
  rw [SixCompile.compile_eq, SixRows.cost_rat]
  have hc := bit_coupled E w
  change (let (p, v) := SixBits.evalBits E stepInt (SixBits.start E, fun _ => 0) w
          let (q, r) := SixBits.evalBits E stepRat (SixBits.start E, fun _ => 1) w
          p = q ∧ ∃ g s, Coupled g s v r) at hc
  cases hi : SixBits.evalBits E stepInt (SixBits.start E, fun _ => 0) w with
  | mk p v =>
    cases hr : SixBits.evalBits E stepRat (SixBits.start E, fun _ => 1) w with
    | mk q r =>
      change (let (i, a) := SixBits.evalBits E stepInt (SixBits.start E, fun _ => 0) w
          Challenge.evalExpr (fun j => (a j : Challenge.Value)) (SixBits.out i).expr) ≤ _ at h
      rw [hi] at h
      change Challenge.evalExpr (fun i => (v i : Challenge.Value)) (SixBits.out p).expr ≤ _ at h
      rw [output_int] at h
      rw [hi, hr] at hc
      obtain ⟨rfl, g, s, hs⟩ := hc
      apply (weight_antitone (a := outputInt v (SixBits.out p)) ?_).trans (output_lower hs _)
      exact WithTop.coe_le_coe.mp h

theorem isolated_of_bounded (D : BinaryCRA.OpDFA) (z : ℕ)
    (h : Challenge.Bounded (SixCompile.compile D z)) : SixChallenge.Isolated (SixCompile.compile D z) := by
  obtain ⟨B, hB⟩ := h
  exact ⟨weight B, weight_pos _, fun w => weight_le_of_cost_le D z w (hB w).le⟩

/-- The first minus commit replaces the inactive group. The next one can
    add a second term. The two counter fields remain single terms. -/
theorem count_controls :
    terms (cap 0 0) ((Action.commit false false false).plan (group false)) = 1 ∧
    terms (cap 0 0) ((Action.commit false false true).plan (group false)) = 2 ∧
    terms (cap 5 7) ((Action.endTrial).plan score) = 9 ∧
    terms (cap 5 7) ((Action.commit true true true).plan (x true)) = 1 := by decide

end SixCouple

#print axioms SixCouple.action_cap
#print axioms SixCouple.Coupled.fold
#print axioms SixCouple.bit_coupled
#print axioms SixCouple.isolated_of_bounded
#print axioms SixCouple.final_upper
#print axioms SixCouple.count_controls
