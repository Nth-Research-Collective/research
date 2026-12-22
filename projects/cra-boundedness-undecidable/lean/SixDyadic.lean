import SixRatHard

namespace SixDyadic

open Challenge

abbrev Config := ℕ × ℕ × List ℕ

def coef (c : ℤ) : ℕ := if c = -1 then 4 else if c = 0 then 2 else 1

def num {r : ℕ} (d : ℕ) (v : List ℕ) : Expr r → ℕ
  | .inl _ => 2 * d
  | .inr ts => ts.foldl (fun a (i, c) => a + v.getD i.val 0 * coef c) 0

def step {r : ℕ} (A : Code r) (p : Config) (b : Bool) : Config :=
  match A[p.1]? with
  | none => p
  | some row =>
    let e := bif b then row.2.1 else row.1
    (e.1, 2 * p.2.1, e.2.map (num p.2.1 p.2.2))

def init (r : ℕ) : Config := (0, 1, List.replicate r 1)

def finish {r : ℕ} (A : Code r) (p : Config) : ℕ × ℕ :=
  match A[p.1]? with
  | none => (1, 0)
  | some row => (2 * p.2.1, num p.2.1 p.2.2 row.2.2)

/-- The pair stores the positive denominator first and the numerator second. -/
def cost {r : ℕ} (A : Code r) (w : List Bool) : ℕ × ℕ :=
  finish A (w.foldl (step A) (init r))

private def lift {r : ℕ} (p : Config) : ℕ × (Fin r → ℚ) :=
  (p.1, fun i => (p.2.2.getD i.val 0 : ℚ) / (p.2.1 : ℚ))

private theorem coef_sound (c : ℤ) (h : -1 ≤ c ∧ c ≤ 1) :
    (coef c : ℚ) = 2 * (2 : ℚ) ^ (-c) := by
  obtain ⟨hl, hu⟩ := h
  interval_cases c <;> norm_num [coef]

private theorem fold_sound {r : ℕ} (d : ℕ) (v : List ℕ) (ts : List (Fin r × ℤ))
    (hd : 0 < d) (ht : ∀ t ∈ ts, -1 ≤ t.2 ∧ t.2 ≤ 1) (n : ℕ) :
    ((ts.foldl (fun a (i, c) => a + v.getD i.val 0 * coef c) n : ℕ) : ℚ) / (2 * (d : ℚ)) =
    ts.foldl (fun a (i, c) => a + ((v.getD i.val 0 : ℚ) / (d : ℚ)) * (2 : ℚ) ^ (-c))
      ((n : ℚ) / (2 * (d : ℚ))) := by
  induction ts generalizing n with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨i, c⟩ := t
    simp only [List.foldl_cons]
    rw [ih (fun t hm => ht t (List.mem_cons_of_mem _ hm))]
    congr 1
    push_cast
    rw [coef_sound c (ht (i, c) (by simp))]
    have h : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    field_simp

theorem num_sound {r : ℕ} (d : ℕ) (v : List ℕ) (e : Expr r) (hd : 0 < d)
    (he : unitUpdate e = true) :
    (num d v e : ℚ) / (2 * (d : ℚ)) =
      SixChallenge.evalRat (fun i => (v.getD i.val 0 : ℚ) / (d : ℚ)) e := by
  cases e with
  | inl c =>
    have hz : c = 0 := by simpa [unitUpdate] using he
    subst c
    have h : (d : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
    push_cast [num, SixChallenge.evalRat]
    field_simp
  | inr ts =>
    have h : ∀ t ∈ ts, -1 ≤ t.2 ∧ t.2 ≤ 1 := by
      intro t ht
      have hh := (Bool.and_eq_true_iff.mp he).2
      simpa using List.all_eq_true.mp hh t ht
    simpa [num, SixChallenge.evalRat] using fold_sound d v ts hd h 0

private theorem admissible_row {r : ℕ} {A : Code r} {j : ℕ} {row : Row r}
    (ha : Admissible A) (hr : A[j]? = some row) :
    edgeOK A.length row.1 = true ∧ edgeOK A.length row.2.1 = true ∧ unitOutput row.2.2 = true := by
  have h := List.all_eq_true.mp ((Bool.and_eq_true_iff.mp ha).2) row (List.mem_of_getElem? hr)
  simpa [Bool.and_eq_true, and_assoc] using h

private theorem step_pos {r : ℕ} (A : Code r) (p : Config) (b : Bool) (h : 0 < p.2.1) :
    0 < (step A p b).2.1 := by
  unfold step
  split
  · exact h
  · dsimp only
    omega

theorem step_sound {r : ℕ} (A : Code r) (ha : Admissible A) (p : Config) (b : Bool)
    (hd : 0 < p.2.1) : lift (r := r) (step A p b) = SixChallenge.stepRat A (lift p) b := by
  unfold step lift SixChallenge.stepRat
  cases hrow : A[p.1]? with
  | none => rfl
  | some row =>
    obtain ⟨hl, hr, _⟩ := admissible_row ha hrow
    let edge := bif b then row.2.1 else row.1
    have he : edgeOK A.length edge = true := by cases b <;> assumption
    change (_, _) = (_, _)
    have he' : (if b then row.2.1 else row.1) = edge := by cases b <;> rfl
    rw [he']
    congr 1
    funext i
    change (((edge.2.map (num p.2.1 p.2.2)).getD i.val 0 : ℕ) : ℚ) / (↑(2 * p.2.1) : ℚ) = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    push_cast
    cases h : edge.2[i.val]? with
    | none => simp
    | some e =>
      have he' : unitUpdate e = true := by
        have he₁ := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp he).1).2
        exact List.all_eq_true.mp he₁ e (List.mem_of_getElem? h)
      simpa using num_sound p.2.1 p.2.2 e hd he'

private theorem fold_step {r : ℕ} (A : Code r) (ha : Admissible A) (w : List Bool) (p : Config)
    (hd : 0 < p.2.1) :
    let q := w.foldl (step A) p
    lift (r := r) q = w.foldl (SixChallenge.stepRat A) (lift p) ∧ 0 < q.2.1 := by
  induction w generalizing p with
  | nil => exact ⟨rfl, hd⟩
  | cons b bs ih =>
    simpa only [List.foldl_cons, step_sound A ha p b hd] using ih (step A p b) (step_pos A p b hd)

theorem cost_sound {r : ℕ} (A : Code r) (ha : Admissible A) (w : List Bool) :
    (0 < (cost A w).1) ∧ ((cost A w).2 : ℚ) / ((cost A w).1 : ℚ) = SixChallenge.costRat A w := by
  have hinit : lift (r := r) (init r) = (0, fun _ => 1) := by
    apply Prod.ext
    · rfl
    · funext i
      simp [lift, init, List.getD_eq_getElem?_getD]
  obtain ⟨hs, hp⟩ := fold_step A ha w (init r) (show 0 < 1 by decide)
  rw [hinit] at hs
  unfold cost SixChallenge.costRat
  rw [← hs]
  let q := w.foldl (step A) (init r)
  change 0 < (finish A q).1 ∧ ((finish A q).2 : ℚ) / ((finish A q).1 : ℚ) =
    (A[q.1]?).elim 0 (fun row => SixChallenge.evalRat (lift q).2 row.2.2)
  unfold finish
  cases hrow : A[q.1]? with
  | none => simp
  | some row =>
    have ho := (admissible_row ha hrow).2.2
    have he : unitUpdate row.2.2 = true := by
      revert ho
      cases row.2.2 with
      | inl c => simp [unitOutput]
      | inr ts => exact fun h => (Bool.and_eq_true_iff.mp h).1
    refine ⟨by change 0 < 2 * q.2.1; exact Nat.mul_pos (by decide) hp, ?_⟩
    simpa [lift] using num_sound q.2.1 q.2.2 row.2.2 hp he

end SixDyadic

#print axioms SixDyadic.cost_sound
