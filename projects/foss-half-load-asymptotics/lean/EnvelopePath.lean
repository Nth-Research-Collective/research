import EnvelopeIntervals

namespace FossHalfLoad

/-- Workloads before arrival `n` in forward time, starting at arrival zero. -/
def runFrom {R : Type*} [LinearOrder R] [Sub R] [Add R] [Zero R]
    (A B : ℕ → R) (w : List R) : ℕ → List R
  | 0 => w
  | n + 1 => queueStep (B n) (A n) (runFrom A B w n)

private theorem step_origin (a b x : ℝ) (w : List ℝ) (hx : x ∈ queueStep b a w) :
    x = max 0 (w.headD 0 + b - a) ∨ ∃ y ∈ w, x = max 0 (y - a) := by
  cases w with
  | nil => simp [queueStep] at hx
  | cons u w =>
    change x ∈ (((u + b) :: w).map (fun y => max 0 (y - a))).insertionSort (· ≤ ·) at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ((List.perm_insertionSort (· ≤ ·) _).mem_iff.mp hx)
    rcases List.mem_cons.mp hy with rfl | hy
    · exact Or.inl rfl
    · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, rfl⟩

private theorem residual_add (u a : ℝ) (ha : 0 ≤ a) :
    max 0 (max 0 u - a) = max 0 (u - a) := by
  by_cases hu : u ≤ 0
  · rw [max_eq_left hu, max_eq_left (by linarith : 0 - a ≤ 0),
      max_eq_left (by linarith : u - a ≤ 0)]
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hu))]

/-- Sorting preserves the possible sources of every coordinate. A source is
    either initial work or the completion of a service at an earlier arrival.
    The elapsed time from an assignment includes the gap immediately after it. -/
theorem runFrom_origin (A B T : ℕ → ℝ) (w : List ℝ)
    (hA : ∀ i, 0 ≤ A i) (hT : ∀ i, T (i + 1) = T i + A i)
    (hw : ∀ y ∈ w, 0 ≤ y) (n : ℕ) {x : ℝ} (hx : x ∈ runFrom A B w n) :
    (∃ y ∈ w, x = max 0 (y - (T n - T 0))) ∨
    (∃ i < n, x = max 0 ((runFrom A B w i).headD 0 + B i - (T n - T i))) := by
  induction n generalizing x with
  | zero =>
    exact Or.inl ⟨x, hx, by simp [max_eq_right (hw x hx)]⟩
  | succ n ih =>
    rcases step_origin (A n) (B n) x (runFrom A B w n) hx with h | ⟨y, hy, h⟩
    · refine Or.inr ⟨n, Nat.lt_succ_self n, ?_⟩
      rwa [hT, add_sub_cancel_left]
    · rw [h]
      rcases ih hy with ⟨z, hz, rfl⟩ | ⟨i, hi, rfl⟩
      · refine Or.inl ⟨z, hz, ?_⟩
        rw [residual_add _ _ (hA n), hT]
        congr 1
        ring
      · refine Or.inr ⟨i, hi.trans (Nat.lt_succ_self n), ?_⟩
        rw [residual_add _ _ (hA n), hT]
        congr 1
        ring

/-- The first-failure argument only needs an assignment bound at earlier
    arrivals. The elapsed-time lower bound then controls *every* coordinate
    at the current arrival, even if its total work has not yet been bounded. -/
theorem runFrom_residual_cap (A B T : ℕ → ℝ) (w : List ℝ) (n : ℕ) (X u e : ℝ)
    (hA : ∀ i, 0 ≤ A i) (hT : ∀ i, T (i + 1) = T i + A i)
    (hw : ∀ y ∈ w, 0 ≤ y) (hX : 0 ≤ X) (hu : 0 ≤ u + e) (hu' : u + e ≤ 1)
    (hstart : ∀ y ∈ w, y ≤ u * (X + n))
    (hassign : ∀ i < n, (runFrom A B w i).headD 0 + B i ≤ u * (X + (n - (i : ℝ))))
    (hgap : ∀ i ≤ n, (n : ℝ) - i - e * (X + (n - (i : ℝ))) ≤ T n - T i)
    {x : ℝ} (hx : x ∈ runFrom A B w n) : x ≤ (u + e) * X := by
  have cap (i : ℕ) (hi : i ≤ n) (z : ℝ) (hz : z ≤ u * (X + (n - (i : ℝ)))) :
      max 0 (z - (T n - T i)) ≤ (u + e) * X := by
    have ht : 0 ≤ (n : ℝ) - i := sub_nonneg.mpr (by exact_mod_cast hi)
    refine (max_le_max le_rfl ?_).trans (residual_envelope (u + e) X (n - i) hu hu' hX ht)
    linarith [hgap i hi]
  rcases runFrom_origin A B T w hA hT hw n hx with ⟨y, hy, rfl⟩ | ⟨i, hi, rfl⟩
  · exact cap 0 (Nat.zero_le _) y (by simpa using hstart y hy)
  · exact cap i hi.le _ (hassign i hi)

private theorem head_le_mem {w : List ℝ} (hs : w.Pairwise (· ≤ ·)) {y : ℝ} (hy : y ∈ w) :
    w.headD 0 ≤ y := by
  cases w with
  | nil => simp at hy
  | cons u w =>
    rcases List.mem_cons.mp hy with rfl | hy
    · exact le_rfl
    · exact (List.pairwise_cons.mp hs).1 y hy

private theorem sum_sub_gap (a : ℝ) (w : List ℝ) :
    (w.map (fun y => y - a)).sum = w.sum - w.length * a := by
  induction w with
  | nil => simp
  | cons y w ih => simp [ih, Nat.cast_add]; ring

/-- When the ending minimum is positive there is no floor correction.
    This equality does not require the starting minimum to be positive. -/
theorem queueStep_sum_of_head_pos (a b : ℝ) (w : List ℝ)
    (hp : 0 < (queueStep b a w).headD 0) :
    (queueStep b a w).sum = w.sum + b - w.length * a := by
  cases w with
  | nil => simp [queueStep] at hp
  | cons u w =>
    let raw := (u + b) :: w
    let f : ℝ → ℝ := fun y => max 0 (y - a)
    let next := (raw.map f).insertionSort (· ≤ ·)
    change 0 < next.headD 0 at hp
    change next.sum = _
    have hperm : next.Perm (raw.map f) := List.perm_insertionSort (· ≤ ·) _
    have heq : raw.map f = raw.map (fun y => y - a) := by
      apply List.map_congr_left
      intro y hy
      have hm : f y ∈ next := hperm.mem_iff.mpr (List.mem_map.mpr ⟨y, hy, rfl⟩)
      have hs : next.Pairwise (· ≤ ·) := List.pairwise_insertionSort (· ≤ ·) _
      have hpos : 0 < f y := hp.trans_le (head_le_mem hs hm)
      change 0 < max 0 (y - a) at hpos
      exact max_eq_right (le_of_lt (by simpa only [lt_max_iff, lt_irrefl, false_or] using hpos))
    rw [hperm.sum_eq, heq, sum_sub_gap]
    simp [raw, add_assoc, add_comm]

theorem runFrom_length (A B : ℕ → ℝ) (w : List ℝ) (j : ℕ) :
    (runFrom A B w j).length = w.length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (queueStep (B j) (A j) (runFrom A B w j)).length = _
    rw [queueStep_length, ih]

theorem runFrom_sorted (A B : ℕ → ℝ) (w : List ℝ) (hs : w.Pairwise (· ≤ ·)) (j : ℕ) :
    (runFrom A B w j).Pairwise (· ≤ ·) := by
  cases j with
  | zero => exact hs
  | succ j =>
    change (queueStep (B j) (A j) (runFrom A B w j)).Pairwise (· ≤ ·)
    cases runFrom A B w j with
    | nil => simp [queueStep]
    | cons x xs => exact List.pairwise_insertionSort (· ≤ ·) _

private theorem sum_le_const (K : ℝ) (w : List ℝ) (h : ∀ y ∈ w, y ≤ K) :
    w.sum ≤ w.length * K := by
  induction w with
  | nil => simp
  | cons u w ih =>
    have hu := h u (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

private theorem const_le_sum (K : ℝ) (w : List ℝ) (h : ∀ y ∈ w, K ≤ y) :
    w.length * K ≤ w.sum := by
  induction w with
  | nil => simp
  | cons u w ih =>
    have hu := h u (List.mem_cons_self ..)
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    linarith

/-- Deterministic work envelope on a finite interval. At step `i`, the
    height is `X + (n - i)` in the paper's reverse-age convention.
    `T` and `S` are forward gap and service prefix sums. -/
theorem runFrom_work_envelope (A B T S : ℕ → ℝ) (w : List ℝ) (n r : ℕ)
    (X ρ c c' δ e : ℝ) (hr : 0 < r) (hwlen : w.length = r) (hws : w.Pairwise (· ≤ ·))
    (hw : ∀ y ∈ w, 0 ≤ y) (hA : ∀ i, 0 ≤ A i)
    (hT : ∀ i, T (i + 1) = T i + A i) (hS : ∀ i, S (i + 1) = S i + B i)
    (hX : 0 ≤ X) (hslope : 0 ≤ c / r + δ + e) (hslope' : c / r + δ + e ≤ 1)
    (hstart : ∀ y ∈ w, y ≤ c / (2 * r) * (X + n))
    (hstart' : c / (2 * r) ≤ c / r + δ) (hc' : c / 2 ≤ c')
    (hzero : ((r : ℝ) - 1) * (c / r + δ + e) ≤ c')
    (hsmall : c' + (1 + r) * e ≤ c) (hdrift : c ≤ r - ρ)
    (hB : ∀ i < n, B i ≤ δ * (X + ((n : ℝ) - i)))
    (hgap : ∀ i j : ℕ, i ≤ j → j ≤ n →
      (j : ℝ) - i - e * (X + ((n : ℝ) - i)) ≤ T j - T i)
    (hservice : ∀ i j : ℕ, i ≤ j → j ≤ n →
      S j - S i ≤ ρ * ((j : ℝ) - i) + e * (X + ((n : ℝ) - i))) :
    ∀ j ≤ n, (runFrom A B w j).sum ≤ c * (X + ((n : ℝ) - j)) := by
  let H := fun j : ℕ => X + ((n : ℝ) - j)
  let Q := runFrom A B w
  let U := fun j : ℕ => (Q j).sum
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hlen (j : ℕ) : (Q j).length = r := (runFrom_length A B w j).trans hwlen
  have hH (j : ℕ) (hj : j ≤ n) : 0 ≤ H j :=
    add_nonneg hX (sub_nonneg.mpr (by exact_mod_cast hj))
  have hsplit (i j : ℕ) : H i = H j + ((j : ℝ) - i) := by dsimp [H]; ring
  have hstart0 : U 0 ≤ c' * H 0 := by
    have heq : (r : ℝ) * (c / (2 * r)) = c / 2 := by field_simp
    have hs := sum_le_const (c / (2 * r) * (X + n)) w hstart
    rw [hwlen, ← mul_assoc, heq] at hs
    simpa [U, Q, runFrom, H] using hs.trans
      (mul_le_mul_of_nonneg_right hc' (add_nonneg hX (Nat.cast_nonneg n)))
  suffices ∀ j ≤ n, U j ≤ c * H j ∧ ∃ i ≤ j,
      U i ≤ c' * H i ∧ U j = U i + (S j - S i) - r * (T j - T i) from
    fun j hj => (this j hj).1
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro hj
    have hreset : ∃ i ≤ j, U i ≤ c' * H i ∧ U j = U i + (S j - S i) - r * (T j - T i) := by
      by_cases hj0 : j = 0
      · subst j
        exact ⟨0, le_rfl, hstart0, by ring⟩
      by_cases hz : (Q j).headD 0 = 0
      · have hcap : ∀ x ∈ Q j, x ≤ (c / r + δ + e) * H j := by
          apply runFrom_residual_cap A B T w j (H j) (c / r + δ) e
            hA hT hw (hH j hj) hslope hslope'
          · intro y hy
            have hsplit0 : H j + (j : ℝ) = X + n := by dsimp [H]; ring
            rw [hsplit0]
            exact (hstart y hy).trans (mul_le_mul_of_nonneg_right hstart'
              (add_nonneg hX (Nat.cast_nonneg n)))
          · intro i hij
            rw [← hsplit i j]
            have hlow := const_le_sum ((Q i).headD 0) (Q i)
              (fun y hy => head_le_mem (runFrom_sorted A B w hws i) hy)
            rw [hlen] at hlow
            have hi := (ih i hij (hij.le.trans hj)).1
            have hbound : (Q i).headD 0 ≤ c / r * H i := by
              calc
                _ ≤ (c * H i) / (r : ℝ) := (le_div_iff₀ hr').mpr
                  (by rw [mul_comm]; exact hlow.trans hi)
                _ = _ := by ring
            rw [add_mul]
            exact add_le_add hbound (hB i (hij.trans_le hj))
          · intro i hij
            rw [← hsplit i j]
            exact hgap i j hij hj
        refine ⟨j, le_rfl, ?_, by ring⟩
        cases hQ : Q j with
        | nil => exact (hr.ne' (by simpa [hQ] using (hlen j).symm)).elim
        | cons u xs =>
          have hu : u = 0 := by simpa [hQ] using hz
          have hl : xs.length + 1 = r := by simpa [hQ] using hlen j
          have hl' : (xs.length : ℝ) + 1 = r := by exact_mod_cast hl
          have hxs := sum_le_const ((c / r + δ + e) * H j) xs
            (fun y hy => hcap y (by simpa [hQ] using List.mem_cons_of_mem u hy))
          have heq : (xs.length : ℝ) = (r : ℝ) - 1 := by linarith
          rw [heq, ← mul_assoc] at hxs
          simpa [U, hQ, hu] using hxs.trans (mul_le_mul_of_nonneg_right hzero (hH j hj))
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hk : k < k + 1 := Nat.lt_succ_self k
        obtain ⟨i, hi, hbase, heq⟩ := (ih k hk (hk.le.trans hj)).2
        have hpos : 0 < (Q (k + 1)).headD 0 := by
          cases hp : Q (k + 1) with
          | nil => exact (hz (by simp [hp])).elim
          | cons y ys =>
            have hy : y ∈ queueStep (B k) (A k) (Q k) :=
              show y ∈ Q (k + 1) from by simp [hp]
            simpa [hp] using lt_of_le_of_ne (queueStep_nonnegative _ _ _ hy)
              (Ne.symm (show y ≠ 0 from by simpa [hp] using hz))
        have hs := queueStep_sum_of_head_pos (A k) (B k) (Q k) hpos
        rw [hlen] at hs
        change U (k + 1) = U k + B k - r * A k at hs
        refine ⟨i, hi.trans hk.le, hbase, ?_⟩
        rw [hs, heq, hT, hS]
        ring
    refine ⟨?_, hreset⟩
    obtain ⟨i, hi, hbase, heq⟩ := hreset
    have hG := mul_le_mul_of_nonneg_left (hgap i j hi hj) hr'.le
    have hU : U j ≤ (c' + (1 + r) * e) * H i - (r - ρ) * ((j : ℝ) - i) := by
      have hS' := hservice i j hi hj
      change (r : ℝ) * ((j : ℝ) - i - e * H i) ≤ r * (T j - T i) at hG
      change S j - S i ≤ ρ * ((j : ℝ) - i) + e * H i at hS'
      linarith only [heq, hbase, hG, hS']
    rw [hsplit i j] at hU
    exact hU.trans (drift_envelope _ _ _ _ _ hsmall hdrift (hH j hj)
      (sub_nonneg.mpr (by exact_mod_cast hi)))

private def controlGap (i : ℕ) : ℤ := if i = 0 then 1 else 2
private def controlService (i : ℕ) : ℤ := if i = 0 then 5 else 1

-- The first assignment moves from the head to the last coordinate.
example : runFrom controlGap controlService ([1, 4] : List ℤ) 1 = [3, 5] := by decide +kernel
example : runFrom controlGap controlService ([1, 4] : List ℤ) 2 = [2, 3] := by decide +kernel
-- Omitting the gap right after the first assignment would give 4 instead of 3.
example : (4 : ℤ) ∉ runFrom controlGap controlService [1, 4] 2 := by decide +kernel
-- The floor correction matters when the ending minimum is zero.
example : (queueStep (3 : ℤ) 1 [0, 0]).sum ≠ 0 + 3 - 2 * 1 := by decide +kernel

#print axioms runFrom_origin
#print axioms runFrom_residual_cap
#print axioms queueStep_sum_of_head_pos
#print axioms runFrom_work_envelope

end FossHalfLoad
