import EnvelopePath

namespace FossHalfLoad

open Filter
open scoped Topology BigOperators

/-- Age index zero is the arrival at time index `-1`. -/
def pastIndex (i : ℕ) : ℤ := -((i : ℤ) + 1)

def pastSum (F : ℤ → ℝ) (n : ℕ) : ℝ := ∑ i ∈ Finset.range n, F (pastIndex i)

private def forwardSum (F : ℤ → ℝ) (n j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range j, F ((i : ℤ) - n)

private theorem forwardSum_succ (F : ℤ → ℝ) (n i : ℕ) :
    forwardSum F n (i + 1) = forwardSum F n i + F ((i : ℤ) - n) :=
  Finset.sum_range_succ _ _

private theorem pastIndex_sub (n i : ℕ) (hi : i < n) :
    pastIndex (n - (i + 1)) = (i : ℤ) - n := by
  unfold pastIndex
  rw [Nat.cast_sub (Nat.succ_le_iff.mpr hi)]
  push_cast
  ring

/-- The first `j` forward inputs from age `n` omit the `n-j` youngest inputs. -/
theorem forwardSum_eq (F : ℤ → ℝ) (n j : ℕ) (hj : j ≤ n) :
    forwardSum F n j = pastSum F n - pastSum F (n - j) := by
  induction j with
  | zero => simp [forwardSum]
  | succ j ih =>
    have hlt : j < n := Nat.lt_of_succ_le hj
    have hs : n - j = n - (j + 1) + 1 := by omega
    rw [forwardSum_succ, ih hlt.le, hs]
    simp only [pastSum, Finset.sum_range_succ (n := n - (j + 1)), pastIndex_sub n j hlt]
    ring

private theorem runFrom_eq_fold {R : Type*} [LinearOrder R] [Sub R] [Add R] [Zero R]
    (A B : ℕ → R) (w : List R) (n : ℕ) :
    runFrom A B w n = (List.range n).foldl (fun w i => queueStep (B i) (A i) w) w := by
  induction n with
  | zero => rfl
  | succ n ih => simp [runFrom, ih, List.range_succ]

theorem fromEmpty_eq_runFrom {R : Type*} [LinearOrder R] [Sub R] [Add R] [Zero R]
    (A B : ℤ → R) (s n : ℕ) :
    fromEmpty s n A B = runFrom (fun i : ℕ => A ((i : ℤ) - n))
      (fun i : ℕ => B ((i : ℤ) - n)) (List.replicate s 0) n := by
  rw [runFrom_eq_fold]
  rfl

private theorem choose_margins (r : ℕ) (hr : 0 < r) (c : ℝ) (hc : 0 < c) (hc' : c ≤ 1 / 2) :
    ∃ e d : ℝ, 0 < e ∧ 0 ≤ c / r + e + e ∧ c / r + e + e ≤ 1 ∧
      c / (2 * r) ≤ c / r + e ∧ c / 2 ≤ d ∧
      ((r : ℝ) - 1) * (c / r + e + e) ≤ d ∧ d + (1 + r) * e ≤ c := by
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast (Nat.succ_le_iff.mpr hr)
  have hr0 : (0 : ℝ) < r := by linarith
  let v := c / (r : ℝ)
  let e := v / (8 * (r : ℝ))
  have hv : 0 < v := div_pos hc hr0
  have he : 0 < e := div_pos hv (by positivity)
  have hrv : (r : ℝ) * v = c := by dsimp [v]; field_simp
  have hre : (r : ℝ) * e = v / 8 := by dsimp [e]; field_simp
  have hvle : v ≤ c := by
    rw [← hrv]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 hv.le
  have hele : e ≤ v / 8 := by
    rw [← hre]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hr1 he.le
  have hhalf : c / (2 * (r : ℝ)) = v / 2 := by dsimp [v]; field_simp
  refine ⟨e, c - v / 2, he, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change 0 ≤ v + e + e
    linarith
  · change v + e + e ≤ 1
    linarith
  · rw [hhalf]
    change v / 2 ≤ v + e
    linarith
  · linarith
  · change ((r : ℝ) - 1) * (v + e + e) ≤ c - v / 2
    linarith only [hrv, hre, hv, he]
  · linarith only [hre, hele, hv]

/-- A single random-path-dependent level bounds the work of every finite
    empty history, provided the two reverse prefix averages converge. -/
theorem fromEmpty_sum_bound (s : ℕ) (A B : ℤ → ℝ) (ρ : ℝ) (hs : 0 < s)
    (hρ : ρ < s) (hA : ∀ i, 0 ≤ A i)
    (hBavg : Tendsto (fun n : ℕ => pastSum B n / (n : ℝ)) atTop (𝓝 ρ))
    (hAavg : Tendsto (fun n : ℕ => pastSum A n / (n : ℝ)) atTop (𝓝 1)) :
    ∃ C : ℝ, ∀ n, (fromEmpty s n A B).sum ≤ C := by
  let c := min (1 : ℝ) ((s : ℝ) - ρ) / 2
  have hmin : 0 < min (1 : ℝ) ((s : ℝ) - ρ) := lt_min zero_lt_one (sub_pos.mpr hρ)
  have hc : 0 < c := by dsimp [c]; linarith
  have hc1 : c ≤ 1 / 2 := by dsimp [c]; linarith [min_le_left (1 : ℝ) ((s : ℝ) - ρ)]
  have hcd : c ≤ s - ρ := by dsimp [c]; linarith [min_le_right (1 : ℝ) ((s : ℝ) - ρ)]
  obtain ⟨e, d, he, hlo, hhi, hstart', hhalf, hzero, hsmall⟩ := choose_margins s hs c hc hc1
  obtain ⟨X, hX, hserv, hgap, hcap⟩ :=
    envelope_from_prefix_averages (pastSum B) (pastSum A) ρ e e he he hBavg hAavg
  refine ⟨c * X, ?_⟩
  intro n
  rw [fromEmpty_eq_runFrom]
  let A' := fun i : ℕ => A ((i : ℤ) - n)
  let B' := fun i : ℕ => B ((i : ℤ) - n)
  have hdelta (F : ℤ → ℝ) (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
      forwardSum F n j - forwardSum F n i = pastSum F (n - i) - pastSum F (n - j) := by
    rw [forwardSum_eq F n j hj, forwardSum_eq F n i (hi.trans hj)]
    ring
  have hcast (i j : ℕ) (hi : i ≤ j) (hj : j ≤ n) :
      (((n - i : ℕ) : ℝ) - ((n - j : ℕ) : ℝ)) = (j : ℝ) - i := by
    rw [Nat.cast_sub (hi.trans hj), Nat.cast_sub hj]
    ring
  have hw : (List.replicate s (0 : ℝ)).Pairwise (· ≤ ·) := by simp
  have hinit : ∀ y ∈ List.replicate s (0 : ℝ), y ≤ c / (2 * s) * (X + n) := by
    intro y hy
    rcases List.eq_of_mem_replicate hy with rfl
    positivity
  have H := runFrom_work_envelope A' B' (forwardSum A n) (forwardSum B n)
    (List.replicate s 0) n s X ρ c d e e hs (List.length_replicate) hw
    (fun y hy => (List.eq_of_mem_replicate hy).ge) (fun _ => hA _)
    (forwardSum_succ A n) (forwardSum_succ B n) (by linarith) hlo hhi
    hinit hstart' hhalf hzero hsmall hcd
  have hB : ∀ i < n, B' i ≤ e * (X + ((n : ℝ) - i)) := by
    intro i hi
    have ha : n - (i + 1) + 1 = n - i := by omega
    have h := hcap (n - (i + 1))
    rw [pastSum, Finset.sum_range_succ, ← pastSum, pastIndex_sub n i hi, ha,
      Nat.cast_sub hi.le] at h
    linarith only [h]
  have hg : ∀ i j : ℕ, i ≤ j → j ≤ n →
      (j : ℝ) - i - e * (X + ((n : ℝ) - i)) ≤ forwardSum A n j - forwardSum A n i := by
    intro i j hi hj
    rw [hdelta A i j hi hj]
    have h := hgap (n - i) (n - j) (Nat.sub_le_sub_left hi n)
    rw [hcast i j hi hj, Nat.cast_sub (hi.trans hj)] at h
    exact h
  have hb : ∀ i j : ℕ, i ≤ j → j ≤ n →
      forwardSum B n j - forwardSum B n i ≤ ρ * ((j : ℝ) - i) + e * (X + ((n : ℝ) - i)) := by
    intro i j hi hj
    rw [hdelta B i j hi hj]
    have h := hserv (n - i) (n - j) (Nat.sub_le_sub_left hi n)
    rw [hcast i j hi hj, Nat.cast_sub (hi.trans hj)] at h
    exact h
  simpa only [sub_self, add_zero] using H hB hg hb n le_rfl

private theorem member_le_sum (w : List ℝ) (hw : ∀ z ∈ w, 0 ≤ z) {y : ℝ}
    (hy : y ∈ w) : y ≤ w.sum := by
  induction w with
  | nil => simp at hy
  | cons z w ih =>
    have htail : ∀ v ∈ w, 0 ≤ v := fun v hv => hw v (List.mem_cons_of_mem _ hv)
    rcases List.mem_cons.mp hy with rfl | hy
    · simpa using List.sum_nonneg htail
    · exact (ih htail hy).trans (le_add_of_nonneg_left (hw z (List.mem_cons_self ..)))

theorem historiesBounded_of_past_averages (s : ℕ) (A B : ℤ → ℝ) (ρ : ℝ) (hs : 0 < s)
    (hρ : ρ < s) (hA : ∀ i, 0 ≤ A i)
    (hBavg : Tendsto (fun n : ℕ => pastSum B n / (n : ℝ)) atTop (𝓝 ρ))
    (hAavg : Tendsto (fun n : ℕ => pastSum A n / (n : ℝ)) atTop (𝓝 1)) :
    HistoriesBounded s A B := by
  obtain ⟨C, hC⟩ := fromEmpty_sum_bound s A B ρ hs hρ hA hBavg hAavg
  refine ⟨C, fun n y hy => (member_le_sum _ ?_ hy).trans (hC n)⟩
  intro z hz
  cases n with
  | zero => exact (List.eq_of_mem_replicate hz).ge
  | succ n =>
    rw [fromEmpty_succ_shift] at hz
    exact queueStep_nonnegative _ _ _ hz

-- Starting at index `-2` uses its gap before using the gap at `-1`.
private def ageGap (i : ℤ) : ℤ := if i = -2 then 2 else if i = -1 then 1 else 30
private def ageService (i : ℤ) : ℤ := if i = -2 then 7 else if i = -1 then 4 else 0
example : fromEmpty 2 2 ageGap ageService = [3, 4] := by decide +kernel
example : fromEmpty 2 2 ageGap ageService ≠ [2, 5] := by decide +kernel

#print axioms fromEmpty_eq_runFrom
#print axioms historiesBounded_of_past_averages

end FossHalfLoad
