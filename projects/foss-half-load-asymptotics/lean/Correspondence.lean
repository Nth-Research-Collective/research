import Critical
import Mathlib.Tactic.Linarith

namespace FossHalfLoad

/-- The rational-time restriction has the same supremum as the real path.
Right continuity is needed below time one. Time one itself is rational. -/
theorem rational_sup_eq_path_sup (f : ℝ → ℝ)
    (hr : ∀ t ∈ Set.Ico (0 : ℝ) 1, ContinuousWithinAt f (Set.Ici t) t)
    (hf : BddAbove (f '' Set.Icc (0 : ℝ) 1)) :
    supOnUnit (fun q : ℚ => f q) = sSup (f '' Set.Icc (0 : ℝ) 1) := by
  let S : Set ℝ := (fun q : ℚ => f q) '' Set.Icc (0 : ℚ) 1
  let R : Set ℝ := f '' Set.Icc (0 : ℝ) 1
  change sSup S = sSup R
  have hS : S ⊆ R := by
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨(q : ℝ), ⟨by exact_mod_cast hq.1, by exact_mod_cast hq.2⟩, rfl⟩
  have hSne : S.Nonempty := ⟨f 0, 0, by norm_num, by norm_num⟩
  have hSb : BddAbove S := hf.mono hS
  refine le_antisymm (csSup_le hSne fun r hr' => le_csSup hf (hS hr')) ?_
  refine csSup_le (hSne.mono hS) ?_
  rintro _ ⟨t, ht, rfl⟩
  by_cases h1 : t = 1
  · subst t
    exact le_csSup hSb ⟨1, by norm_num, by norm_num⟩
  by_contra! hgt
  have ht1 : t < 1 := lt_of_le_of_ne ht.2 h1
  obtain ⟨δ, hδ, hdist⟩ := Metric.continuousWithinAt_iff.mp (hr t ⟨ht.1, ht1⟩)
    (f t - sSup S) (sub_pos.mpr hgt)
  obtain ⟨q, hqt, hqhi⟩ := exists_rat_btwn (lt_min ht1 (lt_add_of_pos_right t hδ))
  have hq0 : (0 : ℝ) ≤ q := ht.1.trans hqt.le
  have hq1 : (q : ℝ) ≤ 1 := (hqhi.trans_le (min_le_left _ _)).le
  have hqS : f q ∈ S := ⟨q, ⟨by exact_mod_cast hq0, by exact_mod_cast hq1⟩, rfl⟩
  have hqd : dist (q : ℝ) t < δ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hqt)]
    have h := hqhi.trans_le (min_le_right _ _)
    linarith
  have hd := hdist hqt.le hqd
  have hqle := le_csSup hSb hqS
  rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hqle.trans hgt.le))] at hd
  linarith

/-- From the same past, shift the observation by one arrival.
The service at index minus one is paired with its following gap. -/
theorem fromEmpty_succ_shift {R : Type*} [LinearOrder R] [Sub R] [Add R] [Zero R]
    (s n : ℕ) (A B : ℤ → R) :
    fromEmpty s (n + 1) A B =
      queueStep (B (-1)) (A (-1))
        (fromEmpty s n (fun i => A (i - 1)) (fun i => B (i - 1))) := by
  unfold fromEmpty
  rw [List.range_succ, List.foldl_append]
  have hfun : (fun (w : List R) (j : ℕ) =>
      queueStep (B ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) (A ((j : ℤ) - ((n + 1 : ℕ) : ℤ))) w) =
      (fun w (j : ℕ) => queueStep (B ((j : ℤ) - (n : ℤ) - 1)) (A ((j : ℤ) - (n : ℤ) - 1)) w) := by
    funext w j
    have hi : (j : ℤ) - ((n + 1 : ℕ) : ℤ) = (j : ℤ) - (n : ℤ) - 1 := by omega
    rw [hi]
  dsimp only
  rw [hfun]
  simp only [List.foldl_cons, List.foldl_nil, sub_self, zero_sub]

private def endpointJump (q : ℚ) : ℝ := if q = 1 then 1 else 0

theorem endpoint_included_control : supOnUnit endpointJump = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨1, by norm_num, by simp [endpointJump]⟩, ?_⟩
  rintro _ ⟨q, _, rfl⟩
  simp only [endpointJump]
  split <;> norm_num

theorem endpoint_excluded_control : sSup (endpointJump '' Set.Ico (0 : ℚ) 1) = 0 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨0, by norm_num, by simp [endpointJump]⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  simp [endpointJump, ne_of_lt hq.2]

#print axioms rational_sup_eq_path_sup
#print axioms fromEmpty_succ_shift

end FossHalfLoad
