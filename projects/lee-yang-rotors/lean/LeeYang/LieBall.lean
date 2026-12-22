import LeeYang.TubeLemmas

/-! Lemma 2.3: the open Lie ball is mapped bijectively onto the tube of the complex sphere. -/

open Finset

namespace LeeYang

variable {m : ℕ}

theorem sphere_norms (s : Fin (m + 2) → ℂ) (h1 : ∑ j, s j ^ 2 = 1) :
    ∑ i : Fin (m + 1), ‖s i.succ‖ ^ 2 - (1 + ‖s 0‖ ^ 2) =
      2 * (∑ i : Fin (m + 1), (s i.succ).im ^ 2 - (s 0).re ^ 2) := by
  rw [Fin.sum_univ_succ] at h1
  have h2 := congrArg Complex.re h1
  rw [Complex.add_re, Complex.re_sum] at h2
  simp only [_root_.pow_two, Complex.mul_re, sum_sub_distrib, Complex.one_re] at h2
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sum_add_distrib]
  simp only [_root_.pow_two]; linarith

/-- **Lemma 2.3(a)**: `q ↦ s(q)` maps the open Lie ball bijectively onto `𝒮 ∩ Ω`, with inverse
`s ↦ s_⊥ / (1 + s₁)`. -/
theorem lie_ball_tube :
    (∀ q : Fin (m + 1) → ℂ, lieNorm q < 1 → sq q ∈ Omega m ∧ ∑ j, sq q j ^ 2 = 1 ∧
      ∀ i, sq q (Fin.succ i) / (1 + sq q 0) = q i) ∧
    ∀ s ∈ Omega m, ∑ j, s j ^ 2 = 1 → 1 + s 0 ≠ 0 ∧ lieNorm (fun i : Fin (m + 1) => s i.succ / (1 + s 0)) < 1 ∧
      sq (fun i : Fin (m + 1) => s i.succ / (1 + s 0)) = s := by
  constructor
  · intro q hq
    have hb := (lieNorm_lt_one_iff q).1 hq
    have h0 := ball_X0 hb
    refine ⟨sq_mem_Omega hb, sq_sum h0, fun i => ?_⟩
    have h1 : 1 + sq q 0 = 2 / Xq q none := by
      unfold sq; rw [Xq_zero]; rw [Xq_none] at h0 ⊢; field_simp; ring
    rw [h1]; unfold sq; rw [Xq_succ]; field_simp
  · intro s hs h1
    have hO := (mem_Omega_iff s).1 hs
    let x : Option (Fin (m + 2)) → ℂ := fun o => o.elim 1 s
    have hcone : x (some 0) ^ 2 + ∑ i : Fin (m + 1), x (some i.succ) ^ 2 = x none ^ 2 := by
      simp only [x, Option.elim, one_pow]
      rw [← h1]; exact (Fin.sum_univ_succ fun j => s j ^ 2).symm
    have hn := sphere_norms s h1
    obtain ⟨h2, h3⟩ := ball_of_cone x hcone (by simpa [x] using hO.1) (by
      simp only [x, Option.elim, norm_one, one_pow]; linarith [hO.2])
    have h2' : 1 + s 0 ≠ 0 := h2
    refine ⟨h2', (lieNorm_lt_one_iff _).2 h3, ?_⟩
    have h4 := lift_cone x hcone h2
    funext j
    have h5 := congrFun h4 (some j)
    have h6 := congrFun h4 none
    simp only [Pi.smul_apply, smul_eq_mul] at h5 h6
    show Xq (fun i => x (some i.succ) / (x none + x (some 0))) (some j) /
      Xq (fun i => x (some i.succ) / (x none + x (some 0))) none = x (some j)
    have h7 : (x none + x (some 0)) / 2 ≠ 0 := div_ne_zero h2 two_ne_zero
    have h8 : x none = 1 := rfl
    rw [h8] at h6
    have h9 : Xq (fun i => x (some i.succ) / (x none + x (some 0))) none ≠ 0 := fun h => by
      have h10 : x none + x (some 0) = 1 + x (some 0) := rfl
      rw [h10] at h
      rw [h, mul_zero] at h6; exact one_ne_zero h6
    rw [div_eq_iff h9]
    have h10 : (x none + x (some 0)) / 2 * Xq (fun i => x (some i.succ) / (x none + x (some 0))) none = 1 := h6.symm
    rw [h5]
    linear_combination
      -Xq (fun i => x (some i.succ) / (x none + x (some 0))) (some j) * h10

/-- **Lemma 2.3(b)**: boundary points with `X₀ ≠ 0` satisfy `Re s₁ = |Im s_⊥|`. -/
theorem lie_sphere_boundary (q : Fin (m + 1) → ℂ) (hL : lieNorm q = 1) (h0 : Xq q none ≠ 0) :
    (sq q 0).re = Real.sqrt (∑ i : Fin (m + 1), (sq q i.succ).im ^ 2) := by
  obtain ⟨c1, c2⟩ := (lieNorm_le_one_iff q).1 hL.le
  have hnb : ¬ Ball q := fun h => absurd ((lieNorm_lt_one_iff q).2 h) (by rw [hL]; exact lt_irrefl 1)
  have hQ := norm_Q_le q
  set Q := ∑ i, q i ^ 2 with hQd
  have heq : 2 * ∑ i, ‖q i‖ ^ 2 = 1 + ‖Q‖ ^ 2 := by
    rcases c1.lt_or_eq with h | h
    · by_contra hne
      exact hnb ⟨h, lt_of_le_of_ne c2 hne⟩
    · rw [h] at hQ c2 ⊢; linarith
  have hX : Xq q none = 1 + Q := rfl
  have h1 : ∑ j, sq q j ^ 2 = 1 := sq_sum h0
  have hn := sphere_norms (sq q) h1
  have hp : 0 < ‖1 + Q‖ ^ 2 := by
    have : 1 + Q ≠ 0 := by rwa [hX] at h0
    positivity
  have e0 : sq q 0 = (1 - Q) / (1 + Q) := by unfold sq; rw [Xq_zero, hX]
  have e1 : ∀ i : Fin (m + 1), ‖sq q i.succ‖ ^ 2 = 4 * ‖q i‖ ^ 2 / ‖1 + Q‖ ^ 2 := by
    intro i; unfold sq; rw [Xq_succ, hX, norm_div, norm_mul, div_pow, mul_pow]; norm_num
  have e2 := normSq_add_sub 1 Q
  have h3 : ∑ i : Fin (m + 1), (sq q i.succ).im ^ 2 = (sq q 0).re ^ 2 := by
    have h4 : ∑ i : Fin (m + 1), ‖sq q i.succ‖ ^ 2 = 1 + ‖sq q 0‖ ^ 2 := by
      simp only [e1]
      rw [← sum_div, ← mul_sum, e0, norm_div, div_pow, eq_comm, ← div_self hp.ne', ← add_div]
      congr 1
      rw [e2.1, e2.2, norm_one]; linarith
    linarith
  have h5 : 0 ≤ (sq q 0).re := by
    have h6 : (sq q 0).re = (1 - ‖Q‖ ^ 2) / ‖1 + Q‖ ^ 2 := by
      rw [e0, Complex.div_re, ← add_div, Complex.normSq_eq_norm_sq]
      congr 1
      rw [← Complex.normSq_eq_norm_sq Q, Complex.normSq_apply]
      simp; ring
    rw [h6]; apply div_nonneg _ hp.le
    nlinarith [norm_nonneg Q]
  rw [h3, Real.sqrt_sq h5]

end LeeYang
