import LeeYang.Static
import LeeYang.FlowCalc

/-! The operator `lap` in terms of rotations, and invariance of the polynomials vanishing on the
null cone. -/

open MvPolynomial Finset Filter Topology

set_option linter.unusedSimpArgs false

namespace LeeYang

variable {m : ℕ}

/-- The infinitesimal rotation `Xᵢ ∂ⱼ - Xⱼ ∂ᵢ`. -/
noncomputable def rot (i j : Fin (m + 2)) (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Option (Fin (m + 2))) ℂ :=
  X (some i) * pderiv (some j) P - X (some j) * pderiv (some i) P

theorem rot_homog {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ} (hP : P.IsHomogeneous N)
    (i j : Fin (m + 2)) : (rot i j P).IsHomogeneous N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have : P = C (coeff 0 P) := totalDegree_eq_zero_iff_eq_C.1
      ((totalDegree_zero_iff_isHomogeneous _).2 hP)
    rw [this]; simp only [rot, pderiv_C, mul_zero, sub_zero]; exact isHomogeneous_zero _ _ _
  · have h : ∀ a b : Fin (m + 2), (X (some a) * pderiv (some b) P).IsHomogeneous N := by
      intro a b
      have := (isHomogeneous_X ℂ (some a)).mul (hP.pderiv (i := some b))
      rwa [show 1 + (N - 1) = N by omega] at this
    exact (h i j).sub (h j i)

theorem rot_rot (i j : Fin (m + 2)) (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    rot i j (rot i j P) =
      X (some i) * pderiv (some j) (X (some i) * pderiv (some j) P)
      - X (some i) * pderiv (some j) (X (some j) * pderiv (some i) P)
      - X (some j) * pderiv (some i) (X (some i) * pderiv (some j) P)
      + X (some j) * pderiv (some i) (X (some j) * pderiv (some i) P) := by
  simp only [rot, map_sub]; ring

theorem sum_same (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      X (some i) * pderiv (some j) (X (some i) * pderiv (some j) P) =
    euler P + (∑ i : Fin (m + 2), X (some i) ^ 2) * ∑ j, pderiv (some j) (pderiv (some j) P) := by
  classical
  have h : ∀ i j : Fin (m + 2), X (some i) * pderiv (some j) (X (some i) * pderiv (some j) P) =
      (if i = j then X (some i) * pderiv (some j) P else 0) +
        X (some i) ^ 2 * pderiv (some j) (pderiv (some j) P) := by
    intro i j
    rw [Derivation.leibniz, pderiv_X]
    by_cases hij : i = j
    · subst hij; simp; ring
    · simp [hij, Pi.single_apply, Ne.symm hij]; ring
  simp only [h, sum_add_distrib, sum_ite_eq, mem_univ, if_true, euler, sum_mul_sum]

theorem sum_cross (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      X (some i) * pderiv (some j) (X (some j) * pderiv (some i) P) =
    ((m : ℂ) + 1) • euler P + euler (euler P) := by
  classical
  have h : ∀ i j : Fin (m + 2), X (some i) * pderiv (some j) (X (some j) * pderiv (some i) P) =
      X (some i) * pderiv (some i) P +
        X (some i) * X (some j) * pderiv (some i) (pderiv (some j) P) := by
    intro i j
    rw [Derivation.leibniz, pderiv_X, pderiv_comm (some j) (some i)]
    simp; ring
  have h2 : euler (euler P) = euler P + ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      X (some i) * X (some j) * pderiv (some i) (pderiv (some j) P) := by
    have h3 : ∀ i j : Fin (m + 2), X (some i) * pderiv (some i) (X (some j) * pderiv (some j) P) =
        (if i = j then X (some i) * pderiv (some i) P else 0) +
          X (some i) * X (some j) * pderiv (some i) (pderiv (some j) P) := by
      intro i j
      rw [Derivation.leibniz, pderiv_X]
      by_cases hij : i = j
      · subst hij; simp; ring
      · simp [hij, Pi.single_apply, Ne.symm hij]; ring
    simp only [euler, map_sum, mul_sum, h3, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
  rw [h2]
  simp only [h, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, ← sum_nsmul]
  have h4 : (m + 2) • euler P = ((m : ℂ) + 1) • euler P + euler P := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]; push_cast; module
  rw [← add_assoc, ← h4]; simp only [euler, smul_sum]

/-- `2 lap = ∑ᵢⱼ (Xᵢ∂ⱼ - Xⱼ∂ᵢ)² + 2 (X₀² - X·X) ∑ⱼ ∂ⱼ²`. -/
theorem two_lap (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    (2 : ℂ) • lap P = ∑ i : Fin (m + 2), ∑ j : Fin (m + 2), rot i j (rot i j P) +
      (2 : ℂ) • ((X none ^ 2 - ∑ i : Fin (m + 2), X (some i) ^ 2) *
        ∑ j, pderiv (some j) (pderiv (some j) P)) := by
  have e1 := sum_same P
  have e2 := sum_cross P
  have e3 : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      X (some j) * pderiv (some i) (X (some i) * pderiv (some j) P) =
      ((m : ℂ) + 1) • euler P + euler (euler P) := by rw [sum_comm]; exact e2
  have e4 : ∑ i : Fin (m + 2), ∑ j : Fin (m + 2),
      X (some j) * pderiv (some i) (X (some j) * pderiv (some i) P) =
      euler P + (∑ i : Fin (m + 2), X (some i) ^ 2) *
        ∑ j, pderiv (some j) (pderiv (some j) P) := by
    rw [sum_comm]; exact e1
  simp only [rot_rot, sum_add_distrib, sum_sub_distrib, e1, e2, e3, e4, lap]
  simp only [smul_eq_C_mul, C_add, map_ofNat, C_1]
  ring

/-- If `P` vanishes at the points of the null cone near `x`, then so does `rot i j P` at `x`. -/
theorem rot_cone_near {P : MvPolynomial (Option (Fin (m + 2))) ℂ} (i j : Fin (m + 2))
    {x : Option (Fin (m + 2)) → ℂ} (hx0 : ∑ k : Fin (m + 2), x (some k) ^ 2 = x none ^ 2)
    (hv : ∀ᶠ y in 𝓝 x, ∑ k : Fin (m + 2), y (some k) ^ 2 = y none ^ 2 → eval y P = 0) :
    eval x (rot i j P) = 0 := by
  classical
  by_cases hij : i = j
  · subst hij; simp [rot]
  let y : ℝ → Option (Fin (m + 2)) → ℂ := fun θ o => o.elim (x none) fun k =>
    if k = j then Real.cos θ * x (some j) + Real.sin θ * x (some i)
    else if k = i then Real.cos θ * x (some i) - Real.sin θ * x (some j) else x (some k)
  let y' : Option (Fin (m + 2)) → ℂ := fun o => o.elim 0 fun k =>
    if k = j then x (some i) else if k = i then - x (some j) else 0
  have hy0 : y 0 = x := by
    funext o; cases o with
    | none => rfl
    | some k =>
      show (if k = j then _ else if k = i then _ else _) = _
      split_ifs with h1 h2
      · simp [h1]
      · simp [h2]
      · rfl
  have hc : HasDerivAt (fun θ : ℝ => ((Real.cos θ : ℝ) : ℂ)) 0 0 := by
    simpa using (Real.hasDerivAt_cos 0).ofReal_comp
  have hs : HasDerivAt (fun θ : ℝ => ((Real.sin θ : ℝ) : ℂ)) 1 0 := by
    simpa using (Real.hasDerivAt_sin 0).ofReal_comp
  have hyd : ∀ o, HasDerivAt (fun θ => y θ o) (y' o) 0 := by
    intro o; cases o with
    | none => exact hasDerivAt_const _ _
    | some k =>
      show HasDerivAt (fun θ : ℝ => if k = j then _ else if k = i then _ else _)
        (if k = j then _ else if k = i then _ else _) 0
      split_ifs with h1 h2
      · have h := (hc.mul_const (x (some j))).add (hs.mul_const (x (some i)))
        rw [zero_mul, zero_add, one_mul] at h
        exact h
      · have h := (hc.mul_const (x (some i))).sub (hs.mul_const (x (some j)))
        rw [zero_mul, zero_sub, one_mul] at h
        exact h
      · exact hasDerivAt_const _ _
  have hd := hasDerivAt_eval P y y' 0 hyd
  have hcone : ∀ θ, ∑ k : Fin (m + 2), y θ (some k) ^ 2 = y θ none ^ 2 := by
    intro θ
    have hsc : ((Real.sin θ : ℝ) : ℂ) ^ 2 + ((Real.cos θ : ℝ) : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.sin_sq_add_cos_sq θ
    show _ = x none ^ 2
    rw [← hx0]
    have hi' : i ∈ (univ : Finset (Fin (m + 2))).erase j := by simp [hij]
    rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ (mem_univ j),
      ← add_sum_erase _ _ hi', ← add_sum_erase _ _ hi']
    have e1 : ∑ k ∈ ((univ : Finset (Fin (m + 2))).erase j).erase i, y θ (some k) ^ 2 =
        ∑ k ∈ ((univ : Finset (Fin (m + 2))).erase j).erase i, x (some k) ^ 2 := by
      refine sum_congr rfl fun k hk => ?_
      simp only [mem_erase, mem_univ, and_true] at hk
      show (if k = j then _ else if k = i then _ else x (some k)) ^ 2 = _
      rw [if_neg hk.2, if_neg hk.1]
    have e2 : y θ (some j) = Real.cos θ * x (some j) + Real.sin θ * x (some i) := if_pos rfl
    have e3 : y θ (some i) = Real.cos θ * x (some i) - Real.sin θ * x (some j) :=
      (if_neg hij).trans (if_pos rfl)
    rw [e1, e2, e3]
    linear_combination (x (some i) ^ 2 + x (some j) ^ 2) * hsc
  have hz : (fun θ => eval (y θ) P) =ᶠ[𝓝 0] fun _ => 0 := by
    have hcts : ContinuousAt y 0 := continuousAt_pi.2 fun o => (hyd o).continuousAt
    rw [← hy0] at hv
    filter_upwards [hcts.eventually hv] with θ hθ
    exact hθ (hcone θ)
  have h0 := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hz)
  rw [hy0] at h0
  rw [← h0]
  simp only [rot, D1, map_sub, map_mul, eval_X, Fintype.sum_option]
  have hi' : i ∈ (univ : Finset (Fin (m + 2))).erase j := by simp [hij]
  have ej : y' (some j) = x (some i) := if_pos rfl
  have ei : y' (some i) = - x (some j) := (if_neg hij).trans (if_pos rfl)
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ _ hi',
    sum_eq_zero (s := ((univ : Finset (Fin (m + 2))).erase j).erase i), ej, ei]
  · show _ = (0 : ℂ) * _ + _
    ring
  · intro k hk
    simp only [mem_erase, mem_univ, and_true] at hk
    have : y' (some k) = 0 := (if_neg hk.2).trans (if_neg hk.1)
    rw [this, zero_mul]

/-- Rotations preserve vanishing on the null cone. -/
theorem pull_rot {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ} (hP : P.IsHomogeneous N)
    (h : pull P = 0) (i j : Fin (m + 2)) : pull (rot i j P) = 0 := by
  apply MvPolynomial.funext
  intro q
  rw [map_zero, eval_pull]
  have hc := Xq_cone q
  rw [← Fin.sum_univ_succ (f := fun k : Fin (m + 2) => Xq q (some k) ^ 2)] at hc
  refine rot_cone_near i j hc ?_
  have hne : Xq q none + Xq q (some 0) ≠ 0 := by
    simp only [Xq_none, Xq_zero]; ring_nf; norm_num
  have hcts : Continuous fun y : Option (Fin (m + 2)) → ℂ => y none + y (some 0) := by fun_prop
  filter_upwards [hcts.continuousAt.eventually_ne hne] with y hy hcy
  rw [Fin.sum_univ_succ] at hcy
  rw [lift_cone y hcy hy, eval_smul_homog hP, ← eval_pull, h]; simp

/-- **Lemma 2.5(a)**: `lap` preserves vanishing on the whole null cone. -/
theorem lap_cone {P : MvPolynomial (Option (Fin (m + 2))) ℂ}
    (h : ∀ x : Option (Fin (m + 2)) → ℂ, ∑ k, x (some k) ^ 2 = x none ^ 2 → eval x P = 0)
    (x : Option (Fin (m + 2)) → ℂ) (hx : ∑ k, x (some k) ^ 2 = x none ^ 2) : eval x (lap P) = 0 := by
  have hr : ∀ Q : MvPolynomial (Option (Fin (m + 2))) ℂ,
      (∀ x : Option (Fin (m + 2)) → ℂ, ∑ k, x (some k) ^ 2 = x none ^ 2 → eval x Q = 0) → ∀ i j,
      ∀ x : Option (Fin (m + 2)) → ℂ, ∑ k, x (some k) ^ 2 = x none ^ 2 → eval x (rot i j Q) = 0 :=
    fun Q hQ i j x hx => rot_cone_near i j hx (Eventually.of_forall hQ)
  have h1 : eval x ((2 : ℂ) • lap P) = 0 := by
    rw [two_lap, map_add, map_sum, smul_eval, map_mul]
    simp only [map_sub, map_pow, eval_X, map_sum]
    rw [hx, sub_self, zero_mul, mul_zero, add_zero]
    exact sum_eq_zero fun i _ => sum_eq_zero fun j _ => hr _ (hr P h i j) i j x hx
  rw [smul_eval] at h1
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

/-- `lap` preserves vanishing on the null cone. -/
theorem pull_lap {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ} (hP : P.IsHomogeneous N)
    (h : pull P = 0) : pull (lap P) = 0 := by
  apply MvPolynomial.funext
  intro q
  have h1 : eval (Xq q) ((2 : ℂ) • lap P) = 0 := by
    rw [two_lap, map_add, map_sum]
    have hc : eval (Xq q) (X none ^ 2 - ∑ i : Fin (m + 2), X (some i) ^ 2 :
        MvPolynomial (Option (Fin (m + 2))) ℂ) = 0 := by
      have h2 := Xq_cone q
      rw [← Fin.sum_univ_succ (f := fun k : Fin (m + 2) => Xq q (some k) ^ 2)] at h2
      simp only [map_sub, map_pow, eval_X, map_sum]
      rw [h2, sub_self]
    rw [smul_eval, map_mul, hc, zero_mul, mul_zero, add_zero]
    refine sum_eq_zero fun i _ => ?_
    rw [map_sum]
    refine sum_eq_zero fun j _ => ?_
    rw [← eval_pull, pull_rot (rot_homog hP i j) (pull_rot hP h i j), map_zero]
  rw [smul_eval] at h1
  rw [map_zero, eval_pull]
  exact (mul_eq_zero.1 h1).resolve_left two_ne_zero

end LeeYang
