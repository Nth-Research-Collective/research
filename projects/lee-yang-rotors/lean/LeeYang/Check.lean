import LeeYang.Solution
import LeeYang.LieBall

/-! The final check: the statements, the axioms, and examples that satisfy the
hypotheses of Theorem 1.1 and of Theorems 3.1 and 4.1. -/

example : Challenge.theoremStatements := @Solution.answer
example : Challenge.lemmaStatements := Solution.lemmas
example : Challenge.remarkStatements := @Solution.remarks

/-- The hypotheses of the main theorems hold for two coupled spins with `D = 4`, `J = 1`, `h = e₁`. -/
example : ∃ (J : Fin 2 → Fin 2 → ℝ) (h : Fin 2 → Fin 4 → ℂ), (∀ x y, J x y = J y x) ∧ (∀ x y, 0 ≤ J x y) ∧
    J 0 1 ≠ 0 ∧ (∀ x, h x ∈ Challenge.Omega 2) ∧ Challenge.Z (m := 2) J h ≠ 0 := by
  have h1 : ∀ x : Fin 2, (fun j : Fin 4 => if j = 0 then (1 : ℂ) else 0) ∈ Challenge.Omega 2 := by
    intro _; simp [Challenge.Omega]
  exact ⟨fun _ _ => 1, fun _ j => if j = 0 then 1 else 0, fun _ _ => rfl, fun _ _ => zero_le_one, one_ne_zero, h1,
    Solution.thm_1_1_a 2 (Fin 2) _ (fun _ _ => rfl) (fun _ _ => zero_le_one) _ h1⟩

/-- A non-constant polynomial that satisfies the hypothesis of Theorems 3.1 and 4.1: `X₀ + X₁ = 2`
and `3 X₀ + 3 X₁ + X₂` for `D = 4`. -/
example : ∃ P : MvPolynomial (Option (Fin 4)) ℂ, P.IsHomogeneous 1 ∧
    (∀ q : Fin 3 → ℂ, Challenge.lieNorm (m := 2) q ≤ 1 → MvPolynomial.eval (Challenge.Xq (m := 2) q) P ≠ 0) ∧
    MvPolynomial.eval (Challenge.Xq (m := 2) 0) P ≠ MvPolynomial.eval (Challenge.Xq (m := 2) fun _ => 1) P := by
  refine ⟨3 * (MvPolynomial.X none + MvPolynomial.X (some 0)) + MvPolynomial.X (some 1), ?_, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.add ?_ (MvPolynomial.isHomogeneous_X _ _)
    have h3 : (3 : MvPolynomial (Option (Fin 4)) ℂ) = MvPolynomial.C 3 := (map_ofNat MvPolynomial.C 3).symm
    rw [h3]
    simpa using (MvPolynomial.isHomogeneous_C _ (3 : ℂ)).mul
      ((MvPolynomial.isHomogeneous_X ℂ (none : Option (Fin 4))).add (MvPolynomial.isHomogeneous_X ℂ (some 0)))
  · intro q hq h0
    have hb := ((LeeYang.lieNorm_le_one_iff (m := 2) q).1 hq).norm_le 0
    have h1 : MvPolynomial.eval (Challenge.Xq (m := 2) q)
        (3 * (MvPolynomial.X none + MvPolynomial.X (some 0)) + MvPolynomial.X (some 1)) = 6 + 2 * q 0 := by
      have e0 : Challenge.Xq (m := 2) q none = 1 + ∑ i, q i ^ 2 := rfl
      have e1 : Challenge.Xq (m := 2) q (some 0) = 1 - ∑ i, q i ^ 2 := rfl
      have e2 : Challenge.Xq (m := 2) q (some 1) = 2 * q 0 := rfl
      simp only [map_add, map_mul, map_ofNat, MvPolynomial.eval_X, e0, e1, e2]; ring
    rw [h1] at h0
    have h2 : q 0 = -3 := by linear_combination h0 / 2
    rw [h2] at hb; norm_num at hb
  · have e0 : ∀ q : Fin 3 → ℂ, Challenge.Xq (m := 2) q none = 1 + ∑ i, q i ^ 2 := fun _ => rfl
    have e1 : ∀ q : Fin 3 → ℂ, Challenge.Xq (m := 2) q (some 0) = 1 - ∑ i, q i ^ 2 := fun _ => rfl
    have e2 : ∀ q : Fin 3 → ℂ, Challenge.Xq (m := 2) q (some 1) = 2 * q 0 := fun _ => rfl
    simp only [map_add, map_mul, map_ofNat, MvPolynomial.eval_X, e0, e1, e2]
    norm_num

#print axioms Solution.answer
#print axioms Solution.lemmas
#print axioms Solution.remarks
#print axioms LeeYang.lie_ball_tube
