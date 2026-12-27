import Mathlib.GroupTheory.Coxeter.Basic
import Mathlib.LinearAlgebra.Reflection
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The order of a product of two simple reflections

The geometric representation shows that `s i * s j` has order exactly `M i j`.
-/

open Real Module Polynomial.Chebyshev

namespace PropA

/-- The Chebyshev polynomials `S` at `2 cos θ`. -/
lemma S_cos (θ : ℝ) (n : ℕ) :
    (S ℝ n).eval (2 * cos θ) * sin θ = sin ((n + 1) * θ) ∧
      (S ℝ ((n : ℤ) - 1)).eval (2 * cos θ) * sin θ = sin (n * θ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := S_eq ℝ ((n + 1 : ℕ) : ℤ)
    have e1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℤ) - 2 = n - 1 := by push_cast; ring
    rw [e1, e2] at h3
    rw [e1]
    refine ⟨?_, by push_cast; exact h1⟩
    rw [h3]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    rw [sub_mul, h2, mul_assoc, h1]
    have a1 : ((n + 1 : ℕ) + 1 : ℝ) * θ = (n + 1) * θ + θ := by push_cast; ring
    have a2 : (n : ℝ) * θ = (n + 1) * θ - θ := by ring
    rw [a1, a2, sin_add, sin_sub]; ring

lemma S_two (n : ℕ) :
    (S ℝ n).eval 2 = n + 1 ∧ (S ℝ ((n : ℤ) - 1)).eval 2 = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have h3 := S_eq ℝ ((n + 1 : ℕ) : ℤ)
    have e1 : ((n + 1 : ℕ) : ℤ) - 1 = n := by push_cast; ring
    have e2 : ((n + 1 : ℕ) : ℤ) - 2 = n - 1 := by push_cast; ring
    rw [e1, e2] at h3
    rw [e1]
    refine ⟨?_, by push_cast; exact h1⟩
    rw [h3]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, h1, h2]
    push_cast; ring

section Reflections

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {x y : V} {f g : Dual ℝ V}
  (hf : f x = 2) (hg : g y = 2)

lemma double_angle (m : ℕ) (hfy : f y = -(2 * cos (π / m))) (hgx : g x = -(2 * cos (π / m))) :
    f y * g x - 2 = 2 * cos (2 * π / m) := by
  rw [hfy, hgx, show 2 * π / (m : ℝ) = 2 * (π / m) by ring, cos_two_mul]; ring

/-- The product of two reflections at the angle `π / m` has order dividing `m`. -/
lemma reflections_pow {m : ℕ} (hm : 2 ≤ m) (hfy : f y = -(2 * cos (π / m)))
    (hgx : g x = -(2 * cos (π / m))) : (reflection hf * reflection hg) ^ m = 1 := by
  have ht := double_angle m hfy hgx
  ext z
  rw [reflection_mul_reflection_pow_apply hf hg m z, ht, LinearEquiv.coe_one, id]
  rcases hm.eq_or_lt with rfl | hm
  · have h0 : f y = 0 := by rw [hfy]; simp
    have h0' : g x = 0 := by rw [hgx]; simp
    have h1 : 2 * cos (2 * π / ((2 : ℕ) : ℝ)) = -2 := by
      rw [show 2 * π / ((2 : ℕ) : ℝ) = π by push_cast; ring, cos_pi]; ring
    rw [h1, h0, h0']
    norm_num
    abel
  · have hm0 : (0 : ℝ) < m := by positivity
    set θ := 2 * π / m with hθ
    have hs : sin θ ≠ 0 := by
      refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [hθ, div_lt_iff₀ hm0]
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith [pi_pos]
    have hmθ : (m : ℝ) * θ = 2 * π := by rw [hθ]; field_simp
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
    · -- `m = 2 k`
      have hk : (S ℝ ((k : ℤ) - 1)).eval (2 * cos θ) = 0 := by
        have h := (S_cos θ k).2
        have e : (k : ℝ) * θ = π := by push_cast at hmθ; linarith
        rw [e, sin_pi] at h
        exact (mul_eq_zero.1 h).resolve_right hs
      have a1 : (((2 * k : ℕ) : ℤ) - 2) / 2 = k - 1 := by push_cast; omega
      have a2 : (((2 * k : ℕ) : ℤ) - 1) / 2 = k - 1 := by push_cast; omega
      rw [a1, a2, hk]; simp
    · have hk : (S ℝ (k : ℤ)).eval (2 * cos θ) + (S ℝ ((k : ℤ) - 1)).eval (2 * cos θ) = 0 := by
        obtain ⟨h1, h2⟩ := S_cos θ k
        have e : ((k : ℝ) + 1) * θ = 2 * π - k * θ := by push_cast at hmθ; linarith
        rw [e, sin_two_pi_sub] at h1
        have : ((S ℝ (k : ℤ)).eval (2 * cos θ) + (S ℝ ((k : ℤ) - 1)).eval (2 * cos θ)) * sin θ
            = 0 := by linear_combination h1 + h2
        exact (mul_eq_zero.1 this).resolve_right hs
      have a1 : (((2 * k + 1 : ℕ) : ℤ) - 2) / 2 = k - 1 := by push_cast; omega
      have a2 : (((2 * k + 1 : ℕ) : ℤ) - 1) / 2 = k := by push_cast; omega
      have a3 : (((2 * k + 1 : ℕ) : ℤ) - 3) / 2 = k - 1 := by push_cast; omega
      have a4 : ((2 * k + 1 : ℕ) : ℤ) / 2 = k := by push_cast; omega
      rw [a1, a2, a3, a4, hk]; simp

/-- The product of two reflections at the angle `π / m` has order at least `m`. -/
lemma reflections_pow_ne {m n : ℕ} (hn : 0 < n) (hnm : n < m) (hfy : f y = -(2 * cos (π / m)))
    (hgx : g x = -(2 * cos (π / m))) (hi : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    (reflection hf * reflection hg) ^ n ≠ 1 := by
  intro h
  have ht := double_angle m hfy hgx
  have h1 := reflection_mul_reflection_pow_apply_self hf hg n
  rw [h, ht, LinearEquiv.coe_one, id] at h1
  set θ := 2 * π / m with hθ
  obtain ⟨h2, h3⟩ := hi ((S ℝ n).eval (2 * cos θ) + (S ℝ ((n : ℤ) - 1)).eval (2 * cos θ) - 1)
    ((S ℝ ((n : ℤ) - 1)).eval (2 * cos θ) * -g x) (by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, ← h1, sub_self])
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hn.trans hnm
  rcases (show 2 ≤ m by omega).eq_or_lt with rfl | hm
  · obtain rfl : n = 1 := by omega
    have : cos θ = -1 := by rw [hθ, show 2 * π / ((2 : ℕ) : ℝ) = π by push_cast; ring, cos_pi]
    rw [this] at h2
    norm_num at h2
  · have h3m : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have hs : sin θ ≠ 0 := by
      refine (sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [hθ, div_lt_iff₀ hm0]
      nlinarith [pi_pos]
    have hg0 : -g x ≠ 0 := by
      rw [hgx, neg_neg]
      refine (mul_pos two_pos (cos_pos_of_mem_Ioo ⟨?_, ?_⟩)).ne'
      · have : 0 < π / m := by positivity
        linarith [pi_pos]
      · rw [div_lt_div_iff₀ hm0 two_pos]; nlinarith [pi_pos]
    have h4 := (mul_eq_zero.1 h3).resolve_right hg0
    obtain ⟨h5, h6⟩ := S_cos θ n
    rw [h4, zero_mul] at h6
    rw [h4, add_zero, sub_eq_zero] at h2
    rw [h2, one_mul, add_mul, one_mul, sin_add, ← h6, zero_mul, zero_add] at h5
    have h7 : cos (n * θ) = 1 := by
      have : (cos (n * θ) - 1) * sin θ = 0 := by linear_combination -h5
      linarith [(mul_eq_zero.1 this).resolve_right hs]
    have h8 : 0 < (n : ℝ) * θ := by positivity
    have h9 : (n : ℝ) * θ < 2 * π := by
      rw [hθ, mul_div_assoc', div_lt_iff₀ hm0, mul_comm]
      have : (n : ℝ) < m := by exact_mod_cast hnm
      nlinarith [pi_pos]
    rw [cos_eq_one_iff_of_lt_of_lt (by linarith) h9] at h7
    exact h8.ne' h7

/-- The product of two reflections with `f y = g x = -2` has infinite order. -/
lemma reflections_pow_ne' {n : ℕ} (hn : 0 < n) (hfy : f y = -2) (hgx : g x = -2)
    (hi : ∀ a b : ℝ, a • x + b • y = 0 → a = 0 ∧ b = 0) :
    (reflection hf * reflection hg) ^ n ≠ 1 := by
  intro h
  have h1 := reflection_mul_reflection_pow_apply_self hf hg n
  rw [h, hfy, hgx, show (-2 : ℝ) * -2 - 2 = 2 by norm_num, LinearEquiv.coe_one, id] at h1
  obtain ⟨-, h3⟩ := hi ((S ℝ n).eval 2 + (S ℝ ((n : ℤ) - 1)).eval 2 - 1)
    ((S ℝ ((n : ℤ) - 1)).eval 2 * -(-2)) (by
      rw [sub_smul, one_smul, sub_add_eq_add_sub, ← h1, sub_self])
  rw [(S_two n).2] at h3
  have : (0 : ℝ) < n := by exact_mod_cast hn
  linarith

end Reflections

section Rep

variable {B : Type*} (M : CoxeterMatrix B)

/-- The entries `-2 cos (π / M i j)`; they are `-2` for `M i j = ∞`. -/
noncomputable def cartan (i j : B) : ℝ := if M i j = 0 then -2 else -(2 * cos (π / M i j))

lemma cartan_self (i : B) : cartan M i i = 2 := by simp [cartan]

lemma cartan_comm (i j : B) : cartan M i j = cartan M j i := by
  simp only [cartan, M.symmetric i j]

/-- The coroot of `i`. -/
noncomputable def coroot (i : B) : Dual ℝ (B →₀ ℝ) := Finsupp.linearCombination ℝ (cartan M i)

lemma coroot_single (i j : B) : coroot M i (Finsupp.single j 1) = cartan M i j := by
  simp [coroot]

/-- The reflection of `i` in the geometric representation. -/
noncomputable def refl (i : B) : (B →₀ ℝ) ≃ₗ[ℝ] (B →₀ ℝ) :=
  reflection (show coroot M i (Finsupp.single i 1) = 2 by rw [coroot_single, cartan_self])

lemma refl_liftable : M.IsLiftable (refl M) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal, pow_one]
    refine LinearEquiv.ext fun z => ?_
    rw [LinearEquiv.mul_apply, LinearEquiv.coe_one, id]
    exact involutive_reflection
      (show coroot M i (Finsupp.single i 1) = 2 by rw [coroot_single, cartan_self]) z
  by_cases h0 : M i j = 0
  · rw [h0, pow_zero]
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  refine reflections_pow _ _ (by omega) ?_ ?_
  · rw [coroot_single, cartan, ite_eq_right h0]
  · rw [coroot_single, cartan_comm, cartan, ite_eq_right h0]

variable {W : Type*} [Group W] {M} (cs : CoxeterSystem M W)

/-- No smaller positive power of `s i * s j` is `1`. -/
theorem simple_mul_simple_pow_ne {i j : B} (hij : i ≠ j) {n : ℕ} (hn : 0 < n)
    (hnm : M i j = 0 ∨ n < M i j) : (cs.simple i * cs.simple j) ^ n ≠ 1 := by
  intro h
  have h1 := congrArg (cs.lift ⟨refl M, refl_liftable M⟩) h
  rw [map_pow, map_mul, map_one, cs.lift_apply_simple, cs.lift_apply_simple] at h1
  have hi : ∀ a b : ℝ, a • (Finsupp.single i 1 : B →₀ ℝ) + b • Finsupp.single j 1 = 0 →
      a = 0 ∧ b = 0 := fun a b hab => by
    have h2 := DFunLike.congr_fun hab i
    have h3 := DFunLike.congr_fun hab j
    simp [hij, Ne.symm hij] at h2 h3
    exact ⟨h2, h3⟩
  by_cases h0 : M i j = 0
  · refine reflections_pow_ne' _ _ hn ?_ ?_ hi h1
    · rw [coroot_single, cartan, ite_eq_left h0]
    · rw [coroot_single, cartan_comm, cartan, ite_eq_left h0]
  · refine reflections_pow_ne _ _ hn (hnm.resolve_left h0) ?_ ?_ hi h1
    · rw [coroot_single, cartan, ite_eq_right h0]
    · rw [coroot_single, cartan_comm, cartan, ite_eq_right h0]

end Rep

end PropA
