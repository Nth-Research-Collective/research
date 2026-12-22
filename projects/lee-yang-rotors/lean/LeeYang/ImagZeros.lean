import LeeYang.Hurwitz

/-! Even polynomials with purely imaginary zeros, and their limits. -/

open Finset Filter Topology

namespace LeeYang

/-- The product `c ∏ (1 + a z²)` over a multiset of coefficients. -/
noncomputable def LP (c : ℂ) (A : Multiset ℝ) (z : ℂ) : ℂ :=
  c * (A.map fun a : ℝ => 1 + (a : ℂ) * z ^ 2).prod

/-- An even polynomial with `p(0) ≠ 0` whose zeros are all imaginary is `c ∏ (1 + a z²)`, `a ≥ 0`. -/
theorem even_poly_form (p : Polynomial ℂ) (heven : ∀ z, p.eval (-z) = p.eval z)
    (h0 : p.eval 0 ≠ 0) (hz : ∀ z, p.eval z = 0 → z.re = 0) :
    ∃ A : Multiset ℝ, (∀ a ∈ A, 0 ≤ a) ∧ ∀ z, p.eval z = LP (p.eval 0) A z := by
  classical
  -- `p(z) = q(z²)`
  have hodd : ∀ n, Odd n → p.coeff n = 0 := by
    intro n hn
    have h1 : p.comp (Polynomial.C (-1) * Polynomial.X) = p := Polynomial.funext fun z => by
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        neg_one_mul, heven z]
    have h2 := congrArg (fun q => Polynomial.coeff q n) h1
    simp only [Polynomial.comp_C_mul_X_coeff] at h2
    rw [hn.neg_one_pow] at h2
    have : (2 : ℂ) * p.coeff n = 0 := by linear_combination -h2
    exact (mul_eq_zero.1 this).resolve_left two_ne_zero
  set q := Polynomial.contract 2 p with hq
  have hpq : ∀ z, p.eval z = q.eval (z ^ 2) := by
    intro z
    have h1 : Polynomial.expand ℂ 2 q = p := by
      ext n
      rw [Polynomial.coeff_expand two_pos]
      split_ifs with h
      · obtain ⟨k, rfl⟩ := h
        rw [Nat.mul_div_cancel_left _ two_pos, hq, Polynomial.coeff_contract two_ne_zero, mul_comm]
      · rw [hodd n (Nat.not_even_iff_odd.1 fun h' => h h'.two_dvd)]
    conv_lhs => rw [← h1]
    rw [Polynomial.expand_eval]
  have hq0 : q.eval 0 = p.eval 0 := by have := hpq 0; simpa using this.symm
  have hqne : q ≠ 0 := by rintro h; rw [h] at hq0; simp at hq0; exact h0 hq0.symm
  -- the roots of `q` are negative
  have hroot : ∀ w ∈ q.roots, ∃ y : ℝ, 0 < y ∧ w = -(y : ℂ) := by
    intro w hw
    have hw0 : q.eval w = 0 := (Polynomial.mem_roots hqne).1 hw
    obtain ⟨z, hz2⟩ := IsAlgClosed.exists_pow_nat_eq w (n := 2) two_pos
    have h1 := hz z (by rw [hpq, hz2, hw0])
    have h2 : z = (z.im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [h1]
    have h3 : w = -((z.im ^ 2 : ℝ) : ℂ) := by
      rw [← hz2]; nth_rewrite 1 [h2]; rw [mul_pow, Complex.I_sq]; push_cast; ring
    refine ⟨z.im ^ 2, ?_, h3⟩
    rcases (sq_nonneg z.im).eq_or_lt with h | h
    · exfalso; rw [← h] at h3; simp at h3
      rw [h3, hq0] at hw0; exact h0 hw0
    · exact h
  have hsplit : q = Polynomial.C q.leadingCoeff * (q.roots.map fun a => Polynomial.X - Polynomial.C a).prod :=
    (IsAlgClosed.splits q).eq_prod_roots
  have heval : ∀ w, q.eval w = q.leadingCoeff * (q.roots.map fun a => w - a).prod := by
    intro w
    conv_lhs => rw [hsplit]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    simp
  refine ⟨q.roots.map fun w => -(1 / w.re), ?_, fun z => ?_⟩
  · intro a ha
    obtain ⟨w, hw, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨y, hy, rfl⟩ := hroot w hw
    simp; exact hy.le
  · rw [LP, ← hq0, hpq, heval, heval 0, Multiset.map_map, mul_assoc, ← Multiset.prod_map_mul]
    congr 2
    refine Multiset.map_congr rfl fun w hw => ?_
    obtain ⟨y, hy, rfl⟩ := hroot w hw
    have : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
    simp only [Function.comp, Complex.neg_re, Complex.ofReal_re]
    push_cast; field_simp; ring

/-- Coefficients of `∏ (1 + a w)`: `eₙ ≤ e₁ⁿ / n!`. -/
theorem esymm_bound (A : Multiset ℝ) (hA : ∀ a ∈ A, 0 ≤ a) (n : ℕ) :
    0 ≤ (A.map fun a => 1 + Polynomial.C a * Polynomial.X).prod.coeff n ∧
    (A.map fun a => 1 + Polynomial.C a * Polynomial.X).prod.coeff n ≤ A.sum ^ n / n.factorial := by
  induction A using Multiset.induction_on generalizing n with
  | empty =>
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp
    · simp [Polynomial.coeff_one, h.ne', h.ne]
  | cons a A ih =>
    have ha : 0 ≤ a := hA a (Multiset.mem_cons_self a A)
    have hA' : ∀ b ∈ A, 0 ≤ b := fun b hb => hA b (Multiset.mem_cons_of_mem hb)
    have hS : 0 ≤ A.sum := Multiset.sum_nonneg hA'
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    set P := (A.map fun a => 1 + Polynomial.C a * Polynomial.X).prod
    have h1 : (1 + Polynomial.C a * Polynomial.X) * P = P + Polynomial.C a * (Polynomial.X * P) := by ring
    rw [h1, Polynomial.coeff_add, Polynomial.coeff_C_mul]
    cases n with
    | zero => have := ih hA' 0; simp at this ⊢; exact this
    | succ n =>
      rw [Polynomial.coeff_X_mul]
      obtain ⟨h2, h3⟩ := ih hA' (n + 1)
      obtain ⟨h4, h5⟩ := ih hA' n
      refine ⟨add_nonneg h2 (mul_nonneg ha h4), ?_⟩
      have h6 : (A.sum) ^ (n + 1) + (n + 1) * a * A.sum ^ n ≤ (a + A.sum) ^ (n + 1) := by
        have : ∀ n : ℕ, A.sum ^ (n + 1) + (n + 1) * a * A.sum ^ n ≤ (a + A.sum) ^ (n + 1) := by
          intro n
          induction n with
          | zero => simp; linarith
          | succ n ih =>
            have h7 := mul_le_mul_of_nonneg_right ih (add_nonneg ha hS)
            have h8 : 0 ≤ ((n : ℝ) + 1) * a * A.sum ^ n * a := by positivity
            push_cast
            calc A.sum ^ (n + 1 + 1) + ((n : ℝ) + 1 + 1) * a * A.sum ^ (n + 1)
                ≤ (A.sum ^ (n + 1) + ((n : ℝ) + 1) * a * A.sum ^ n) * (a + A.sum) := by
                  ring_nf at h8 ⊢; nlinarith
              _ ≤ _ := by rw [pow_succ (a + A.sum) (n + 1)]; exact h7
        exact this n
      have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      calc _ ≤ A.sum ^ (n + 1) / (n + 1).factorial + a * (A.sum ^ n / n.factorial) :=
            add_le_add h3 (mul_le_mul_of_nonneg_left h5 ha)
        _ = (A.sum ^ (n + 1) + (n + 1) * a * A.sum ^ n) / (n + 1).factorial := by
            rw [Nat.factorial_succ]; push_cast; field_simp
        _ ≤ _ := div_le_div_of_nonneg_right h6 (Nat.cast_nonneg _)

end LeeYang
