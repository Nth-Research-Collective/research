import NoiseWindows.Calculus
import NoiseWindows.Jet

/-!
# The state space and its basic functions

A state is `S = (a, x, z, Z, u, y)` with `a ∈ ℝ²`, `x ∈ ℝ^J`, `z ∈ ℂ^J`, `Z, u, y ∈ ℝ`.
-/

noncomputable section

namespace NoiseWindows

open Complex

variable {J : Type*} [Fintype J]

/-- Coordinates: `a`, `x`, real and imaginary parts of `z`, and `Z, u, y`. -/
abbrev Idx (J : Type*) := (Fin 2 ⊕ J) ⊕ (J × Fin 2) ⊕ Fin 3

/-- The state space, of dimension `3 |J| + 5`. -/
abbrev St (J : Type*) [Fintype J] := Eu (Idx J)

namespace St

/-- The slow coordinates `X = (a, x)`. -/
abbrev iX (i : Fin 2 ⊕ J) : Idx J := .inl i
abbrev iA (i : Fin 2) : Idx J := .inl (.inl i)
abbrev ix (j : J) : Idx J := .inl (.inr j)
abbrev iz (j : J) (i : Fin 2) : Idx J := .inr (.inl (j, i))
abbrev iZ : Idx J := .inr (.inr 0)
abbrev iu : Idx J := .inr (.inr 1)
abbrev iy : Idx J := .inr (.inr 2)

end St

open St

/-- Coordinate functional. -/
def pr (i : Idx J) : St J →L[ℝ] ℝ := EuclideanSpace.proj i

@[simp] lemma pr_apply (i : Idx J) (S : St J) : pr i S = S i := rfl

/-- `g = 1 + |a|²`. -/
def gg (S : St J) : ℝ := 1 + S (iA 0) ^ 2 + S (iA 1) ^ 2
/-- `r = 1 + |a|² + |x|²`. -/
def rr (S : St J) : ℝ := gg S + ∑ j, S (ix j) ^ 2
/-- `λ_j = x_j²/g`. The frequency of pointer `j` is `M_j = 1 + λ_j`. -/
def lam (j : J) (S : St J) : ℝ := S (ix j) ^ 2 * (gg S)⁻¹
/-- `ζ = (a₁ + i a₂)²/g`. -/
def zeta (S : St J) : ℂ := ((S (iA 0) : ℂ) + I * S (iA 1)) ^ 2 * ((gg S)⁻¹ : ℝ)
/-- `z_j`. -/
def zc (j : J) (S : St J) : ℂ := (S (iz j 0) : ℂ) + I * S (iz j 1)

lemma one_le_gg (S : St J) : 1 ≤ gg S := by
  unfold gg; nlinarith [sq_nonneg (S (iA 0)), sq_nonneg (S (iA 1))]

lemma gg_le_rr (S : St J) : gg S ≤ rr S := by
  unfold rr; linarith [Finset.sum_nonneg fun (j : J) (_ : j ∈ Finset.univ) => sq_nonneg (S (ix j))]

lemma one_le_rr (S : St J) : 1 ≤ rr S := (one_le_gg S).trans (gg_le_rr S)

lemma gg_pos (S : St J) : 0 < gg S := zero_lt_one.trans_le (one_le_gg S)
lemma rr_pos (S : St J) : 0 < rr S := zero_lt_one.trans_le (one_le_rr S)

lemma sq_x_le (j : J) (S : St J) : S (ix j) ^ 2 ≤ rr S - gg S := by
  have : S (ix j) ^ 2 ≤ ∑ j, S (ix j) ^ 2 :=
    Finset.single_le_sum (f := fun j => S (ix j) ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  unfold rr; linarith

lemma sq_a_le (i : Fin 2) (S : St J) : S (iA i) ^ 2 ≤ gg S - 1 := by
  revert i; rw [Fin.forall_fin_two]; unfold gg
  constructor <;> nlinarith [sq_nonneg (S (iA 0)), sq_nonneg (S (iA 1))]

/-- `|X|² = r - 1`. -/
lemma sum_sq_X (S : St J) : ∑ i : Fin 2 ⊕ J, S (iX i) ^ 2 = rr S - 1 := by
  simp [Fintype.sum_sum_type, rr, gg, Fin.sum_univ_two]; ring

lemma rr_le_norm (S : St J) : rr S ≤ 1 + ‖S‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have h := sum_sq_X S
  have : 0 ≤ ∑ i : (J × Fin 2) ⊕ Fin 3, ‖S (.inr i)‖ ^ 2 := Finset.sum_nonneg fun i _ => by positivity
  simp only [Real.norm_eq_abs, sq_abs] at *
  linarith

lemma lam_nonneg (j : J) (S : St J) : 0 ≤ lam j S := by
  have := gg_pos S; unfold lam; positivity

lemma lam_le (j : J) (S : St J) : 1 + lam j S ≤ rr S * (gg S)⁻¹ := by
  have h := gg_pos S
  have h1 := sq_x_le j S
  have h2 : gg S * (gg S)⁻¹ = 1 := mul_inv_cancel₀ h.ne'
  have h3 : 0 < (gg S)⁻¹ := inv_pos.2 h
  unfold lam; nlinarith

lemma norm_zeta (S : St J) : ‖zeta S‖ = 1 - (gg S)⁻¹ := by
  have h := gg_pos S
  have h1 : ‖(S (iA 0) : ℂ) + I * S (iA 1)‖ ^ 2 = gg S - 1 := by
    rw [← Complex.normSq_eq_norm_sq, mul_comm I, Complex.normSq_add_mul_I]; unfold gg; ring
  rw [zeta, norm_mul, norm_pow, h1, Complex.norm_real, Real.norm_of_nonneg (inv_pos.2 h).le]
  field_simp

lemma norm_zeta_le (S : St J) : ‖zeta S‖ ≤ 1 := by
  rw [norm_zeta]; linarith [inv_pos.2 (gg_pos S)]

/-! ### Polynomial bounds -/

lemma PB_of_real {F : St J → ℝ} (h : PB rr F) : PB rr (fun S => (F S : ℂ)) :=
  h.clm one_le_rr ofRealCLM

lemma PB_coord {i : Idx J} (h : ∀ S : St J, S i ^ 2 ≤ rr S) : PB rr (fun S : St J => S i) := by
  refine PB.of_clm one_le_rr (pr i) (C := 1) (K := 1) zero_le_one fun S => ?_
  have h1 := one_le_rr S
  rw [Real.norm_eq_abs, one_mul, pow_one, pr_apply]
  exact abs_le_of_sq_le_sq (by nlinarith [h S]) (by linarith)

lemma PB_a (i : Fin 2) : PB rr (fun S : St J => S (iA i)) :=
  PB_coord fun S => by linarith [sq_a_le i S, gg_le_rr S]

lemma PB_x (j : J) : PB rr (fun S : St J => S (ix j)) :=
  PB_coord fun S => by linarith [sq_x_le j S, gg_pos S]

lemma PB_gg : PB rr (gg (J := J)) :=
  ((PB.const 1).add one_le_rr ((PB_a 0).pow one_le_rr 2)).add one_le_rr ((PB_a 1).pow one_le_rr 2)

lemma PB_rr : PB rr (rr (J := J)) :=
  PB_gg.add one_le_rr (PB.sum one_le_rr _ fun j => (PB_x j).pow one_le_rr 2)

lemma PB_ginv : PB rr (fun S : St J => (gg S)⁻¹) := PB_gg.inv one_le_rr one_le_gg
lemma PB_rinv : PB rr (fun S : St J => (rr S)⁻¹) := PB_rr.inv one_le_rr one_le_rr

lemma PB_lam (j : J) : PB rr (lam (J := J) j) :=
  ((PB_x j).pow one_le_rr 2).mul one_le_rr PB_ginv

lemma PB_zeta : PB rr (zeta (J := J)) :=
  (((PB_of_real (PB_a 0)).add one_le_rr ((PB.const I).mul one_le_rr
    (PB_of_real (PB_a 1)))).pow one_le_rr 2).mul one_le_rr (PB_of_real PB_ginv)

/-! ### The rotation of `a` -/

variable [DecidableEq J]

/-- The rotation field `½ (-a₂ ∂₁ + a₁ ∂₂)`, for which `ζ` turns at unit speed. -/
def rotV (S : St J) : St J := (-(S (iA 1)) / 2) • e (iA 0) + ((S (iA 0)) / 2) • e (iA 1)

/-- The orbit of `S` under the rotation. -/
def rotC (S : St J) (θ : ℝ) : St J :=
  S + (Real.cos (θ / 2) - 1) • (S (iA 0) • e (iA 0) + S (iA 1) • e (iA 1))
    + Real.sin (θ / 2) • (S (iA 0) • e (iA 1) - S (iA 1) • e (iA 0))

lemma e_apply (i j : Idx J) : (e i : St J) j = if j = i then 1 else 0 := by
  simp [e, EuclideanSpace.single_apply]

lemma rotC_zero (S : St J) : rotC S 0 = S := by simp [rotC]

lemma hasDerivAt_rotC (S : St J) : HasDerivAt (rotC S) (rotV S) 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => Real.cos (θ / 2) - 1) 0 0 := by
    have := ((Real.hasDerivAt_cos ((0:ℝ) / 2)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).div_const 2)).sub_const 1
    simpa [Function.comp_def] using this
  have h2 : HasDerivAt (fun θ : ℝ => Real.sin (θ / 2)) (1 / 2) 0 := by
    have := (Real.hasDerivAt_sin ((0:ℝ) / 2)).comp (0:ℝ) ((hasDerivAt_id (0:ℝ)).div_const 2)
    simpa [Function.comp_def] using this
  have := ((h1.smul_const (S (iA 0) • e (iA 0) + S (iA 1) • e (iA 1))).const_add S).add
    (h2.smul_const (S (iA 0) • e (iA 1) - S (iA 1) • e (iA 0)))
  refine this.congr_deriv ?_
  unfold rotV; module

lemma rotC_a0 (S : St J) (θ : ℝ) :
    rotC S θ (iA 0) = Real.cos (θ / 2) * S (iA 0) - Real.sin (θ / 2) * S (iA 1) := by
  simp [rotC, e_apply]; ring

lemma rotC_a1 (S : St J) (θ : ℝ) :
    rotC S θ (iA 1) = Real.cos (θ / 2) * S (iA 1) + Real.sin (θ / 2) * S (iA 0) := by
  simp [rotC, e_apply]; ring

lemma rotC_x (S : St J) (θ : ℝ) (j : J) : rotC S θ (ix j) = S (ix j) := by
  simp [rotC, e_apply]

lemma gg_rotC (S : St J) (θ : ℝ) : gg (rotC S θ) = gg S := by
  unfold gg; rw [rotC_a0, rotC_a1]
  linear_combination (S (iA 0) ^ 2 + S (iA 1) ^ 2) * Real.sin_sq_add_cos_sq (θ / 2)

lemma rr_rotC (S : St J) (θ : ℝ) : rr (rotC S θ) = rr S := by
  unfold rr; simp only [gg_rotC, rotC_x]

lemma lam_rotC (S : St J) (θ : ℝ) (j : J) : lam j (rotC S θ) = lam j S := by
  unfold lam; rw [gg_rotC, rotC_x]

lemma zeta_rotC (S : St J) (θ : ℝ) : zeta (rotC S θ) = exp (I * θ) * zeta S := by
  have h : exp (I * θ) = (Real.cos (θ / 2) + Real.sin (θ / 2) * I) ^ 2 := by
    rw [Complex.ofReal_cos, Complex.ofReal_sin, ← Complex.exp_mul_I, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  unfold zeta; rw [gg_rotC, rotC_a0, rotC_a1, h]
  push_cast
  have hI : I ^ 2 = -1 := I_sq
  ring_nf; rw [hI]; ring_nf
  have hI3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
  have hI4 : I ^ 4 = 1 := I_pow_four
  simp only [hI3, hI4]; ring

/-- A function that turns with frequency `ω` along rotation orbits. -/
lemma fderiv_rot {F : St J → ℂ} (hF : Differentiable ℝ F) {w : ℂ} (S : St J)
    (h : ∀ θ : ℝ, F (rotC S θ) = exp (w * θ) * F S) : fderiv ℝ F S (rotV S) = w * F S := by
  have h1 : HasDerivAt (fun θ : ℝ => F (rotC S θ)) (fderiv ℝ F S (rotV S)) 0 := by
    have hd : HasFDerivAt F (fderiv ℝ F S) (rotC S 0) := by rw [rotC_zero]; exact (hF S).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_rotC S)
  have h2 : HasDerivAt (fun θ : ℝ => exp (w * θ) * F S) (w * F S) 0 := by
    have h3 : HasDerivAt (fun θ : ℝ => w * (θ : ℂ)) w 0 := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := (0:ℝ))).const_mul w
    have := (h3.cexp).mul_const (F S)
    simpa using this
  rw [show (fun θ : ℝ => F (rotC S θ)) = fun θ : ℝ => exp (w * θ) * F S from funext h] at h1
  exact h1.unique h2

/-- An invariant function has no derivative along the rotation. -/
lemma fderiv_rot_real {F : St J → ℝ} (hF : Differentiable ℝ F) (S : St J)
    (h : ∀ θ : ℝ, F (rotC S θ) = F S) : fderiv ℝ F S (rotV S) = 0 := by
  have h1 : HasDerivAt (fun θ : ℝ => F (rotC S θ)) (fderiv ℝ F S (rotV S)) 0 := by
    have hd : HasFDerivAt F (fderiv ℝ F S) (rotC S 0) := by rw [rotC_zero]; exact (hF S).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) (hasDerivAt_rotC S)
  rw [show (fun θ : ℝ => F (rotC S θ)) = fun _ => F S from funext h] at h1
  exact h1.unique (hasDerivAt_const _ _)

end NoiseWindows
