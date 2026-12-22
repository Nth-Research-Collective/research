import SoftCost
import Cooling

/-! Homogeneous systems on a finite additive group, and the cutoff in the particle number. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ}

/-! ### Chemical potential -/

theorem exp_shift {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (c : ℝ) :
    NormedSpace.exp (A + (c : ℂ) • 1) = (Real.exp c : ℂ) • NormedSpace.exp A := by
  have hc : Commute A ((c : ℂ) • (1 : Matrix n n ℂ)) := (Commute.one_right A).smul_right _
  rw [Matrix.exp_add_of_commute _ _ hc]
  have h₁ (z : ℂ) : z • (1 : Matrix n n ℂ) = diagonal fun _ => z := by
    ext p q
    by_cases h : p = q <;> simp [Matrix.one_apply, Matrix.diagonal_apply, h]
  have : NormedSpace.exp ((c : ℂ) • (1 : Matrix n n ℂ)) = (Real.exp c : ℂ) • 1 := by
    rw [h₁, h₁]
    exact Cooling.exp_real_diagonal fun _ => c
  rw [this, Matrix.mul_smul, Matrix.mul_one]

theorem T0_shift (δ : ℝ) (N : ℕ) : block (hard := hard) (T0 w U (fun x => v x - δ) β) N =
    block (T0 w U v β) N + ((β * δ * N : ℝ) : ℂ) • 1 := by
  ext p q
  rw [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, block, block, T0, T0, ham, ham]
  have hE : energy U (fun x => v x - δ) p.1 = energy U v p.1 - δ * N := by
    have hN : ((∑ x, p.1.1 x : ℕ) : ℝ) = N := by exact_mod_cast p.2
    rw [energy, energy, ← hN]
    push_cast
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  by_cases h : p = q
  · subst h
    rw [if_pos rfl, if_pos rfl, if_pos rfl, hE]
    push_cast
    simp only [smul_eq_mul]
    ring
  · have h' : p.1 ≠ q.1 := fun e => h (Subtype.ext e)
    simp [h, h']

theorem eK_shift (δ : ℝ) (N : ℕ) : eK w U (fun x => v x - δ) β hard N =
    (Real.exp (β * δ * N) : ℂ) • eK w U v β hard N := by
  rw [eK, T0_shift, exp_shift, eK]

theorem zs_shift (δ : ℝ) (N : ℕ) : zs hard w U (fun x => v x - δ) β N =
    Real.exp (β * δ * N) * zs hard w U v β N := by
  rw [zs, eK_shift, trace_smul, smul_eq_mul, Complex.re_ofReal_mul, zs]

/-- The partition trace of two copies in one sector. -/
theorem tr2_one_shift (δ : ℝ) (M : ℕ) :
    tr2 (hard := hard) (M := M) w U (fun x => v x - δ) β 1 =
      Real.exp (β * δ * M) * tr2 (hard := hard) (M := M) w U v β 1 := by
  rw [tr2, tr2, Matrix.mul_one, Matrix.mul_one, trace, trace, Complex.re_sum, Complex.re_sum,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.diag_apply, Matrix.diag_apply, e2_entry, e2_entry]
  have hl (n : Config hard) : lift (eK w U (fun x => v x - δ) β hard) n n =
      (Real.exp (β * δ * number n) : ℂ) * lift (eK w U v β hard) n n := by
    rw [lift, dif_pos rfl, lift, dif_pos rfl, eK_shift]
    rfl
  have hM : ((number p.1.1 : ℕ) : ℝ) + number p.1.2 = M := by exact_mod_cast p.2
  have e : (Real.exp (β * δ * number p.1.1) : ℂ) * lift (eK w U v β hard) p.1.1 p.1.1 *
      ((Real.exp (β * δ * number p.1.2) : ℂ) * lift (eK w U v β hard) p.1.2 p.1.2) =
      ((Real.exp (β * δ * M) : ℝ) : ℂ) * (lift (eK w U v β hard) p.1.1 p.1.1 *
        lift (eK w U v β hard) p.1.2 p.1.2) := by
    rw [← hM, mul_add, Real.exp_add]
    push_cast
    ring
  rw [hl, hl, e, Complex.re_ofReal_mul]

theorem tr2_one_hasSum (h : Sys w U β) :
    HasSum (fun M => tr2 (hard := hard) (M := M) w U v β 1) (Zp hard w U v β ^ 2) := by
  refine (e2_trace_hasSum h).congr_fun fun M => ?_
  rw [tr2, Matrix.mul_one]
  rfl

/-! ### Homogeneous systems -/

variable [AddCommGroup X]

variable (hard w U v) in
/-- Invariance under all translations. -/
structure Hom : Prop where
  w : ∀ c x y, w (c + x) (c + y) = w x y
  U : ∀ c x, U (c + x) = U x
  v : ∀ c x, v (c + x) = v x
  hard : ∀ c x, hard (c + x) = hard x

variable (hard w U v β) in
/-- The correlation as a function of the displacement. -/
def gr (r : X) : ℝ := corr hard w U v β 0 r
variable (hard w U v β) in
def gn (r : X) : ℝ := corrN hard w U v β 0 r
/-- The number of sites. -/
def vol (X : Type) [Fintype X] : ℝ := Fintype.card X

omit [DecidableEq X] in
theorem vol_pos : 0 < vol X := by
  have : 0 < Fintype.card X := Fintype.card_pos_iff.mpr ⟨0⟩
  exact Nat.cast_pos.mpr this

variable (t : Hom hard w U v)
include t

theorem gs_trans (c x y : X) (N : ℕ) :
    gs hard w U v β (c + x) (c + y) N = gs hard w U v β x y N :=
  gs_perm (Equiv.addLeft c) (t.w c) (t.U c) (t.v c) (t.hard c) x y N

theorem gs_zero (x y : X) (N : ℕ) : gs hard w U v β x y N = gs hard w U v β 0 (y - x) N := by
  have := gs_trans (β := β) t x 0 (y - x) N
  rwa [add_zero, add_sub_cancel] at this

theorem gs_diag (x : X) (N : ℕ) : vol X * gs hard w U v β x x N = N * zs hard w U v β N := by
  have h (y : X) : gs hard w U v β y y N = gs hard w U v β x x N := by
    rw [gs_zero t y y, gs_zero t x x, sub_self, sub_self]
  rw [← gs_total (hard := hard) (w := w) (U := U) (v := v) (β := β) N]
  simp only [h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

theorem corr_gr (h : Sys w U β) (x y : X) : corr hard w U v β x y = gr hard w U v β (y - x) := by
  have h₀ := (gs_hasSum (hard := hard) (v := v) h 0 (y - x)).congr_fun
    fun N => gs_zero (β := β) t x y N
  have h₁ := (gs_hasSum (hard := hard) (v := v) h x y).unique h₀
  have hz := (Zp_pos (hard := hard) (v := v) h).ne'
  unfold gr
  exact mul_left_cancel₀ hz h₁

theorem corrN_gn (x y : X) : corrN hard w U v β x y = gn hard w U v β (y - x) := by
  have e : ∑' N : ℕ, (N : ℝ) * gs hard w U v β x y N =
      ∑' N : ℕ, (N : ℝ) * gs hard w U v β 0 (y - x) N :=
    tsum_congr fun N => by rw [gs_zero t x y]
  rw [gn, corrN, corrN, e]

theorem gr_neg (h : Sys w U β) (r : X) : gr hard w U v β (-r) = gr hard w U v β r := by
  rw [← zero_sub r, ← corr_gr t h r 0, corr_symm h, corr_gr t h, sub_zero]

theorem gr_zero_vol (h : Sys w U β) : HasSum (fun N : ℕ => (N : ℝ) * zs hard w U v β N)
    (Zp hard w U v β * (vol X * gr hard w U v β 0)) := by
  have := (gs_hasSum (hard := hard) (v := v) h 0 0).mul_left (vol X)
  refine (congrArg (HasSum _) ?_).mp (this.congr_fun fun N => (gs_diag t 0 N).symm)
  rw [gr]
  ring

theorem gs_le_zs (h : Sys w U β) (x y : X) (N : ℕ) :
    vol X * gs hard w U v β x y N ≤ N * zs hard w U v β N := by
  have h₁ := gs_le (hard := hard) (v := v) h x y N
  have h₂ := mul_le_mul_of_nonneg_left h₁ (vol_pos (X := X)).le
  rw [mul_add, gs_diag t x, gs_diag t y] at h₂
  linarith

theorem gr_le (h : Sys w U β) (r : X) : gr hard w U v β r ≤ gr hard w U v β 0 := by
  have h₁ := (gs_hasSum (hard := hard) (v := v) h 0 r).mul_left (vol X)
  have h₂ := hasSum_le (fun N => gs_le_zs t h 0 r N) h₁ (gr_zero_vol t h)
  have hz := Zp_pos (hard := hard) (v := v) h
  have hv := vol_pos (X := X)
  have : (vol X * Zp hard w U v β) * gr hard w U v β r ≤
      (vol X * Zp hard w U v β) * gr hard w U v β 0 := by
    unfold gr at *
    linarith
  exact le_of_mul_le_mul_left this (by positivity)

omit t in
theorem gr_nonneg (h : Sys w U β) (r : X) : 0 ≤ gr hard w U v β r := corr_nonneg h 0 r

/-! ### The cutoff -/

omit [DecidableEq X] [AddCommGroup X] t in
theorem weight_cut {V r s : ℝ} (hV : 0 < V) (hr : 0 ≤ r) (hs : 1 / V ≤ s) (N : ℕ)
    (hN : r * V < N) : Real.exp (N / V) ≤ Real.exp (r - s * r * V) * Real.exp (s * N) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have h₁ : 0 ≤ (s - 1 / V) * (N - r * V) := mul_nonneg (by linarith) (by linarith)
  have h₂ : (s - 1 / V) * (N - r * V) = s * N - s * r * V - N / V + r := by
    field_simp
    ring
  linarith

/-- The number of particles per site is at most `r` up to a small error, inside the correlation. -/
theorem cutoff (h : Sys w U β) {r r' δ : ℝ} (hr : 0 ≤ r) (hδ : 1 / vol X ≤ β * δ)
    (hz : Zp hard w U (fun x => v x - δ) β ≤ Real.exp (β * δ * r' * vol X) * Zp hard w U v β) (s : X) :
    gn hard w U v β s ≤ vol X * (r * gr hard w U v β s +
      2 * Real.exp (r - β * δ * (r - r') * vol X)) := by
  have hV := vol_pos (X := X)
  have hZ := Zp_pos (hard := hard) (v := v) h
  set T := Real.exp (r - β * δ * r * vol X) with hT
  have hterm (N : ℕ) : (N : ℝ) * gs hard w U v β 0 s N ≤ vol X * r * gs hard w U v β 0 s N +
      vol X * (2 * T * zs hard w U (fun x => v x - δ) β N) := by
    have hg := gs_nonneg (hard := hard) (v := v) h 0 s N
    have hz₀ := zs_nonneg (hard := hard) (v := v) h N
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    rw [zs_shift]
    by_cases hc : (N : ℝ) ≤ r * vol X
    · have h₁ : (N : ℝ) * gs hard w U v β 0 s N ≤ vol X * r * gs hard w U v β 0 s N :=
        mul_le_mul_of_nonneg_right (by linarith) hg
      have : 0 ≤ vol X * (2 * T * (Real.exp (β * δ * N) * zs hard w U v β N)) := by positivity
      linarith
    · have h₁ := weight_cut hV hr hδ N (not_le.mp hc)
      have h₂ := gs_le_zs t h 0 s N
      have hx : (0 : ℝ) ≤ N / vol X := by positivity
      have h₃ : (N / vol X) ^ 2 ≤ 2 * Real.exp (N / vol X) := by
        have := Real.quadratic_le_exp_of_nonneg hx
        nlinarith
      have h₄ : (N : ℝ) * gs hard w U v β 0 s N ≤ vol X * ((N / vol X) ^ 2 * zs hard w U v β N) := by
        have e : vol X * ((N / vol X) ^ 2 * zs hard w U v β N) =
            N * (N * zs hard w U v β N) / vol X := by field_simp
        rw [e, le_div_iff₀ hV]
        have := mul_le_mul_of_nonneg_left h₂ hN
        linarith
      have h₅ : (N / vol X) ^ 2 * zs hard w U v β N ≤
          2 * T * (Real.exp (β * δ * N) * zs hard w U v β N) := by
        have := mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_left h₁ zero_le_two)) hz₀
        linarith
      have h₆ : 0 ≤ vol X * r * gs hard w U v β 0 s N := by positivity
      have := mul_le_mul_of_nonneg_left h₅ hV.le
      linarith
  have hsum := hasSum_le hterm (corrN_hasSum (hard := hard) (v := v) h 0 s)
    (((gs_hasSum h 0 s).mul_left _).add
      (((zs_hasSum (hard := hard) (v := fun x => v x - δ) h).mul_left (2 * T)).mul_left (vol X)))
  rw [← corrN_eq h] at hsum
  have h₇ : T * Zp hard w U (fun x => v x - δ) β ≤
      Real.exp (r - β * δ * (r - r') * vol X) * Zp hard w U v β := by
    refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h₈ : Zp hard w U v β * gn hard w U v β s ≤ Zp hard w U v β * (vol X * (r * gr hard w U v β s +
      2 * Real.exp (r - β * δ * (r - r') * vol X))) := by
    have := mul_le_mul_of_nonneg_left h₇ (by positivity : 0 ≤ 2 * vol X)
    unfold gn gr
    nlinarith
  exact le_of_mul_le_mul_left h₈ hZ

/-- The density is at most `r` up to a small error. -/
theorem density_cutoff (h : Sys w U β) {r r' δ : ℝ} (hr : 0 ≤ r) (hδ : 1 / vol X ≤ β * δ)
    (hz : Zp hard w U (fun x => v x - δ) β ≤ Real.exp (β * δ * r' * vol X) * Zp hard w U v β) :
    gr hard w U v β 0 ≤ r + Real.exp (r - β * δ * (r - r') * vol X) := by
  have hV := vol_pos (X := X)
  have hZ := Zp_pos (hard := hard) (v := v) h
  set T := Real.exp (r - β * δ * r * vol X) with hT
  have hterm (N : ℕ) : (N : ℝ) * zs hard w U v β N ≤ vol X * r * zs hard w U v β N +
      vol X * (T * zs hard w U (fun x => v x - δ) β N) := by
    have hz₀ := zs_nonneg (hard := hard) (v := v) h N
    rw [zs_shift]
    by_cases hc : (N : ℝ) ≤ r * vol X
    · have h₁ : (N : ℝ) * zs hard w U v β N ≤ vol X * r * zs hard w U v β N :=
        mul_le_mul_of_nonneg_right (by linarith) hz₀
      have : 0 ≤ vol X * (T * (Real.exp (β * δ * N) * zs hard w U v β N)) := by positivity
      linarith
    · have h₁ := weight_cut hV hr hδ N (not_le.mp hc)
      have h₂ : (N : ℝ) / vol X ≤ Real.exp (N / vol X) := by
        have := Real.add_one_le_exp ((N : ℝ) / vol X)
        linarith
      have h₃ := mul_le_mul_of_nonneg_right (h₂.trans h₁) hz₀
      have h₄ : (N : ℝ) * zs hard w U v β N = vol X * (N / vol X * zs hard w U v β N) := by
        field_simp
      have h₆ : 0 ≤ vol X * r * zs hard w U v β N := by positivity
      have := mul_le_mul_of_nonneg_left h₃ hV.le
      rw [h₄]
      linarith
  have hsum := hasSum_le hterm (gr_zero_vol t h) (((zs_hasSum (hard := hard) (v := v) h).mul_left _).add
    (((zs_hasSum (hard := hard) (v := fun x => v x - δ) h).mul_left T).mul_left (vol X)))
  have h₇ : T * Zp hard w U (fun x => v x - δ) β ≤
      Real.exp (r - β * δ * (r - r') * vol X) * Zp hard w U v β := by
    refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    ring
  have h₈ : (Zp hard w U v β * vol X) * gr hard w U v β 0 ≤ (Zp hard w U v β * vol X) *
      (r + Real.exp (r - β * δ * (r - r') * vol X)) := by
    have := mul_le_mul_of_nonneg_left h₇ hV.le
    nlinarith
  exact le_of_mul_le_mul_left h₈ (by positivity)

end Bec.Soft

#print axioms Bec.Soft.cutoff
#print axioms Bec.Soft.density_cutoff
