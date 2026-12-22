import SoftFlat

/-! Comparison of anchor weights, and the cost of a small set of anchors. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ} {M : ℕ}

/-! ### Symmetry and comparison of the weights -/

theorem tr2_qf_comm (c d : X → ℝ) (T : Mat₂ hard M) :
    tr2 w U v β (qf hard c d T) = tr2 w U v β (qf hard d c T) := by
  have e : cj hard M (qf hard c d T) = cj hard M (qf hard d c T) := by
    ext p q
    rw [cj_qf, cj_qf]
    congr 2
    ring
  have h (S : Mat₂ hard M) : tr2 w U v β S =
      (trace (NormedSpace.exp (cj hard M (A2 w U v β hard M)) * cj hard M S)).re := by
    rw [trace_exp_cj]
    rfl
  rw [h, h, e]

variable (hard) in
/-- The bond with both orientations. -/
def bd (x y : X) (M : ℕ) : Mat₂ hard M := mat hard M M (K2 hard x y) + mat hard M M (K2 hard y x)

theorem bd_nn (x y : X) : Nn (bd hard x y M) := (mat_nn (K2_pos x y) M).add (mat_nn (K2_pos y x) M)
theorem Tame.bd (x y : X) : Tame hard fun M => Soft.bd hard x y M := (Tame.K2 x y).add (Tame.K2 y x)

/-- Weights that are at most `a` outside a set cost at most `a²` times the flat cost and a rest. -/
theorem spread_le (h : Sys w U β) (x y : X) {W e : X → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hW : ∀ u, 0 ≤ W u) (he₀ : ∀ u, 0 ≤ e u) (he₁ : ∀ u, e u ≤ 1) (hle : ∀ u, W u ≤ a + b * e u) :
    av w U v β (fun M => qf hard W W (bd hard x y M)) ≤
      a ^ 2 * av w U v β (fun M => qf hard (fun _ => 1) (fun _ => 1) (bd hard x y M)) +
        (2 * a * b + b ^ 2) * av w U v β (fun M => qf hard e (fun _ => 1) (bd hard x y M)) := by
  have t₁ := Tame.qf (hard := hard) (fun _ => 1) (fun _ => 1) (Tame.bd x y)
  have t₂ := Tame.qf (hard := hard) e (fun _ => 1) (Tame.bd x y)
  rw [← av_smul h t₁, ← av_smul h t₂, ← av_add h (t₁.smul _) (t₂.smul _)]
  refine av_mono h (Tame.qf W W (Tame.bd x y)) ((t₁.smul _).add (t₂.smul _)) fun M => ?_
  have hn := bd_nn (hard := hard) (M := M) x y
  have h₁ := tr2_mono (v := v) h (qf_mono hW hle hW hle hn)
  have e₁ : qf hard (fun u => a + b * e u) (fun u => a + b * e u) (bd hard x y M) =
      ((a * a : ℝ) : ℂ) • qf hard (fun _ => 1) (fun _ => 1) (bd hard x y M) +
      ((a * b : ℝ) : ℂ) • qf hard (fun _ => 1) e (bd hard x y M) +
      (((b * a : ℝ) : ℂ) • qf hard e (fun _ => 1) (bd hard x y M) +
      ((b * b : ℝ) : ℂ) • qf hard e e (bd hard x y M)) := by
    rw [← qf_smul, ← qf_smul, ← qf_smul, ← qf_smul]
    simp only [mul_one]
    rw [qf_add_left, qf_add_right, qf_add_right]
  rw [e₁, tr2_add, tr2_add, tr2_add, tr2_smul, tr2_smul, tr2_smul, tr2_smul,
    tr2_qf_comm (fun _ => 1) e] at h₁
  have h₂ := tr2_mono (v := v) h (qf_mono he₀ (fun u => le_refl (e u)) he₀ he₁ hn)
  have h₃ := mul_le_mul_of_nonneg_left h₂ (mul_nonneg hb hb)
  rw [tr2_add, tr2_smul, tr2_smul]
  linarith

/-! ### Relabelling of a bond -/

variable (hard w U v β) in
/-- The anchor weight `1 / (S(x,u) S(y,u))`. -/
def wq (x y u : X) : ℝ := (symmCorr hard w U v β x u * symmCorr hard w U v β y u)⁻¹

section Hom

variable [AddCommGroup X] (t : Hom hard w U v)
include t

theorem symmCorr_trans (h : Sys w U β) (c x y : X) :
    symmCorr hard w U v β (c + x) (c + y) = symmCorr hard w U v β x y := by
  unfold symmCorr
  rw [corr_gr t h, corr_gr t h, corr_gr t h, corr_gr t h, t.hard]
  simp only [add_right_inj, add_sub_add_left_eq_sub, sub_self]

theorem bond_shift (h : Sys w U β) (c x y : X) :
    av w U v β (fun M => qf hard (wq hard w U v β (c + x) (c + y)) (wq hard w U v β (c + x) (c + y))
      (mat hard M M (K2 hard (c + x) (c + y)))) =
    av w U v β (fun M => qf hard (wq hard w U v β x y) (wq hard w U v β x y)
      (mat hard M M (K2 hard x y))) := by
  have e (M : ℕ) : tr2 w U v β (qf hard (wq hard w U v β (c + x) (c + y))
      (wq hard w U v β (c + x) (c + y)) (mat hard M M (K2 hard (c + x) (c + y)))) =
      tr2 w U v β (qf hard (wq hard w U v β x y) (wq hard w U v β x y)
        (mat hard M M (K2 hard x y))) := by
    have h₁ : (fun u => wq hard w U v β (c + x) (c + y) (Equiv.addLeft c u)) = wq hard w U v β x y := by
      funext u
      change (symmCorr hard w U v β (c + x) (c + u) * symmCorr hard w U v β (c + y) (c + u))⁻¹ = _
      rw [symmCorr_trans t h, symmCorr_trans t h]
      rfl
    have h₂ := rel₂_qf (M := M) (Equiv.addLeft c) (t.hard c) (wq hard w U v β (c + x) (c + y))
      (wq hard w U v β (c + x) (c + y)) (mat hard M M (K2 hard x y))
    rw [h₁, rel₂_K2] at h₂
    have h₃ := tr2_rel (β := β) (Equiv.addLeft c) (t.hard c) (t.w c) (t.U c) (t.v c)
      (qf hard (wq hard w U v β x y) (wq hard w U v β x y) (mat hard M M (K2 hard x y)))
    rw [h₂] at h₃
    exact h₃
  unfold av
  simp only [e]

/-! ### A small set of anchors -/

theorem bond_total (h : Sys w U β) (x y : X) (M : ℕ) :
    vol X * tr2 w U v β (bd hard x y M) ≤ 2 * M * tr2 (hard := hard) (M := M) w U v β 1 := by
  have := bond_average (β := β) (M := M) t h x y (Q := 1) conjTranspose_one fun c => map_one _
  rwa [Matrix.one_mul, Matrix.mul_one, Matrix.mul_one] at this

omit [AddCommGroup X] t in
/-- A weighted number operator is at most the total number. -/
theorem half_le (h : Sys w U β) {c : X → ℝ} (hc₀ : ∀ u, 0 ≤ c u) (hc₁ : ∀ u, c u ≤ 1) {T : Mat₂ hard M}
    (hT : Nn T) : tr2 w U v β ((1 / 2 : ℂ) • antiComm (Ym hard c M) T) ≤ M * tr2 w U v β T := by
  rw [← tr2_smul]
  refine tr2_mono h fun p q => ?_
  rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Ym_eq, antiComm_diagonal, smul_eq_mul,
    smul_eq_mul]
  have e : ((M : ℝ) : ℂ) * T p q - 1 / 2 * ((((yv c (occ p) : ℝ) : ℂ) + ((yv c (occ q) : ℝ) : ℂ)) * T p q) =
      ((M - (yv c (occ p) + yv c (occ q)) / 2 : ℝ) : ℂ) * T p q := by
    push_cast
    ring
  have hy (p : Sector₂ hard M) : yv c (occ p) ≤ M := by
    rw [← yv_one p]
    refine Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hc₁ u) (by positivity)
  rw [e]
  exact mul_nonneg (Complex.zero_le_real.mpr (by linarith [hy p, hy q])) (hT p q)

theorem part_cut (h : Sys w U β) {r r' δ : ℝ} (hr : 0 ≤ r) (hδ : 1 / vol X ≤ β * δ)
    (hz : Zp hard w U (fun x => v x - δ) β ≤ Real.exp (β * δ * r' * vol X) * Zp hard w U v β)
    {c : X → ℝ} (hc₀ : ∀ u, 0 ≤ c u) (hc₁ : ∀ u, c u ≤ 1) (x y : X) :
    av w U v β (fun M => qf hard c (fun _ => 1) (bd hard x y M)) ≤
      2 * r * vol X * av w U v β (fun M => (1 / 2 : ℂ) • antiComm (Ym hard c M) (bd hard x y M)) +
        12 * vol X ^ 2 * Real.exp (2 * r - 2 * (β * δ * (r - r') * vol X)) := by
  have hV := vol_pos (X := X)
  have hZ := Zp_pos (hard := hard) (v := v) h
  have hZ' := Zp_pos (hard := hard) (v := fun x => v x - δ) h
  set T := Real.exp (2 * r - β * δ * (2 * r) * vol X) with hT
  let H : ∀ M, Mat₂ hard M := fun M => (1 / 2 : ℂ) • antiComm (Ym hard c M) (bd hard x y M)
  have tH : Tame hard H := ((Tame.Ym c).anti (Tame.bd x y)).smul _
  have nH (M : ℕ) : Nn (H M) := (Nn.anti (Ym_nn hc₀) (bd_nn x y)).smul (by
    have : (0 : ℂ) ≤ ((1 / 2 : ℝ) : ℂ) := Complex.zero_le_real.mpr (by norm_num)
    simpa using this)
  have hterm (M : ℕ) : tr2 w U v β (qf hard c (fun _ => 1) (bd hard x y M)) ≤
      2 * r * vol X * tr2 w U v β (H M) +
        12 * vol X ^ 2 * (T * tr2 (hard := hard) (M := M) w U (fun x => v x - δ) β 1) := by
    have h₁ : tr2 w U v β (qf hard c (fun _ => 1) (bd hard x y M)) ≤ M * tr2 w U v β (H M) := by
      have a := tr2_part_le (hard := hard) (v := v) (M := M) h hc₀ x y
      have b := tr2_part_le (hard := hard) (v := v) (M := M) h hc₀ y x
      have e : H M = (1 / 2 : ℂ) • antiComm (Ym hard c M) (mat hard M M (K2 hard x y)) +
          (1 / 2 : ℂ) • antiComm (Ym hard c M) (mat hard M M (K2 hard y x)) := by
        change (1 / 2 : ℂ) • antiComm (Ym hard c M) (_ + _) = _
        unfold antiComm
        rw [← smul_add]
        congr 1
        noncomm_ring
      rw [bd, qf_add_bond, tr2_add, e, tr2_add]
      linarith
    have h₀ := tr2_nonneg (v := v) h (nH M)
    have hone := tr2_nonneg (hard := hard) (M := M) (v := v) h Nn.one
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    refine h₁.trans ?_
    rw [tr2_one_shift]
    by_cases hcut : (M : ℝ) ≤ 2 * r * vol X
    · have := mul_le_mul_of_nonneg_right hcut h₀
      have h₂ : 0 ≤ 12 * vol X ^ 2 * (T * (Real.exp (β * δ * M) *
        tr2 (hard := hard) (M := M) w U v β 1)) := by positivity
      linarith
    · have h₂ := weight_cut hV (by linarith : 0 ≤ 2 * r) hδ M (not_le.mp hcut)
      have hx : (0 : ℝ) ≤ M / vol X := by positivity
      have h₃ : (M / vol X) ^ 3 ≤ 6 * Real.exp (M / vol X) := by
        have := Real.pow_div_factorial_le_exp _ hx 3
        rw [div_le_iff₀ (by positivity)] at this
        have e : ((Nat.factorial 3 : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
        rw [e] at this
        linarith
      have h₄ := half_le (v := v) h hc₀ hc₁ (bd_nn (hard := hard) (M := M) x y)
      have h₅ := bond_total (β := β) t h x y M
      have h₆ : M * tr2 w U v β (H M) ≤
          2 * vol X ^ 2 * ((M / vol X) ^ 3 * tr2 (hard := hard) (M := M) w U v β 1) := by
        have a₁ : M * tr2 w U v β (H M) ≤ M * (M * tr2 w U v β (bd hard x y M)) :=
          mul_le_mul_of_nonneg_left h₄ hM
        have a₂ : tr2 w U v β (bd hard x y M) ≤
            2 * M * tr2 (hard := hard) (M := M) w U v β 1 / vol X := by
          rw [le_div_iff₀ hV]
          linarith
        have a₃ := mul_le_mul_of_nonneg_left a₂ (mul_nonneg hM hM)
        have e : 2 * vol X ^ 2 * ((M / vol X) ^ 3 * tr2 (hard := hard) (M := M) w U v β 1) =
            M * M * (2 * M * tr2 (hard := hard) (M := M) w U v β 1 / vol X) := by field_simp
        rw [e]
        linarith
      have h₇ := mul_le_mul_of_nonneg_right (h₃.trans (mul_le_mul_of_nonneg_left h₂
        (by norm_num : (0 : ℝ) ≤ 6))) hone
      have h₈ := mul_le_mul_of_nonneg_left h₇ (by positivity : 0 ≤ 2 * vol X ^ 2)
      have h₉ : 0 ≤ 2 * r * vol X * tr2 w U v β (H M) := by positivity
      linarith
  have hsum := hasSum_le hterm (av_hasSum h (Tame.qf c (fun _ => 1) (Tame.bd x y)))
    (((av_hasSum h tH).mul_left _).add (((tr2_one_hasSum (hard := hard)
      (v := fun x => v x - δ) h).mul_left T).mul_left _))
  have h₁ : T * Zp hard w U (fun x => v x - δ) β ^ 2 ≤
      Real.exp (2 * r - 2 * (β * δ * (r - r') * vol X)) * Zp hard w U v β ^ 2 := by
    have a := pow_le_pow_left₀ hZ'.le hz 2
    refine (mul_le_mul_of_nonneg_left a (Real.exp_pos _).le).trans (le_of_eq ?_)
    rw [mul_pow, ← mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]
    congr 2
    push_cast
    ring
  have h₂ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 12 * vol X ^ 2)
  refine le_of_mul_le_mul_left ?_ (pow_pos hZ 2)
  change _ ≤ Zp hard w U v β ^ 2 * (2 * r * vol X * av w U v β H + _)
  linarith

end Hom

end Bec.Soft

#print axioms Bec.Soft.spread_le
#print axioms Bec.Soft.bond_shift
#print axioms Bec.Soft.part_cut
