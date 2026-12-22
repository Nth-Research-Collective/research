import SoftAverage

/-! The cost of the flat flow. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {β : ℝ} {M : ℕ}

theorem Bm_star (c : X → ℝ) : (Bm hard c M)ᴴ = Bm hard c M := by
  rw [Bm, conjTranspose_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conjTranspose_smul, E2_star]
  congr 1
  exact Complex.conj_ofReal _

theorem K2_sum_sh : Sh hard (∑ z, K2 hard z z) 0 0 := Sh.sum _ fun z _ => K2_sh z z

theorem num_XX (M : ℕ) : ((M : ℝ) : ℂ) • (Xm hard M * Xm hard M) =
    ∑ u, ∑ y, mat hard M M (E2 hard u u * E2 hard y y * ∑ z, K2 hard z z) := by
  have h (u y : X) : mat hard M M (E2 hard u u * E2 hard y y * ∑ z, K2 hard z z) =
      ((M : ℝ) : ℂ) • (mat hard M M (E2 hard u u) * mat hard M M (E2 hard y y)) := by
    rw [← mat_mul _ K2_sum_sh (M := M) (by omega), ← mat_mul _ (E2_sh y y) (M := M) (by omega),
      mat_sum, K2_total, Matrix.mul_smul, Matrix.mul_one, Complex.ofReal_natCast]
  simp only [h, Xm, Bm, Complex.ofReal_one, one_smul]
  rw [Finset.sum_mul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.mul_sum, Finset.smul_sum]

theorem Tame.Xm : Tame hard fun M => Soft.Xm hard M := Tame.Bm _

theorem tame_mat {S : Op2 X} {T : Op2 X} (hS : Tame hard fun M => mat hard M M S)
    (hT : Tame hard fun M => mat hard M M T) (hs : Sh hard T 0 0) :
    Tame hard fun M => mat hard M M (S * T) :=
  (hS.mul hT).mono fun M => (congrArg norm (mat_mul S hs (M := M) (by omega)).symm).le

theorem av_XX (h : Sys w U β) :
    av w U v β (fun M => ((M : ℝ) : ℂ) • (Xm hard M * Xm hard M)) =
      ∑ u, ∑ y, sqv hard w U v β u y := by
  have hK : Tame hard fun M => mat hard M M (∑ z, K2 hard z z) :=
    (Tame.sum Finset.univ fun z _ => Tame.K2 (hard := hard) z z).mono fun M =>
      (congrArg norm (mat_sum _ _ _ _)).le
  have ht (u y : X) : Tame hard fun M =>
      mat hard M M (E2 hard u u * E2 hard y y * ∑ z, K2 hard z z) :=
    tame_mat (tame_mat (E2_EB u u) (E2_EB y y) (E2_sh y y)) hK K2_sum_sh
  have e : (fun M : ℕ => ((M : ℝ) : ℂ) • (Xm hard M * Xm hard M)) =
      fun M => ∑ u, ∑ y, mat hard M M (E2 hard u u * E2 hard y y * ∑ z, K2 hard z z) :=
    funext num_XX
  rw [e, av_sum h _ fun u _ => Tame.sum _ fun y _ => ht u y]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [av_sum h _ fun y _ => ht u y]
  exact Finset.sum_congr rfl fun y _ => sqv_has h u y

section Hom

variable [AddCommGroup X] (t : Hom hard w U v)
include t

theorem sqv_sum_le (h : Sys w U β) : ∑ u, ∑ y, sqv hard w U v β u y ≤
    vol X * (4 * ∑ r, gn hard w U v β r * gr hard w U v β r +
      2 * (gn hard w U v β 0 + vol X * gr hard w U v β 0 ^ 2)) := by
  have hN (u y : X) : corrN hard w U v β y u = corrN hard w U v β u y := by
    rw [corrN, corrN]
    simp only [gs_symm h y u]
  have hle (u y : X) : sqv hard w U v β u y ≤ 4 * (gn hard w U v β (y - u) * gr hard w U v β (y - u)) +
      if u = y then 2 * (gn hard w U v β 0 + vol X * gr hard w U v β 0 ^ 2) else 0 := by
    by_cases e : u = y
    · subst e
      have h₁ := sqv_self (hard := hard) (v := v) h u
      have h₂ : ∑ z, corr hard w U v β z z = vol X * gr hard w U v β 0 := by
        simp only [corr_gr t h, sub_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rfl
      rw [h₂, corrN_gn t, corr_gr t h, sub_self] at h₁
      rw [if_pos rfl, sub_self]
      linarith
    · rw [if_neg e, sqv_ne h e (hN u y), corrN_gn t, corr_gr t h]
      linarith
  have hs (u : X) : ∑ y, (4 * (gn hard w U v β (y - u) * gr hard w U v β (y - u)) +
      if u = y then 2 * (gn hard w U v β 0 + vol X * gr hard w U v β 0 ^ 2) else 0) =
      4 * ∑ r, gn hard w U v β r * gr hard w U v β r +
        2 * (gn hard w U v β 0 + vol X * gr hard w U v β 0 ^ 2) := by
    have e : ∑ y, gn hard w U v β (y - u) * gr hard w U v β (y - u) =
        ∑ r, gn hard w U v β r * gr hard w U v β r :=
      Equiv.sum_comp (Equiv.subRight u) fun r => gn hard w U v β r * gr hard w U v β r
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, if_pos (Finset.mem_univ _), e]
  refine (Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun y _ => hle u y).trans (le_of_eq ?_)
  simp only [hs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rfl

/-- The cost of the flat flow. -/
theorem flat_cost (h : Sys w U β) (x y : X) :
    av w U v β (fun M => qf hard (fun _ => 1) (fun _ => 1)
      (mat hard M M (K2 hard x y) + mat hard M M (K2 hard y x))) ≤
      8 * ∑ r, gn hard w U v β r * gr hard w U v β r +
        4 * (gn hard w U v β 0 + vol X * gr hard w U v β 0 ^ 2) + 4 * gr hard w U v β (y - x) := by
  have hV := vol_pos (X := X)
  have tK : Tame hard fun M => mat hard M M (K2 hard x y) + mat hard M M (K2 hard y x) :=
    (Tame.K2 x y).add (Tame.K2 y x)
  have tS : Tame hard fun M => Xm hard M * (mat hard M M (K2 hard x y) + mat hard M M (K2 hard y x)) *
      Xm hard M := (Tame.Xm.mul tK).mul Tame.Xm
  have h₁ := av_mono (v := v) h (Tame.qf (fun _ => 1) (fun _ => 1) tK) (tS.add tK) fun M => by
    rw [qf_add_bond, tr2_add, tr2_add, Matrix.mul_add, Matrix.add_mul, tr2_add, tr2_add]
    have a := tr2_mid_le (hard := hard) (v := v) (M := M) h x y
    have b := tr2_mid_le (hard := hard) (v := v) (M := M) h y x
    linarith
  rw [av_add h tS tK, av_add h (Tame.K2 x y) (Tame.K2 y x), av_K2 h, av_K2 h, corr_symm h y x,
    corr_gr t h] at h₁
  have h₂ := av_mono (v := v) h (tS.smul ((vol X : ℝ) : ℂ))
    (((Tame.Xm (hard := hard)).mul Tame.Xm).num.smul ((2 : ℝ) : ℂ)) fun M => by
      have hr (c : X) : rel₂ (Equiv.addLeft c) (t.hard c) M (Xm hard M) = Xm hard M :=
        rel₂_Bm (M := M) (Equiv.addLeft c) (t.hard c) fun _ => 1
      have := bond_average (β := β) t h x y (Q := Xm hard M) (Bm_star _) hr
      rw [tr2_smul, tr2_smul, tr2_smul]
      linarith
  rw [av_smul h tS, av_smul h ((Tame.Xm (hard := hard)).mul Tame.Xm).num, av_XX h] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (sqv_sum_le t h) zero_le_two)
  have h₄ := le_of_mul_le_mul_left (h₃.trans (le_of_eq (by ring :
    2 * (vol X * (4 * ∑ r, gn hard w U v β r * gr hard w U v β r +
      2 * (gn hard w U v β 0 + vol X * gr hard w U v β 0 ^ 2))) =
    vol X * (8 * ∑ r, gn hard w U v β r * gr hard w U v β r +
      4 * (gn hard w U v β 0 + vol X * gr hard w U v β 0 ^ 2))))) hV
  linarith

end Hom

end Bec.Soft

#print axioms Bec.Soft.flat_cost
