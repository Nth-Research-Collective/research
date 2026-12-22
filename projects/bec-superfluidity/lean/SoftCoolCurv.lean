import SoftCool

/-! The curvature is nonnegative and converges on cooling. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Topology
open Matrix ChallengeSoft Filter

namespace Bec.Soft

open Cooling Pairing Challenge

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ} {b : ℝ} {a : X → X → ℝ}

theorem curvature_nonneg (h : Sys w U b) (ha : ChallengeSoft.IsAntisymm a) :
    0 ≤ curvature hard w U v a b := by
  have hz := Zp_pos (hard := hard) (v := v) h
  have hb := h.hb
  have s₁ := Complex.hasSum_re (double_hasSum (hard := hard) (v := v) h (mild_P0 w a))
  have s₂ := Complex.hasSum_re (current_hasSum (hard := hard) (v := v) h ha)
  have r (z : ℂ) : (2 * (Zp hard w U v b : ℂ) * z).re = 2 * Zp hard w U v b * z.re := by
    rw [show (2 * (Zp hard w U v b : ℂ)) = ((2 * Zp hard w U v b : ℝ) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [r] at s₁ s₂
  have hcurv := curvature_eq (hard := hard) (v := v) h ha
  have hn := ((s₁.mul_left b).add (s₂.mul_left (b ^ 2))).nonneg fun M => by
    have hq := level_quadratic (hard := hard) w U v b a (fun _ _ _ => 0) hb.le h.hw h.hd
      (fun x => (h.hU x).le) 1 0 M
    have e₁ : ((1 : ℝ) : ℂ) • curA w a hard M + ((0 : ℝ) : ℂ) • curB w (fun _ _ _ => 0) hard M =
        curA w a hard M := by
      rw [Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero]
    have e₂ : ((1 ^ 2 : ℝ) : ℂ) • quadA w a hard M +
        ((2 * 1 * 0 : ℝ) : ℂ) • quadX w a (fun _ _ _ => 0) hard M +
        ((0 ^ 2 : ℝ) : ℂ) • quadB w (fun _ _ _ => 0) hard M = block₂ (double (P0 w a)) M := by
      rw [quadA_eq, one_pow, mul_zero, zero_pow two_ne_zero, Complex.ofReal_one, one_smul,
        Complex.ofReal_zero, zero_smul, zero_smul, add_zero, add_zero]
    rw [e₁, e₂] at hq
    exact hq
  have key : 0 ≤ (2 * b * Zp hard w U v b ^ 2) * curvature hard w U v a b := by
    refine hn.trans (le_of_eq ?_)
    linear_combination (-(2 * b * Zp hard w U v b)) * hcurv
  exact (mul_nonneg_iff_of_pos_left (by positivity)).mp key

theorem J0_star (h : Sys w U b) (ha : ChallengeSoft.IsAntisymm a) (N : ℕ) :
    (block (hard := hard) (J0 w a) N)ᴴ = -block (J0 w a) N := by
  ext p q
  rw [Matrix.conjTranspose_apply, Matrix.neg_apply, block, block, J0, J0, star_sum,
    ← Finset.sum_neg_distrib]
  simp only [star_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hr : star (hop y x q.1 p.1) = hop x y p.1 q.1 := by
    rw [hop_symm y x]
    exact Complex.conj_eq_iff_im.mpr (Complex.le_def.mp (hop_nonneg x y p.1 q.1)).2.symm
  rw [star_mul', hr, h.hs y x, ha x y]
  have : star ((w x y * -a x y : ℝ) : ℂ) = -((w x y * a x y : ℝ) : ℂ) := by
    refine (Complex.conj_ofReal _).trans ?_
    push_cast
    ring
  rw [this, neg_mul]

/-! ### Pairs of levels -/

variable (hard) in
/-- The weight of a pair of levels in the current response. -/
def cc (h : Sys w U 1) (v : X → ℝ) (a : X → X → ℝ) (N : ℕ) (i j : Sector hard N) : ℝ :=
  (eig (Hm_herm (hard := hard) (v := v) h N) (block (J0 w a) N) i j *
    eig (Hm_herm (hard := hard) (v := v) h N) (block (J0 w a) N) j i).re

theorem cc_nonpos (h : Sys w U 1) (ha : ChallengeSoft.IsAntisymm a) (N : ℕ) (i j : Sector hard N) :
    cc hard h v a N i j ≤ 0 := anti_entry _ (J0_star h ha N) i j

variable (hard) in
def cb (w : X → X → ℝ) (a : X → X → ℝ) (N : ℕ) : ℝ :=
  ((Fintype.card (Sector hard N) : ℝ) ^ 2 * ‖block (hard := hard) (J0 w a) N‖) ^ 2

theorem cc_abs (h : Sys w U 1) (N : ℕ) (i j : Sector hard N) :
    |cc hard h v a N i j| ≤ cb hard w a N := by
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, cb, pow_two]
  exact mul_le_mul (eig_entry _ _ _ _) (eig_entry _ _ _ _) (norm_nonneg _) (by positivity)

theorem cb_EB : EB (cb hard w a) := by
  have hc := card_EB (hard := hard)
  have h₁ : EB fun N => (Fintype.card (Sector hard N) : ℝ) ^ 2 * ‖block (hard := hard) (J0 w a) N‖ :=
    ((hc.mul hc fun N => Nat.cast_nonneg _).mul (mild_J0 w a).block fun N => norm_nonneg _).mono
      fun N => by rw [pow_two]
  exact (h₁.mul h₁ fun N => by positivity).mono fun N => by rw [cb, pow_two]

/-- The bound for sums over pairs of levels. -/
def pb (h : Sys w U 1) (v : X → ℝ) (hard : X → Bool) (a : X → X → ℝ) (E₀ g : ℝ) (N : ℕ) : ℝ :=
  ∑ i : Sector hard N, ∑ j : Sector hard N, cb hard w a N * ((1 + 1 / g) *
    (Real.exp (-(En h v hard N i - E₀)) + Real.exp (-(En h v hard N j - E₀))))

theorem pb_summable (h : Sys w U 1) (E₀ : ℝ) {g : ℝ} (hg : 0 < g) :
    Summable (pb h v hard a E₀ g) := by
  have e (N : ℕ) : pb h v hard a E₀ g N = 2 * (1 + 1 / g) * Real.exp E₀ *
      (zs hard w U v 1 N * (Fintype.card (Sector hard N) * cb hard w a N)) := by
    have h₁ (i : Sector hard N) : Real.exp (-(En h v hard N i - E₀)) =
        Real.exp E₀ * Real.exp (-1 * En h v hard N i) := by
      rw [← Real.exp_add]; congr 1; ring
    unfold pb
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    simp only [h₁, ← Finset.mul_sum, ← zs_spec h]
    ring
  refine Summable.congr ?_ fun N => (e N).symm
  refine Summable.mul_left _ (Decay.summable ((zs_decay h).mul_EB ((card_EB (hard := hard)).mul
    cb_EB fun N => sq_nonneg _) fun N => ?_) fun N => mul_nonneg (zs_nonneg h N) ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
  · exact mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- A sum over pairs with bounded factors. -/
theorem pair_bound (h : Sys w U 1) {E₀ g : ℝ} (N : ℕ) {k : Sector hard N → Sector hard N → ℝ}
    (hk : ∀ i j, |k i j| ≤ (1 + 1 / g) *
      (Real.exp (-(En h v hard N i - E₀)) + Real.exp (-(En h v hard N j - E₀)))) :
    ‖∑ i, ∑ j, cc hard h v a N i j * k i j‖ ≤ pb h v hard a E₀ g N := by
  rw [Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul (cc_abs h N i j) (hk i j) (abs_nonneg _) (sq_nonneg _)

open Classical in
/-- The current response converges on cooling. The part that grows with `b` vanishes because the
curvature is nonnegative. -/
theorem curvature_cool (h : Sys w U 1) (ha : ChallengeSoft.IsAntisymm a) :
    ∃ l, Tendsto (fun b => curvature hard w U v a b) atTop (𝓝 l) := by
  obtain ⟨E₀, g, hg, hex, hE⟩ := ground h v hard
  have hE' (N : ℕ) (i : Sector hard N) : En h v hard N i - E₀ = 0 ∨ g ≤ En h v hard N i - E₀ := by
    rcases hE N i with e | e
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  obtain ⟨P, hP⟩ := Qs_tendsto (hard := hard) (v := v) h hg hE (T := fun N => block (P0 w a) N)
    (mild_P0 w a).block
  obtain ⟨D, hD⟩ := Qs_tendsto (hard := hard) (v := v) h hg hE (T := fun _ => 1) one_EB
  have hD₁ : 1 ≤ D := ge_of_tendsto hD (by
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact Ds_ge h hex hb)
  let low : ∀ N, Sector hard N → Sector hard N → Prop := fun N i j =>
    En h v hard N i - E₀ = 0 ∧ En h v hard N j - E₀ = 0
  let kr : ℝ → ∀ N, Sector hard N → Sector hard N → ℝ := fun b N i j => if low N i j then 0 else
    b * dd (-b * (En h v hard N i - E₀)) (-b * (En h v hard N j - E₀))
  let k₀ : ∀ N, Sector hard N → Sector hard N → ℝ := fun N i j => if low N i j then 1 else 0
  let Rb : ℝ → ℕ → ℝ := fun b N => ∑ i, ∑ j, cc hard h v a N i j * kr b N i j
  let Γ : ℕ → ℝ := fun N => ∑ i, ∑ j, cc hard h v a N i j * k₀ N i j
  have hpos (N : ℕ) (i j : Sector hard N) : 0 ≤ (1 + 1 / g) *
      (Real.exp (-(En h v hard N i - E₀)) + Real.exp (-(En h v hard N j - E₀))) := by positivity
  have hR (b : ℝ) (hb : 1 ≤ b) (N : ℕ) : ‖Rb b N‖ ≤ pb h v hard a E₀ g N := by
    refine pair_bound h N fun i j => ?_
    change |if low N i j then 0 else _| ≤ _
    split_ifs with hl
    · rw [abs_zero]; exact hpos N i j
    · exact dd_bound hg hb (hE' N i) (hE' N j) hl
  have hΓ (N : ℕ) : ‖Γ N‖ ≤ pb h v hard a E₀ g N := by
    refine pair_bound h N fun i j => ?_
    change |if low N i j then (1 : ℝ) else 0| ≤ _
    split_ifs with hl
    · rw [hl.1, hl.2, neg_zero, Real.exp_zero, abs_one]
      have : 0 < 1 / g := by positivity
      linarith
    · rw [abs_zero]; exact hpos N i j
  have hsum := pb_summable (v := v) (hard := hard) (a := a) h E₀ hg
  have hΓs : Summable Γ := Summable.of_norm_bounded hsum hΓ
  have hRlim : ∃ l, Tendsto (fun b => ∑' N, Rb b N) atTop (𝓝 l) := by
    have hk (N : ℕ) (i j : Sector hard N) : ∃ l, Tendsto (fun b => kr b N i j) atTop (𝓝 l) := by
      by_cases hl : low N i j
      · exact ⟨0, tendsto_const_nhds.congr fun b => (if_pos hl).symm⟩
      · obtain ⟨l, hl'⟩ := dd_tendsto hg (hE' N i) (hE' N j) hl
        exact ⟨l, hl'.congr fun b => (if_neg hl).symm⟩
    choose l hl using hk
    refine ⟨∑' N, ∑ i, ∑ j, cc hard h v a N i j * l N i j, ?_⟩
    refine tendsto_tsum_of_dominated_convergence hsum (fun N => ?_) ?_
    · exact tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => (hl N i j).const_mul _
    · filter_upwards [eventually_ge_atTop 1] with b hb N
      exact hR b hb N
  obtain ⟨R, hRt⟩ := hRlim
  -- the curvature in terms of the scaled sums
  have hcurv (b : ℝ) (hb : 1 ≤ b) : curvature hard w U v a b * Ds h v hard E₀ b =
      ∑' N, Qs hard h v E₀ (fun N => block (P0 w a) N) b N + b * ∑' N, Γ N + ∑' N, Rb b N := by
    have hb₀ : 0 < b := by linarith
    have h₁ := curvature_eq (hard := hard) (v := v) (h.at hb₀) ha
    have h₂ := (Complex.hasSum_re (tt_hasSum (hard := hard) (v := v) (h.at hb₀) (mild_P0 w a))).tsum_eq
    have h₃ := (Complex.hasSum_re (kt_hasSum (hard := hard) (v := v) (a := a) (h.at hb₀)
      (mild_J0 w a))).tsum_eq
    have h₄ (N : ℕ) : b * (pair (block (hard := hard) (T0 w U v b) N) (block (J0 w a) N)
        (block (J0 w a) N)).re = Real.exp (-b * E₀) * (b * Γ N + Rb b N) := by
      have e₁ : (pair (block (hard := hard) (T0 w U v b) N) (block (J0 w a) N) (block (J0 w a) N)).re =
          ∑ i, ∑ j, cc hard h v a N i j * dd (-b * En h v hard N i) (-b * En h v hard N j) :=
        pair_spectral (Hm_herm (hard := hard) (v := v) h N) b (block (J0 w a) N)
      change _ = Real.exp (-b * E₀) * (b * ∑ i, ∑ j, _ + ∑ i, ∑ j, _)
      rw [e₁]
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have e₂ : dd (-b * En h v hard N i) (-b * En h v hard N j) = Real.exp (-b * E₀) *
          dd (-b * (En h v hard N i - E₀)) (-b * (En h v hard N j - E₀)) := by
        rw [← dd_shift]
        congr 1 <;> ring
      rw [e₂]
      change _ = _ * (b * (_ * if low N i j then 1 else 0) + _ * if low N i j then 0 else _)
      split_ifs with hl
      · rw [hl.1, hl.2, dd, if_pos rfl, mul_zero, Real.exp_zero]
        ring
      · ring
    have hbR : Summable (Rb b) := Summable.of_norm_bounded hsum (hR b hb)
    have h₅ : b * (kt w U v a b (J0 w a : Config hard → Config hard → ℂ)).re =
        Real.exp (-b * E₀) * (b * ∑' N, Γ N + ∑' N, Rb b N) := by
      rw [← h₃, ← tsum_mul_left, ← tsum_mul_left, ← (hΓs.mul_left b).tsum_add hbR, ← tsum_mul_left]
      exact tsum_congr h₄
    have h₆ : (tt w U v b (P0 w a : Config hard → Config hard → ℂ)).re =
        Real.exp (-b * E₀) * ∑' N, Qs hard h v E₀ (fun N => block (P0 w a) N) b N := by
      rw [← h₂, ← tsum_mul_left]
      exact tsum_congr fun N => Qs_eq h E₀ (fun N => block (P0 w a) N) b N
    rw [Zp_Ds h E₀ hb₀, h₅, h₆] at h₁
    refine mul_left_cancel₀ (Real.exp_pos (-b * E₀)).ne' ?_
    linarith
  -- the growing part vanishes
  have hΓ₀ : ∑' N, Γ N = 0 := by
    refine le_antisymm (tsum_nonpos fun N => Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
      mul_nonpos_of_nonpos_of_nonneg (cc_nonpos h ha N i j) ?_) ?_
    · change (0 : ℝ) ≤ if low N i j then 1 else 0
      split_ifs <;> norm_num
    · have hlim : Tendsto (fun b : ℝ => (∑' N, Qs hard h v E₀ (fun N => block (P0 w a) N) b N +
          ∑' N, Rb b N) / b) atTop (𝓝 0) := (hP.add hRt).div_atTop tendsto_id
      have hge : ∀ᶠ b : ℝ in atTop, -∑' N, Γ N ≤ (∑' N, Qs hard h v E₀ (fun N => block (P0 w a) N) b N +
          ∑' N, Rb b N) / b := by
        filter_upwards [eventually_ge_atTop 1] with b hb
        have hb₀ : 0 < b := by linarith
        have h₁ := mul_nonneg (curvature_nonneg (hard := hard) (v := v) (h.at hb₀) ha)
          (zero_le_one.trans (Ds_ge (hard := hard) (v := v) h hex hb₀))
        rw [hcurv b hb] at h₁
        rw [le_div_iff₀ hb₀]
        linarith
      have := ge_of_tendsto hlim hge
      linarith
  refine ⟨(P + R) / D, ((hP.add hRt).div hD (by linarith)).congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with b hb
  have hD₀ : 0 < Ds h v hard E₀ b := lt_of_lt_of_le one_pos (Ds_ge h hex (by linarith))
  have h₁ := hcurv b hb
  rw [hΓ₀, mul_zero, add_zero] at h₁
  change (_ + _) / Ds h v hard E₀ b = _
  rw [← h₁, mul_div_cancel_right₀ _ hD₀.ne']

end Bec.Soft

#print axioms Bec.Soft.curvature_nonneg
#print axioms Bec.Soft.curvature_cool
