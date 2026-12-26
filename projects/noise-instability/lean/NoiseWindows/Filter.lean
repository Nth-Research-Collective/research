import NoiseWindows.Calculus

/-!
# The flat profile and the filter lemma

`G(s) = t³/(1+t)²` with `t = (s - 1/4)₊`. It vanishes for `s ≤ 1/4` and grows linearly.
If the deviation `w` of a linear filter from its target contracts at rate `A` up to an error `E`,
then `L G(‖w‖²) ≤ -A ‖w‖² G'(‖w‖²) + 42 E²/A`.
-/

noncomputable section

namespace NoiseWindows

/-- Positive part of `s - 1/4`. -/
def tp (s : ℝ) : ℝ := max (s - 1 / 4) 0

/-- The profile. -/
def Gf (s : ℝ) : ℝ := tp s ^ 3 / (1 + tp s) ^ 2
/-- Its derivative. -/
def Gf1 (s : ℝ) : ℝ := tp s ^ 2 * (tp s + 3) / (1 + tp s) ^ 3
/-- Its second derivative. -/
def Gf2 (s : ℝ) : ℝ := 6 * tp s / (1 + tp s) ^ 4

lemma tp_nonneg (s : ℝ) : 0 ≤ tp s := le_max_right _ _

/-- A function of `(s - a)₊` with vanishing value and derivative at `0` is differentiable. -/
lemma hasDerivAt_pos_part {h h' : ℝ → ℝ} {a : ℝ} (hh : ∀ t, 0 ≤ t → HasDerivAt h (h' t) t)
    (h0 : h 0 = 0) (h0' : h' 0 = 0) (s : ℝ) :
    HasDerivAt (fun s => h (max (s - a) 0)) (h' (max (s - a) 0)) s := by
  rcases lt_trichotomy s a with hs | hs | hs
  · have : (fun s => h (max (s - a) 0)) =ᶠ[nhds s] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds hs] with x hx
      rw [max_eq_right (by linarith [Set.mem_Iio.1 hx]), h0]
    rw [max_eq_right (by linarith), h0']
    exact (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq this
  · subst hs
    have key : HasDerivAt h 0 0 := by simpa [h0'] using hh 0 le_rfl
    simp only [sub_self, max_self, h0']
    rw [hasDerivAt_iff_isLittleO_nhds_zero] at key ⊢
    simp only [zero_add, h0, sub_zero, smul_zero, add_sub_cancel_left, sub_self, max_self] at key ⊢
    have hc : Filter.Tendsto (fun x : ℝ => max x 0) (nhds 0) (nhds 0) := by
      have : Continuous fun x : ℝ => max x 0 := by fun_prop
      simpa using this.tendsto 0
    refine (key.comp_tendsto hc).trans_isBigO ?_
    refine Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x => ?_)
    simp only [Function.comp, Real.norm_eq_abs, one_mul]
    rcases le_total x 0 with h | h
    · simp [max_eq_right h]
    · simp [max_eq_left h]
  · have : (fun s => h (max (s - a) 0)) =ᶠ[nhds s] fun s => h (s - a) := by
      filter_upwards [Ioi_mem_nhds hs] with x hx
      rw [max_eq_left (by linarith [Set.mem_Ioi.1 hx])]
    rw [max_eq_left (by linarith)]
    have h1 := (hh (s - a) (by linarith)).comp s ((hasDerivAt_id s).sub_const a)
    simp only [mul_one] at h1
    exact h1.congr_of_eventuallyEq this

lemma hasDerivAt_Gf (s : ℝ) : HasDerivAt Gf (Gf1 s) s := by
  refine hasDerivAt_pos_part (h := fun t => t ^ 3 / (1 + t) ^ 2)
    (h' := fun t => t ^ 2 * (t + 3) / (1 + t) ^ 3) (fun t ht => ?_) (by simp) (by simp) s
  have h1 : (1 + t) ≠ 0 := by positivity
  have := ((hasDerivAt_id t).pow 3).div (((hasDerivAt_id t).const_add 1).pow 2) (by simpa using h1)
  refine HasDerivAt.congr_deriv (show HasDerivAt (fun t : ℝ => t ^ 3 / (1 + t) ^ 2) _ t from this) ?_
  simp [id]; field_simp; ring

lemma hasDerivAt_Gf1 (s : ℝ) : HasDerivAt Gf1 (Gf2 s) s := by
  refine hasDerivAt_pos_part (h := fun t => t ^ 2 * (t + 3) / (1 + t) ^ 3)
    (h' := fun t => 6 * t / (1 + t) ^ 4) (fun t ht => ?_) (by simp) (by simp) s
  have h1 : (1 + t) ≠ 0 := by positivity
  have := (((hasDerivAt_id t).pow 2).mul ((hasDerivAt_id t).add_const 3)).div
    (((hasDerivAt_id t).const_add 1).pow 3) (by simpa using h1)
  refine HasDerivAt.congr_deriv
    (show HasDerivAt (fun t : ℝ => t ^ 2 * (t + 3) / (1 + t) ^ 3) _ t from this) ?_
  simp [id]; field_simp; ring

lemma continuous_tp : Continuous tp := by unfold tp; fun_prop

lemma continuous_Gf2 : Continuous Gf2 := by
  unfold Gf2
  refine (continuous_const.mul continuous_tp).div ((continuous_const.add continuous_tp).pow 4)
    fun s => ?_
  have := tp_nonneg s; positivity

lemma contDiff_two_of {g g1 g2 : ℝ → ℝ} (hg : ∀ t, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t, HasDerivAt g1 (g2 t) t) (hc : Continuous g2) : ContDiff ℝ 2 g := by
  have e1 : deriv g = g1 := funext fun t => (hg t).deriv
  have e2 : deriv g1 = g2 := funext fun t => (hg1 t).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hg t).differentiableAt, by simp, ?_⟩
  rw [e1, contDiff_one_iff_deriv, e2]
  exact ⟨fun t => (hg1 t).differentiableAt, hc⟩

lemma contDiff_Gf : ContDiff ℝ 2 Gf := contDiff_two_of hasDerivAt_Gf hasDerivAt_Gf1 continuous_Gf2

lemma Gf_nonneg (s : ℝ) : 0 ≤ Gf s := by have := tp_nonneg s; unfold Gf; positivity
lemma Gf1_nonneg (s : ℝ) : 0 ≤ Gf1 s := by have := tp_nonneg s; unfold Gf1; positivity
lemma Gf2_nonneg (s : ℝ) : 0 ≤ Gf2 s := by have := tp_nonneg s; unfold Gf2; positivity

lemma Gf_zero : Gf 0 = 0 := by norm_num [Gf, tp]

lemma Gf1_le_one (s : ℝ) : Gf1 s ≤ 1 := by
  have := tp_nonneg s
  unfold Gf1; rw [div_le_one (by positivity)]; nlinarith

/-- `s ≤ tp s + 1/4`, with equality where the profile is active. -/
lemma le_tp (s : ℝ) : s ≤ tp s + 1 / 4 := by
  have := le_max_left (s - 1 / 4) 0; unfold tp; linarith

lemma tp_eq (s : ℝ) (h : tp s ≠ 0) : s = tp s + 1 / 4 := by
  unfold tp at *
  rcases le_total (s - 1 / 4) 0 with h1 | h1
  · exact absurd (max_eq_right h1) h
  · rw [max_eq_left h1]; ring

/-- The profile is controlled by its dissipation `s G'(s)`. -/
lemma Gf_le (s : ℝ) : Gf s ≤ s * Gf1 s := by
  have ht := tp_nonneg s
  by_cases h : tp s = 0
  · simp [Gf, Gf1, h]
  have hs := tp_eq s h
  set t := tp s
  have : s * Gf1 s = (t + 1 / 4) * (t ^ 2 * (t + 3) / (1 + t) ^ 3) := by
    rw [Gf1]; change s * (t ^ 2 * (t + 3) / (1 + t) ^ 3) = _; rw [← hs]
  rw [this, Gf]; change t ^ 3 / (1 + t) ^ 2 ≤ _
  rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
  have : 0 ≤ t ^ 2 * (1 + t) ^ 2 * (2 * t ^ 0 * t + 3 / 4 + t / 4) := by positivity
  nlinarith

/-- Outside the unit ball the dissipation is at least `1/4`. -/
lemma dis_ge (s : ℝ) (hs : 1 ≤ s) : 1 / 4 ≤ s * Gf1 s := by
  have ht : tp s = s - 1 / 4 := by unfold tp; rw [max_eq_left (by linarith)]
  have h3 : 3 / 4 ≤ tp s := by rw [ht]; linarith
  have : 1 / 4 ≤ Gf1 s := by
    unfold Gf1; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_nonneg (tp s), sq_nonneg (tp s - 3 / 4), mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3), mul_nonneg (mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h3)) (sub_nonneg.2 h3)]
  nlinarith [Gf1_nonneg s]

/-- Outside the unit ball the profile is at least `1/16`. -/
lemma Gf_ge (s : ℝ) (hs : 1 ≤ s) : 1 / 16 ≤ Gf s := by
  have ht : tp s = s - 1 / 4 := by unfold tp; rw [max_eq_left (by linarith)]
  have h3 : 3 / 4 ≤ tp s := by rw [ht]; linarith
  unfold Gf; rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  nlinarith [sq_nonneg (tp s), mul_nonneg (sub_nonneg.2 h3) (sq_nonneg (tp s))]

/-- `s ≤ 4 G(s) + 2`: the profile grows linearly. -/
lemma le_Gf (s : ℝ) : s ≤ 4 * Gf s + 2 := by
  have ht := tp_nonneg s
  have hs := le_tp s
  have : tp s ≤ 4 * Gf s + 7 / 4 := by
    unfold Gf
    set t := tp s
    have h : 4 * (t ^ 3 / (1 + t) ^ 2) = 4 * t ^ 3 / (1 + t) ^ 2 := by ring
    rw [h, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (t - 1), mul_nonneg ht (sq_nonneg (t - 1)), pow_nonneg ht 3]
  linarith

/-- The noise and error weights are controlled by the dissipation. -/
lemma weight_sq_le {s : ℝ} (hs : 0 ≤ s) :
    (2 * Real.sqrt s * Gf1 s + Gf1 s + 2 * s * Gf2 s) ^ 2 ≤ 168 * (s * Gf1 s) := by
  have ht := tp_nonneg s
  by_cases h : tp s = 0
  · simp [Gf2, Gf1, h]
  have hs' := tp_eq s h
  have h1 := Gf1_nonneg s
  have h2 := Gf1_le_one s
  have hq : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs
  have a1 : (2 * Real.sqrt s * Gf1 s) ^ 2 ≤ 4 * (s * Gf1 s) := by
    calc (2 * Real.sqrt s * Gf1 s) ^ 2 = 4 * (s * Gf1 s) * Gf1 s := by rw [mul_pow, mul_pow, hq]; ring
      _ ≤ 4 * (s * Gf1 s) * 1 := by gcongr
      _ = _ := by ring
  have a2 : Gf1 s ^ 2 ≤ 4 * (s * Gf1 s) := by nlinarith [mul_nonneg ht h1]
  have a3 : (2 * s * Gf2 s) ^ 2 ≤ 48 * (s * Gf1 s) := by
    have e1 : (2 * s * Gf2 s) ^ 2 = s * (144 * s * tp s ^ 2 / (1 + tp s) ^ 8) := by
      unfold Gf2; field_simp; ring
    have e2 : 48 * (s * Gf1 s) = s * (48 * (tp s ^ 2 * (tp s + 3)) / (1 + tp s) ^ 3) := by
      unfold Gf1; ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ hs
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have h5 : 144 * s ≤ 48 * (tp s + 3) * (1 + tp s) ^ 5 := by
      have : 1 + 5 * tp s ≤ (1 + tp s) ^ 5 := by
        have := one_add_mul_le_pow (a := tp s) (by linarith) 5
        push_cast at this; linarith
      nlinarith [mul_le_mul_of_nonneg_left this (by linarith : (0:ℝ) ≤ tp s + 3), sq_nonneg (tp s)]
    calc 144 * s * tp s ^ 2 * (1 + tp s) ^ 3 = (144 * s) * (tp s ^ 2 * (1 + tp s) ^ 3) := by ring
      _ ≤ (48 * (tp s + 3) * (1 + tp s) ^ 5) * (tp s ^ 2 * (1 + tp s) ^ 3) := by gcongr
      _ = _ := by ring
  nlinarith [sq_nonneg (2 * Real.sqrt s * Gf1 s - Gf1 s), sq_nonneg (Gf1 s - 2 * s * Gf2 s),
    sq_nonneg (2 * Real.sqrt s * Gf1 s - 2 * s * Gf2 s)]

section filter

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- **Filter lemma.** -/
theorem filter_lemma {b : Eu ι → Eu ι} {s : ℝ} (hs : 0 ≤ s) {w : Eu ι → W} (hw : ContDiff ℝ 2 w)
    (S : Eu ι) {A E : ℝ} (hA : 0 < A)
    (h1 : inner ℝ (w S) (gen b s w S) ≤ -A * ‖w S‖ ^ 2 + E * ‖w S‖)
    (h2 : s * ∑ i, ‖pd i w S‖ ^ 2 ≤ E) :
    gen b s (fun S => Gf (‖w S‖ ^ 2)) S
      ≤ -A * (‖w S‖ ^ 2 * Gf1 (‖w S‖ ^ 2)) + 42 * E ^ 2 / A := by
  have hF : ContDiff ℝ 2 fun S => ‖w S‖ ^ 2 := hw.norm_sq ℝ
  rw [gen_comp hF hasDerivAt_Gf hasDerivAt_Gf1, gen_norm_sq hw]
  have h3 := sum_pd_norm_sq_le hw S
  set n := ‖w S‖ with hn
  have hn0 : 0 ≤ n := norm_nonneg _
  set q := ∑ i, ‖pd i w S‖ ^ 2
  have hq0 : 0 ≤ q := Finset.sum_nonneg fun i _ => by positivity
  have hE : 0 ≤ E := le_trans (by positivity) h2
  have g1 := Gf1_nonneg (n ^ 2)
  have g2 := Gf2_nonneg (n ^ 2)
  have hw2 := weight_sq_le (s := n ^ 2) (by positivity)
  rw [Real.sqrt_sq hn0] at hw2
  set u := 2 * n * Gf1 (n ^ 2) + Gf1 (n ^ 2) + 2 * n ^ 2 * Gf2 (n ^ 2) with hu
  have t1 : Gf1 (n ^ 2) * (2 * inner ℝ (w S) (gen b s w S) + s * q)
      ≤ Gf1 (n ^ 2) * (2 * (-A * n ^ 2 + E * n) + E) := by gcongr
  have t2 : s / 2 * (Gf2 (n ^ 2) * ∑ i, pd i (fun S => ‖w S‖ ^ 2) S ^ 2)
      ≤ 2 * n ^ 2 * Gf2 (n ^ 2) * E := by
    calc s / 2 * (Gf2 (n ^ 2) * ∑ i, pd i (fun S => ‖w S‖ ^ 2) S ^ 2)
        ≤ s / 2 * (Gf2 (n ^ 2) * (4 * n ^ 2 * q)) := by gcongr
      _ = 2 * n ^ 2 * Gf2 (n ^ 2) * (s * q) := by ring
      _ ≤ _ := by gcongr
  have t3 : E * u ≤ A * (n ^ 2 * Gf1 (n ^ 2)) + 42 * E ^ 2 / A := by
    have : 42 * E ^ 2 / A = 42 * E ^ 2 * A⁻¹ := by rw [div_eq_mul_inv]
    have hA' : A * A⁻¹ = 1 := mul_inv_cancel₀ hA.ne'
    have hAi : 0 < A⁻¹ := inv_pos.2 hA
    have h4 : A⁻¹ * u ^ 2 * E ^ 2 ≤ A⁻¹ * (168 * (n ^ 2 * Gf1 (n ^ 2))) * E ^ 2 := by gcongr
    by_cases hd : n ^ 2 * Gf1 (n ^ 2) = 0
    · have : u = 0 := by
        rw [hd, mul_zero] at hw2; exact pow_eq_zero_iff (two_ne_zero) |>.1 (le_antisymm hw2 (sq_nonneg _))
      rw [this, hd]; simp; positivity
    · have hd' : 0 < n ^ 2 * Gf1 (n ^ 2) := lt_of_le_of_ne (by positivity) (Ne.symm hd)
      set D := n ^ 2 * Gf1 (n ^ 2)
      have hu0 : 0 ≤ u := by positivity
      -- `(E u)² ≤ 168 D E² ≤ (A D + 42 E²/A)²`
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      calc (E * u) ^ 2 = E ^ 2 * u ^ 2 := by ring
        _ ≤ E ^ 2 * (168 * D) := by gcongr
        _ = 4 * (A * D) * (42 * E ^ 2 / A) := by field_simp; ring
        _ ≤ (A * D + 42 * E ^ 2 / A) ^ 2 := by nlinarith [sq_nonneg (A * D - 42 * E ^ 2 / A)]
  calc _ ≤ Gf1 (n ^ 2) * (2 * (-A * n ^ 2 + E * n) + E) + 2 * n ^ 2 * Gf2 (n ^ 2) * E :=
        add_le_add t1 t2
    _ = -(2 * A) * (n ^ 2 * Gf1 (n ^ 2)) + E * u := by rw [hu]; ring
    _ ≤ _ := by linarith

end filter

end NoiseWindows
