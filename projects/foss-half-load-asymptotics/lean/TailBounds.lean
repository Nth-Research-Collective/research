import Critical
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section RegularVariationCore

lemma tail_antitone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) : Antitone (tail μ X) := by
  intro x y hxy
  unfold tail
  exact ENNReal.toReal_mono (measure_ne_top μ _)
    (measure_mono (fun ω hω => lt_of_le_of_lt hxy hω))

lemma tail_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (X : Ω → ℝ) (x : ℝ) :
    0 ≤ tail μ X x :=
  ENNReal.toReal_nonneg

lemma regularServiceTail_pos {α : ℝ} {F : ℝ → ℝ} (hF : RegularServiceTail α F) :
    ∀ᶠ x in atTop, 0 < F x := by
  rcases hF with ⟨ℓ, ⟨hℓ_pos, _⟩, hF_eq⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hℓ_pos, hF_eq] with x hx0 hℓx hEq
  rw [hEq]
  exact mul_pos (Real.rpow_pos_of_pos hx0 _) hℓx

lemma regularServiceTail_ratio {α : ℝ} {F : ℝ → ℝ} (hF : RegularServiceTail α F)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x => F (u * x) / F x) atTop (𝓝 (u ^ (-α))) := by
  rcases hF with ⟨ℓ, ⟨_, hℓ_sv⟩, hF_eq⟩
  have h1 : Tendsto (fun x => u ^ (-α) * (ℓ (u * x) / ℓ x)) atTop (𝓝 (u ^ (-α) * 1)) :=
    (hℓ_sv u hu).const_mul (u ^ (-α))
  rw [mul_one] at h1
  refine h1.congr' ?_
  have hux : ∀ᶠ x in atTop, F (u * x) = (u * x) ^ (-α) * ℓ (u * x) :=
    (tendsto_id.const_mul_atTop hu).eventually hF_eq
  filter_upwards [eventually_gt_atTop (0 : ℝ), hF_eq, hux] with x hx0 hFx hFux
  rw [hFx, hFux, Real.mul_rpow hu.le hx0.le]
  have hxpow : x ^ (-α) ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos hx0 _)
  field_simp [hxpow]

lemma regularServiceTail_H_ratio {α : ℝ} {F : ℝ → ℝ} (hF : RegularServiceTail α F)
    {u : ℝ} (hu : 0 < u) :
    Tendsto (fun x => H F (u * x) / H F x) atTop (𝓝 (u ^ (-(α - 1)))) := by
  have h1 : Tendsto (fun x => u * (F (u * x) / F x)) atTop (𝓝 (u * u ^ (-α))) :=
    (regularServiceTail_ratio hF hu).const_mul u
  have hpow : u * u ^ (-α) = u ^ (-(α - 1)) := by
    calc
      u * u ^ (-α) = u ^ (1 : ℝ) * u ^ (-α) := by rw [Real.rpow_one]
      _ = u ^ (1 + -α) := by rw [← Real.rpow_add hu]
      _ = u ^ (-(α - 1)) := by ring_nf
  rw [hpow] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
  unfold H
  field_simp [hx0.ne']

/-- Uniform convergence on compact positive intervals `[a, b]` by geometric mesh and
    monotonicity (`foundations.tex` Section 1.4). -/
lemma regularServiceTail_uniform_compact {α : ℝ} (hα : 0 < α) {F : ℝ → ℝ}
    (hanti : Antitone F) (hF : RegularServiceTail α F)
    {a b ε : ℝ} (ha : 0 < a) (_hab : a ≤ b) (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ u ∈ Set.Icc a b, |F (u * x) / F x - u ^ (-α)| ≤ ε := by
  have hcont : ContinuousAt (fun r : ℝ => r ^ α) 1 :=
    Real.continuousAt_rpow_const 1 α (Or.inl one_ne_zero)
  have hlim : Tendsto (fun r : ℝ => (r ^ α - 1) * a ^ (-α)) (𝓝 1) (𝓝 0) := by
    have h1 := (hcont.tendsto.sub (tendsto_const_nhds (x := (1 : ℝ)))).mul_const (a ^ (-α))
    simpa [Real.one_rpow] using h1
  obtain ⟨δ, hδ_pos, hδ_mem⟩ := Metric.tendsto_nhds_nhds.mp hlim (ε / 2) (by linarith)
  let r : ℝ := 1 + δ / 2
  have hr_gt1 : 1 < r := by simp only [r]; linarith
  have hr_pos : 0 < r := by linarith
  have hr_small : (r ^ α - 1) * a ^ (-α) ≤ ε / 2 := by
    have hdist : dist r 1 < δ := by
      rw [Real.dist_eq]
      simp only [r, add_sub_cancel_left, abs_of_pos (by linarith : 0 < δ / 2)]
      linarith
    have hval := hδ_mem hdist
    rw [Real.dist_eq, sub_zero] at hval
    exact (le_abs_self _).trans hval.le
  obtain ⟨N, hN⟩ := (tendsto_pow_atTop_atTop_of_one_lt hr_gt1).eventually_ge_atTop (b / a) |>.exists
  let M : ℕ := N + 1
  have hM_bound : b ≤ a * r ^ M := by
    have h1 : b ≤ a * r ^ N := by rwa [div_le_iff₀ ha, mul_comm] at hN
    have h2 : r ^ N ≤ r ^ M := pow_le_pow_right₀ hr_gt1.le (Nat.le_succ N)
    exact h1.trans (mul_le_mul_of_nonneg_left h2 ha.le)
  have hmesh_ev : ∀ j : Fin (M + 1),
      ∀ᶠ x in atTop, |F ((a * r ^ (j : ℕ)) * x) / F x - (a * r ^ (j : ℕ)) ^ (-α)| ≤ ε / 2 := by
    intro j
    have huj : 0 < a * r ^ (j : ℕ) := mul_pos ha (pow_pos hr_pos _)
    filter_upwards [Metric.tendsto_nhds.mp (regularServiceTail_ratio hF huj) (ε / 2) (by linarith)]
      with x hx
    exact le_of_lt (by simpa [Real.dist_eq] using hx)
  filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF,
      Filter.eventually_all.mpr hmesh_ev] with x hx0 hFx_pos hmesh
  intro u hu
  -- Find j < M with a * r^j ≤ u ≤ a * r^(j+1)
  have hex_j : ∃ j < M, a * r ^ j ≤ u ∧ u ≤ a * r ^ (j + 1) := by
    have hS : ∃ m ≤ M, u ≤ a * r ^ m := ⟨M, le_rfl, hu.2.trans hM_bound⟩
    let m := Nat.find hS
    have hm_spec : m ≤ M ∧ u ≤ a * r ^ m := Nat.find_spec hS
    by_cases hm0 : m = 0
    · refine ⟨0, Nat.succ_pos N, ?_, ?_⟩
      · simpa using hu.1
      · have hu_le_a : u ≤ a := by simpa [hm0] using hm_spec.2
        rw [zero_add, pow_one]
        nlinarith
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      refine ⟨m - 1, by omega, ?_, ?_⟩
      · have hnot : ¬ (m - 1 ≤ M ∧ u ≤ a * r ^ (m - 1)) := Nat.find_min hS (by omega)
        have hlt : a * r ^ (m - 1) < u := by
          by_contra hge; exact hnot ⟨by omega, le_of_not_gt hge⟩
        exact hlt.le
      · have hsucc : m - 1 + 1 = m := by omega
        rw [hsucc]; exact hm_spec.2
  rcases hex_j with ⟨j, hjM, hj_lo, hj_hi⟩
  let u₀ := a * r ^ j
  let u₁ := a * r ^ (j + 1)
  have hu₀_pos : 0 < u₀ := mul_pos ha (pow_pos hr_pos j)
  have hu₁_pos : 0 < u₁ := mul_pos ha (pow_pos hr_pos (j + 1))
  have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
  have hF_lo : F (u₁ * x) / F x ≤ F (u * x) / F x :=
    div_le_div_of_nonneg_right (hanti (mul_le_mul_of_nonneg_right hj_hi hx0.le)) hFx_pos.le
  have hF_hi : F (u * x) / F x ≤ F (u₀ * x) / F x :=
    div_le_div_of_nonneg_right (hanti (mul_le_mul_of_nonneg_right hj_lo hx0.le)) hFx_pos.le
  have hp_lo : u₁ ^ (-α) ≤ u ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hu_pos hj_hi (by linarith)
  have hp_hi : u ^ (-α) ≤ u₀ ^ (-α) :=
    Real.rpow_le_rpow_of_nonpos hu₀_pos hj_lo (by linarith)
  have hgap : u₀ ^ (-α) - u₁ ^ (-α) ≤ ε / 2 := by
    have hu₁_eq : u₁ = r * u₀ := by simp only [u₀, u₁, pow_succ]; ring
    have hratio : u₀ ^ (-α) = r ^ α * u₁ ^ (-α) := by
      rw [hu₁_eq, Real.mul_rpow hr_pos.le hu₀_pos.le, ← mul_assoc, ← Real.rpow_add hr_pos]
      simp
    have hu₁_ge_a : a ≤ u₁ := hu.1.trans hj_hi
    have hu₁_pow_le : u₁ ^ (-α) ≤ a ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos ha hu₁_ge_a (by linarith)
    have hrα_ge1 : 1 ≤ r ^ α := Real.one_le_rpow hr_gt1.le hα.le
    calc
      u₀ ^ (-α) - u₁ ^ (-α) = (r ^ α - 1) * u₁ ^ (-α) := by rw [hratio]; ring
      _ ≤ (r ^ α - 1) * a ^ (-α) := mul_le_mul_of_nonneg_left hu₁_pow_le (by linarith)
      _ ≤ ε / 2 := hr_small
  have hm0 := abs_le.mp (hmesh ⟨j, by omega⟩)
  have hm1 := abs_le.mp (hmesh ⟨j + 1, by omega⟩)
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Potter bounds for `u ≥ 1` (`foundations.tex` Section 1.4): iterating the ratio at `2`. -/
theorem regularServiceTail_potter_ge_one {α : ℝ} (hα : 0 < α) {F : ℝ → ℝ}
    (hanti : Antitone F) (hF : RegularServiceTail α F) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ x₀ > 0, ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ x ≥ x₀, ∀ u ≥ 1,
        C₁ * u ^ (-α - ζ) ≤ F (u * x) / F x ∧ F (u * x) / F x ≤ C₂ * u ^ (-α + ζ) := by
  have h2_lim := regularServiceTail_ratio hF (by norm_num : (0 : ℝ) < 2)
  have hlo_lt : (2 : ℝ) ^ (-α - ζ) < (2 : ℝ) ^ (-α) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have hhi_gt : (2 : ℝ) ^ (-α) < (2 : ℝ) ^ (-α + ζ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)
  have h_ev : ∀ᶠ y in atTop, 0 < y ∧ 0 < F y ∧
      (2 : ℝ) ^ (-α - ζ) ≤ F (2 * y) / F y ∧ F (2 * y) / F y ≤ (2 : ℝ) ^ (-α + ζ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF,
        h2_lim.eventually (Ioo_mem_nhds hlo_lt hhi_gt)] with y hy0 hFy hy_mem
    exact ⟨hy0, hFy, hy_mem.1.le, hy_mem.2.le⟩
  rcases eventually_atTop.mp h_ev with ⟨x₀, hx₀⟩
  have hx₀_pos : 0 < x₀ := (hx₀ x₀ le_rfl).1
  -- Iterate by induction on n
  have hpow2 : ∀ n : ℕ, ∀ x ≥ x₀,
      ((2 : ℝ) ^ n) ^ (-α - ζ) ≤ F ((2 : ℝ) ^ n * x) / F x ∧
      F ((2 : ℝ) ^ n * x) / F x ≤ ((2 : ℝ) ^ n) ^ (-α + ζ) := by
    intro n
    induction n with
    | zero =>
      intro x hx
      have hFx_pos : 0 < F x := (hx₀ x hx).2.1
      simp [div_self hFx_pos.ne']
    | succ k ih =>
      intro x hx
      have hkx : x₀ ≤ (2 : ℝ) ^ k * x := by
        have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        nlinarith [hx₀_pos]
      have hstep := hx₀ ((2 : ℝ) ^ k * x) hkx
      have hprev := ih x hx
      have hFx_pos : 0 < F x := (hx₀ x hx).2.1
      have hFkx_pos : 0 < F ((2 : ℝ) ^ k * x) := hstep.2.1
      have hmul_eq : F ((2 : ℝ) ^ (k + 1) * x) / F x =
          (F (2 * ((2 : ℝ) ^ k * x)) / F ((2 : ℝ) ^ k * x)) * (F ((2 : ℝ) ^ k * x) / F x) := by
        have harg : (2 : ℝ) ^ (k + 1) * x = 2 * ((2 : ℝ) ^ k * x) := by rw [pow_succ]; ring
        rw [harg]
        field_simp [hFx_pos.ne', hFkx_pos.ne']
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
      have hpow_split : ∀ e : ℝ, ((2 : ℝ) ^ (k + 1)) ^ e = (2 : ℝ) ^ e * ((2 : ℝ) ^ k) ^ e := by
        intro e
        rw [pow_succ', Real.mul_rpow (by norm_num) h2k_pos.le]
      rw [hmul_eq, hpow_split (-α - ζ), hpow_split (-α + ζ)]
      constructor
      · exact mul_le_mul hstep.2.2.1 hprev.1
          (Real.rpow_nonneg h2k_pos.le _)
          (le_trans (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _) hstep.2.2.1)
      · exact mul_le_mul hstep.2.2.2 hprev.2
          (div_nonneg hFkx_pos.le hFx_pos.le) (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
  refine ⟨x₀, hx₀_pos, (2 : ℝ) ^ (-α - ζ), Real.rpow_pos_of_pos (by norm_num) _,
    max 1 ((2 : ℝ) ^ (α - ζ)), lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro x hx u hu
  have hFx_pos : 0 < F x := (hx₀ x hx).2.1
  have hx_pos : 0 < x := lt_of_lt_of_le hx₀_pos hx
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
  -- Find n such that 2^n ≤ u < 2^(n+1)
  have hex_n : ∃ n : ℕ, (2 : ℝ) ^ n ≤ u ∧ u < (2 : ℝ) ^ (n + 1) := by
    have hS : ∃ m : ℕ, u < (2 : ℝ) ^ m :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).eventually_gt_atTop u |>.exists
    let m := Nat.find hS
    have hm_gt : u < (2 : ℝ) ^ m := Nat.find_spec hS
    have hm_pos : 0 < m := by
      by_contra h0; push Not at h0
      have hm0 : m = 0 := Nat.le_zero.mp h0
      rw [hm0] at hm_gt; norm_num at hm_gt; linarith
    refine ⟨m - 1, ?_, ?_⟩
    · have hnot : ¬ (u < (2 : ℝ) ^ (m - 1)) := Nat.find_min hS (by omega)
      exact le_of_not_gt hnot
    · have hsucc : m - 1 + 1 = m := by omega
      rwa [hsucc]
  rcases hex_n with ⟨n, hn_lo, hn_hi⟩
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  constructor
  · have h1 := (hpow2 (n + 1) x hx).1
    have h2 : F ((2 : ℝ) ^ (n + 1) * x) / F x ≤ F (u * x) / F x :=
      div_le_div_of_nonneg_right (hanti (mul_le_mul_of_nonneg_right hn_hi.le hx_pos.le)) hFx_pos.le
    have h3 : ((2 : ℝ) ^ (n + 1)) ^ (-α - ζ) = (2 : ℝ) ^ (-α - ζ) * ((2 : ℝ) ^ n) ^ (-α - ζ) := by
      rw [pow_succ', Real.mul_rpow (by norm_num) h2n_pos.le]
    have h4 : u ^ (-α - ζ) ≤ ((2 : ℝ) ^ n) ^ (-α - ζ) :=
      Real.rpow_le_rpow_of_nonpos h2n_pos hn_lo (by linarith)
    have h5 := mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-α - ζ))
    linarith [h1, h2, h3, h5]
  · have h1 := (hpow2 n x hx).2
    have h2 : F (u * x) / F x ≤ F ((2 : ℝ) ^ n * x) / F x :=
      div_le_div_of_nonneg_right (hanti (mul_le_mul_of_nonneg_right hn_lo hx_pos.le)) hFx_pos.le
    have h3 : ((2 : ℝ) ^ n) ^ (-α + ζ) ≤ max 1 ((2 : ℝ) ^ (α - ζ)) * u ^ (-α + ζ) := by
      by_cases hexp : -α + ζ ≤ 0
      · have hu_half : u / 2 ≤ (2 : ℝ) ^ n := by
          have : u < 2 * (2 : ℝ) ^ n := by simpa [pow_succ'] using hn_hi
          linarith
        have hle : ((2 : ℝ) ^ n) ^ (-α + ζ) ≤ (u / 2) ^ (-α + ζ) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hu_half hexp
        have hdiv : (u / 2) ^ (-α + ζ) = (2 : ℝ) ^ (α - ζ) * u ^ (-α + ζ) := by
          rw [Real.div_rpow hu_pos.le (by norm_num), div_eq_mul_inv,
            ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), mul_comm]
          have : -(-α + ζ) = α - ζ := by ring
          rw [this]
        rw [hdiv] at hle
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu_pos.le _))
      · push Not at hexp
        have hle : ((2 : ℝ) ^ n) ^ (-α + ζ) ≤ u ^ (-α + ζ) :=
          Real.rpow_le_rpow h2n_pos.le hn_lo hexp.le
        have h1' : u ^ (-α + ζ) ≤ max 1 ((2 : ℝ) ^ (α - ζ)) * u ^ (-α + ζ) := by
          simpa using mul_le_mul_of_nonneg_right (le_max_left (1 : ℝ) ((2 : ℝ) ^ (α - ζ)))
            (Real.rpow_nonneg hu_pos.le (-α + ζ))
        exact hle.trans h1'
    exact h2.trans (h1.trans h3)

lemma regularServiceTail_tendsto_zero {α : ℝ} (hα : 0 < α) {F : ℝ → ℝ}
    (hanti : Antitone F) (hF : RegularServiceTail α F) :
    Tendsto F atTop (𝓝 0) := by
  obtain ⟨x₀, hx₀, _, _, C₂, hC₂, hpot⟩ := regularServiceTail_potter_ge_one hα hanti hF (by linarith : 0 < α / 2)
  have hFx₀_pos : 0 < F x₀ := by
    -- Pick x₁ ≥ x₀ with F x₁ > 0
    obtain ⟨x₁, hx₁, hFx₁⟩ := (eventually_ge_atTop x₀ |>.and (regularServiceTail_pos hF)).exists
    exact lt_of_lt_of_le hFx₁ (hanti hx₁)
  have hbound : ∀ᶠ x in atTop, 0 ≤ F x ∧ F x ≤ (C₂ * F x₀ * x₀ ^ (α / 2)) * x ^ (-(α / 2)) := by
    filter_upwards [eventually_ge_atTop x₀, regularServiceTail_pos hF] with x hx hFx
    refine ⟨hFx.le, ?_⟩
    have hu : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx
    have h2 := (hpot x₀ le_rfl (x / x₀) hu).2
    have hmul : x / x₀ * x₀ = x := div_mul_cancel₀ x hx₀.ne'
    rw [hmul, div_le_iff₀ hFx₀_pos] at h2
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
    have hexp : -α + α / 2 = -(α / 2) := by ring
    rw [hexp, Real.div_rpow hx_pos.le hx₀.le] at h2
    have hre : C₂ * (x ^ (-(α / 2)) / x₀ ^ (-(α / 2))) * F x₀ =
        (C₂ * F x₀ * x₀ ^ (α / 2)) * x ^ (-(α / 2)) := by
      rw [Real.rpow_neg hx₀.le, div_inv_eq_mul]
      ring
    linarith
  have hlim0 : Tendsto (fun x : ℝ => (C₂ * F x₀ * x₀ ^ (α / 2)) * x ^ (-(α / 2))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < α / 2)).const_mul (C₂ * F x₀ * x₀ ^ (α / 2))
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hlim0

lemma regularServiceTail_H_tendsto_zero {α : ℝ} (hα : 1 < α) {F : ℝ → ℝ}
    (hanti : Antitone F) (hF : RegularServiceTail α F) :
    Tendsto (H F) atTop (𝓝 0) := by
  have hζ : 0 < (α - 1) / 2 := by linarith
  obtain ⟨x₀, hx₀, _, _, C₂, _, hpot⟩ := regularServiceTail_potter_ge_one (by linarith) hanti hF hζ
  obtain ⟨x₁, hx₁, hFx₁⟩ := (eventually_ge_atTop x₀ |>.and (regularServiceTail_pos hF)).exists
  have hFx₀_pos : 0 < F x₀ := lt_of_lt_of_le hFx₁ (hanti hx₁)
  have hbound : ∀ᶠ x in atTop,
      0 ≤ H F x ∧ H F x ≤ (C₂ * F x₀ * x₀ ^ (α - (α - 1) / 2)) * x ^ (-((α - 1) / 2)) := by
    filter_upwards [eventually_ge_atTop x₀, regularServiceTail_pos hF] with x hx hFx
    have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx
    refine ⟨mul_nonneg hx_pos.le hFx.le, ?_⟩
    have hu : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx
    have h2 := (hpot x₀ le_rfl (x / x₀) hu).2
    have hmul : x / x₀ * x₀ = x := div_mul_cancel₀ x hx₀.ne'
    rw [hmul, div_le_iff₀ hFx₀_pos] at h2
    have hF_le : F x ≤ (C₂ * F x₀ * x₀ ^ (α - (α - 1) / 2)) * x ^ (-α + (α - 1) / 2) := by
      rw [Real.div_rpow hx_pos.le hx₀.le] at h2
      have hneg : x₀ ^ (-α + (α - 1) / 2) = (x₀ ^ (α - (α - 1) / 2))⁻¹ := by
        rw [← Real.rpow_neg hx₀.le]
        congr 1; ring
      rw [hneg, div_inv_eq_mul] at h2
      linarith
    have hmul_x : x * x ^ (-α + (α - 1) / 2) = x ^ (-((α - 1) / 2)) := by
      calc
        x * x ^ (-α + (α - 1) / 2) = x ^ (1 : ℝ) * x ^ (-α + (α - 1) / 2) := by rw [Real.rpow_one]
        _ = x ^ (1 + (-α + (α - 1) / 2)) := by rw [← Real.rpow_add hx_pos]
        _ = x ^ (-((α - 1) / 2)) := by ring_nf
    unfold H
    calc
      x * F x ≤ x * ((C₂ * F x₀ * x₀ ^ (α - (α - 1) / 2)) * x ^ (-α + (α - 1) / 2)) :=
        mul_le_mul_of_nonneg_left hF_le hx_pos.le
      _ = (C₂ * F x₀ * x₀ ^ (α - (α - 1) / 2)) * (x * x ^ (-α + (α - 1) / 2)) := by ring
      _ = (C₂ * F x₀ * x₀ ^ (α - (α - 1) / 2)) * x ^ (-((α - 1) / 2)) := by rw [hmul_x]
  have hlim0 : Tendsto (fun x : ℝ => (C₂ * F x₀ * x₀ ^ (α - (α - 1) / 2)) * x ^ (-((α - 1) / 2)))
      atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hζ).const_mul (C₂ * F x₀ * x₀ ^ (α - (α - 1) / 2))
  exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hlim0

lemma regularServiceTail_x_lt_inv_F {α : ℝ} (hα : 1 < α) {F : ℝ → ℝ}
    (hanti : Antitone F) (hF : RegularServiceTail α F) :
    ∀ᶠ x in atTop, x < 1 / F x := by
  have hH := (regularServiceTail_H_tendsto_zero hα hanti hF).eventually (Iio_mem_nhds zero_lt_one)
  filter_upwards [regularServiceTail_pos hF, hH] with x hFx hHx
  rw [lt_div_iff₀ hFx]
  simpa [H] using hHx

end RegularVariationCore

section NetIncrementAndCriticalScale

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma net_tail_upper {A B : ℤ → Ω → ℝ} {k : ℕ}
    (hQ : QueueInput μ A B (k : ℝ)) (x : ℝ) :
    tail μ (fun ω => B 0 ω - (k : ℝ) * A 0 ω) x ≤ tail μ (B 0) x := by
  unfold tail
  refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
  refine measure_mono_ae ?_
  filter_upwards [hQ.nonnegativeA 0] with ω hA hX
  change x < B 0 ω - (k : ℝ) * A 0 ω at hX
  show x < B 0 ω
  have hka : (0 : ℝ) ≤ (k : ℝ) * A 0 ω := mul_nonneg (Nat.cast_nonneg k) hA
  linarith

lemma net_tail_lower {A B : ℤ → Ω → ℝ} {k : ℕ}
    (hQ : QueueInput μ A B (k : ℝ)) {x z : ℝ} :
    tail μ (B 0) ((1 + z) * x) * (μ {ω | (k : ℝ) * A 0 ω ≤ z * x}).toReal ≤
      tail μ (fun ω => B 0 ω - (k : ℝ) * A 0 ω) x := by
  have hind : IndepFun (B 0) (A 0) μ :=
    hQ.independent.indepFun (by simp : (Sum.inr (0 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inl 0)
  let sB : Set ℝ := Set.Ioi ((1 + z) * x)
  let sA : Set ℝ := {a : ℝ | (k : ℝ) * a ≤ z * x}
  have hsB : MeasurableSet sB := measurableSet_Ioi
  have hsA : MeasurableSet sA := measurableSet_le (measurable_const.mul measurable_id) measurable_const
  have hsub : (B 0 ⁻¹' sB) ∩ (A 0 ⁻¹' sA) ⊆ {ω | x < B 0 ω - (k : ℝ) * A 0 ω} := by
    intro ω ⟨hB, hA⟩
    simp only [Set.mem_preimage, sB, Set.mem_Ioi, sA, Set.mem_setOf_eq] at hB hA ⊢
    linarith
  have hmul : μ ((B 0 ⁻¹' sB) ∩ (A 0 ⁻¹' sA)) = μ (B 0 ⁻¹' sB) * μ (A 0 ⁻¹' sA) :=
    hind.measure_inter_preimage_eq_mul sB sA hsB hsA
  have hle : μ (B 0 ⁻¹' sB) * μ (A 0 ⁻¹' sA) ≤ μ {ω | x < B 0 ω - (k : ℝ) * A 0 ω} := by
    rw [← hmul]; exact measure_mono hsub
  have htoReal := ENNReal.toReal_mono (measure_ne_top μ _) hle
  rw [ENNReal.toReal_mul] at htoReal
  exact htoReal

/-- `P(B₀ - k A₀ > x) ~ F(x)` (`foundations.tex` Section 1.4). -/
theorem net_tail_equiv {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ} (_hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    equivTail (tail μ (fun ω => B 0 ω - (k : ℝ) * A 0 ω)) (tail μ (B 0)) := by
  let F := tail μ (B 0)
  let X := fun ω => B 0 ω - (k : ℝ) * A 0 ω
  refine ⟨regularServiceTail_pos hF, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  -- Choose z > 0 with (1 + z)^(-α) > 1 - ε/2
  have hcont : ContinuousAt (fun z : ℝ => (1 + z) ^ (-α)) 0 := by
    have h1 : ContinuousAt (fun u : ℝ => u ^ (-α)) (1 + (0 : ℝ)) := by
      simpa using Real.continuousAt_rpow_const 1 (-α) (Or.inl one_ne_zero)
    exact h1.comp (continuousAt_const.add continuousAt_id)
  have h1z : Tendsto (fun z : ℝ => (1 + z) ^ (-α)) (𝓝 0) (𝓝 1) := by
    simpa [Real.one_rpow] using hcont.tendsto
  obtain ⟨z₀, hz₀_pos, hz₀_mem⟩ := Metric.tendsto_nhds_nhds.mp h1z (ε / 4) (by linarith)
  let z : ℝ := z₀ / 2
  have hz_pos : 0 < z := by positivity
  have h1z_ge : 1 - ε / 4 ≤ (1 + z) ^ (-α) := by
    have hdist : dist z 0 < z₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hz_pos]; simp only [z]; linarith
    have hv := (abs_le.mp (le_of_lt (by simpa [Real.dist_eq] using hz₀_mem hdist))).1
    linarith
  have hprobA : Tendsto (fun x : ℝ => (μ {ω | (k : ℝ) * A 0 ω ≤ z * x}).toReal) atTop (𝓝 1) := by
    -- Complement has measure ≤ μ {A 0 > z * x / (k + 1)} → 0 by Markov
    have hcompl : Tendsto (fun x : ℝ => (μ {ω | z * x < (k : ℝ) * A 0 ω}).toReal) atTop (𝓝 0) := by
      have hmarkov : ∀ᶠ x in atTop,
          0 ≤ (μ {ω | z * x < (k : ℝ) * A 0 ω}).toReal ∧
          (μ {ω | z * x < (k : ℝ) * A 0 ω}).toReal ≤ ((k : ℝ) * 1) / (z * x) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx0
        refine ⟨ENNReal.toReal_nonneg, ?_⟩
        have hzx : 0 < z * x := mul_pos hz_pos hx0
        have hint : Integrable (fun ω => (k : ℝ) * A 0 ω) μ := hQ.integrableA.const_mul (k : ℝ)
        have hnn : 0 ≤ᵐ[μ] (fun ω => (k : ℝ) * A 0 ω) :=
          (hQ.nonnegativeA 0).mono fun ω h => mul_nonneg (Nat.cast_nonneg k) h
        have hm := mul_meas_ge_le_integral_of_nonneg hnn hint (z * x)
        have hsub : {ω | z * x < (k : ℝ) * A 0 ω} ⊆ {ω | z * x ≤ (k : ℝ) * A 0 ω} :=
          fun _ h => show z * x ≤ (k : ℝ) * A 0 _ from le_of_lt h
        have hle1 : (μ {ω | z * x < (k : ℝ) * A 0 ω}).toReal ≤
            (μ {ω | z * x ≤ (k : ℝ) * A 0 ω}).toReal :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub)
        have hint_val : ∫ ω, (k : ℝ) * A 0 ω ∂μ = (k : ℝ) * 1 := by
          rw [integral_const_mul, hQ.meanA]
        rw [Measure.real] at hm
        rw [le_div_iff₀ hzx]
        linarith [mul_le_mul_of_nonneg_left hle1 hzx.le, hm, hint_val]
      have h0 : Tendsto (fun x : ℝ => ((k : ℝ) * 1) / (z * x)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop hz_pos)
      exact squeeze_zero' (hmarkov.mono fun _ h => h.1) (hmarkov.mono fun _ h => h.2) h0
    have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub hcompl
    rw [sub_zero] at h1
    refine h1.congr' (Eventually.of_forall fun x => ?_)
    have hmeas : MeasurableSet {ω | (k : ℝ) * A 0 ω ≤ z * x} :=
      measurableSet_le (measurable_const.mul (hQ.measurableA 0)) measurable_const
    have hcompl_set : {ω | (k : ℝ) * A 0 ω ≤ z * x}ᶜ = {ω | z * x < (k : ℝ) * A 0 ω} := by
      ext ω; simp [not_le]
    have hadd := measure_add_measure_compl (μ := μ) hmeas
    rw [measure_univ, hcompl_set] at hadd
    have htr := congrArg ENNReal.toReal hadd
    rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _), ENNReal.toReal_one] at htr
    linarith
  have hprod : Tendsto (fun x => (F ((1 + z) * x) / F x) *
      (μ {ω | (k : ℝ) * A 0 ω ≤ z * x}).toReal) atTop (𝓝 ((1 + z) ^ (-α) * 1)) :=
    (regularServiceTail_ratio hF (by linarith)).mul hprobA
  rw [mul_one] at hprod
  filter_upwards [regularServiceTail_pos hF,
      Metric.tendsto_nhds.mp hprod (ε / 4) (by linarith)] with x hFx hprod_x
  have hprod_lo := (abs_le.mp (le_of_lt (by simpa [Real.dist_eq] using hprod_x))).1
  have hup : tail μ X x / F x ≤ 1 := (div_le_one hFx).mpr (net_tail_upper hQ x)
  have hlo : (F ((1 + z) * x) / F x) * (μ {ω | (k : ℝ) * A 0 ω ≤ z * x}).toReal ≤
      tail μ X x / F x := by
    have h1 := net_tail_lower hQ (x := x) (z := z)
    have h2 := div_le_div_of_nonneg_right h1 hFx.le
    simpa [mul_div_right_comm, F, X] using h2
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Negative tail of `X = B₀ - k A₀` is `o(F(x))` under the light gap-tail hypothesis. -/
theorem net_neg_tail_littleO {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ} (hk : 0 < k) (_hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    Tendsto (fun x => (μ {ω | B 0 ω - (k : ℝ) * A 0 ω < -x}).toReal / tail μ (B 0) x)
      atTop (𝓝 0) := by
  let F := tail μ (B 0)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h_inv_k : (0 : ℝ) < (k : ℝ)⁻¹ := inv_pos.mpr hk_pos
  have h1 : Tendsto (fun x => tail μ (A 0) ((k : ℝ)⁻¹ * x) / F ((k : ℝ)⁻¹ * x)) atTop (𝓝 0) :=
    hlight.comp (tendsto_id.const_mul_atTop h_inv_k)
  have h2 : Tendsto (fun x => F ((k : ℝ)⁻¹ * x) / F x) atTop (𝓝 (((k : ℝ)⁻¹) ^ (-α))) :=
    regularServiceTail_ratio hF h_inv_k
  have hprod : Tendsto (fun x => (tail μ (A 0) ((k : ℝ)⁻¹ * x) / F ((k : ℝ)⁻¹ * x)) *
      (F ((k : ℝ)⁻¹ * x) / F x)) atTop (𝓝 0) := by
    simpa using h1.mul h2
  refine squeeze_zero' ?_ ?_ hprod
  · filter_upwards [regularServiceTail_pos hF] with x hFx
    exact div_nonneg ENNReal.toReal_nonneg hFx.le
  · have hFk : ∀ᶠ x in atTop, 0 < F ((k : ℝ)⁻¹ * x) :=
      (tendsto_id.const_mul_atTop h_inv_k).eventually (regularServiceTail_pos hF)
    filter_upwards [regularServiceTail_pos hF, hFk] with x hFx hFkx
    have hle : (μ {ω | B 0 ω - (k : ℝ) * A 0 ω < -x}).toReal ≤ tail μ (A 0) ((k : ℝ)⁻¹ * x) := by
      unfold tail
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae ?_)
      filter_upwards [hQ.nonnegativeB 0] with ω hB hneg
      change B 0 ω - (k : ℝ) * A 0 ω < -x at hneg
      show (k : ℝ)⁻¹ * x < A 0 ω
      have : x < (k : ℝ) * A 0 ω := by linarith
      rw [inv_mul_lt_iff₀ hk_pos]
      exact this
    have hdiv := div_le_div_of_nonneg_right hle hFx.le
    have hsimp : tail μ (A 0) ((k : ℝ)⁻¹ * x) / F x =
        (tail μ (A 0) ((k : ℝ)⁻¹ * x) / F ((k : ℝ)⁻¹ * x)) * (F ((k : ℝ)⁻¹ * x) / F x) := by
      rw [div_mul_div_comm, mul_comm (tail μ (A 0) _), mul_div_mul_left _ _ hFkx.ne']
    rwa [hsimp] at hdiv

/-- `P(|B₀ - k A₀| > x) ~ F(x)` under `QueueInput`, `RegularServiceTail`, and light gap tail. -/
theorem net_abs_tail_equiv {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    equivTail (fun x => (μ {ω | x < |B 0 ω - (k : ℝ) * A 0 ω|}).toReal) (tail μ (B 0)) := by
  let F := tail μ (B 0)
  let X := fun ω => B 0 ω - (k : ℝ) * A 0 ω
  have hpos := (net_tail_equiv hα hQ hF).2
  have hneg := net_neg_tail_littleO hk hα hQ hF hlight
  refine ⟨regularServiceTail_pos hF, ?_⟩
  have hsum : Tendsto (fun x => tail μ X x / F x + (μ {ω | X ω < -x}).toReal / F x) atTop (𝓝 1) := by
    simpa using hpos.add hneg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hpos hsum ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx0 hFx
    refine div_le_div_of_nonneg_right ?_ hFx.le
    exact ENNReal.toReal_mono (measure_ne_top μ _)
      (measure_mono (fun ω hω => show x < |B 0 ω - (k : ℝ) * A 0 ω| from
        lt_of_lt_of_le hω (le_abs_self _)))
  · filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx0 hFx
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hFx.le
    have hsub : {ω | x < |X ω|} ⊆ {ω | x < X ω} ∪ {ω | X ω < -x} := by
      intro ω hω
      change x < |X ω| at hω
      rcases lt_abs.mp hω with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (show X ω < -x by linarith)
    have hmu : μ {ω | x < |X ω|} ≤ μ {ω | x < X ω} + μ {ω | X ω < -x} :=
      (measure_mono hsub).trans (measure_union_le _ _)
    have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) hmu
    rwa [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at htr

omit [IsProbabilityMeasure μ] in
private lemma measurable_net {A B : ℤ → Ω → ℝ} {k : ℕ} (hQ : QueueInput μ A B (k : ℝ)) :
    Measurable (fun ω => B 0 ω - (k : ℝ) * A 0 ω) :=
  (hQ.measurableB 0).sub (measurable_const.mul (hQ.measurableA 0))

private lemma integrable_V_integrand {A B : ℤ → Ω → ℝ} {k : ℕ}
    (hQ : QueueInput μ A B (k : ℝ)) (x : ℝ) :
    let net := fun ω => B 0 ω - (k : ℝ) * A 0 ω
    Integrable (Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ))) μ := by
  intro net
  have hmeas : Measurable net := measurable_net hQ
  have hset : MeasurableSet {ω | |net ω| ≤ x} :=
    measurableSet_le (continuous_abs.measurable.comp hmeas) measurable_const
  refine Integrable.of_bound
    ((hmeas.pow_const 2).indicator hset).aestronglyMeasurable (x ^ (2 : ℕ)) (ae_of_all _ fun ω => ?_)
  by_cases hω : ω ∈ {ω | |net ω| ≤ x}
  · simp only [Set.indicator_of_mem hω, Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hω 2
  · simp only [Set.indicator_of_notMem hω, norm_zero]; positivity

/-- `V(x)` is monotone in `x` on `[0, ∞)` and strictly positive for all large `x`. -/
theorem V_pos_eventually {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∀ᶠ x in atTop, 0 < V μ (A 0) (B 0) (k : ℝ) x := by
  let net := fun ω => B 0 ω - (k : ℝ) * A 0 ω
  let tabs := fun x : ℝ => (μ {ω | x < |net ω|}).toReal
  have heq := net_abs_tail_equiv hk hα hQ hF hlight
  have hF_zero : Tendsto (tail μ (B 0)) atTop (𝓝 0) :=
    regularServiceTail_tendsto_zero (by linarith) (tail_antitone μ (B 0)) hF
  have htabs_pos : ∀ᶠ x in atTop, 0 < tabs x := by
    filter_upwards [heq.1, heq.2.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with x hFx hr
    have := (lt_div_iff₀ hFx).mp hr
    linarith
  have htabs_zero : Tendsto tabs atTop (𝓝 0) := by
    have hprod : Tendsto (fun x => (tabs x / tail μ (B 0) x) * tail μ (B 0) x) atTop (𝓝 (1 * 0)) :=
      heq.2.mul hF_zero
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [heq.1] with x hFx
    exact div_mul_cancel₀ _ hFx.ne'
  obtain ⟨x₁, hx₁_pos, hx₁_tabs⟩ := ((eventually_gt_atTop (0 : ℝ)).and htabs_pos).exists
  obtain ⟨x₂, hx₂_gt, hx₂_lt⟩ :=
    ((eventually_gt_atTop x₁).and (htabs_zero.eventually (Iio_mem_nhds hx₁_tabs))).exists
  let G : Set Ω := {ω | x₁ < |net ω| ∧ |net ω| ≤ x₂}
  have hmeas : Measurable net := measurable_net hQ
  have hG_meas : MeasurableSet G :=
    (measurableSet_lt measurable_const (continuous_abs.measurable.comp hmeas)).inter
      (measurableSet_le (continuous_abs.measurable.comp hmeas) measurable_const)
  have hG_eq : G = {ω | x₁ < |net ω|} \ {ω | x₂ < |net ω|} := by
    ext ω; simp [G, not_lt]
  have hsub : {ω | x₂ < |net ω|} ⊆ {ω | x₁ < |net ω|} := fun ω hω => lt_trans hx₂_gt hω
  have hG_pos : 0 < μ.real G := by
    rw [Measure.real, hG_eq, measure_sdiff hsub
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hmeas)).nullMeasurableSet
      (measure_ne_top μ _),
      ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)]
    linarith
  filter_upwards [eventually_ge_atTop x₂] with x hx
  unfold V
  have hG_sub : G ⊆ {ω | |net ω| ≤ x} := fun ω hω => hω.2.trans hx
  have hmono : (∫ ω, Set.indicator G (fun _ => x₁ ^ (2 : ℕ)) ω ∂μ) ≤
      ∫ ω, Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω ∂μ := by
    refine integral_mono ((integrable_const _).indicator hG_meas) (integrable_V_integrand hQ x)
      (fun ω => ?_)
    by_cases hω : ω ∈ G
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (hG_sub hω)]
      have : |net ω| ^ (2 : ℕ) = net ω ^ (2 : ℕ) := sq_abs _
      rw [← this]
      exact pow_le_pow_left₀ hx₁_pos.le hω.1.le 2
    · rw [Set.indicator_of_notMem hω]
      by_cases hE : ω ∈ {ω | |net ω| ≤ x}
      · rw [Set.indicator_of_mem hE]; positivity
      · rw [Set.indicator_of_notMem hE]
  have hval : ∫ ω, Set.indicator G (fun _ => x₁ ^ (2 : ℕ)) ω ∂μ = x₁ ^ (2 : ℕ) * μ.real G := by
    rw [integral_indicator hG_meas, setIntegral_const, smul_eq_mul, mul_comm]
  have hpos_val : 0 < x₁ ^ (2 : ℕ) * μ.real G := mul_pos (sq_pos_of_pos hx₁_pos) hG_pos
  linarith

/-- For `α ≥ 2`, `x^2 * F(x) / V(x) → 0` (`foundations.tex` Section 1.4):
    uses Potter decay for `α > 2` and finite dyadic shells for `α = 2`. -/
theorem V_x_sq_F_littleO {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 2 ≤ α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    Tendsto (fun x => x ^ (2 : ℕ) * tail μ (B 0) x / V μ (A 0) (B 0) (k : ℝ) x) atTop (𝓝 0) := by
  let F := tail μ (B 0)
  let net := fun ω => B 0 ω - (k : ℝ) * A 0 ω
  let VX := fun x => V μ (A 0) (B 0) (k : ℝ) x
  have hα1 : 1 < α := by linarith
  have hV_pos := V_pos_eventually hk hα1 hQ hF hlight
  have hV_mono : ∀ x y : ℝ, x ≤ y → VX x ≤ VX y := by
    intro x y hxy
    refine integral_mono (integrable_V_integrand hQ x) (integrable_V_integrand hQ y) (fun ω => ?_)
    by_cases hx : ω ∈ {ω | |net ω| ≤ x}
    · have hy : ω ∈ {ω | |net ω| ≤ y} := le_trans hx hxy
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hx]
      by_cases hy : ω ∈ {ω | |net ω| ≤ y}
      · rw [Set.indicator_of_mem hy]; positivity
      · rw [Set.indicator_of_notMem hy]
  rcases lt_or_eq_of_le hα with hα_gt2 | rfl
  · -- Case α > 2: V(x) ≥ c > 0 eventually, and x^2 F(x) → 0 by Potter
    obtain ⟨x_v, hxv_pos⟩ := hV_pos.exists
    set c₀ := VX x_v
    have hζ : 0 < (α - 2) / 2 := by linarith
    obtain ⟨x₀, hx₀, _, _, C₂, _, hpot⟩ :=
      regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF hζ
    obtain ⟨x₁, hx₁, hFx₁⟩ := (eventually_ge_atTop x₀ |>.and (regularServiceTail_pos hF)).exists
    have hFx₀_pos : 0 < F x₀ := lt_of_lt_of_le hFx₁ (tail_antitone μ (B 0) hx₁)
    have hbound : ∀ᶠ x in atTop,
        0 ≤ x ^ (2 : ℕ) * F x / VX x ∧
        x ^ (2 : ℕ) * F x / VX x ≤
          (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2) / c₀) * x ^ (-((α - 2) / 2)) := by
      filter_upwards [eventually_ge_atTop (max x₀ x_v), regularServiceTail_pos hF] with x hx hFx
      have hx_x0 : x₀ ≤ x := (le_max_left _ _).trans hx
      have hx_xv : x_v ≤ x := (le_max_right _ _).trans hx
      have hx_pos : 0 < x := lt_of_lt_of_le hx₀ hx_x0
      have hVx_ge : c₀ ≤ VX x := hV_mono x_v x hx_xv
      have hVx_pos : 0 < VX x := lt_of_lt_of_le hxv_pos hVx_ge
      refine ⟨div_nonneg (mul_nonneg (sq_nonneg x) hFx.le) hVx_pos.le, ?_⟩
      have hu : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx_x0
      have h2 := (hpot x₀ le_rfl (x / x₀) hu).2
      have hmul : x / x₀ * x₀ = x := div_mul_cancel₀ x hx₀.ne'
      rw [hmul, div_le_iff₀ hFx₀_pos] at h2
      rw [Real.div_rpow hx_pos.le hx₀.le] at h2
      have hneg : x₀ ^ (-α + (α - 2) / 2) = (x₀ ^ (α - (α - 2) / 2))⁻¹ := by
        rw [← Real.rpow_neg hx₀.le]; congr 1; ring
      rw [hneg, div_inv_eq_mul] at h2
      have hF_le : F x ≤ (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2)) * x ^ (-α + (α - 2) / 2) := by linarith
      have hsq_pow : x ^ (2 : ℕ) * x ^ (-α + (α - 2) / 2) = x ^ (-((α - 2) / 2)) := by
        calc
          x ^ (2 : ℕ) * x ^ (-α + (α - 2) / 2) = x ^ (2 : ℝ) * x ^ (-α + (α - 2) / 2) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          _ = x ^ ((2 : ℝ) + (-α + (α - 2) / 2)) := by rw [← Real.rpow_add hx_pos]
          _ = x ^ (-((α - 2) / 2)) := by ring_nf
      have hnum : x ^ (2 : ℕ) * F x ≤
          (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2)) * x ^ (-((α - 2) / 2)) := by
        calc
          x ^ (2 : ℕ) * F x ≤ x ^ (2 : ℕ) * ((C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2)) *
              x ^ (-α + (α - 2) / 2)) := mul_le_mul_of_nonneg_left hF_le (sq_nonneg x)
          _ = (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2)) * (x ^ (2 : ℕ) * x ^ (-α + (α - 2) / 2)) := by ring
          _ = (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2)) * x ^ (-((α - 2) / 2)) := by rw [hsq_pow]
      have hdiv1 : x ^ (2 : ℕ) * F x / VX x ≤ x ^ (2 : ℕ) * F x / c₀ :=
        div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg x) hFx.le) hxv_pos hVx_ge
      have hdiv2 : x ^ (2 : ℕ) * F x / c₀ ≤
          (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2) / c₀) * x ^ (-((α - 2) / 2)) := by
        calc
          x ^ (2 : ℕ) * F x / c₀
              ≤ ((C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2)) * x ^ (-((α - 2) / 2))) / c₀ :=
                div_le_div_of_nonneg_right hnum hxv_pos.le
          _ = (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2) / c₀) * x ^ (-((α - 2) / 2)) := by ring
      exact hdiv1.trans hdiv2
    have hlim0 : Tendsto (fun x : ℝ => (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2) / c₀) *
        x ^ (-((α - 2) / 2))) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop hζ).const_mul (C₂ * F x₀ * x₀ ^ (α - (α - 2) / 2) / c₀)
    exact squeeze_zero' (hbound.mono fun _ h => h.1) (hbound.mono fun _ h => h.2) hlim0
  · -- Case α = 2: finite dyadic shells lower bound V(x) / (x^2 F(x)) ≥ M / 2
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (2 / ε)
    have hM_pos : 0 < M := by
      by_contra h0; push Not at h0
      have hM0 : M = 0 := Nat.le_zero.mp h0
      rw [hM0] at hM; simp at hM
      have : (0 : ℝ) < 2 / ε := by positivity
      linarith
    have heq := net_abs_tail_equiv hk (by norm_num : (1 : ℝ) < 2) hQ hF hlight
    let tabs := fun u : ℝ => (μ {ω | u < |net ω|}).toReal
    -- For each shell j < M, tabs(x / 2^(j+1)) / F(x) → 4^(j+1) and tabs(x / 2^j) / F(x) → 4^j
    have hshell_lim : ∀ j : Fin M,
        Tendsto (fun x => ((tabs (x / (2 : ℝ) ^ ((j : ℕ) + 1)) - tabs (x / (2 : ℝ) ^ (j : ℕ))) /
            F x) / (4 : ℝ) ^ ((j : ℕ) + 1)) atTop (𝓝 (3 / 4 : ℝ)) := by
      intro j
      have hscale : ∀ m : ℕ, Tendsto (fun x => tabs (x / (2 : ℝ) ^ m) / F x) atTop
          (𝓝 ((4 : ℝ) ^ m)) := by
        intro m
        have hpos_c : (0 : ℝ) < ((2 : ℝ) ^ m)⁻¹ := inv_pos.mpr (pow_pos (by norm_num) m)
        have h1 : Tendsto (fun x => tabs (((2 : ℝ) ^ m)⁻¹ * x) / F (((2 : ℝ) ^ m)⁻¹ * x))
            atTop (𝓝 1) := heq.2.comp (tendsto_id.const_mul_atTop hpos_c)
        have h2 : Tendsto (fun x => F (((2 : ℝ) ^ m)⁻¹ * x) / F x) atTop
            (𝓝 ((((2 : ℝ) ^ m)⁻¹) ^ (-2 : ℝ))) := regularServiceTail_ratio hF hpos_c
        have hpow_val : (((2 : ℝ) ^ m)⁻¹) ^ (-2 : ℝ) = (4 : ℝ) ^ m := by
          rw [Real.rpow_neg hpos_c.le, Real.inv_rpow (pow_nonneg (by norm_num) m), inv_inv,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm m 2,
            pow_mul]
          norm_num
        rw [hpow_val] at h2
        have hmul := h1.mul h2
        rw [one_mul] at hmul
        refine hmul.congr' ?_
        have hF_c : ∀ᶠ x in atTop, 0 < F (((2 : ℝ) ^ m)⁻¹ * x) :=
          (tendsto_id.const_mul_atTop hpos_c).eventually (regularServiceTail_pos hF)
        filter_upwards [regularServiceTail_pos hF, hF_c] with x hFx hFcx
        have harg : x / (2 : ℝ) ^ m = ((2 : ℝ) ^ m)⁻¹ * x := div_eq_inv_mul x ((2 : ℝ) ^ m)
        rw [harg, div_mul_div_comm, mul_comm (tabs _), mul_div_mul_left _ _ hFcx.ne']
      have hdiff := ((hscale ((j : ℕ) + 1)).sub (hscale (j : ℕ))).div_const ((4 : ℝ) ^ ((j : ℕ) + 1))
      have hval : ((4 : ℝ) ^ ((j : ℕ) + 1) - (4 : ℝ) ^ (j : ℕ)) / (4 : ℝ) ^ ((j : ℕ) + 1) = 3 / 4 := by
        have hne : (4 : ℝ) ^ (j : ℕ) ≠ 0 := pow_ne_zero _ (by norm_num)
        rw [pow_succ]
        field_simp [hne]
        ring
      rw [hval] at hdiff
      refine hdiff.congr' (Eventually.of_forall fun x => ?_)
      dsimp only
      ring
    have hshell_ev : ∀ j : Fin M, ∀ᶠ x in atTop,
        (1 / 2 : ℝ) ≤ ((tabs (x / (2 : ℝ) ^ ((j : ℕ) + 1)) - tabs (x / (2 : ℝ) ^ (j : ℕ))) /
            F x) / (4 : ℝ) ^ ((j : ℕ) + 1) := by
      intro j
      exact (hshell_lim j).eventually (Ici_mem_nhds (by norm_num : (1 / 2 : ℝ) < 3 / 4))
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hV_pos,
        Filter.eventually_all.mpr hshell_ev] with x hx0 hFx hVx hshells
    -- Disjoint shells E_j = { x / 2^(j+1) < |net| ≤ x / 2^j } inside { |net| ≤ x }
    let E : Fin M → Set Ω := fun j =>
      {ω | x / (2 : ℝ) ^ ((j : ℕ) + 1) < |net ω| ∧ |net ω| ≤ x / (2 : ℝ) ^ (j : ℕ)}
    have hmeas_net : Measurable net := measurable_net hQ
    have hE_meas : ∀ j : Fin M, MeasurableSet (E j) := fun j =>
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp hmeas_net)).inter
        (measurableSet_le (continuous_abs.measurable.comp hmeas_net) measurable_const)
    have hE_disj : Pairwise (Function.onFun Disjoint E) := by
      intro i j hij
      dsimp only [Function.onFun]
      rw [Set.disjoint_left]
      intro ω hωi hωj
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
      · have hle : (2 : ℝ) ^ ((i : ℕ) + 1) ≤ (2 : ℝ) ^ (j : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hlt)
        have hdiv : x / (2 : ℝ) ^ (j : ℕ) ≤ x / (2 : ℝ) ^ ((i : ℕ) + 1) :=
          div_le_div_of_nonneg_left hx0.le (pow_pos (by norm_num) _) hle
        linarith [hωi.1, hωj.2]
      · have hle : (2 : ℝ) ^ ((j : ℕ) + 1) ≤ (2 : ℝ) ^ (i : ℕ) :=
          pow_le_pow_right₀ (by norm_num) (Nat.succ_le_of_lt hgt)
        have hdiv : x / (2 : ℝ) ^ (i : ℕ) ≤ x / (2 : ℝ) ^ ((j : ℕ) + 1) :=
          div_le_div_of_nonneg_left hx0.le (pow_pos (by norm_num) _) hle
        linarith [hωj.1, hωi.2]
    have hE_real : ∀ j : Fin M,
        μ.real (E j) = tabs (x / (2 : ℝ) ^ ((j : ℕ) + 1)) - tabs (x / (2 : ℝ) ^ (j : ℕ)) := by
      intro j
      have hdiff : E j = {ω | x / (2 : ℝ) ^ ((j : ℕ) + 1) < |net ω|} \
          {ω | x / (2 : ℝ) ^ (j : ℕ) < |net ω|} := by
        ext ω; simp [E, not_lt]
      have hsub : {ω | x / (2 : ℝ) ^ (j : ℕ) < |net ω|} ⊆
          {ω | x / (2 : ℝ) ^ ((j : ℕ) + 1) < |net ω|} := by
        intro ω hω
        have hle : x / (2 : ℝ) ^ ((j : ℕ) + 1) ≤ x / (2 : ℝ) ^ (j : ℕ) :=
          div_le_div_of_nonneg_left hx0.le (pow_pos (by norm_num) _)
            (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))
        exact lt_of_le_of_lt hle hω
      rw [Measure.real, hdiff, measure_sdiff hsub
        (measurableSet_lt measurable_const (continuous_abs.measurable.comp hmeas_net)).nullMeasurableSet
        (measure_ne_top μ _),
        ENNReal.toReal_sub_of_le (measure_mono hsub) (measure_ne_top μ _)]
    -- Lower bound V(x) by ∑_{j : Fin M} (x / 2^(j+1))^2 * μ.real (E j)
    let fsum : Ω → ℝ := fun ω => ∑ j : Fin M, Set.indicator (E j)
      (fun _ => (x / (2 : ℝ) ^ ((j : ℕ) + 1)) ^ (2 : ℕ)) ω
    have hfsum_int : Integrable fsum μ :=
      integrable_finsetSum _ (fun j _ => (integrable_const _).indicator (hE_meas j))
    have hfsum_le : ∀ ω, fsum ω ≤ Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω := by
      intro ω
      by_cases hex : ∃ j : Fin M, ω ∈ E j
      · rcases hex with ⟨j₀, hj₀⟩
        have honly : fsum ω = (x / (2 : ℝ) ^ ((j₀ : ℕ) + 1)) ^ (2 : ℕ) := by
          simp only [fsum]
          rw [Finset.sum_eq_single j₀]
          · exact Set.indicator_of_mem hj₀ _
          · intro j _ hne
            have hnot : ω ∉ E j := fun hj => (Set.disjoint_left.mp (hE_disj hne)) hj hj₀
            exact Set.indicator_of_notMem hnot _
          · intro h; exact absurd (Finset.mem_univ j₀) h
        have hle_x : ω ∈ {ω | |net ω| ≤ x} := by
          have h1 : x / (2 : ℝ) ^ (j₀ : ℕ) ≤ x :=
            div_le_self hx0.le (one_le_pow₀ (by norm_num))
          exact hj₀.2.trans h1
        rw [honly, Set.indicator_of_mem hle_x]
        have : |net ω| ^ (2 : ℕ) = net ω ^ (2 : ℕ) := sq_abs _
        rw [← this]
        exact pow_le_pow_left₀ (by positivity) hj₀.1.le 2
      · push Not at hex
        have h0 : fsum ω = 0 := Finset.sum_eq_zero (fun j _ => Set.indicator_of_notMem (hex j) _)
        rw [h0]
        by_cases hE : ω ∈ {ω | |net ω| ≤ x}
        · rw [Set.indicator_of_mem hE]; positivity
        · rw [Set.indicator_of_notMem hE]
    have hV_ge_sum : (∑ j : Fin M, (x / (2 : ℝ) ^ ((j : ℕ) + 1)) ^ (2 : ℕ) * μ.real (E j)) ≤ VX x := by
      have h1 : (∫ ω, fsum ω ∂μ) ≤ VX x :=
        integral_mono hfsum_int (integrable_V_integrand hQ x) hfsum_le
      have h2 : ∫ ω, fsum ω ∂μ =
          ∑ j : Fin M, (x / (2 : ℝ) ^ ((j : ℕ) + 1)) ^ (2 : ℕ) * μ.real (E j) := by
        simp only [fsum]
        rw [integral_finsetSum _ (fun j _ => (integrable_const _).indicator (hE_meas j))]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [integral_indicator (hE_meas j), setIntegral_const, smul_eq_mul, mul_comm]
      linarith
    have hterm_ge : ∀ j : Fin M,
        (1 / 2 : ℝ) * (x ^ (2 : ℕ) * F x) ≤
          (x / (2 : ℝ) ^ ((j : ℕ) + 1)) ^ (2 : ℕ) * μ.real (E j) := by
      intro j
      have hsj := hshells j
      rw [← hE_real j] at hsj
      have hpow4 : ((2 : ℝ) ^ ((j : ℕ) + 1)) ^ (2 : ℕ) = (4 : ℝ) ^ ((j : ℕ) + 1) := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h4pos : (0 : ℝ) < (4 : ℝ) ^ ((j : ℕ) + 1) := pow_pos (by norm_num) _
      have hE_ge : (1 / 2 : ℝ) * (4 : ℝ) ^ ((j : ℕ) + 1) * F x ≤ μ.real (E j) := by
        have h1 := (le_div_iff₀ h4pos).mp hsj
        have h2 := (le_div_iff₀ hFx).mp h1
        linarith
      calc
        (1 / 2 : ℝ) * (x ^ (2 : ℕ) * F x)
            = (x ^ (2 : ℕ) / (4 : ℝ) ^ ((j : ℕ) + 1)) * ((1 / 2 : ℝ) * (4 : ℝ) ^ ((j : ℕ) + 1) * F x) := by
              field_simp [h4pos.ne']
        _ ≤ (x ^ (2 : ℕ) / (4 : ℝ) ^ ((j : ℕ) + 1)) * μ.real (E j) :=
              mul_le_mul_of_nonneg_left hE_ge (by positivity)
        _ = (x / (2 : ℝ) ^ ((j : ℕ) + 1)) ^ (2 : ℕ) * μ.real (E j) := by
              rw [div_pow, hpow4]
    have hV_ge_M : (M : ℝ) / 2 * (x ^ (2 : ℕ) * F x) ≤ VX x := by
      have hsum_ge : ∑ _j : Fin M, (1 / 2 : ℝ) * (x ^ (2 : ℕ) * F x) ≤
          ∑ j : Fin M, (x / (2 : ℝ) ^ ((j : ℕ) + 1)) ^ (2 : ℕ) * μ.real (E j) :=
        Finset.sum_le_sum (fun j _ => hterm_ge j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_ge
      linarith
    have hratio_le : x ^ (2 : ℕ) * F x / VX x ≤ 2 / (M : ℝ) := by
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [div_le_iff₀ hVx, div_mul_eq_mul_div, le_div_iff₀ hM_rpos]
      linarith
    have h2M_lt : 2 / (M : ℝ) < ε := by
      have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
      rw [div_lt_iff₀ hM_rpos]
      have := (div_lt_iff₀ hε).mp hM
      linarith
    have hratio_nn : 0 ≤ x ^ (2 : ℕ) * F x / VX x :=
      div_nonneg (mul_nonneg (sq_nonneg x) hFx.le) hVx.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hratio_nn]
    exact lt_of_le_of_lt hratio_le h2M_lt

/-- For `α ≥ 2`, `V(x) / x → 0` (hence `x < T(x) = x^2 / V(x)` eventually). -/
theorem V_div_x_tendsto_zero {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    Tendsto (fun x => V μ (A 0) (B 0) (k : ℝ) x / x) atTop (𝓝 0) := by
  let net := fun ω => B 0 ω - (k : ℝ) * A 0 ω
  let VX := fun x => V μ (A 0) (B 0) (k : ℝ) x
  have hnet_int : Integrable (fun ω => |net ω|) μ :=
    (hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))).abs
  set L : ℝ := ∫ ω, |net ω| ∂μ
  have hL_nn : 0 ≤ L := integral_nonneg (fun ω => abs_nonneg _)
  have heq := net_abs_tail_equiv hk hα hQ hF hlight
  rw [Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := ε / (2 * (L + 1))
  have hη_pos : 0 < η := by positivity
  -- x * P(|net| > η x) → 0 since P(|net| > η x) ~ η^(-α) F(x) and x F(x) → 0
  have htail_term : Tendsto (fun x => x * (μ {ω | η * x < |net ω|}).toReal) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x => (μ {ω | η * x < |net ω|}).toReal / tail μ (B 0) (η * x))
        atTop (𝓝 1) := heq.2.comp (tendsto_id.const_mul_atTop hη_pos)
    have h2 : Tendsto (fun x => tail μ (B 0) (η * x) / tail μ (B 0) x)
        atTop (𝓝 (η ^ (-α))) := regularServiceTail_ratio hF hη_pos
    have h3 : Tendsto (H (tail μ (B 0))) atTop (𝓝 0) :=
      regularServiceTail_H_tendsto_zero hα (tail_antitone μ (B 0)) hF
    have hprod : Tendsto (fun x =>
        ((μ {ω | η * x < |net ω|}).toReal / tail μ (B 0) (η * x)) *
        (tail μ (B 0) (η * x) / tail μ (B 0) x) * H (tail μ (B 0)) x) atTop (𝓝 0) := by
      simpa using (h1.mul h2).mul h3
    refine hprod.congr' ?_
    have hFη : ∀ᶠ x in atTop, 0 < tail μ (B 0) (η * x) :=
      (tendsto_id.const_mul_atTop hη_pos).eventually (regularServiceTail_pos hF)
    filter_upwards [regularServiceTail_pos hF, hFη] with x hFx hFηx
    unfold H
    field_simp [hFx.ne', hFηx.ne']
  filter_upwards [eventually_gt_atTop (0 : ℝ),
      htail_term.eventually (Iio_mem_nhds (by linarith : 0 < ε / 2))] with x hx0 htail_x
  have hmeas : Measurable net := measurable_net hQ
  have hset_hi : MeasurableSet {ω | η * x < |net ω|} :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hmeas)
  have h_pt : ∀ ω, Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω ≤
      (η * x) * |net ω| + Set.indicator {ω | η * x < |net ω|} (fun _ => x ^ (2 : ℕ)) ω := by
    intro ω
    by_cases hle : ω ∈ {ω | |net ω| ≤ x}
    · rw [Set.indicator_of_mem hle]
      by_cases hbig : ω ∈ {ω | η * x < |net ω|}
      · rw [Set.indicator_of_mem hbig]
        have hsq : net ω ^ (2 : ℕ) ≤ x ^ (2 : ℕ) := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
        have hnn : 0 ≤ (η * x) * |net ω| := mul_nonneg (mul_nonneg hη_pos.le hx0.le) (abs_nonneg _)
        linarith
      · rw [Set.indicator_of_notMem hbig, add_zero]
        have hsmall : |net ω| ≤ η * x := le_of_not_gt hbig
        have hsq : net ω ^ (2 : ℕ) = |net ω| * |net ω| := by rw [← sq_abs, sq]
        rw [hsq]
        exact mul_le_mul_of_nonneg_right hsmall (abs_nonneg _)
    · rw [Set.indicator_of_notMem hle]
      have h1 : 0 ≤ (η * x) * |net ω| := mul_nonneg (mul_nonneg hη_pos.le hx0.le) (abs_nonneg _)
      have h2 : 0 ≤ Set.indicator {ω | η * x < |net ω|} (fun _ => x ^ (2 : ℕ)) ω := by
        by_cases hbig : ω ∈ {ω | η * x < |net ω|}
        · rw [Set.indicator_of_mem hbig]; positivity
        · rw [Set.indicator_of_notMem hbig]
      linarith
  have h_int_rhs : Integrable (fun ω => (η * x) * |net ω| +
      Set.indicator {ω | η * x < |net ω|} (fun _ => x ^ (2 : ℕ)) ω) μ :=
    (hnet_int.const_mul (η * x)).add ((integrable_const _).indicator hset_hi)
  have hV_le : VX x ≤ (η * x) * L + x ^ (2 : ℕ) * (μ {ω | η * x < |net ω|}).toReal := by
    have h1 := integral_mono (integrable_V_integrand hQ x) h_int_rhs h_pt
    have h2 : ∫ ω, ((η * x) * |net ω| +
        Set.indicator {ω | η * x < |net ω|} (fun _ => x ^ (2 : ℕ)) ω) ∂μ =
        (η * x) * L + x ^ (2 : ℕ) * (μ {ω | η * x < |net ω|}).toReal := by
      rw [integral_add (hnet_int.const_mul _) ((integrable_const _).indicator hset_hi),
        integral_const_mul, integral_indicator hset_hi, setIntegral_const, smul_eq_mul]
      simp only [Measure.real, L]
      ring
    exact h1.trans_eq h2
  have hV_nn : 0 ≤ VX x := by
    refine integral_nonneg (fun ω => ?_)
    show (0 : ℝ) ≤ Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω
    by_cases h : ω ∈ {ω | |net ω| ≤ x}
    · rw [Set.indicator_of_mem h]; positivity
    · rw [Set.indicator_of_notMem h]
  have hdiv_le : VX x / x ≤ η * L + x * (μ {ω | η * x < |net ω|}).toReal := by
    have h1 := div_le_div_of_nonneg_right hV_le hx0.le
    have h2 : ((η * x) * L + x ^ (2 : ℕ) * (μ {ω | η * x < |net ω|}).toReal) / x =
        η * L + x * (μ {ω | η * x < |net ω|}).toReal := by
      field_simp [hx0.ne']
    linarith
  have hηL : η * L < ε / 2 := by
    simp only [η]
    have hpos1 : 0 < 2 * (L + 1) := by positivity
    rw [div_mul_eq_mul_div, div_lt_iff₀ hpos1]
    nlinarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg hV_nn hx0.le)]
  linarith

/-- For `α ≥ 2`, `V(x)` is slowly varying (`foundations.tex` Section 1.4). -/
theorem V_slowly_varying {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ} (hk : 0 < k) (hα : 2 ≤ α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    IsSlowlyVarying (V μ (A 0) (B 0) (k : ℝ)) := by
  let net := fun ω => B 0 ω - (k : ℝ) * A 0 ω
  let VX := fun x => V μ (A 0) (B 0) (k : ℝ) x
  have hα1 : 1 < α := by linarith
  have hV_pos := V_pos_eventually hk hα1 hQ hF hlight
  have hlittleO := V_x_sq_F_littleO hk hα hQ hF hlight
  have heq := net_abs_tail_equiv hk hα1 hQ hF hlight
  -- Helper for u ≥ 1
  have hge1 : ∀ u : ℝ, 1 ≤ u → Tendsto (fun x => VX (u * x) / VX x) atTop (𝓝 1) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu
    have herr : Tendsto (fun x => u ^ (2 : ℕ) * ((μ {ω | x < |net ω|}).toReal / tail μ (B 0) x) *
        (x ^ (2 : ℕ) * tail μ (B 0) x / VX x)) atTop (𝓝 0) := by
      simpa using ((heq.2.const_mul (u ^ (2 : ℕ))).mul hlittleO)
    have hhi : Tendsto (fun x => 1 + u ^ (2 : ℕ) * ((μ {ω | x < |net ω|}).toReal / tail μ (B 0) x) *
        (x ^ (2 : ℕ) * tail μ (B 0) x / VX x)) atTop (𝓝 1) := by
      simpa using herr.const_add (1 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hV_pos] with x hx0 hVx
      rw [one_le_div hVx]
      refine integral_mono (integrable_V_integrand hQ x) (integrable_V_integrand hQ (u * x))
        (fun ω => ?_)
      by_cases h1 : ω ∈ {ω | |net ω| ≤ x}
      · have h2 : ω ∈ {ω | |net ω| ≤ u * x} := h1.trans (le_mul_of_one_le_left hx0.le hu)
        rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      · rw [Set.indicator_of_notMem h1]
        by_cases h2 : ω ∈ {ω | |net ω| ≤ u * x}
        · rw [Set.indicator_of_mem h2]; positivity
        · rw [Set.indicator_of_notMem h2]
    · filter_upwards [eventually_gt_atTop (0 : ℝ), hV_pos, regularServiceTail_pos hF] with x hx0 hVx hFx
      have hmeas : Measurable net := measurable_net hQ
      have hset_gt : MeasurableSet {ω | x < |net ω|} :=
        measurableSet_lt measurable_const (continuous_abs.measurable.comp hmeas)
      have hpt : ∀ ω, Set.indicator {ω | |net ω| ≤ u * x} (fun ω => net ω ^ (2 : ℕ)) ω ≤
          Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω +
          Set.indicator {ω | x < |net ω|} (fun _ => (u * x) ^ (2 : ℕ)) ω := by
        intro ω
        by_cases hux : ω ∈ {ω | |net ω| ≤ u * x}
        · rw [Set.indicator_of_mem hux]
          by_cases hx : ω ∈ {ω | |net ω| ≤ x}
          · have hnot : ω ∉ {ω | x < |net ω|} := show ¬ (x < |net ω|) from not_lt.mpr hx
            rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hnot, add_zero]
          · have hgt : ω ∈ {ω | x < |net ω|} := show x < |net ω| from lt_of_not_ge hx
            rw [Set.indicator_of_notMem hx, zero_add, Set.indicator_of_mem hgt]
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) hux 2
        · rw [Set.indicator_of_notMem hux]
          have h1 : 0 ≤ Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω := by
            by_cases hx : ω ∈ {ω | |net ω| ≤ x}
            · rw [Set.indicator_of_mem hx]; positivity
            · rw [Set.indicator_of_notMem hx]
          have h2 : 0 ≤ Set.indicator {ω | x < |net ω|} (fun _ => (u * x) ^ (2 : ℕ)) ω := by
            by_cases hx : ω ∈ {ω | x < |net ω|}
            · rw [Set.indicator_of_mem hx]; positivity
            · rw [Set.indicator_of_notMem hx]
          linarith
      have hdiff : VX (u * x) ≤ VX x + (u * x) ^ (2 : ℕ) * (μ {ω | x < |net ω|}).toReal := by
        have h1 := integral_mono (integrable_V_integrand hQ (u * x))
          ((integrable_V_integrand hQ x).add ((integrable_const _).indicator hset_gt)) hpt
        have h2 : ∫ ω, (Set.indicator {ω | |net ω| ≤ x} (fun ω => net ω ^ (2 : ℕ)) ω +
            Set.indicator {ω | x < |net ω|} (fun _ => (u * x) ^ (2 : ℕ)) ω) ∂μ =
            VX x + (u * x) ^ (2 : ℕ) * (μ {ω | x < |net ω|}).toReal := by
          rw [integral_add (integrable_V_integrand hQ x) ((integrable_const _).indicator hset_gt),
            integral_indicator hset_gt, setIntegral_const, smul_eq_mul, mul_comm]
          rfl
        exact h1.trans_eq h2
      have hVx' : 0 < VX x := hVx
      have hdiv := div_le_div_of_nonneg_right hdiff hVx'.le
      have hsimp : (VX x + (u * x) ^ (2 : ℕ) * (μ {ω | x < |net ω|}).toReal) / VX x =
          1 + u ^ (2 : ℕ) * ((μ {ω | x < |net ω|}).toReal / tail μ (B 0) x) *
            (x ^ (2 : ℕ) * tail μ (B 0) x / VX x) := by
        rw [mul_pow]
        field_simp [hVx'.ne', hFx.ne']
      linarith
  refine ⟨hV_pos, fun u hu => ?_⟩
  by_cases hu1 : 1 ≤ u
  · exact hge1 u hu1
  · push Not at hu1
    have hinv_ge : 1 ≤ u⁻¹ := (one_le_inv₀ hu).mpr hu1.le
    have h1 := (hge1 u⁻¹ hinv_ge).comp (tendsto_id.const_mul_atTop hu)
    have h2 : Tendsto (fun x => (VX (u⁻¹ * (u * x)) / VX (u * x))⁻¹) atTop (𝓝 1⁻¹) :=
      h1.inv₀ one_ne_zero
    rw [inv_one] at h2
    refine h2.congr' (Eventually.of_forall fun x => ?_)
    rw [← mul_assoc, inv_mul_cancel₀ hu.ne', one_mul, inv_div]

/-- General proof of the first conclusion conjunct of `Challenge.frozen` for every
    integer load `k ≥ 1` and every `QueueInput` + `RegularServiceTail` + light gap tail. -/
theorem challenge_side_conditions {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let F := tail μ (B 0)
    let variance := V μ (A 0) (B 0) (k : ℝ)
    let time := T α F variance
    ∀ᶠ x in atTop, F x > 0 ∧ (2 ≤ α → variance x > 0) ∧ x < time x := by
  intro F variance time
  have hF_pos := regularServiceTail_pos hF
  have hV_pos := V_pos_eventually hk hα hQ hF hlight
  by_cases hα2 : α < 2
  · have hxT := regularServiceTail_x_lt_inv_F hα (tail_antitone μ (B 0)) hF
    filter_upwards [hF_pos, hV_pos, hxT] with x hFx hVx hxTx
    refine ⟨hFx, fun h => absurd h (not_le.mpr hα2), ?_⟩
    unfold time T
    rw [if_pos hα2]
    exact hxTx
  · push Not at hα2
    have hVdiv := (V_div_x_tendsto_zero hk hα hQ hF hlight).eventually (Iio_mem_nhds zero_lt_one)
    filter_upwards [eventually_gt_atTop (0 : ℝ), hF_pos, hV_pos, hVdiv] with x hx0 hFx hVx hVlt
    refine ⟨hFx, fun _ => hVx, ?_⟩
    unfold time T
    rw [if_neg (not_lt.mpr hα2), lt_div_iff₀ hVx]
    have hV_lt_x : variance x < x := (div_lt_one hx0).mp hVlt
    nlinarith

end NetIncrementAndCriticalScale

section Controls

/-- Negative control for `1 < α`: at `α = 1`, `F(x) = 1 / x` fails `x < 1 / F(x)`. -/
theorem alpha_one_not_x_lt_inv_F :
    ¬ (∀ᶠ x : ℝ in atTop, x < 1 / (1 / x)) := by
  intro h
  obtain ⟨x, hx0, hlt⟩ := ((eventually_gt_atTop (0 : ℝ)).and h).exists
  rw [one_div_one_div] at hlt
  exact lt_irrefl x hlt

end Controls

end

#print axioms regularServiceTail_uniform_compact
#print axioms regularServiceTail_potter_ge_one
#print axioms regularServiceTail_H_tendsto_zero
#print axioms net_tail_equiv
#print axioms net_abs_tail_equiv
#print axioms V_pos_eventually
#print axioms V_x_sq_F_littleO
#print axioms V_div_x_tendsto_zero
#print axioms V_slowly_varying
#print axioms challenge_side_conditions
#print axioms alpha_one_not_x_lt_inv_F

end FossHalfLoad
