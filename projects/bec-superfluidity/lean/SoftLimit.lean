import SoftThermal

/-! Theorem 2: every repulsion, in the limit of large volumes. -/

noncomputable section

open scoped BigOperators Topology ENNReal
open ChallengeLimit Filter

namespace Bec.Soft

open Challenge (Torus torusWeights torusPhase normSq direction profile)

variable {d L : ℕ} {t μ : ℝ} {U β : ℝ≥0∞} {ℱ : Filter ℕ}

/-! ### Secants of the pressure -/

variable (d t U β μ) in
def Sc (L : ℕ) (δ : ℝ) : ℝ := (pressure d L t U β (μ + δ) - pressure d L t U β μ) / δ

theorem green_le_Sc (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    green (d := d) (L := L) t U μ β 0 ≤ Sc d t μ U β L δ := by
  rw [Sc, le_div_iff₀ hδ]
  have := pressure_subgrad (d := d) (L := L) (μ := μ) ht hU hβ δ
  linarith

theorem Sc_nonneg (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {δ : ℝ} (hδ : 0 < δ) :
    0 ≤ Sc d t μ U β L δ := ((green_pos ht hU hβ).nonneg 0).trans (green_le_Sc ht hU hβ hδ)

theorem Sc_mono (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {δ' δ : ℝ} (hδ' : 0 < δ') (hle : δ' ≤ δ) :
    Sc d t μ U β L δ' ≤ Sc d t μ U β L δ := by
  have hδ := hδ'.trans_le hle
  set g := green (d := d) (L := L) t U (μ + δ') β 0
  have h₁ := pressure_subgrad (d := d) (L := L) (μ := μ + δ') ht hU hβ (-δ')
  have h₂ := pressure_subgrad (d := d) (L := L) (μ := μ + δ') ht hU hβ (δ - δ')
  rw [add_neg_cancel_right] at h₁
  rw [show μ + δ' + (δ - δ') = μ + δ by ring] at h₂
  have h₃ : Sc d t μ U β L δ' ≤ g := by
    rw [Sc, div_le_iff₀ hδ']
    linarith
  have h₄ : Sc d t μ U β L δ' * δ' = pressure d L t U β (μ + δ') - pressure d L t U β μ := by
    rw [Sc, div_mul_cancel₀ _ hδ'.ne']
  have h₅ := mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hle)
  conv_rhs => rw [Sc]
  rw [le_div_iff₀ hδ]
  linarith

theorem slope_finite [ℱ.NeBot] (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ densitySlope ℱ d t U β μ = ρ := by
  have h₀ : (0 : EReal) ≤ densitySlope ℱ d t U β μ := by
    refine le_iInf fun δ => le_trans ?_ liminf_le_limsup
    refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun L => ?_)
    exact EReal.coe_nonneg.mpr (Sc_nonneg (d := d) (L := L) (μ := μ) ht hU hβ δ.2)
  obtain ⟨C, hC⟩ := pressure_le (t := t) (U := U) (β := β) ht hU hβ d (μ + 1)
  have h₁ : densitySlope ℱ d t U β μ ≤ (C : EReal) := by
    refine (iInf_le _ ⟨1, one_pos⟩).trans ?_
    refine limsup_le_of_le (by isBoundedDefault) (Eventually.of_forall fun L => ?_)
    refine EReal.coe_le_coe_iff.mpr ?_
    have := hC L
    have := pressure_nonneg (d := d) (L := L) (μ := μ) ht hU hβ
    rw [div_one]
    linarith
  have ht' : densitySlope ℱ d t U β μ ≠ ⊤ := ne_top_of_le_ne_top (EReal.coe_ne_top C) h₁
  have hb' : densitySlope ℱ d t U β μ ≠ ⊥ := ne_bot_of_le_ne_bot EReal.zero_ne_bot h₀
  exact ⟨_, EReal.toReal_nonneg h₀, (EReal.coe_toReal ht' hb').symm⟩

/-- Below every number above `ρ₊` there is a secant for all large volumes. -/
theorem secant_lt {ρ r' : ℝ} (hρ : densitySlope ℱ d t U β μ = ρ) (hr : ρ < r') :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L in ℱ, Sc d t μ U β L δ < r' := by
  have h : densitySlope ℱ d t U β μ < (r' : EReal) := by rw [hρ]; exact EReal.coe_lt_coe_iff.mpr hr
  obtain ⟨δ, hδ⟩ := iInf_lt_iff.mp h
  exact ⟨δ.1, δ.2, (eventually_lt_of_limsup_lt hδ).mono fun L hL => EReal.coe_lt_coe_iff.mp hL⟩

/-! ### From finite temperature to `β` -/

theorem min_ge (ht : 0 < t) (hU : 0 < U) {c : ℝ}
    (h : ∀ᶠ b in Bf β, ∀ a : Torus d L → ℝ, (∀ x, a (x + direction 0) = a x) → 0 < normSq a →
      c ≤ Rs (hcf U) t (ue U) μ b a) : (c : EReal) ≤ minStiffness d L t U μ β := by
  refine le_iInf fun k => EReal.coe_le_coe_iff.mpr ?_
  refine ge_of_tendsto (stiffness_tendsto (β := β) ht hU (profile k.1.1 k.1.2)) (h.mono fun b hb => ?_)
  exact hb _ (TorusFlow.profile_periodic k.1.1 k.1.2 k.2.1) k.2.2

theorem sum_tendsto (ht : 0 < t) (hU : 0 < U) :
    Tendsto (fun b => (∑ r : Torus d L, Gs (hcf U) t (ue U) μ b r) / vol (Torus d L)) (Bf β)
      (𝓝 (condensate d L t U μ β)) :=
  (tendsto_finset_sum _ fun r _ => green_tendsto (β := β) ht hU r).div_const _

theorem cut_at (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {δ r' : ℝ} (hδ : 0 < δ)
    (h : Sc d t μ U β L δ < r') : ∀ᶠ b in Bf β, Zt (hcf U) t (ue U) (μ + δ) b d L ≤
      Real.exp (b * δ * r' * vol (Torus d L)) * Zt (hcf U) t (ue U) μ b d L := by
  refine cut_eventually ht hU hβ ?_
  rw [Sc, div_lt_iff₀ hδ] at h
  linarith

/-- Part (a). -/
theorem part_a (hℱ : ℱ ≤ atTop) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : densitySlope ℱ d t U β μ = ρ)
    (h : 0 < liminf (fun L => (condensate d L t U μ β : EReal)) ℱ) :
    0 < liminf (fun L => minStiffness d L t U μ β) ℱ := by
  obtain ⟨ν, hν, hν'⟩ := EReal.lt_iff_exists_real_btwn.mp h
  have hν₀ : 0 < ν := EReal.coe_pos.mp hν
  obtain ⟨δ, hδ, hS⟩ := secant_lt hρ (lt_add_one ρ)
  obtain ⟨b₁, hb₁, hb⟩ := Bf_ge hβ
  obtain ⟨c, hc, L₀, H⟩ := uniform_a μ d (hcf U) ht (ue_pos hU) hb₁ (r := ρ + 2) (r' := ρ + 1)
    (by linarith) (by linarith) hδ hν₀
  refine lt_of_lt_of_le (EReal.coe_pos.mpr hc) (le_liminf_of_le (by isBoundedDefault) ?_)
  filter_upwards [hS, eventually_lt_of_lt_liminf hν', hℱ (eventually_ge_atTop L₀)] with L h₁ h₂ h₃
  refine min_ge ht hU ?_
  filter_upwards [hb, cut_at ht hU hβ hδ h₁,
    (sum_tendsto (d := d) (L := L) (μ := μ) (β := β) ht hU).eventually_const_lt
      (EReal.coe_lt_coe_iff.mp h₂)] with b k₁ k₂ k₃
  have hV := vol_pos (X := Torus d L)
  rw [lt_div_iff₀ hV] at k₃
  exact H L h₃ b k₁ k₂ k₃.le

/-! ### Part (b) -/

theorem data_of (g : Torus d L → ℝ) {n θ ξ η : ℝ} (hn : 0 < n) (hθ : θ < n)
    (h₁ : η * (1 + 2 * n) ≤ ξ) (h₂ : η ≤ ξ * (n - θ) ^ 2)
    (h₃ : (∑ r, g r) / vol (Torus d L) < n + η) (h₄ : n / 2 < (∑ r, g r) / vol (Torus d L))
    (h₅ : (∑ r, (g r - n) ^ 2) / vol (Torus d L) < η) :
    n / 2 * vol (Torus d L) ≤ ∑ r, g r ∧ (∑ r, g r ^ 2) / vol (Torus d L) ≤ n ^ 2 + ξ ∧
      ∑ r, (if g r < θ then 1 else 0 : ℝ) ≤ ξ * vol (Torus d L) := by
  have hV := vol_pos (X := Torus d L)
  refine ⟨((lt_div_iff₀ hV).mp h₄).le, ?_, ?_⟩
  · have e : (∑ r, (g r - n) ^ 2) / vol (Torus d L) = (∑ r, g r ^ 2) / vol (Torus d L) -
        2 * n * ((∑ r, g r) / vol (Torus d L)) + n ^ 2 := by
      have : ∑ r, (g r - n) ^ 2 = ∑ r, g r ^ 2 - 2 * n * ∑ r, g r + vol (Torus d L) * n ^ 2 := by
        rw [vol, Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.card_univ,
          ← Finset.sum_const, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [this]
      field_simp
    rw [e] at h₅
    have := mul_lt_mul_of_pos_left h₃ (by positivity : 0 < 2 * n)
    nlinarith
  · have hp : 0 < (n - θ) ^ 2 := by have := sub_pos.mpr hθ; positivity
    rw [div_lt_iff₀ hV] at h₅
    have h₆ : (n - θ) ^ 2 * ∑ r, (if g r < θ then 1 else 0 : ℝ) ≤ ∑ r, (g r - n) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r _ => ?_
      split_ifs with h
      · rw [mul_one]
        nlinarith
      · rw [mul_zero]
        exact sq_nonneg _
    have h₇ : (n - θ) ^ 2 * ∑ r, (if g r < θ then 1 else 0 : ℝ) ≤
        (n - θ) ^ 2 * (ξ * vol (Torus d L)) := by
      have := mul_le_mul_of_nonneg_right h₂ hV.le
      linarith
    exact le_of_mul_le_mul_left h₇ hp

theorem condensate_le (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) :
    condensate d L t U μ β ≤ green (d := d) (L := L) t U μ β 0 := by
  have h := green_pos (d := d) (L := L) (μ := μ) ht hU hβ
  rw [condensate_eq, ← TorusFourier.sum_md h]
  exact Finset.single_le_sum (fun q _ => TorusFourier.md_nonneg h q) (Finset.mem_univ 0)

theorem slope_ge [ℱ.NeBot] (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {ρ n : ℝ}
    (hρ : densitySlope ℱ d t U β μ = ρ)
    (hn : Tendsto (fun L => condensate d L t U μ β) ℱ (𝓝 n)) : n ≤ ρ := by
  refine le_of_forall_gt_imp_ge_of_dense fun r' hr => ?_
  obtain ⟨δ, hδ, hS⟩ := secant_lt hρ hr
  exact le_of_tendsto hn (hS.mono fun L hL =>
    ((condensate_le ht hU hβ).trans (green_le_Sc ht hU hβ hδ)).trans hL.le)

/-- The choice of the constants in part (b). -/
theorem choice {ρ n c : ℝ} (hρ : 0 < ρ) (hn : 0 < n) (hc : 0 < c) (hcn : c < n ^ 2 / (2 * ρ)) :
    ∃ ε : ℝ, 0 < ε ∧ ε < n ∧ (((n - ε)⁻¹) ^ 2) ^ 2 * (8 * ((ρ + ε) * n ^ 2)) < 4 / c := by
  let f : ℝ → ℝ := fun ε => (((n - ε)⁻¹) ^ 2) ^ 2 * (8 * ((ρ + ε) * n ^ 2))
  have hf : ContinuousAt f 0 := by
    have h₁ : ContinuousAt (fun ε : ℝ => (n - ε)⁻¹) 0 :=
      (continuousAt_const.sub continuousAt_id).inv₀ (by simpa using hn.ne')
    exact ((h₁.pow 2).pow 2).mul (continuousAt_const.mul
      ((continuousAt_const.add continuousAt_id).mul continuousAt_const))
  have h₀ : f 0 < 4 / c := by
    have e : f 0 = 8 * ρ / n ^ 2 := by
      unfold f
      rw [sub_zero, add_zero]
      field_simp
    rw [lt_div_iff₀ (by positivity)] at hcn
    rw [e, div_lt_div_iff₀ (by positivity) hc]
    linarith
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), f ε < 4 / c ∧ ε < n :=
    ((hf.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const h₀).and
      (nhdsWithin_le_nhds (eventually_lt_nhds hn))
  obtain ⟨ε, ⟨h₁, h₂⟩, h₃⟩ := (hev.and self_mem_nhdsWithin).exists
  exact ⟨ε, h₃, h₂, h₁⟩

/-- The variance of the correlation function vanishes for large volumes. -/
theorem variance_tendsto (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {ρ n : ℝ}
    (hρ : densitySlope ℱ d t U β μ = ρ)
    (hn : Tendsto (fun L => condensate d L t U μ β) ℱ (𝓝 n))
    (hq : Tendsto (fun L => ⨆ q : {q : Torus d L // q ≠ 0}, mode t U μ β q.1) ℱ (𝓝 0)) :
    Tendsto (fun L => (∑ r : Torus d L, (green t U μ β r - n) ^ 2) / vol (Torus d L)) ℱ (𝓝 0) := by
  obtain ⟨δ, hδ, hS⟩ := secant_lt hρ (lt_add_one ρ)
  have h₁ : Tendsto (fun L => (condensate d L t U μ β - n) ^ 2 +
      (⨆ q : {q : Torus d L // q ≠ 0}, mode t U μ β q.1) * (ρ + 1)) ℱ (𝓝 0) := by
    have := ((hn.sub_const n).pow 2).add (hq.mul_const (ρ + 1))
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h₁
    (Eventually.of_forall fun L => ?_) (hS.mono fun L hL => ?_)
  · exact div_nonneg (Finset.sum_nonneg fun r _ => sq_nonneg _) (vol_pos (X := Torus d L)).le
  · have hg := green_pos (d := d) (L := L) (μ := μ) ht hU hβ
    have h₂ := TorusFourier.variance_le hg n
    rw [← condensate_eq] at h₂
    simp only [← mode_eq] at h₂
    refine h₂.trans (add_le_add_right (mul_le_mul_of_nonneg_left
      ((green_le_Sc ht hU hβ hδ).trans hL.le) (Real.iSup_nonneg fun q => ?_)) _)
    rw [mode_eq]
    exact TorusFourier.md_nonneg hg q.1

theorem part_b_real (hℱ : ℱ ≤ atTop) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {ρ n c : ℝ}
    (hρ : densitySlope ℱ d t U β μ = ρ) (hρ₀ : 0 < ρ) (hn₀ : 0 < n)
    (hn : Tendsto (fun L => condensate d L t U μ β) ℱ (𝓝 n))
    (hq : Tendsto (fun L => ⨆ q : {q : Torus d L // q ≠ 0}, mode t U μ β q.1) ℱ (𝓝 0))
    (hc : 0 < c) (hcn : c < n ^ 2 / (2 * ρ)) :
    ∀ᶠ L in ℱ, (c : EReal) ≤ minStiffness d L t U μ β := by
  obtain ⟨ε, hε, hεn, hB⟩ := choice hρ₀ hn₀ hc hcn
  obtain ⟨δ, hδ, hS⟩ := secant_lt hρ (by linarith : ρ < ρ + ε / 2)
  obtain ⟨b₁, hb₁, hb⟩ := Bf_ge hβ
  obtain ⟨ξ, hξ, L₀, H⟩ := uniform_b μ d (hcf U) ht (ue_pos hU) hb₁ (r := ρ + ε) (r' := ρ + ε / 2)
    (by linarith) (by linarith) hδ hn₀ (sub_pos.mpr hεn) hB
  have hp : 0 < ξ * (n - (n - ε)) ^ 2 := by rw [sub_sub_cancel]; positivity
  set η := min (ξ / (1 + 2 * n)) (ξ * (n - (n - ε)) ^ 2)
  have hη : 0 < η := lt_min (by positivity) hp
  have hη₁ : η * (1 + 2 * n) ≤ ξ := (le_div_iff₀ (by positivity)).mp (min_le_left _ _)
  have hv := (variance_tendsto ht hU hβ hρ hn hq).eventually_lt_const hη
  filter_upwards [hS, hv, hn.eventually_lt_const (by linarith : n < n + η),
    hn.eventually_const_lt (half_lt_self hn₀), hℱ (eventually_ge_atTop L₀)] with L h₁ h₂ h₃ h₄ h₅
  refine min_ge ht hU ?_
  have hs := sum_tendsto (d := d) (L := L) (μ := μ) (β := β) ht hU
  have hvb : Tendsto (fun b => (∑ r : Torus d L, (Gs (hcf U) t (ue U) μ b r - n) ^ 2) /
      vol (Torus d L)) (Bf β) (𝓝 ((∑ r : Torus d L, (green t U μ β r - n) ^ 2) / vol (Torus d L))) :=
    (tendsto_finset_sum _ fun r _ => ((green_tendsto (β := β) ht hU r).sub_const n).pow 2).div_const _
  filter_upwards [hb, cut_at ht hU hβ hδ h₁, hvb.eventually_lt_const h₂, hs.eventually_lt_const h₃,
    hs.eventually_const_lt h₄] with b k₁ k₂ k₃ k₄ k₅ a ha hpos
  obtain ⟨m₁, m₂, m₃⟩ := data_of (fun r => Gs (hcf U) t (ue U) μ b r) hn₀
    (sub_lt_self n hε) hη₁ (min_le_right _ _) k₄ k₅ k₃
  have h := H L h₅ b k₁ k₂ m₁ m₂ m₃ a ha hpos
  rwa [div_div_cancel₀ (by norm_num : (4 : ℝ) ≠ 0)] at h

/-- Part (b). -/
theorem part_b [ℱ.NeBot] (hℱ : ℱ ≤ atTop) (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {ρ n : ℝ}
    (hρ : densitySlope ℱ d t U β μ = ρ) (hn₀ : 0 < n)
    (hn : Tendsto (fun L => condensate d L t U μ β) ℱ (𝓝 n))
    (hq : Tendsto (fun L => ⨆ q : {q : Torus d L // q ≠ 0}, mode t U μ β q.1) ℱ (𝓝 0)) :
    0 < ρ ∧ ((n ^ 2 / (2 * ρ) : ℝ) : EReal) ≤ liminf (fun L => minStiffness d L t U μ β) ℱ := by
  have hρ₀ : 0 < ρ := hn₀.trans_le (slope_ge ht hU hβ hρ hn)
  refine ⟨hρ₀, ?_⟩
  by_contra hlt
  obtain ⟨c, h₁, h₂⟩ := EReal.lt_iff_exists_real_btwn.mp (not_le.mp hlt)
  have h₂' := EReal.coe_lt_coe_iff.mp h₂
  have hT : 0 < n ^ 2 / (2 * ρ) := by positivity
  have h₃ := part_b_real (c := max c (n ^ 2 / (2 * ρ) / 2)) hℱ ht hU hβ hρ hρ₀ hn₀ hn hq
    (lt_max_of_lt_right (half_pos hT)) (max_lt h₂' (half_lt_self hT))
  have h₄ : ((max c (n ^ 2 / (2 * ρ) / 2) : ℝ) : EReal) ≤
      liminf (fun L => minStiffness d L t U μ β) ℱ := le_liminf_of_le (by isBoundedDefault) h₃
  exact absurd (h₁.trans_le (EReal.coe_le_coe_iff.mpr (le_max_left _ _))) (not_lt.mpr h₄)

/-! ### The value of the density slope -/

theorem right_derivative [ℱ.NeBot] (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {ρ : ℝ}
    (hρ : densitySlope ℱ d t U β μ = ρ) {p : ℝ → ℝ}
    (hp : ∀ᶠ ν in 𝓝 μ, Tendsto (fun L => pressure d L t U β ν) ℱ (𝓝 (p ν))) :
    HasDerivWithinAt p ρ (Set.Ioi μ) μ := by
  have hμ : Tendsto (fun L => pressure d L t U β μ) ℱ (𝓝 (p μ)) := hp.self_of_nhds
  have hs {y : ℝ} (hy : Tendsto (fun L => pressure d L t U β y) ℱ (𝓝 (p y))) :
      Tendsto (fun L => Sc d t μ U β L (y - μ)) ℱ (𝓝 (slope p μ y)) := by
    have := (hy.sub hμ).div_const (y - μ)
    unfold Sc
    rw [add_sub_cancel, slope_def_field]
    exact this
  rw [hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)]
  have hp' : ∀ᶠ y in 𝓝[>] μ, Tendsto (fun L => pressure d L t U β y) ℱ (𝓝 (p y)) :=
    nhdsWithin_le_nhds hp
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hp', self_mem_nhdsWithin] with y h₁ h₂
    refine ha.trans_le (EReal.coe_le_coe_iff.mp ?_)
    rw [← hρ, ← ((continuous_coe_real_ereal.tendsto _).comp (hs h₁)).limsup_eq]
    exact iInf_le (fun δ : {δ : ℝ // 0 < δ} => limsup (fun L => (((pressure d L t U β (μ + δ) -
      pressure d L t U β μ) / δ : ℝ) : EReal)) ℱ) ⟨y - μ, sub_pos.mpr h₂⟩
  · obtain ⟨r', h₁, h₂⟩ := exists_between ha
    obtain ⟨δ, hδ, hS⟩ := secant_lt hρ h₁
    filter_upwards [hp', Ioo_mem_nhdsGT (lt_add_of_pos_right μ hδ)] with y h₃ h₄
    refine lt_of_le_of_lt (le_of_tendsto (hs h₃) (hS.mono fun L hL => ?_)) h₂
    exact (Sc_mono ht hU hβ (sub_pos.mpr h₄.1) (by linarith [h₄.2])).trans hL.le

theorem density_tendsto [ℱ.NeBot] (ht : 0 < t) (hU : 0 < U) (hβ : 0 < β) {ρ : ℝ}
    (hρ : densitySlope ℱ d t U β μ = ρ) {p : ℝ → ℝ}
    (hp : ∀ᶠ ν in 𝓝 μ, Tendsto (fun L => pressure d L t U β ν) ℱ (𝓝 (p ν)))
    (hd : DifferentiableAt ℝ p μ) :
    Tendsto (fun L => green (d := d) (L := L) t U μ β 0) ℱ (𝓝 ρ) := by
  have hμ : Tendsto (fun L => pressure d L t U β μ) ℱ (𝓝 (p μ)) := hp.self_of_nhds
  have h₀ := right_derivative ht hU hβ hρ hp
  have h₁ : HasDerivAt p ρ μ := by
    have := (uniqueDiffWithinAt_Ioi μ).eq_deriv _ hd.hasDerivAt.hasDerivWithinAt h₀
    rw [← this]
    exact hd.hasDerivAt
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have h₂ : ∀ᶠ y in 𝓝[<] μ, a < slope p μ y :=
      (hasDerivAt_iff_tendsto_slope.mp h₁ |>.mono_left
        (nhdsWithin_mono _ fun y hy => ne_of_lt hy)).eventually_const_lt ha
    obtain ⟨y, ⟨h₃, h₄⟩, h₅⟩ := ((h₂.and (nhdsWithin_le_nhds hp)).and self_mem_nhdsWithin).exists
    have hy : y - μ < 0 := sub_neg.mpr h₅
    have h₆ : Tendsto (fun L => (pressure d L t U β y - pressure d L t U β μ) / (y - μ)) ℱ
        (𝓝 (slope p μ y)) := by
      rw [slope_def_field]
      exact (h₄.sub hμ).div_const _
    refine (h₆.eventually_const_lt h₃).mono fun L hL => hL.trans_le ?_
    have h₇ := pressure_subgrad (d := d) (L := L) (μ := μ) ht hU hβ (y - μ)
    rw [add_sub_cancel] at h₇
    rw [div_le_iff_of_neg hy]
    linarith
  · obtain ⟨δ, hδ, hS⟩ := secant_lt hρ ha
    exact hS.mono fun L hL => (green_le_Sc ht hU hβ hδ).trans_lt hL

/-- Theorem 2 of the paper. -/
theorem everyRepulsion : ChallengeLimit.everyRepulsion := by
  intro d t U μ β ht hU hβ
  refine ⟨fun L => defined ht hU, fun ℱ hne hℱ => ?_⟩
  obtain ⟨ρ, hρ₀, hρ⟩ := slope_finite (ℱ := ℱ) (d := d) (μ := μ) ht hU hβ
  exact ⟨part_a hℱ ht hU hβ hρ₀ hρ, ρ, hρ, fun n hn₀ hn hq => part_b hℱ ht hU hβ hρ hn₀ hn hq,
    fun p hp => ⟨right_derivative ht hU hβ hρ hp, density_tendsto ht hU hβ hρ hp⟩⟩

end Bec.Soft

#check (Bec.Soft.everyRepulsion : ChallengeLimit.everyRepulsion)
#print axioms Bec.Soft.everyRepulsion
