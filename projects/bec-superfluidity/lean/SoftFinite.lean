import SoftTorus

/-! Explicit bounds for the cost at finite volume and finite temperature. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Challenge (Torus torusWeights torusPhase normSq direction)
open TorusGeom TorusFlow

variable {d L : ℕ} {hc : Bool} {t u μ b : ℝ}

variable (hc t u μ b) in
/-- The partition trace on the torus. -/
def Zt (d L : ℕ) : ℝ := Zp (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b

/-- A cut in the density: the free energy changes by at most `δ r'` per site, and `σ` bounds the
errors. -/
structure Cut (hc : Bool) (t u μ b r r' δ σ : ℝ) (d L : ℕ) : Prop where
  ht : 0 < t
  hu : 0 < u
  hb : 0 < b
  hr : 0 ≤ r
  hδ : 1 / vol (Torus d L) ≤ b * δ
  hz : Zt hc t u (μ + δ) b d L ≤ Real.exp (b * δ * r' * vol (Torus d L)) * Zt hc t u μ b d L
  hσ : 2 * Real.exp (r - b * δ * (r - r') * vol (Torus d L)) ≤ σ
  hV : 1 / vol (Torus d L) ≤ σ

variable {r r' δ σ : ℝ}

section
variable (h : Cut hc t u μ b r r' δ σ d L)
include h

theorem Cut.sys : Sys (torusWeights t : Torus d L → Torus d L → ℝ) (fun _ => u) b :=
  torus_sys h.ht h.hu h.hb

theorem Cut.pos : 0 < σ := lt_of_lt_of_le (by positivity) h.hσ

theorem Cut.hz' : Zp (hf d L hc) (torusWeights t) (fun _ => u) (fun x => (fun _ => -μ) x - δ) b ≤
    Real.exp (b * δ * r' * vol (Torus d L)) *
      Zp (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b := by
  have e : (fun x : Torus d L => (fun _ => -μ) x - δ) = fun _ => -(μ + δ) := funext fun _ => by ring
  rw [e]
  exact h.hz

theorem Cut.gn_le (s : Torus d L) :
    gn (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b s ≤
      vol (Torus d L) * (r * Gs hc t u μ b s + σ) := by
  refine (cutoff (torus_hom t u μ) h.sys h.hr h.hδ h.hz' s).trans ?_
  have := h.hσ
  exact mul_le_mul_of_nonneg_left (by unfold Gs; linarith) (vol_pos (X := Torus d L)).le

theorem Cut.density : Gs hc t u μ b (0 : Torus d L) ≤ r + σ := by
  have h₁ := density_cutoff (torus_hom (d := d) (L := L) (hc := hc) t u μ) h.sys h.hr h.hδ h.hz'
  have h₂ := h.hσ
  have := Real.exp_pos (r - b * δ * (r - r') * vol (Torus d L))
  unfold Gs
  linarith

theorem Cut.G_le (s : Torus d L) : Gs hc t u μ b s ≤ r + σ :=
  (gr_le (torus_hom t u μ) h.sys s).trans h.density

theorem Cut.G_nonneg (s : Torus d L) : 0 ≤ Gs hc t u μ b s := gr_nonneg h.sys s

/-- The convolution bound. -/
theorem Cut.conv (s : Torus d L) : ∑ z, Gs hc t u μ b z * Gs hc t u μ b (s - z) ≤
    vol (Torus d L) * ((2 * r + σ) * Gs hc t u μ b s + σ) := by
  have hm := torus_hom (d := d) (L := L) (hc := hc) t u μ
  have h₁ := corr_convolution (hard := hf d L hc) (v := fun _ => -μ) h.sys 0 s
  have h₂ : ∑ z : Torus d L, corr (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b z z =
      vol (Torus d L) * Gs hc t u μ b (0 : Torus d L) := by
    simp only [corr_gr hm h.sys, sub_self, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rfl
  simp only [corr_gr hm h.sys, corrN_gn hm, sub_self, sub_zero, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at h₁
  refine h₁.trans ?_
  have h₃ := h.gn_le s
  have h₄ := mul_le_mul_of_nonneg_right h.density (h.G_nonneg s)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (vol_pos (X := Torus d L)).le
  change _ + vol (Torus d L) * Gs hc t u μ b 0 * Gs hc t u μ b s ≤ _
  linarith

omit h in
/-- The mean square of the correlation. -/
def msq (hc : Bool) (t u μ b : ℝ) (d L : ℕ) : ℝ :=
  (∑ s : Torus d L, Gs hc t u μ b s ^ 2) / vol (Torus d L)

omit h in
def ΦF (r q σ : ℝ) : ℝ :=
  8 * (r * q + σ * (r + σ)) + 4 * σ * (r * (r + σ) + σ + (r + σ) ^ 2) + 4 * (r + σ) * σ ^ 2

/-- The flat cost per squared volume. -/
theorem Cut.flat {q : ℝ} (hq : msq hc t u μ b d L ≤ q) :
    av (torusWeights t) (fun _ => u) (fun _ => -μ) b (fun M => qf (hf d L hc) (fun _ => 1) (fun _ => 1)
      (bd (hf d L hc) 0 (direction 0) M)) ≤ vol (Torus d L) ^ 2 * ΦF r q σ := by
  have hV := vol_pos (X := Torus d L)
  have hσ := h.pos
  have hr := h.hr
  set V := vol (Torus d L)
  have hc₁ := flat_cost (torus_hom (d := d) (L := L) (hc := hc) t u μ) h.sys 0 (direction 0)
  refine (show _ ≤ _ from hc₁).trans ?_
  have h₁ : ∑ s, gn (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b s * Gs hc t u μ b s ≤
      V ^ 2 * (r * q + σ * (r + σ)) := by
    have a : ∑ s, gn (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b s * Gs hc t u μ b s ≤
        ∑ s : Torus d L, (V * r * Gs hc t u μ b s ^ 2 + V * (σ * (r + σ))) := by
      refine Finset.sum_le_sum fun s _ => ?_
      have a₁ := mul_le_mul_of_nonneg_right (h.gn_le s) (h.G_nonneg s)
      have a₂ := mul_le_mul_of_nonneg_left (h.G_le s) (by positivity : 0 ≤ V * σ)
      linarith
    refine a.trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have b₁ : ∑ s : Torus d L, Gs hc t u μ b s ^ 2 ≤ q * V := (div_le_iff₀ hV).mp hq
    have b₂ := mul_le_mul_of_nonneg_left b₁ (by positivity : 0 ≤ V * r)
    change _ + V * _ ≤ _
    linarith
  have h₂ := h.gn_le 0
  have h₃ := h.density
  have h₄ := h.G_nonneg 0
  have h₅ := h.G_le (direction 0 - 0)
  have hVσ : 1 ≤ V * σ := by
    have := h.hV
    rwa [div_le_iff₀ hV, mul_comm] at this
  have h₆ : Gs hc t u μ b (0 : Torus d L) ^ 2 ≤ (r + σ) ^ 2 := pow_le_pow_left₀ h₄ h₃ 2
  have h₇ : gn (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b 0 +
      V * Gs hc t u μ b (0 : Torus d L) ^ 2 ≤ V ^ 2 * (σ * (r * (r + σ) + σ + (r + σ) ^ 2)) := by
    have a₁ : r * Gs hc t u μ b (0 : Torus d L) ≤ r * (r + σ) := mul_le_mul_of_nonneg_left h₃ hr
    have a₂ : gn (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b 0 +
        V * Gs hc t u μ b (0 : Torus d L) ^ 2 ≤ V * (r * (r + σ) + σ + (r + σ) ^ 2) := by nlinarith
    refine a₂.trans ?_
    have a₃ : 0 ≤ V * (r * (r + σ) + σ + (r + σ) ^ 2) := by positivity
    have := mul_le_mul_of_nonneg_left hVσ a₃
    linarith
  have h₈ : Gs hc t u μ b (direction 0 - 0 : Torus d L) ≤ V ^ 2 * ((r + σ) * σ ^ 2) := by
    refine h₅.trans ?_
    have a₁ : 1 ≤ (V * σ) ^ 2 := one_le_pow₀ hVσ
    have := mul_le_mul_of_nonneg_left a₁ (by positivity : 0 ≤ r + σ)
    linarith
  unfold Gs at h₁ h₇ h₈
  unfold ΦF
  linarith

omit h in
def ΦP (r m σ : ℝ) : ℝ := 8 * r * σ * (2 * (2 * m + (r + σ)) + 4 * (r + σ) ^ 2) + 12 * σ ^ 2

/-- The cost of a small set of anchors per squared volume. -/
theorem Cut.part {m : ℝ} (hm : ∀ z : Torus d L, xp (hf d L hc) (torusWeights t) (fun _ => u)
      (fun _ => -μ) b (nu (hf d L hc) z * nu (hf d L hc) z) ≤ m) (hm₀ : 0 ≤ m)
    {c : Torus d L → ℝ} (hc₀ : ∀ z, 0 ≤ c z) (hc₁ : ∀ z, c z ≤ 1)
    (hs : ∑ z, c z ≤ 4 * σ * vol (Torus d L)) :
    av (torusWeights t) (fun _ => u) (fun _ => -μ) b (fun M => qf (hf d L hc) c (fun _ => 1)
      (bd (hf d L hc) 0 (direction 0) M)) ≤ vol (Torus d L) ^ 2 * ΦP r m σ := by
  have hV := vol_pos (X := Torus d L)
  have hσ := h.pos
  have hr := h.hr
  set V := vol (Torus d L)
  have h₁ := part_cut (torus_hom (d := d) (L := L) (hc := hc) t u μ) h.sys h.hr h.hδ h.hz' hc₀ hc₁
    0 (direction 0)
  refine h₁.trans ?_
  have h₂ := half_set_le (hard := hf d L hc) (v := fun _ => -μ) h.sys
    (direction_ne (d := d) (L := L) 0).symm hm (ρ := r + σ) (fun x y => by
      rw [corr_gr (torus_hom t u μ) h.sys]
      exact h.G_le _) hc₀
  have h₃ : 0 ≤ 2 * (2 * m + (r + σ)) + 4 * (r + σ) ^ 2 := by positivity
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_right hs h₃)
  have h₅ := mul_le_mul_of_nonneg_left h₄ (by positivity : 0 ≤ 2 * r * V)
  have h₆ : Real.exp (2 * r - 2 * (b * δ * (r - r') * V)) ≤ σ ^ 2 := by
    have a₁ : Real.exp (2 * r - 2 * (b * δ * (r - r') * V)) =
        Real.exp (r - b * δ * (r - r') * V) ^ 2 := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [a₁]
    refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2
    have := h.hσ
    have := Real.exp_pos (r - b * δ * (r - r') * V)
    linarith
  have h₇ := mul_le_mul_of_nonneg_left h₆ (by positivity : 0 ≤ 12 * V ^ 2)
  unfold ΦP
  linarith

/-! ### Anchor weights -/

theorem Cut.symm_ge {κ : ℝ} (hκ : ∀ s, κ ≤ Gs hc t u μ b (s : Torus d L)) (hκ₁ : κ ≤ 1 / 2)
    (x z : Torus d L) : κ ≤ symmCorr (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b x z := by
  unfold symmCorr
  split_ifs
  · exact hκ₁
  · have := corr_nonneg (hard := hf d L hc) (v := fun _ => -μ) h.sys x x
    linarith
  · rw [corr_gr (torus_hom t u μ) h.sys]
    exact hκ _

theorem Cut.symm_ne {x z : Torus d L} (hxz : x ≠ z) :
    symmCorr (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b x z =
      Gs hc t u μ b (z - x) := by
  unfold symmCorr
  rw [if_neg hxz, corr_gr (torus_hom t u μ) h.sys]
  rfl

theorem Cut.cost_a {κ q : ℝ} (hκ₀ : 0 < κ) (hκ : ∀ s, κ ≤ Gs hc t u μ b (s : Torus d L))
    (hκ₁ : κ ≤ 1 / 2) (hq : msq hc t u μ b d L ≤ q) :
    Tw hc t u μ b d L ≤ vol (Torus d L) ^ 2 * ((κ⁻¹ ^ 2) ^ 2 * ΦF r q σ) := by
  have hS := h.symm_ge hκ hκ₁
  have hW (z : Torus d L) : 0 ≤ wq (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b 0
      (direction 0) z := inv_nonneg.mpr (mul_nonneg (hκ₀.le.trans (hS _ _)) (hκ₀.le.trans (hS _ _)))
  have h₁ := spread_le (hard := hf d L hc) (v := fun _ => -μ) h.sys 0 (direction 0) (e := fun _ => 0)
    (a := κ⁻¹ ^ 2) (b := 0) (by positivity) le_rfl hW (fun _ => le_rfl) (fun _ => zero_le_one)
    fun z => by
      rw [zero_mul, add_zero, pow_two, ← mul_inv]
      exact inv_anti₀ (by positivity) (mul_le_mul (hS _ _) (hS _ _) hκ₀.le (hκ₀.le.trans (hS _ _)))
  have h₂ := mul_le_mul_of_nonneg_left (h.flat hq) (by positivity : 0 ≤ (κ⁻¹ ^ 2) ^ 2)
  refine (show Tw hc t u μ b d L ≤ _ from h₁).trans ?_
  rw [mul_zero, zero_pow two_ne_zero, add_zero, zero_mul, add_zero]
  linarith

/-- The cost when the correlation is at least `θ` outside a small set. -/
theorem Cut.cost_b {κ θ q m : ℝ} (hκ₀ : 0 < κ) (hκ : ∀ s, κ ≤ Gs hc t u μ b (s : Torus d L))
    (hκ₁ : κ ≤ 1 / 2) (hθ : 0 < θ) (hq : msq hc t u μ b d L ≤ q)
    (hm : ∀ z : Torus d L, xp (hf d L hc) (torusWeights t) (fun _ => u)
      (fun _ => -μ) b (nu (hf d L hc) z * nu (hf d L hc) z) ≤ m) (hm₀ : 0 ≤ m)
    (hcard : ∑ s : Torus d L, (if Gs hc t u μ b s < θ then 1 else 0 : ℝ) ≤ σ * vol (Torus d L)) :
    Tw hc t u μ b d L ≤ vol (Torus d L) ^ 2 * ((θ⁻¹ ^ 2) ^ 2 * ΦF r q σ +
      (2 * θ⁻¹ ^ 2 * κ⁻¹ ^ 2 + (κ⁻¹ ^ 2) ^ 2) * ΦP r m σ) := by
  classical
  have hV := vol_pos (X := Torus d L)
  have hS := h.symm_ge hκ hκ₁
  have hW (z : Torus d L) : 0 ≤ wq (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b 0
      (direction 0) z := inv_nonneg.mpr (mul_nonneg (hκ₀.le.trans (hS _ _)) (hκ₀.le.trans (hS _ _)))
  let bad : Torus d L → Prop := fun z => z = 0 ∨ z = direction 0 ∨ Gs hc t u μ b z < θ ∨
    Gs hc t u μ b (z - direction 0) < θ
  let e : Torus d L → ℝ := fun z => if bad z then 1 else 0
  have he₀ (z : Torus d L) : 0 ≤ e z := by change (0 : ℝ) ≤ if bad z then 1 else 0; split_ifs <;> norm_num
  have he₁ (z : Torus d L) : e z ≤ 1 := by change (if bad z then 1 else 0 : ℝ) ≤ 1; split_ifs <;> norm_num
  have hle (z : Torus d L) : wq (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b 0
      (direction 0) z ≤ θ⁻¹ ^ 2 + κ⁻¹ ^ 2 * e z := by
    by_cases hb : bad z
    · have a : e z = 1 := if_pos hb
      rw [a, mul_one]
      have : wq (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b 0 (direction 0) z ≤
          κ⁻¹ ^ 2 := by
        rw [pow_two, ← mul_inv]
        exact inv_anti₀ (by positivity) (mul_le_mul (hS _ _) (hS _ _) hκ₀.le (hκ₀.le.trans (hS _ _)))
      have : 0 ≤ θ⁻¹ ^ 2 := by positivity
      linarith
    · have a : e z = 0 := if_neg hb
      rw [a, mul_zero, add_zero]
      simp only [bad, not_or, not_lt] at hb
      obtain ⟨b₁, b₂, b₃, b₄⟩ := hb
      have s₁ := h.symm_ne (Ne.symm b₁)
      have s₂ := h.symm_ne (Ne.symm b₂)
      rw [sub_zero] at s₁
      rw [wq, s₁, s₂, pow_two, ← mul_inv]
      exact inv_anti₀ (by positivity) (mul_le_mul b₃ b₄ hθ.le (hθ.le.trans b₃))
  have hsum : ∑ z, e z ≤ 4 * σ * vol (Torus d L) := by
    have a (z : Torus d L) : e z ≤ (if z = 0 then 1 else 0) + (if z = direction 0 then 1 else 0) +
        ((if Gs hc t u μ b z < θ then 1 else 0) +
          (if Gs hc t u μ b (z - direction 0) < θ then 1 else 0)) := by
      by_cases hb : bad z
      · have a : e z = 1 := if_pos hb
        rw [a]
        have p₁ : (0 : ℝ) ≤ if z = 0 then 1 else 0 := by split_ifs <;> norm_num
        have p₂ : (0 : ℝ) ≤ if z = direction 0 then 1 else 0 := by split_ifs <;> norm_num
        have p₃ : (0 : ℝ) ≤ if Gs hc t u μ b z < θ then 1 else 0 := by split_ifs <;> norm_num
        have p₄ : (0 : ℝ) ≤ if Gs hc t u μ b (z - direction 0) < θ then 1 else 0 := by
          split_ifs <;> norm_num
        rcases hb with hb | hb | hb | hb
        · rw [if_pos hb] at *; linarith
        · rw [if_pos hb] at *; linarith
        · rw [if_pos hb] at *; linarith
        · rw [if_pos hb] at *; linarith
      · have a : e z = 0 := if_neg hb
        rw [a]
        positivity
    refine (Finset.sum_le_sum fun z _ => a z).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)]
    have e₁ : ∑ z : Torus d L, (if Gs hc t u μ b (z - direction 0) < θ then 1 else 0 : ℝ) =
        ∑ z : Torus d L, (if Gs hc t u μ b z < θ then 1 else 0 : ℝ) :=
      Equiv.sum_comp (Equiv.subRight (direction 0 : Torus d L))
        fun z => (if Gs hc t u μ b z < θ then 1 else 0 : ℝ)
    have hVσ : 1 ≤ σ * vol (Torus d L) := by
      have := h.hV
      rwa [div_le_iff₀ hV] at this
    rw [e₁]
    linarith
  have h₁ := spread_le (hard := hf d L hc) (v := fun _ => -μ) h.sys 0 (direction 0) (e := e)
    (a := θ⁻¹ ^ 2) (b := κ⁻¹ ^ 2) (by positivity) (by positivity) hW he₀ he₁ hle
  have h₂ := mul_le_mul_of_nonneg_left (h.flat hq) (by positivity : 0 ≤ (θ⁻¹ ^ 2) ^ 2)
  have h₃ := mul_le_mul_of_nonneg_left (h.part hm hm₀ he₀ he₁ hsum)
    (by positivity : 0 ≤ 2 * θ⁻¹ ^ 2 * κ⁻¹ ^ 2 + (κ⁻¹ ^ 2) ^ 2)
  refine (show Tw hc t u μ b d L ≤ _ from h₁).trans ?_
  linarith

end

end Bec.Soft

#print axioms Bec.Soft.Cut.cost_a
#print axioms Bec.Soft.Cut.cost_b
