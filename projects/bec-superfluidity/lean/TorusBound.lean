import TorusCorr

/-! A positive box average forces a positive correlation at half the side. -/

noncomputable section

open scoped BigOperators Matrix
open Challenge

namespace Bec.TorusBound

open TorusGeom Corr TorusCorr

variable {d L : ℕ}

/-- The occupation of one site is at most one. -/
theorem density_le_one {X : Type} [Fintype X] [DecidableEq X] {w : X → X → ℝ} (v : X → ℝ) {β : ℝ}
    (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (x : X) :
    corr w v β x x ≤ 1 := by
  have hZ := Gibbs.trace_exp_eq v hb hw
  have h := trace_exp_mul_star_nonneg (Gibbs.gen_isHermitian w v β hs) (annihilate x)ᴴ
  rw [Matrix.conjTranspose_conjTranspose] at h
  change 0 ≤ (Gibbs.Fr (Gibbs.gen w v β) x x).re at h
  rw [Gibbs.Fr_eq, if_pos rfl, hZ.1, Gibbs.F_eq_corr v hb hw, ← Complex.ofReal_sub,
    Complex.ofReal_re] at h
  have : corr w v β x x * Gibbs.Z w v β ≤ 1 * Gibbs.Z w v β := by linarith
  exact le_of_mul_le_mul_right this hZ.2

/-- A sum over the torus of a function of the first coordinate. -/
theorem sum_first (h : ZMod (L + 3) → ℝ) :
    ((L : ℝ) + 3) * ∑ r : Torus d L, h (r 0) =
      (Fintype.card (Torus d L) : ℝ) * ∑ m, h m := by
  have hs (m : ZMod (L + 3)) : ∑ r : Torus d L, h (r 0) = ∑ r : Torus d L, h (r 0 + m) := by
    have := Equiv.sum_comp (Equiv.addRight (line m : Torus d L)) fun r => h (r 0)
    rw [← this]
    simp [line]
  have h₁ : ∑ m : ZMod (L + 3), ∑ r : Torus d L, h (r 0 + m) =
      (Fintype.card (Torus d L) : ℝ) * ∑ m, h m := by
    rw [Finset.sum_comm]
    have : ∀ r : Torus d L, ∑ m, h (r 0 + m) = ∑ m, h m := fun r =>
      Equiv.sum_comp (Equiv.addLeft (r 0)) h
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← h₁]
  simp only [← hs, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  push_cast
  rfl

/-- The elementary geometric estimate over one period. -/
theorem sum_period {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1) :
    ∑ m : ZMod (L + 3), (if m.val = 0 then 1 else ε ^ m.val + ε ^ (L + 3 - m.val)) ≤
      1 + 2 * (ε / (1 - ε)) := by
  have e : ∑ m : ZMod (L + 3), (if m.val = 0 then 1 else ε ^ m.val + ε ^ (L + 3 - m.val)) =
      ∑ k ∈ Finset.range (L + 3), (if k = 0 then 1 else ε ^ k + ε ^ (L + 3 - k)) :=
    Fin.sum_univ_eq_sum_range (fun k => if k = 0 then 1 else ε ^ k + ε ^ (L + 3 - k)) (L + 3)
  rw [e, Finset.sum_range_succ', if_pos rfl]
  have h₂ : ∑ k ∈ Finset.range (L + 2), (if k + 1 = 0 then 1 else ε ^ (k + 1) + ε ^ (L + 3 - (k + 1))) =
      2 * ∑ k ∈ Finset.range (L + 2), ε ^ (k + 1) := by
    have hr := Finset.sum_range_reflect (fun k => ε ^ (k + 1)) (L + 2)
    have : ∀ k ∈ Finset.range (L + 2),
        (if k + 1 = 0 then 1 else ε ^ (k + 1) + ε ^ (L + 3 - (k + 1))) =
          ε ^ (k + 1) + ε ^ (L + 2 - 1 - k + 1) := by
      intro k hk
      have hk' := Finset.mem_range.mp hk
      rw [if_neg (by omega), show L + 3 - (k + 1) = L + 2 - 1 - k + 1 by omega]
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, hr]
    ring
  rw [h₂]
  have h₃ : ∑ k ∈ Finset.range (L + 2), ε ^ (k + 1) ≤ ε / (1 - ε) := by
    have hg := (summable_geometric_of_lt_one h₀.le h₁).sum_le_tsum (Finset.range (L + 2))
      (fun k _ => (pow_pos h₀ k).le)
    rw [tsum_geometric_of_lt_one h₀.le h₁] at hg
    simp only [pow_succ, ← Finset.sum_mul]
    calc _ ≤ (1 - ε)⁻¹ * ε := mul_le_mul_of_nonneg_right hg h₀.le
      _ = _ := by rw [mul_comm, div_eq_mul_inv]
  linarith

section

variable {t μ β : ℝ} (ht : 0 < t) (hb : 0 < β)

include ht hb

theorem gs_pos : 0 < gs d L t μ β := g_pos ht hb _

theorem gs_le_half : gs d L t μ β ≤ 1 / 2 := g_le_half ht hb (by omega) (by omega)

/-- Decay along the axis at the rate fixed by the endpoint value. -/
theorem g_le_pow {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1)
    (hε : ε ^ (2 * ((L + 3) / 2)) = gs d L t μ β) {j : ℕ} (hj : 1 ≤ j) (hJ : j ≤ (L + 3) / 2) :
    g d L t μ β j ≤ ε ^ j := by
  set J := (L + 3) / 2 with hJdef
  set k := (J + j - 1) / j with hk
  have hk₁ : k * j ≤ J + j - 1 := Nat.div_mul_le_self _ _
  have hk₂ : J ≤ k * j := by
    have h : J + j - 1 < k * j + j := Nat.lt_div_mul_add (a := J + j - 1) hj
    omega
  have hk₃ : 1 ≤ k := by
    rcases Nat.eq_zero_or_pos k with h | h
    · rw [h, zero_mul] at hk₂
      omega
    · exact h
  have h := g_pow (d := d) (L := L) (μ := μ) ht hb hj hJ k hk₃ J (by omega) hk₂ le_rfl
  have h' : g d L t μ β j ^ k ≤ (ε ^ j) ^ k := by
    refine h.trans ?_
    change gs d L t μ β ≤ _
    rw [← hε, ← pow_mul]
    refine pow_le_pow_of_le_one h₀.le h₁.le ?_
    rw [mul_comm j k]
    omega
  exact le_of_pow_le_pow_left₀ (by omega) (pow_pos h₀ j).le h'

theorem G_line_le {ε : ℝ} (h₀ : 0 < ε) (h₁ : ε < 1)
    (hε : ε ^ (2 * ((L + 3) / 2)) = gs d L t μ β) (m : ZMod (L + 3)) :
    G t μ β (line m : Torus d L) ≤
      if m.val = 0 then 1 else ε ^ m.val + ε ^ (L + 3 - m.val) := by
  have hv := val_lt m
  split_ifs with hm
  · have : m = 0 := (ZMod.val_eq_zero m).mp hm
    subst this
    have hz := line_zero (d := d) (L := L)
    rw [Nat.cast_zero] at hz
    rw [hz]
    exact density_le_one _ hb.le (weight_nonneg ht) (weight_symm t) 0
  · by_cases h : m.val ≤ (L + 3) / 2
    · have h' := g_le_pow (d := d) (μ := μ) ht hb h₀ h₁ hε (by omega) h
      unfold g at h'
      rw [ZMod.natCast_zmod_val] at h'
      exact h'.trans (le_add_of_nonneg_right (pow_pos h₀ _).le)
    · have h' := g_le_pow (d := d) (μ := μ) ht hb h₀ h₁ hε
        (show 1 ≤ L + 3 - m.val by omega) (by omega)
      have e : ((L + 3 - m.val : ℕ) : ZMod (L + 3)) = -m := by
        rw [Nat.cast_sub hv.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
      unfold g at h'
      rw [e] at h'
      have hn := G_neg_coord (d := d) (L := L) t μ β 0 (line m)
      have e' : Function.update (line m : Torus d L) 0 (-(line m : Torus d L) 0) = line (-m) := by
        rw [line_eq, line_eq, Function.update_self, Function.update_idem]
      rw [e'] at hn
      rw [hn] at h'
      exact h'.trans (le_add_of_nonneg_left (pow_pos h₀ _).le)

theorem condensate_eq : condensate d L t μ β =
    (∑ r : Torus d L, G t μ β r) / Fintype.card (Torus d L) := by
  have hc : (0 : ℝ) < Fintype.card (Torus d L) := by exact_mod_cast Fintype.card_pos
  unfold condensate
  have : ∀ x : Torus d L, ∑ y : Torus d L, corr (torusWeights t) (fun _ => -μ) β x y =
      ∑ r : Torus d L, G t μ β r := by
    intro x
    simp only [corr_eq_G]
    exact Equiv.sum_comp (Equiv.subRight x) fun r => G t μ β r
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The box average is controlled by the logarithm of the endpoint correlation. -/
theorem condensate_le : condensate d L t μ β ≤
    1 / ((L : ℝ) + 3) + 2 / Real.log (1 / gs d L t μ β) := by
  have hg := gs_pos (d := d) (L := L) (μ := μ) ht hb
  have hg' := gs_le_half (d := d) (L := L) (μ := μ) ht hb
  set J := (L + 3) / 2 with hJ
  have hJ₁ : (1 : ℝ) ≤ J := by exact_mod_cast (show 1 ≤ (L + 3) / 2 by omega)
  have hJ₂ : 2 * (J : ℝ) ≤ (L : ℝ) + 3 := by exact_mod_cast (show 2 * ((L + 3) / 2) ≤ L + 3 by omega)
  set K := Real.log (1 / gs d L t μ β) with hK
  have hKpos : 0 < K := Real.log_pos (by rw [lt_div_iff₀ hg]; linarith)
  have hKe : Real.log (gs d L t μ β) = -K := by rw [hK, one_div, Real.log_inv, neg_neg]
  set ε := Real.exp (-(K / (2 * J))) with hεdef
  have hdiv : 0 < K / (2 * J) := by positivity
  have h₀ : 0 < ε := Real.exp_pos _
  have h₁ : ε < 1 := by rw [hεdef, Real.exp_lt_one_iff]; linarith
  have hε : ε ^ (2 * J) = gs d L t μ β := by
    rw [hεdef, ← Real.exp_nat_mul]
    push_cast
    rw [show 2 * (J : ℝ) * -(K / (2 * J)) = -K by field_simp, ← hKe, Real.exp_log hg]
  have hc : (0 : ℝ) < Fintype.card (Torus d L) := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) < (L : ℝ) + 3 := by positivity
  have hsum : ((L : ℝ) + 3) * ∑ r : Torus d L, G t μ β r ≤
      (Fintype.card (Torus d L) : ℝ) * (1 + 2 * (ε / (1 - ε))) := by
    have h₂ : ∑ r : Torus d L, G t μ β r ≤ ∑ r : Torus d L,
        (fun m : ZMod (L + 3) => if m.val = 0 then 1 else ε ^ m.val + ε ^ (L + 3 - m.val)) (r 0) :=
      Finset.sum_le_sum fun r _ => (G_le_line ht hb.le r).trans (G_line_le ht hb h₀ h₁ hε _)
    refine (mul_le_mul_of_nonneg_left h₂ hn.le).trans ?_
    exact (sum_first (d := d) fun m : ZMod (L + 3) =>
      if m.val = 0 then 1 else ε ^ m.val + ε ^ (L + 3 - m.val)).trans_le
        (mul_le_mul_of_nonneg_left (sum_period h₀ h₁) hc.le)
  have hgeo : ε / (1 - ε) ≤ 2 * J / K := by
    have h₂ : K / (2 * J) + 1 ≤ 1 / ε := by
      rw [hεdef, Real.exp_neg, one_div, inv_inv]
      exact Real.add_one_le_exp _
    have h₃ : 0 < 1 - ε := by linarith
    rw [div_le_div_iff₀ h₃ hKpos]
    have h₄ : (K / (2 * J) + 1) * ε ≤ 1 := by
      have := mul_le_mul_of_nonneg_right h₂ h₀.le
      rwa [one_div, inv_mul_cancel₀ h₀.ne'] at this
    have h₅ : K / (2 * J) * ε ≤ 1 - ε := by linarith
    calc ε * K = (2 * J) * (K / (2 * J) * ε) := by field_simp
      _ ≤ 2 * J * (1 - ε) := mul_le_mul_of_nonneg_left h₅ (by positivity)
  rw [condensate_eq ht hb]
  have h₆ : (∑ r : Torus d L, G t μ β r) / Fintype.card (Torus d L) ≤
      (1 + 2 * (ε / (1 - ε))) / ((L : ℝ) + 3) := by
    rw [div_le_div_iff₀ hc hn]
    linarith
  refine h₆.trans ?_
  rw [add_div]
  have h₇ : 2 * (ε / (1 - ε)) / ((L : ℝ) + 3) ≤ 2 / K := by
    rw [div_le_div_iff₀ hn hKpos]
    have h₈ := mul_le_mul_of_nonneg_right hgeo hKpos.le
    rw [div_mul_cancel₀ _ hKpos.ne'] at h₈
    linarith
  linarith

/-- The explicit lower bound for the smallest correlation on the axis. -/
theorem gs_ge (hn : 1 / ((L : ℝ) + 3) < condensate d L t μ β) :
    Real.exp (-2 / (condensate d L t μ β - 1 / ((L : ℝ) + 3))) ≤ gs d L t μ β := by
  have hg := gs_pos (d := d) (L := L) (μ := μ) ht hb
  have hg' := gs_le_half (d := d) (L := L) (μ := μ) ht hb
  have h := condensate_le (d := d) (L := L) (μ := μ) ht hb
  set δ := condensate d L t μ β - 1 / ((L : ℝ) + 3) with hδ
  have hδpos : 0 < δ := by linarith
  have hKpos : 0 < Real.log (1 / gs d L t μ β) := Real.log_pos (by rw [lt_div_iff₀ hg]; linarith)
  have h₁ : δ ≤ 2 / Real.log (1 / gs d L t μ β) := by linarith
  rw [le_div_iff₀ hKpos] at h₁
  rw [← Real.le_log_iff_exp_le hg]
  rw [one_div, Real.log_inv] at h₁
  rw [div_le_iff₀ hδpos]
  linarith

end

end Bec.TorusBound

#print axioms Bec.TorusBound.gs_ge
