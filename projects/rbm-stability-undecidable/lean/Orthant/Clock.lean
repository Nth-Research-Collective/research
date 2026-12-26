import Orthant.Net

/-! # The clock and the signals in one turn (first half of the turn lemma, Section 3) -/

namespace Orthant
open Finset Set

/-- All noise components oscillate by at most `ν` on `[a, b]`. -/
def Osc {ι : Type} (N : Crd ι → ℝ → ℝ) (ν a b : ℝ) : Prop :=
  ∀ i s t, a ≤ s → s ≤ t → t ≤ b → |N i t - N i s| ≤ ν

theorem Osc.mono {ι : Type} {N : Crd ι → ℝ → ℝ} {ν a b a' b' : ℝ} (h : Osc N ν a b) (h1 : a ≤ a')
    (h2 : b' ≤ b) : Osc N ν a' b' := fun i s t hs hst ht => h i s t (h1.trans hs) hst (ht.trans h2)

/-- Existence of a first zero, by contradiction. -/
theorem Refl.exists_first_zero {x ξ y : ℝ → ℝ} (h : Refl x ξ y) {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (H : (∀ u ∈ Icc s t, 0 < x u) → x t ≤ 0) :
    ∃ u ∈ Icc s t, x u = 0 ∧ ∀ v, s ≤ v → v ≤ u → y v = y s := by
  have : ∃ u ∈ Icc s t, x u = 0 := by
    by_contra hc
    push Not at hc
    have hp : ∀ u ∈ Icc s t, 0 < x u := fun u hu =>
      lt_of_le_of_ne (h.nonneg u (hs.trans hu.1)) (Ne.symm (hc u hu))
    exact absurd (H hp) (not_le.2 (hp t ⟨hst, le_rfl⟩))
  obtain ⟨u, hu, hxu⟩ := this
  obtain ⟨u', hu', hx', hpos⟩ := first_zero h.contx h.nonneg hs hu.1 hxu
  refine ⟨u', ⟨hu'.1, hu'.2.trans hu.2⟩, hx', fun v hsv hv => ?_⟩
  rcases (h.mono s v hs hsv).eq_or_lt with e | hlt
  · exact e.symm
  · exfalso
    -- the last push time `r` before `v`, and the regulator is constant before `u'`
    obtain ⟨r, hr, hr0, hry⟩ := h.last_push hs hsv hlt
    have hru : r = u' := le_antisymm (hr.2.trans hv) (by
      by_contra hc; push Not at hc; exact absurd (hpos r hr.1 hc) (by rw [hr0]; exact lt_irrefl _))
    -- `y` is constant on `[s, u')`, hence at `u'` by continuity
    have hc : ContinuousOn y (Icc s u') := h.conty.mono fun w hw => hs.trans hw.1
    have hsu : s < u' := by
      rcases hu'.1.eq_or_lt with e | h'
      · exfalso; rw [← hry, hru, ← e] at hlt; exact lt_irrefl _ hlt
      · exact h'
    have hcl : IsClosed (Icc s u' ∩ y ⁻¹' {y s}) :=
      hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    have hsub : Ico s u' ⊆ Icc s u' ∩ y ⁻¹' {y s} := fun w hw => ⟨⟨hw.1, hw.2.le⟩,
      h.flat s w hs hw.1 fun z hz => hpos z hz.1 (hz.2.trans_lt hw.2)⟩
    have : u' ∈ Icc s u' ∩ y ⁻¹' {y s} :=
      hcl.closure_subset_iff.2 hsub (by rw [closure_Ico hsu.ne]; exact ⟨hsu.le, le_rfl⟩)
    have h3 : y u' = y s := this.2
    rw [← hry, hru, h3] at hlt; exact lt_irrefl _ hlt

namespace Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} {X Y N : Crd ι → ℝ → ℝ} (h : Sol n X Y N) (g : n.Good)
  {a b s t ν : ℝ}

theorem q_zero (k : ℕ) (hk : k = 0) (t : ℝ) : q Y k t = Y .C2 t := by simp [q, Net.qq, hk]
theorem q_succ (k : Fin 24) (t : ℝ) : q Y (k + 1) t = Y (.T k) t := by simp [q, Net.qq]

include h
theorem q_mono (k : ℕ) (hs : 0 ≤ s) (hst : s ≤ t) : q Y k s ≤ q Y k t := by
  unfold q Net.qq; split_ifs
  · exact h.mono _ _ _ hs hst
  · exact h.mono _ _ _ hs hst
  · exact le_rfl

include g
theorem q_le (hν : 0 ≤ ν) (hN : Osc N ν s t) (k : ℕ) (hs : 0 ≤ s) (hst : s ≤ t) :
    q Y k t - q Y k s ≤ Y .C2 t - Y .C2 s + ν := by
  have hC2 := h.mono .C2 s t hs hst
  unfold q Net.qq; split_ifs with h1 h2
  · linarith
  · refine (h.refl (.T ⟨k - 1, h2⟩)).push_le hs hst (by linarith) fun u hu _ => ?_
    have e1 := h.eT ⟨k - 1, h2⟩ hs hu.1
    have e2 := (h.refl (.T ⟨k - 1, h2⟩)).eq s u hs hu.1
    have e3 := h.nonneg (.T ⟨k - 1, h2⟩) s hs
    have e4 := h.mono .C1 s u hs hu.1
    have e5 := h.mono .C2 u t (hs.trans hu.1) hu.2
    have e6 := (abs_le.1 (hN (.T ⟨k - 1, h2⟩) s u le_rfl hu.1 hu.2)).1
    have e7 : 0 ≤ (((k - 1 : ℕ) : ℝ) + 1) / 25 * n.B * (Y .C1 u - Y .C1 s) := by
      have := g.B0; have : 0 ≤ Y .C1 u - Y .C1 s := by linarith
      positivity
    beta_reduce at e1 e2 ⊢
    linarith
  · linarith

theorem sg_abs (hν : 0 ≤ ν) (hN : Osc N ν s t) (k : ℕ) (hs : 0 ≤ s) (hst : s ≤ t) :
    |sg Y k t - sg Y k s| ≤ 25 * (Y .C2 t - Y .C2 s + ν) := by
  have h1 := h.q_le g hν hN k hs hst
  have h2 := h.q_le g hν hN (k + 1) hs hst
  have h3 := h.q_mono k hs hst
  have h4 := h.q_mono (k + 1) hs hst
  simp only [sg_def]; rw [abs_le]; constructor <;> linarith

/-- A store loses at most what its reset takes away. -/
theorem s_ge (hν : 0 ≤ ν) (hN : Osc N ν s t) (j : ι) (hs : 0 ≤ s) (hst : s ≤ t) :
    -(25 * n.D * (Y .C2 t - Y .C2 s + ν)) ≤
      (X (.s j) t - X (.s j) s) - (N (.s j) t - N (.s j) s) := by
  have h1 := h.es j hs hst
  have h2 := (abs_le.1 (h.sg_abs g hν hN (rsI (n.lev j)) hs hst)).2
  have h3 := mul_le_mul_of_nonneg_left h2 g.D0.le
  have h4 := h.mono (.z j) s t hs hst
  have h5 := h.mono (.s j) s t hs hst
  linarith

theorem v_le (hν : 0 ≤ ν) (hN : Osc N ν s t) (j : ι) (hs : 0 ≤ s) (hst : s ≤ t) :
    Y (.s j) t - Y (.s j) s ≤ 25 * n.D * (Y .C2 t - Y .C2 s + ν) + ν := by
  have hC2 := h.mono .C2 s t hs hst
  have hD := g.D0
  refine (h.refl (.s j)).push_le hs hst (by nlinarith [mul_nonneg hD.le (by linarith : 0 ≤ Y .C2 t - Y .C2 s + ν)])
    fun u hu _ => ?_
  have hN' := hN.mono le_rfl hu.2
  have e1 := h.es j hs hu.1
  have e2 := (h.refl (.s j)).eq s u hs hu.1
  have e3 := h.nonneg (.s j) s hs
  have e4 := h.mono (.z j) s u hs hu.1
  have e5 := h.mono .C2 u t (hs.trans hu.1) hu.2
  have e6 := (abs_le.1 (hN (.s j) s u le_rfl hu.1 hu.2)).1
  have e7 := mul_le_mul_of_nonneg_left (abs_le.1 (h.sg_abs g hν hN' (rsI (n.lev j)) hs hu.1)).2 hD.le
  have e8 := mul_le_mul_of_nonneg_left e5 hD.le
  beta_reduce at e1 e2 ⊢
  linarith

/-- Weighted sums of store changes are bounded below. -/
theorem sum_w_ge {κ : ℝ} (j : ι) (f : ι → ℝ) (hκ : 0 ≤ κ) (hf : ∀ i, n.w j i ≠ 0 → -κ ≤ f i) :
    -(n.wS * κ) ≤ ∑ i, n.w j i * f i := by
  have h1 : ∑ i, n.w j i * (-κ) ≤ ∑ i, n.w j i * f i := sum_le_sum fun i _ => by
    by_cases hw : n.w j i = 0
    · simp [hw]
    · exact mul_le_mul_of_nonneg_left (hf i hw) (g.w0 j i)
  rw [← sum_mul] at h1
  have h2 := mul_le_mul_of_nonneg_right (g.w_le j) hκ
  linarith

theorem y_le (hν : 0 ≤ ν) (hN : Osc N ν s t) (j : ι) (hs : 0 ≤ s) (hst : s ≤ t) :
    Y (.z j) t - Y (.z j) s ≤
      25 * (n.D * n.wS + n.lam + 2 * n.b j) * (Y .C2 t - Y .C2 s + ν) + ν := by
  have hC2 := h.mono .C2 s t hs hst
  have hD := g.D0; have hl := g.lam0; have hb := g.b0 j; have hw := g.wS0
  have hc : 0 ≤ 25 * (n.D * n.wS + n.lam + 2 * n.b j) := by positivity
  refine (h.refl (.z j)).push_le hs hst (by nlinarith [mul_nonneg hc (by linarith : 0 ≤ Y .C2 t - Y .C2 s + ν)])
    fun u hu _ => ?_
  have hN' := hN.mono le_rfl hu.2
  have hC2' := h.mono .C2 s u hs hu.1
  have e1 := h.ez j hs hu.1
  have e2 := (h.refl (.z j)).eq s u hs hu.1
  have e3 := h.nonneg (.z j) s hs
  have e5 := h.mono .C2 u t (hs.trans hu.1) hu.2
  have e6 := (abs_le.1 (hN (.z j) s u le_rfl hu.1 hu.2)).1
  have e7 := mul_le_mul_of_nonneg_left (abs_le.1 (h.sg_abs g hν hN' (rsI (n.lev j)) hs hu.1)).2 hl.le
  have e8 := mul_le_mul_of_nonneg_left (abs_le.1 (h.sg_abs g hν hN' (upI (n.lev j)) hs hu.1)).2 hb
  have e9 := mul_le_mul_of_nonneg_left (abs_le.1 (h.sg_abs g hν hN' (dnI (n.lev j)) hs hu.1)).1 hb
  have e10 := h.sum_w_ge g (κ := 25 * n.D * (Y .C2 u - Y .C2 s + ν)) j
    (fun i => (X (.s i) u - X (.s i) s) - (N (.s i) u - N (.s i) s))
    (mul_nonneg (by linarith) (by linarith)) fun i _ => h.s_ge g hν hN' i hs hu.1
  have e11 := mul_le_mul_of_nonneg_left e5 hc
  beta_reduce at e1 e2 e10 ⊢
  linarith

theorem yc_le (hν : 0 ≤ ν) (hN : Osc N ν s t) (hs : 0 ≤ s) (hst : s ≤ t) :
    Y .c t - Y .c s ≤ n.Mc * (Y .C2 t - Y .C2 s) + (n.Mc + 1 + 2 * n.φS) * ν := by
  have hC2 := h.mono .C2 s t hs hst
  have hη := g.ηpos; have hφ := g.φS0; have hM := g.Mc0; have hD := g.D0; have hl := g.lam0
  have hw := g.wS0; have hbS := g.bS0
  refine (h.refl .c).push_le hs hst (by have : 0 ≤ Y .C2 t - Y .C2 s := by linarith
                                        positivity) fun u hu _ => ?_
  have hN' := hN.mono le_rfl hu.2
  have hC2' := h.mono .C2 s u hs hu.1
  have e1 := h.ec hs hu.1
  have e2 := (h.refl .c).eq s u hs hu.1
  have e3 := h.nonneg .c s hs
  have e5 := h.mono .C2 u t (hs.trans hu.1) hu.2
  have e6 := (abs_le.1 (hN .c s u le_rfl hu.1 hu.2)).1
  have e7 := mul_le_mul_of_nonneg_left (abs_le.1 (h.sg_abs g hν hN' (rsI 7) hs hu.1)).2 hη.le
  have e8 : ∑ j, n.φ j * ((X (.s j) u - X (.s j) s) - (N (.s j) u - N (.s j) s)) ≤
      n.φS * (25 * (n.D * n.wS + 2 * n.D + n.lam + 2 * n.bS) * (Y .C2 u - Y .C2 s + ν) + 2 * ν) := by
    rw [Net.φS, sum_mul]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (g.φ0 j)
    have f1 := h.es j hs hu.1
    have f2 := h.y_le g hν hN' j hs hu.1
    have f3 := h.v_le g hν hN' j hs hu.1
    have f4 := mul_le_mul_of_nonneg_left (abs_le.1 (h.sg_abs g hν hN' (rsI (n.lev j)) hs hu.1)).1 hD.le
    have f5 := mul_le_mul_of_nonneg_right (g.b_le j) (by linarith : 0 ≤ Y .C2 u - Y .C2 s + ν)
    linarith
  have e9 := mul_le_mul_of_nonneg_left e5 hM
  have e10 : n.φS * (25 * (n.D * n.wS + 2 * n.D + n.lam + 2 * n.bS) * (Y .C2 u - Y .C2 s + ν) + 2 * ν)
      + n.η * (25 * (Y .C2 u - Y .C2 s + ν)) = n.Mc * (Y .C2 u - Y .C2 s + ν) + 2 * n.φS * ν := by
    unfold Net.Mc; ring
  beta_reduce at e1 e2 e8 ⊢
  linarith

end Sol
end Orthant
