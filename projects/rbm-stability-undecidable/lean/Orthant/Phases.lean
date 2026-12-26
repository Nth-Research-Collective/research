import Orthant.Clock

/-! # The three phases of a turn (Section 3, "Clock") -/

namespace Orthant
open Set

theorem Net.Good.M_le {ι : Type} [Fintype ι] {n : Net ℝ ι} (g : n.Good) : n.M ≤ 7 / 5 := by
  have := g.A2; unfold Net.M; rw [div_le_iff₀ (by linarith)]; linarith

namespace Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} {X Y N : Crd ι → ℝ → ℝ} (h : Sol n X Y N) (g : n.Good)
  {a b s t ν τ L : ℝ}

/-- The constant in the bound for `y_c`. -/
noncomputable def _root_.Orthant.Net.kc (n : Net ℝ ι) : ℝ := n.Mc + 1 + 2 * n.φS

include g
omit h in
theorem kc1 : 1 ≤ n.kc := by have := g.Mc0; have := g.φS0; unfold Net.kc; linarith

omit h in
theorem MB_le : 0 ≤ n.M / n.B ∧ n.M / n.B ≤ 1 / 1000 := by
  have h1 := g.Mpos; have h2 := g.M_le; have h3 := g.B_ge
  exact ⟨div_nonneg (by linarith) (by linarith), by rw [div_le_iff₀ (by linarith)]; linarith⟩

omit h in
theorem B_inv : 0 < 1 / (2 * n.B) ∧ 1 / (2 * n.B) ≤ 1 / 5000 := by
  have h3 := g.B_ge
  exact ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith)⟩

include h
theorem h0_le (hν : 0 ≤ ν) (hN : Osc N ν s t) (hs : 0 ≤ s) (hst : s ≤ t) :
    Y .C0 t - Y .C0 s ≤ (t - s) + ν := by
  refine (h.refl .C0).push_le hs hst (by linarith) fun u hu _ => ?_
  have e1 := h.eC0 hs hu.1
  have e2 := (h.refl .C0).eq s u hs hu.1
  have e3 := h.nonneg .C0 s hs
  have e4 := mul_nonneg (by linarith [g.B0] : 0 ≤ 1 + n.B) (sub_nonneg.2 (h.mono .C1 s u hs hu.1))
  have e6 := (abs_le.1 (hN .C0 s u le_rfl hu.1 hu.2)).1
  beta_reduce at e1 e2 ⊢
  linarith [hu.2]

theorem h2_le (hν : 0 ≤ ν) (hN : Osc N ν s t) (hs : 0 ≤ s) (hst : s ≤ t) :
    Y .C2 t - Y .C2 s ≤ (t - s) + ν := by
  refine (h.refl .C2).push_le hs hst (by linarith) fun u hu _ => ?_
  have e1 := h.eC2 hs hu.1
  have e2 := (h.refl .C2).eq s u hs hu.1
  have e3 := h.nonneg .C2 s hs
  have e4 := h.mono .C0 s u hs hu.1
  have e6 := (abs_le.1 (hN .C2 s u le_rfl hu.1 hu.2)).1
  beta_reduce at e1 e2 ⊢
  linarith [hu.2]

theorem h1_le (hν : 0 ≤ ν) (hN : Osc N ν s t) (hs : 0 ≤ s) (hst : s ≤ t) :
    Y .C1 t - Y .C1 s ≤ (t - s) + ν := by
  refine (h.refl .C1).push_le hs hst (by linarith) fun u hu _ => ?_
  have e1 := h.eC1 hs hu.1
  have e2 := (h.refl .C1).eq s u hs hu.1
  have e3 := h.nonneg .C1 s hs
  have e4 := mul_nonneg (by linarith [(B_inv g).1] : 0 ≤ 1 + 1 / (2 * n.B))
    (sub_nonneg.2 (h.mono .C2 s u hs hu.1))
  have e5 := mul_nonneg (MB_le g).1 (sub_nonneg.2 (h.mono .c s u hs hu.1))
  have e6 := (abs_le.1 (hN .C1 s u le_rfl hu.1 hu.2)).1
  beta_reduce at e1 e2 ⊢
  linarith [hu.2]

/-- Phase 0: `C_0` is near `0` and `h_1` is constant. -/
theorem phase0 (hτ : 0 ≤ τ) (hν : 0 ≤ ν) (hN : Osc N ν s t) (hs : 0 ≤ s) (hst : s ≤ t)
    (h0 : X .C0 s ≤ τ) (hc : ∀ u ∈ Icc s t, Y .C1 u = Y .C1 s) :
    (t - s) - (τ + ν) ≤ Y .C0 t - Y .C0 s ∧ Y .C2 t - Y .C2 s ≤ 2 * τ + 3 * ν := by
  have key : ∀ u ∈ Icc s t, (u - s) - (τ + ν) ≤ Y .C0 u - Y .C0 s := fun u hu => by
    have e0 := (h.refl .C0).le_push hs hu.1 le_rfl
    have e1 := h.eC0 hs hu.1
    have e2 := (h.refl .C0).eq s u hs hu.1
    have e6 := (abs_le.1 (hN .C0 s u le_rfl hu.1 hu.2)).2
    rw [hc u hu] at e1
    beta_reduce at e0 e1 e2
    linarith
  refine ⟨key t ⟨hst, le_rfl⟩, (h.refl .C2).push_le hs hst (by linarith) fun u hu _ => ?_⟩
  have e1 := h.eC2 hs hu.1
  have e2 := (h.refl .C2).eq s u hs hu.1
  have e3 := h.nonneg .C2 s hs
  have e6 := (abs_le.1 (hN .C2 s u le_rfl hu.1 hu.2)).1
  have e7 := key u hu
  beta_reduce at e1 e2 ⊢
  linarith [hu.1]

/-- The backlog regulator while `h_2` is constant. -/
theorem yc_flat (hν : 0 ≤ ν) (hN : Osc N ν s t) (hs : 0 ≤ s) (hst : s ≤ t)
    (hc : Y .C2 t = Y .C2 s) : n.M / n.B * (Y .c t - Y .c s) ≤ n.kc * ν := by
  have e1 := h.yc_le g hν hN hs hst
  rw [hc, sub_self, mul_zero, zero_add] at e1
  have e2 := h.mono .c s t hs hst
  have := MB_le g
  calc _ ≤ 1 * (Y .c t - Y .c s) := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    _ ≤ _ := by unfold Net.kc; linarith

/-- Phase 1: `C_1 = 0` at the start and `h_2` is constant. -/
theorem phase1 (hν : 0 ≤ ν) (hN : Osc N ν s t) (hs : 0 ≤ s) (hst : s ≤ t)
    (h0 : X .C1 s = 0) (hc : ∀ u ∈ Icc s t, Y .C2 u = Y .C2 s) :
    (t - s) - (1 + n.kc) * ν ≤ Y .C1 t - Y .C1 s ∧
      Y .C0 t - Y .C0 s ≤ (1 + (1 + n.B) * (1 + n.kc)) * ν := by
  have hk := kc1 g
  have hB := g.B0
  have key : ∀ u ∈ Icc s t, (u - s) - (1 + n.kc) * ν ≤ Y .C1 u - Y .C1 s := fun u hu => by
    have e0 := (h.refl .C1).le_push hs hu.1 le_rfl
    have e1 := h.eC1 hs hu.1
    have e2 := (h.refl .C1).eq s u hs hu.1
    have e5 := h.yc_flat g hν (hN.mono le_rfl hu.2) hs hu.1 (hc u hu)
    have e6 := (abs_le.1 (hN .C1 s u le_rfl hu.1 hu.2)).2
    rw [hc u hu] at e1
    beta_reduce at e0 e1 e2
    linarith
  refine ⟨key t ⟨hst, le_rfl⟩, (h.refl .C0).push_le hs hst (by positivity) fun u hu _ => ?_⟩
  have e1 := h.eC0 hs hu.1
  have e2 := (h.refl .C0).eq s u hs hu.1
  have e3 := h.nonneg .C0 s hs
  have e6 := (abs_le.1 (hN .C0 s u le_rfl hu.1 hu.2)).1
  have e7 := mul_le_mul_of_nonneg_left (key u hu) (by linarith : 0 ≤ 1 + n.B)
  have e8 := mul_nonneg hB.le (sub_nonneg.2 hu.1)
  beta_reduce at e1 e2 ⊢
  linarith

/-- Phase 2: `C_2 = 0` at the start and `h_0` is constant. -/
theorem phase2 (hν : 0 ≤ ν) (hN : Osc N ν s t) (hs : 0 ≤ s) (hst : s ≤ t)
    (h0 : X .C2 s = 0) (hc : ∀ u ∈ Icc s t, Y .C0 u = Y .C0 s) :
    (t - s) - ν ≤ Y .C2 t - Y .C2 s ∧ Y .C1 t - Y .C1 s ≤ 3 * ν ∧ X .C2 t ≤ 2 * ν := by
  have hi := B_inv g
  have key : ∀ u ∈ Icc s t, (u - s) - ν ≤ Y .C2 u - Y .C2 s := fun u hu => by
    have e0 := (h.refl .C2).le_push hs hu.1 le_rfl
    have e1 := h.eC2 hs hu.1
    have e2 := (h.refl .C2).eq s u hs hu.1
    have e6 := (abs_le.1 (hN .C2 s u le_rfl hu.1 hu.2)).2
    rw [hc u hu] at e1
    beta_reduce at e0 e1 e2
    linarith
  refine ⟨key t ⟨hst, le_rfl⟩, (h.refl .C1).push_le hs hst (by linarith) fun u hu _ => ?_, ?_⟩
  · have e1 := h.eC1 hs hu.1
    have e2 := (h.refl .C1).eq s u hs hu.1
    have e3 := h.nonneg .C1 s hs
    have e5 := mul_nonneg (MB_le g).1 (sub_nonneg.2 (h.mono .c s u hs hu.1))
    have e6 := (abs_le.1 (hN .C1 s u le_rfl hu.1 hu.2)).1
    have e7 := mul_le_mul_of_nonneg_left (key u hu) (by linarith : 0 ≤ 1 + 1 / (2 * n.B))
    have e8 := mul_nonneg hi.1.le (sub_nonneg.2 hu.1)
    have e9 := mul_le_mul_of_nonneg_right hi.2 hν
    beta_reduce at e1 e2 ⊢
    linarith
  · have e1 := h.eC2 hs hst
    have e2 := h.h2_le g hν hN hs hst
    have e6 := (abs_le.1 (hN .C2 s t le_rfl hst le_rfl)).2
    rw [hc t ⟨hst, le_rfl⟩] at e1
    linarith

end Sol

/-- The constant of the clock lemma. -/
noncomputable def Net.K1 {ι : Type} [Fintype ι] (n : Net ℝ ι) : ℝ := 200 * (1 + n.B) ^ 2 * (1 + n.kc)

/-- What the clock does in a turn from `a` with length `L`, with start errors and noise together `e`. -/
structure ClockTurn {ι : Type} [Fintype ι] (n : Net ℝ ι) (X Y : Crd ι → ℝ → ℝ) (a L e ν : ℝ)
    (t1 t2 t3 : ℝ) : Prop where
  h1 : a ≤ t1
  h2 : t1 ≤ t2
  h3 : t2 ≤ t3
  len1 : |t1 - a - L / n.B| ≤ n.K1 * e
  len2 : |t2 - t1 - L / n.B| ≤ n.K1 * e
  len3 : |t3 - t2 - L| ≤ n.K1 * e
  end3 : t3 ≤ a + 2 * L
  zero : X .C0 t3 = 0
  c0const : ∀ u ∈ Icc t2 t3, Y .C0 u = Y .C0 t2
  h2pre : Y .C2 t2 - Y .C2 a ≤ n.K1 * e
  c2 : ∀ u ∈ Icc t2 t3, X .C2 u ≤ 2 * ν
  h1post : ∀ u ∈ Icc t2 t3, Y .C1 u - Y .C1 t2 ≤ 3 * ν
  h2post : ∀ r u, t2 ≤ r → r ≤ u → u ≤ t3 → |Y .C2 u - Y .C2 r - (u - r)| ≤ 2 * ν
  bh1 : |n.B * (Y .C1 t2 - Y .C1 a) - L| ≤ n.K1 * e
  next : |n.B * X .C1 t3 - (L / 2 + n.M * (Y .c t3 - Y .c t2))| ≤ n.K1 * e
  big : ∀ u ∈ Icc a t3, L / (4 * n.B) - n.K1 * e ≤ X .C0 u + X .C1 u + X .C2 u

end Orthant
