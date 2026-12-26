import Orthant.Phases

/-! # The clock lemma: existence of the three phase ends -/

namespace Orthant
open Set
namespace Sol
variable {ι : Type} [Fintype ι] {n : Net ℝ ι} {X Y N : Crd ι → ℝ → ℝ} (h : Sol n X Y N) (g : n.Good)
  {a ν τ L : ℝ}

include h g in
theorem big_phase2 {t2 u l κ : ℝ} (hν : 0 ≤ ν) (hN : Osc N ν t2 u) (t20 : 0 ≤ t2) (hu2 : t2 ≤ u)
    (z2 : X .C2 t2 = 0) (hc : ∀ v ∈ Icc t2 u, Y .C0 v = Y .C0 t2) (hl : l = L / n.B) (hl0 : 0 < l)
    (hκ : 0 ≤ κ) (C0t2 : L - κ / 2 ≤ X .C0 t2) (hνκ : 20 * ν ≤ κ) :
    l / 4 - κ ≤ X .C0 u + X .C1 u + X .C2 u := by
  have hB0 := g.B0
  have hMB := MB_le g
  have hBi := B_inv g
  have n0 := h.nonneg .C0 u (t20.trans hu2)
  have n2 := h.nonneg .C2 u (t20.trans hu2)
  have p := h.phase2 g hν hN t20 hu2 z2 hc
  have q1 := h.eC0 t20 hu2
  have q2 := h.eC1 t20 hu2
  have q3 := (abs_le.1 (hN .C0 t2 u le_rfl hu2 le_rfl)).1
  have q4 := (abs_le.1 (hN .C1 t2 u le_rfl hu2 le_rfl)).1
  have q5 := mul_nonneg (by linarith : 0 ≤ 1 + n.B) (sub_nonneg.2 (h.mono .C1 _ _ t20 hu2))
  have q6 := mul_nonneg hMB.1 (sub_nonneg.2 (h.mono .c _ _ t20 hu2))
  have q7 := h.mono .C1 _ _ t20 hu2
  have q8 := mul_le_mul_of_nonneg_left p.1 (by linarith : 0 ≤ 1 + 1 / (2 * n.B))
  have q9 := h.nonneg .C1 t2 t20
  rw [hc u ⟨hu2, le_rfl⟩] at q1
  obtain ⟨i, hi⟩ : ∃ i, i = 1 / (2 * n.B) := ⟨_, rfl⟩
  rw [← hi] at q2 q8 hBi
  have hiL : i * L = l / 2 := by rw [hi, hl]; field_simp
  have s1 : i * X .C0 u ≤ X .C0 u := by nlinarith [hBi.2]
  have s2 : i * (X .C0 t2 - (u - t2) - ν) ≤ i * X .C0 u :=
    mul_le_mul_of_nonneg_left (by linarith) hBi.1.le
  have s4 : i * (L - κ / 2) ≤ i * X .C0 t2 := mul_le_mul_of_nonneg_left C0t2 hBi.1.le
  have s5 : i * ν ≤ ν := by nlinarith [hBi.2]
  have s6 : i * κ ≤ κ := by nlinarith [hBi.2]
  linarith

set_option maxHeartbeats 1000000 in
include h g in
theorem clock_turn (ha : 0 ≤ a) (hL : 0 < L) (hτ : 0 ≤ τ) (hν : 0 ≤ ν)
    (hN : Osc N ν a (a + 2 * L)) (c0 : X .C0 a ≤ τ) (c2 : X .C2 a ≤ τ) (c1 : n.B * X .C1 a = L)
    (small : 8 * n.K1 * (τ + ν) ≤ L) :
    ∃ t1 t2 t3, ClockTurn n X Y a L (τ + ν) ν t1 t2 t3 := by
  have hk := kc1 g
  have hB := g.B_ge
  have hB0 := g.B0
  have hMB := MB_le g
  have hBi := B_inv g
  have hMc := g.Mc0
  have hkM : n.Mc ≤ n.kc := by have := g.φS0; unfold Net.kc; linarith
  obtain ⟨e, he⟩ : ∃ e, e = τ + ν := ⟨_, rfl⟩
  rw [← he] at small ⊢
  have e0 : 0 ≤ e := by linarith
  have hνe : ν ≤ e := by linarith
  -- monomials
  have m1 : 0 ≤ n.B * e := by positivity
  have m2 : 0 ≤ n.B * n.B * e := by positivity
  have m3 : 0 ≤ n.kc * e := by positivity
  have m4 : 0 ≤ n.B * n.kc * e := by positivity
  have m5 : 0 ≤ n.B * n.B * n.kc * e := by positivity
  have v1 : n.B * ν ≤ n.B * e := mul_le_mul_of_nonneg_left hνe hB0.le
  have v2 : n.kc * ν ≤ n.kc * e := mul_le_mul_of_nonneg_left hνe (by linarith)
  have v3 : n.B * n.kc * ν ≤ n.B * n.kc * e := mul_le_mul_of_nonneg_left hνe (by positivity)
  have v4 : n.B * (n.B * ν) ≤ n.B * (n.B * e) := mul_le_mul_of_nonneg_left v1 hB0.le
  have v5 : n.B * (n.B * n.kc * ν) ≤ n.B * (n.B * n.kc * e) := mul_le_mul_of_nonneg_left v3 hB0.le
  have K1e : n.K1 * e = 200 * (e + 2 * (n.B * e) + n.B * n.B * e + n.kc * e + 2 * (n.B * n.kc * e)
      + n.B * n.B * n.kc * e) := by unfold Net.K1; ring
  have small' : 8 * (n.K1 * e) ≤ L := by linarith
  obtain ⟨l, hl⟩ : ∃ l, l = L / n.B := ⟨_, rfl⟩
  have hBl : n.B * l = L := by rw [hl]; field_simp
  have hl0 : 0 < l := by rw [hl]; positivity
  have hlL : 2500 * l ≤ L := by rw [← hBl]; exact mul_le_mul_of_nonneg_right hB hl0.le
  have c1' : X .C1 a = l := by rw [hl, ← c1]; field_simp
  -- phase 0
  have E1 : ∃ t1 ∈ Icc a (a + l + (10 + 4 * n.kc) * e), X .C1 t1 = 0 ∧
      ∀ v, a ≤ v → v ≤ t1 → Y .C1 v = Y .C1 a := by
    have hst : a ≤ a + l + (10 + 4 * n.kc) * e := by nlinarith
    refine (h.refl .C1).exists_first_zero ha hst fun hp => ?_
    have hN' : Osc N ν a (a + l + (10 + 4 * n.kc) * e) := hN.mono le_rfl (by linarith)
    have hc : ∀ u ∈ Icc a (a + l + (10 + 4 * n.kc) * e), Y .C1 u = Y .C1 a := fun u hu =>
      h.flat .C1 a u ha hu.1 fun v hv => hp v ⟨hv.1, hv.2.trans hu.2⟩
    have p := h.phase0 g hτ hν hN' ha hst c0 hc
    have q1 := h.eC1 ha hst
    have q2 := h.yc_le g hν hN' ha hst
    have q3 := (abs_le.1 (hN' .C1 a _ le_rfl hst le_rfl)).2
    have q4 := h.mono .C2 a _ ha hst
    have q5 := h.mono .c a _ ha hst
    have q6 : n.Mc * (Y .C2 (a + l + (10 + 4 * n.kc) * e) - Y .C2 a) ≤ n.kc * (3 * e) :=
      mul_le_mul hkM (by linarith [p.2]) (by linarith) (by linarith)
    have q7 : n.M / n.B * (Y .c (a + l + (10 + 4 * n.kc) * e) - Y .c a) ≤
        1 * (Y .c (a + l + (10 + 4 * n.kc) * e) - Y .c a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have q8 : 1 / (2 * n.B) * (Y .C2 (a + l + (10 + 4 * n.kc) * e) - Y .C2 a) ≤
        1 * (Y .C2 (a + l + (10 + 4 * n.kc) * e) - Y .C2 a) :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have q9 : (n.Mc + 1 + 2 * n.φS) * ν = n.kc * ν := by unfold Net.kc; ring
    rw [hc _ ⟨hst, le_rfl⟩, c1'] at q1
    linarith [p.2]
  obtain ⟨t1, ⟨at1, t1b⟩, z1, hc1⟩ := E1
  have t10 : 0 ≤ t1 := ha.trans at1
  have hN1 : Osc N ν a t1 := hN.mono le_rfl (by linarith)
  have P0 := h.phase0 g hτ hν hN1 ha at1 c0 fun u hu => hc1 u hu.1 hu.2
  have P0' := h.h0_le g hν hN1 ha at1
  have t1a : l - ν ≤ t1 - a := by
    have q1 := h.eC1 ha at1
    have q3 := (abs_le.1 (hN1 .C1 a _ le_rfl at1 le_rfl)).1
    have q4 := mul_nonneg (by linarith : 0 ≤ 1 + 1 / (2 * n.B)) (sub_nonneg.2 (h.mono .C2 a _ ha at1))
    have q5 := mul_nonneg hMB.1 (sub_nonneg.2 (h.mono .c a _ ha at1))
    rw [hc1 t1 at1 le_rfl, c1', z1] at q1
    linarith
  have C2t1 : (t1 - a) - 3 * e ≤ X .C2 t1 ∧ X .C2 t1 ≤ (t1 - a) + 7 * e := by
    have q1 := h.eC2 ha at1
    have q3 := abs_le.1 (hN1 .C2 a _ le_rfl at1 le_rfl)
    have q4 := h.mono .C2 a _ ha at1
    have q5 := h.nonneg .C2 a ha
    constructor <;> linarith [P0.1, P0.2, q3.1, q3.2]
  have C0t1 : X .C0 t1 ≤ 3 * e := by
    have q1 := h.eC0 ha at1
    have q3 := (abs_le.1 (hN1 .C0 a _ le_rfl at1 le_rfl)).2
    rw [hc1 t1 at1 le_rfl] at q1
    linarith
  -- phase 1
  have E2 : ∃ t2 ∈ Icc t1 (t1 + X .C2 t1 + (5 + 4 * (1 + n.B) * (1 + n.kc)) * e), X .C2 t2 = 0 ∧
      ∀ v, t1 ≤ v → v ≤ t2 → Y .C2 v = Y .C2 t1 := by
    have hst : t1 ≤ t1 + X .C2 t1 + (5 + 4 * (1 + n.B) * (1 + n.kc)) * e := by
      have := h.nonneg .C2 t1 t10; nlinarith
    refine (h.refl .C2).exists_first_zero t10 hst fun hp => ?_
    have hN' : Osc N ν t1 (t1 + X .C2 t1 + (5 + 4 * (1 + n.B) * (1 + n.kc)) * e) :=
      hN.mono at1 (by linarith [C2t1.2])
    have hc : ∀ u ∈ Icc t1 (t1 + X .C2 t1 + (5 + 4 * (1 + n.B) * (1 + n.kc)) * e), Y .C2 u = Y .C2 t1 :=
      fun u hu => h.flat .C2 t1 u t10 hu.1 fun v hv => hp v ⟨hv.1, hv.2.trans hu.2⟩
    have p := h.phase1 g hν hN' t10 hst z1 hc
    have q1 := h.eC2 t10 hst
    have q3 := (abs_le.1 (hN' .C2 t1 _ le_rfl hst le_rfl)).2
    rw [hc _ ⟨hst, le_rfl⟩] at q1
    linarith [p.2]
  obtain ⟨t2, ⟨t12, t2b⟩, z2, hc2⟩ := E2
  have t20 : 0 ≤ t2 := t10.trans t12
  have hN2 : Osc N ν t1 t2 := hN.mono at1 (by linarith [C2t1.2])
  have P1 := h.phase1 g hν hN2 t10 t12 z1 fun u hu => hc2 u hu.1 hu.2
  have P1' := h.h1_le g hν hN2 t10 t12
  have t2a : X .C2 t1 - ν ≤ t2 - t1 := by
    have q1 := h.eC2 t10 t12
    have q3 := (abs_le.1 (hN2 .C2 t1 _ le_rfl t12 le_rfl)).1
    have q4 := h.mono .C0 _ _ t10 t12
    rw [hc2 t2 t12 le_rfl, z2] at q1
    linarith
  have d2 : l - 5 * e ≤ t2 - t1 ∧ t2 - t1 ≤ l + (22 + 4 * n.kc + 4 * (1 + n.B) * (1 + n.kc)) * e := by
    constructor <;> linarith [C2t1.1, C2t1.2]
  have Bd2 : L - 5 * (n.B * e) ≤ n.B * (t2 - t1) ∧
      n.B * (t2 - t1) ≤ L + n.B * ((22 + 4 * n.kc + 4 * (1 + n.B) * (1 + n.kc)) * e) := by
    have q1 := mul_le_mul_of_nonneg_left d2.1 hB0.le
    have q2 := mul_le_mul_of_nonneg_left d2.2 hB0.le
    constructor <;> linarith
  have BP1 : n.B * (t2 - t1) - n.B * ((1 + n.kc) * ν) ≤ n.B * (Y .C1 t2 - Y .C1 t1) ∧
      n.B * (Y .C1 t2 - Y .C1 t1) ≤ n.B * (t2 - t1) + n.B * ν := by
    have q1 := mul_le_mul_of_nonneg_left P1.1 hB0.le
    have q2 := mul_le_mul_of_nonneg_left P1' hB0.le
    constructor <;> linarith
  have C0t2 : |X .C0 t2 - L| ≤ (40 * n.B * (1 + n.B) * (1 + n.kc) + 10 * (1 + n.B) * (1 + n.kc)) * e := by
    have q1 := h.eC0 t10 t12
    have q3 := abs_le.1 (hN2 .C0 t1 _ le_rfl t12 le_rfl)
    have q4 := h.mono .C0 _ _ t10 t12
    have q5 := h.nonneg .C0 t1 t10
    rw [abs_le]
    constructor <;> linarith [Bd2.1, Bd2.2, BP1.1, BP1.2, P1.1, P1.2, q3.1, q3.2]
  have C1t2 : X .C1 t2 ≤ (2 + n.kc) * e := by
    have q1 := h.eC1 t10 t12
    have q3 := (abs_le.1 (hN2 .C1 t1 _ le_rfl t12 le_rfl)).2
    have q4 := h.yc_flat g hν hN2 t10 t12 (hc2 t2 t12 le_rfl)
    rw [hc2 t2 t12 le_rfl, z1] at q1
    linarith
  -- phase 2
  have E3 : ∃ t3 ∈ Icc t2 (t2 + X .C0 t2 + (4 + 3 * n.B) * ν), X .C0 t3 = 0 ∧
      ∀ v, t2 ≤ v → v ≤ t3 → Y .C0 v = Y .C0 t2 := by
    have hst : t2 ≤ t2 + X .C0 t2 + (4 + 3 * n.B) * ν := by
      have := h.nonneg .C0 t2 t20; nlinarith
    refine (h.refl .C0).exists_first_zero t20 hst fun hp => ?_
    have hN' : Osc N ν t2 (t2 + X .C0 t2 + (4 + 3 * n.B) * ν) :=
      hN.mono (at1.trans t12) (by linarith [(abs_le.1 C0t2).2, C2t1.2])
    have hc : ∀ u ∈ Icc t2 (t2 + X .C0 t2 + (4 + 3 * n.B) * ν), Y .C0 u = Y .C0 t2 :=
      fun u hu => h.flat .C0 t2 u t20 hu.1 fun v hv => hp v ⟨hv.1, hv.2.trans hu.2⟩
    have p := h.phase2 g hν hN' t20 hst z2 hc
    have q1 := h.eC0 t20 hst
    have q3 := (abs_le.1 (hN' .C0 t2 _ le_rfl hst le_rfl)).2
    have q4 := mul_le_mul_of_nonneg_left p.2.1 (by linarith : 0 ≤ 1 + n.B)
    rw [hc _ ⟨hst, le_rfl⟩] at q1
    linarith
  obtain ⟨t3, ⟨t23, t3b⟩, z3, hc3⟩ := E3
  have t30 : 0 ≤ t3 := t20.trans t23
  have at2 : a ≤ t2 := at1.trans t12
  have t3w : t3 ≤ a + 2 * L := by linarith [(abs_le.1 C0t2).2, C2t1.2]
  have hN3 : Osc N ν t2 t3 := hN.mono at2 t3w
  have P2 : ∀ u ∈ Icc t2 t3, _ := fun u hu =>
    h.phase2 g hν (hN3.mono le_rfl hu.2) t20 hu.1 z2 fun v hv => hc3 v hv.1 (hv.2.trans hu.2)
  have P2' : ∀ r u, t2 ≤ r → r ≤ u → u ≤ t3 → Y .C2 u - Y .C2 r ≤ (u - r) + ν := fun r u h1 h2 h3 =>
    h.h2_le g hν (hN3.mono h1 h3) (t20.trans h1) h2
  have t3a : X .C0 t2 - ν ≤ t3 - t2 := by
    have q1 := h.eC0 t20 t23
    have q3 := (abs_le.1 (hN3 .C0 t2 _ le_rfl t23 le_rfl)).1
    have q4 := mul_nonneg (by linarith : 0 ≤ 1 + n.B) (sub_nonneg.2 (h.mono .C1 _ _ t20 t23))
    rw [hc3 t3 t23 le_rfl, z3] at q1
    linarith
  have Mc3 : n.Mc * e ≤ n.kc * e := mul_le_mul_of_nonneg_right hkM e0
  refine ⟨t1, t2, t3, ⟨at1, t12, t23, ?_, ?_, ?_, t3w, z3, fun u hu => hc3 u hu.1 hu.2, ?_,
    fun u hu => (P2 u hu).2.2, fun u hu => (P2 u hu).2.1, ?_, ?_, ?_, ?_⟩⟩
  · rw [← hl, abs_le]; constructor <;> linarith
  · rw [← hl, abs_le]; constructor <;> linarith [d2.1, d2.2]
  · rw [abs_le]; constructor <;> linarith [abs_le.1 C0t2]
  · rw [hc2 t2 t12 le_rfl]; linarith [P0.2]
  · intro r u h1 h2 h3
    have q1 := (P2 u ⟨h1.trans h2, h3⟩).1
    have q2 := P2' t2 r le_rfl h1 (h2.trans h3)
    have q3 := P2' r u h1 h2 h3
    rw [abs_le]; constructor <;> linarith
  · rw [← hc1 t1 at1 le_rfl, abs_le]
    constructor <;> linarith [Bd2.1, Bd2.2, BP1.1, BP1.2]
  · have q1 := h.eC1 t20 t23
    have q2 := abs_le.1 (hN3 .C1 t2 _ le_rfl t23 le_rfl)
    have q3 := (P2 t3 ⟨t23, le_rfl⟩).2.1
    have q4 := h.mono .C1 _ _ t20 t23
    have q5 := (P2 t3 ⟨t23, le_rfl⟩).1
    have q6 := P2' t2 t3 le_rfl t23 le_rfl
    have q7 := h.nonneg .C1 t2 t20
    have r1 : n.B * X .C1 t3 = n.B * X .C1 t2 + n.B * (N .C1 t3 - N .C1 t2) + n.B * (Y .C1 t3 - Y .C1 t2)
        + n.B * ((Y .C2 t3 - Y .C2 t2) - (t3 - t2)) + (Y .C2 t3 - Y .C2 t2) / 2
        + n.M * (Y .c t3 - Y .c t2) := by
      have : X .C1 t3 = X .C1 t2 + (-(t3 - t2) + (N .C1 t3 - N .C1 t2) + (Y .C1 t3 - Y .C1 t2)
        + (1 + 1 / (2 * n.B)) * (Y .C2 t3 - Y .C2 t2) + n.M / n.B * (Y .c t3 - Y .c t2)) := by linarith
      rw [this]; field_simp; ring
    have r2 := mul_le_mul_of_nonneg_left C1t2 hB0.le
    have r3 := mul_nonneg hB0.le q7
    have r4 := mul_le_mul_of_nonneg_left q2.1 hB0.le
    have r5 := mul_le_mul_of_nonneg_left q2.2 hB0.le
    have r6 := mul_le_mul_of_nonneg_left q3 hB0.le
    have r7 := mul_nonneg hB0.le (sub_nonneg.2 q4)
    have r8 := mul_le_mul_of_nonneg_left (by linarith : -ν ≤ (Y .C2 t3 - Y .C2 t2) - (t3 - t2)) hB0.le
    have r9 := mul_le_mul_of_nonneg_left (by linarith : (Y .C2 t3 - Y .C2 t2) - (t3 - t2) ≤ ν) hB0.le
    have r10 := abs_le.1 C0t2
    rw [r1, abs_le]
    constructor <;> linarith [r10.1, r10.2]
  · have hL4 : L / (4 * n.B) = l / 4 := by rw [hl]; field_simp
    rw [hL4]
    intro u hu
    have n0 := h.nonneg .C0 u (ha.trans hu.1)
    have n1 := h.nonneg .C1 u (ha.trans hu.1)
    have n2 := h.nonneg .C2 u (ha.trans hu.1)
    rcases le_total u t1 with hu1 | hu1
    · have hN' := hN1.mono le_rfl hu1
      have p := h.phase0 g hτ hν hN' ha hu.1 c0 fun v hv => hc1 v hv.1 (hv.2.trans hu1)
      have q1 := h.eC1 ha hu.1
      have q2 := h.eC2 ha hu.1
      have q3 := (abs_le.1 (hN' .C1 a u le_rfl hu.1 le_rfl)).1
      have q4 := (abs_le.1 (hN' .C2 a u le_rfl hu.1 le_rfl)).1
      have q5 := mul_nonneg (by linarith : 0 ≤ 1 + 1 / (2 * n.B)) (sub_nonneg.2 (h.mono .C2 a _ ha hu.1))
      have q6 := mul_nonneg hMB.1 (sub_nonneg.2 (h.mono .c a _ ha hu.1))
      have q7 := h.mono .C2 a _ ha hu.1
      have q8 := h.nonneg .C2 a ha
      rw [hc1 u hu.1 hu1, c1'] at q1
      linarith [p.1]
    · rcases le_total u t2 with hu2 | hu2
      · have hN' := hN2.mono le_rfl hu2
        have p := h.phase1 g hν hN' t10 hu1 z1 fun v hv => hc2 v hv.1 (hv.2.trans hu2)
        have q1 := h.eC0 t10 hu1
        have q2 := h.eC2 t10 hu1
        have q3 := (abs_le.1 (hN' .C0 t1 u le_rfl hu1 le_rfl)).1
        have q4 := (abs_le.1 (hN' .C2 t1 u le_rfl hu1 le_rfl)).1
        have q5 := mul_le_mul_of_nonneg_left p.1 (by linarith : 0 ≤ 1 + n.B)
        have q6 := h.mono .C0 _ _ t10 hu1
        have q7 := h.nonneg .C0 t1 t10
        have q8 := mul_nonneg (by linarith : 0 ≤ n.B - 1) (sub_nonneg.2 hu1)
        rw [hc2 u hu1 hu2] at q2
        linarith [C2t1.1]
      · exact h.big_phase2 g hν (hN3.mono le_rfl hu.2) t20 hu2 z2
          (fun v hv => hc3 v hv.1 (hv.2.trans hu.2)) hl hl0 (by linarith)
          (by linarith [(abs_le.1 C0t2).1]) (by linarith)

end Sol
end Orthant
