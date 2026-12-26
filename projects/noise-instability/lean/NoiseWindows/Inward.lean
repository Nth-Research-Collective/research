import NoiseWindows.Penalty
import NoiseWindows.NearOut
import NoiseWindows.Radial

/-! # Nonexplosion for every `σ`, and the drift condition when there is no solution -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Par J}

/-- **The Lyapunov function** `V = r + Ψ`. -/
def Par.Vin (D : Par J) (s δ W : ℝ) (S : St J) : ℝ := rr S + D.Psi s δ W S

lemma Good.contDiff_Vin (h : Good D) {s δ W : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    ContDiff ℝ 2 (D.Vin s δ W) := PB_rr.1.add (h.contDiff_Psi hs hδ)

lemma one_le_Ga (S : St J) : 1 ≤ D.Ga S := by
  have h : 1 ≤ rr S ^ D.N3 := one_le_pow₀ (one_le_rr S)
  have h2 : (0 : ℝ) ≤ D.N2 := Nat.cast_nonneg _
  unfold Par.Ga; nlinarith

/-- If `K Z²` is not small, the dissipation of `Z⁸` is at least of order `r⁴`. -/
lemma sensor_big (h2 : D.N2 = 4) (h3 : 20 ≤ D.N3) {δ : ℝ} (hδ : 0 < δ) {S : St J}
    (h : δ < D.K S * S iZ ^ 2) : δ ^ 4 / 1000 * rr S ^ 4 ≤ D.Ga S * S iZ ^ 8 := by
  have hr := one_le_rr S
  have hr0 := rr_pos S
  have hK : D.K S = 10 * rr S ^ 4 := by rw [Par.K, h2]
  have hG : 18 * rr S ^ 20 ≤ D.Ga S := by
    have : rr S ^ 20 ≤ rr S ^ D.N3 := pow_le_pow_right₀ hr h3
    rw [Par.Ga, h2]; norm_num; linarith
  have h4 : δ ^ 4 ≤ (D.K S * S iZ ^ 2) ^ 4 := by gcongr
  have h5 : (D.K S * S iZ ^ 2) ^ 4 = 10000 * rr S ^ 16 * S iZ ^ 8 := by rw [hK]; ring
  rw [h5] at h4
  have hZ : 0 ≤ S iZ ^ 8 := by positivity
  calc δ ^ 4 / 1000 * rr S ^ 4 ≤ (10000 * rr S ^ 16 * S iZ ^ 8) / 1000 * rr S ^ 4 := by gcongr
    _ = 10 * rr S ^ 20 * S iZ ^ 8 := by ring
    _ ≤ 18 * rr S ^ 20 * S iZ ^ 8 := by gcongr; norm_num
    _ ≤ _ := by gcongr

lemma settled_of (hc : 1 ≤ D.c0) {σ : ℝ} (hσ : 0 < σ) {S : St J}
    (hz : ∀ j, ‖D.wz j S‖ ^ 2 < 1) (hu : ‖D.wu (σ ^ 2) (σ ^ 3 / 1000) S‖ ^ 2 < 1)
    (hy : ‖D.wy S‖ ^ 2 < 1) (hK : D.K S * S iZ ^ 2 ≤ σ ^ 3 / 1000) : Settled D σ S := by
  have hc' : (1 : ℝ) ≤ D.c0 := by exact_mod_cast hc
  have lt1 : ∀ {x : ℝ}, 0 ≤ x → x ^ 2 < 1 → x < 1 := fun h0 h => by nlinarith
  have hr0 := rr_pos S
  refine ⟨fun j => ?_, ?_, ?_⟩
  · have := lt1 (norm_nonneg _) (hz j)
    rw [Par.wz, norm_smul, Real.norm_of_nonneg (by linarith)] at this
    rw [le_div_iff₀ (by linarith)]; linarith
  · have h1 := lt1 (norm_nonneg _) hu
    have hδ : 0 < σ ^ 3 / 1000 := by positivity
    rw [Par.wu, norm_mul, Real.norm_of_nonneg (inv_pos.2 hδ).le, inv_mul_lt_iff₀ hδ, mul_one,
      Real.norm_eq_abs] at h1
    have h2 := abs_lt.1 h1
    have h3 : 0 ≤ D.K S * S iZ ^ 2 := by unfold Par.K; positivity
    rw [abs_le]; constructor <;> linarith
  · have h1 := lt1 (norm_nonneg _) hy
    rw [Par.wy, norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs] at h1
    linarith

/-- Either everything is settled or the dissipation is large. -/
lemma settled_or (hc : 1 ≤ D.c0) (h2 : D.N2 = 4) (h3 : 20 ≤ D.N3) {σ : ℝ} (hσ : 0 < σ) (S : St J) :
    Settled D σ S ∨ 1 / 4 ≤ D.Dis (σ ^ 2) (σ ^ 3 / 1000) S
      ∨ (σ ^ 3 / 1000) ^ 4 / 1000 * rr S ^ 4 ≤ D.Ga S * S iZ ^ 8 := by
  have hδ : 0 < σ ^ 3 / 1000 := by positivity
  have ht := pow_nonneg (ty_nonneg S) 4
  have nz : ∀ j ∈ Finset.univ, 0 ≤ dis (‖D.wz j S‖ ^ 2) := fun j _ => dis_nonneg (sq_nonneg _)
  have sz := Finset.sum_nonneg nz
  have nu := dis_nonneg (sq_nonneg ‖D.wu (σ ^ 2) (σ ^ 3 / 1000) S‖)
  have ny := dis_nonneg (sq_nonneg ‖D.wy S‖)
  by_cases hK : D.K S * S iZ ^ 2 ≤ σ ^ 3 / 1000
  · by_cases hz : ∀ j, ‖D.wz j S‖ ^ 2 < 1
    · by_cases hu : ‖D.wu (σ ^ 2) (σ ^ 3 / 1000) S‖ ^ 2 < 1
      · by_cases hy : ‖D.wy S‖ ^ 2 < 1
        · exact .inl (settled_of hc hσ hz hu hy hK)
        · refine .inr (.inl ?_)
          have := dis_ge _ (not_lt.1 hy)
          unfold Par.Dis; unfold dis at *; linarith
      · refine .inr (.inl ?_)
        have := dis_ge _ (not_lt.1 hu)
        unfold Par.Dis; unfold dis at *; linarith
    · push_neg at hz
      obtain ⟨j, hj⟩ := hz
      refine .inr (.inl ?_)
      have := dis_ge _ hj
      have h5 := Finset.single_le_sum nz (Finset.mem_univ j)
      unfold Par.Dis; unfold dis at *; linarith
  · exact .inr (.inr (sensor_big h2 h3 hδ (not_le.1 hK)))

/-- `Ψ ≤ W (Dis + Z⁸)`. -/
lemma Psi_le (s δ : ℝ) {W : ℝ} (hW : 1 ≤ W) (S : St J) :
    D.Psi s δ W S ≤ W * (D.Dis s δ S + S iZ ^ 8) := by
  have h1 := D.Phi_le_Dis s δ S
  have h2 := D.Phi_nonneg s δ S
  have h3 : D.Phi s δ S ≤ W * D.Phi s δ S := le_mul_of_one_le_left h2 hW
  have h4 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ W)
  unfold Par.Psi; linarith

/-- **No explosion**: for `l = 0` and every `σ`, `L V ≤ 2 V + C`. -/
theorem no_explosion (hG : Good D) (h4 : 3 ≤ D.N4) (hl : D.l = 0) {s δ : ℝ} (hs : 0 ≤ s)
    (hδ : 0 < δ) : ∃ W C : ℝ, 1 ≤ W ∧ 0 ≤ C ∧
      ∀ S, gen D.drift s (D.Vin s δ W) S ≤ 2 * D.Vin s δ W S + C := by
  obtain ⟨W, C, hW, hC, h⟩ := hG.penalty h4 hs hδ
  refine ⟨W, C + s * (2 + Fintype.card J), hW, by positivity, fun S => ?_⟩
  have hr := one_le_rr S
  have e : D.Vin s δ W = fun S => rr S + D.Psi s δ W S := rfl
  rw [e, gen_add PB_rr.1 (hG.contDiff_Psi hs hδ), gen_rr, hl]
  have h1 := h S
  have h2 := D.Dis_nonneg s δ S
  have h3 := D.Psi_nonneg s δ (by linarith : 0 ≤ W) S
  have h5 : 0 ≤ W * (D.Ga S * S iZ ^ 8) := by
    have := one_le_Ga (D := D) S; have : 0 ≤ S iZ ^ 8 := by positivity
    positivity
  have h6 : 0 ≤ rr S ^ 3 * D.Dis s δ S := by have := rr_pos S; positivity
  have h7 : C * (rr S)⁻¹ ≤ C := mul_le_of_le_one_right hC (inv_le_one_of_one_le₀ hr)
  have h8 : Rf (S iy) * (rr S - 1) ≤ 1 * (rr S - 1) :=
    mul_le_mul_of_nonneg_right (Rf_le_one _) (by linarith)
  rw [pow_zero, one_mul]
  linarith

lemma far_arith {r c X P U : ℝ} (hr : 1 ≤ r) (hc : 0 < c) (h1 : P ≤ X) (h3 : c * r ^ 3 ≤ X)
    (hU : U ≤ 2 * r ^ 2) : U - X ≤ -r - 1 / 2 * P + 1 + 108 / c ^ 2 := by
  have h2 : 3 * r ^ 2 ≤ 1 / 2 * (c * r ^ 3) + 108 / c ^ 2 := by
    rcases le_total r (6 / c) with h | h
    · have : r ^ 2 ≤ (6 / c) ^ 2 := by gcongr
      have e : 108 / c ^ 2 = 3 * (6 / c) ^ 2 := by ring
      rw [e]; have : 0 ≤ c * r ^ 3 := by positivity
      linarith
    · have h6 : 6 ≤ c * r := by rw [div_le_iff₀ hc] at h; linarith
      have := mul_le_mul_of_nonneg_right h6 (sq_nonneg r)
      have : 0 ≤ 108 / c ^ 2 := by positivity
      linarith [(by ring : c * r * r ^ 2 = c * r ^ 3)]
  have h4 : r ≤ r ^ 2 := le_self_pow₀ hr (by norm_num)
  linarith

set_option maxHeartbeats 800000 in
/-- **Drift condition** when there is no solution. -/
theorem inward (hG : Good D) (h4 : 3 ≤ D.N4) (hT : Tuned D) {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (hσ : Win n σ) (hP : ¬ Zero D n) : ∃ W β C : ℝ, 1 ≤ W ∧ 0 < β ∧ 0 ≤ C ∧
      ∀ S, gen D.drift (σ ^ 2) (D.Vin (σ ^ 2) (σ ^ 3 / 1000) W) S
        ≤ -β * D.Vin (σ ^ 2) (σ ^ 3 / 1000) W S + C := by
  obtain ⟨hσ0, -, -, -, hσ1⟩ := hσ.bounds hn
  have hs : 0 ≤ σ ^ 2 := sq_nonneg _
  set δ := σ ^ 3 / 1000 with hδdef
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    have : σ ^ 3 ≤ (1001 / 1000) ^ 3 := by gcongr
    rw [hδdef]; linarith [(by norm_num : ((1001:ℝ) / 1000) ^ 3 ≤ 2)]
  obtain ⟨W, C0, hW, hC0, h⟩ := hG.penalty h4 hs hδ
  set c := δ ^ 4 / 1000 with hc
  have hc0 : 0 < c := by positivity
  have hc1 : c ≤ 1 / 4 := by
    have : δ ^ 4 ≤ 1 := pow_le_one₀ hδ.le hδ1
    rw [hc]; linarith
  set c2 := σ ^ 2 * (2 + Fintype.card J) with hc2
  have hc20 : 0 ≤ c2 := by positivity
  have hW0 : 0 < W := by linarith
  refine ⟨W, 1 / (2 * W), C0 + c2 + 1 + 108 / c ^ 2, hW, by positivity, by positivity, fun S => ?_⟩
  have hr := one_le_rr S
  have hr0 := rr_pos S
  have hDis := D.Dis_nonneg (σ ^ 2) δ S
  have hPsi := D.Psi_nonneg (σ ^ 2) δ hW0.le S
  have hZ : 0 ≤ S iZ ^ 8 := by positivity
  have hGa := one_le_Ga (D := D) S
  have hr3 : 1 ≤ rr S ^ 3 := one_le_pow₀ hr
  set X := rr S ^ 3 * D.Dis (σ ^ 2) δ S + W * (D.Ga S * S iZ ^ 8) with hX
  have hX1 : 1 / W * D.Psi (σ ^ 2) δ W S ≤ X := by
    have h1 := Psi_le (D := D) (σ ^ 2) δ hW S
    have h2 : 1 / W * D.Psi (σ ^ 2) δ W S ≤ D.Dis (σ ^ 2) δ S + S iZ ^ 8 := by
      rw [one_div, inv_mul_le_iff₀ hW0]; exact h1
    have h3 : D.Dis (σ ^ 2) δ S ≤ rr S ^ 3 * D.Dis (σ ^ 2) δ S := le_mul_of_one_le_left hDis hr3
    have h4 : S iZ ^ 8 ≤ W * (D.Ga S * S iZ ^ 8) := by
      have : S iZ ^ 8 ≤ D.Ga S * S iZ ^ 8 := le_mul_of_one_le_left hZ hGa
      exact this.trans (le_mul_of_one_le_left (by positivity) hW)
    linarith
  have hC1 : C0 * (rr S)⁻¹ ≤ C0 := mul_le_of_le_one_right hC0 (inv_le_one_of_one_le₀ hr)
  have hrl : 1 ≤ rr S ^ D.l := one_le_pow₀ hr
  have hrl2 : rr S ^ D.l ≤ rr S := by
    calc rr S ^ D.l ≤ rr S ^ 1 := pow_le_pow_right₀ hr hG.2.2.1
      _ = _ := pow_one _
  have hβ : 1 / (2 * W) * rr S ≤ rr S := by
    refine mul_le_of_le_one_left hr0.le ?_
    rw [div_le_one (by positivity)]; linarith
  have hβ2 : 1 / (2 * W) * D.Psi (σ ^ 2) δ W S = 1 / 2 * (1 / W * D.Psi (σ ^ 2) δ W S) := by
    field_simp
  have hβ3 : 0 ≤ 1 / W * D.Psi (σ ^ 2) δ W S := by positivity
  have e : D.Vin (σ ^ 2) δ W = fun S => rr S + D.Psi (σ ^ 2) δ W S := rfl
  rw [e, gen_add PB_rr.1 (hG.contDiff_Psi hs hδ), gen_rr]
  have hpen := h S
  have key : 2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1) - X
      ≤ -rr S - 1 / 2 * (1 / W * D.Psi (σ ^ 2) δ W S) + 1 + 108 / c ^ 2 := by
    have hpos : 0 ≤ 108 / c ^ 2 := by positivity
    have h' := settled_or (D := D) (by have := hG.1; omega) hG.2.2.2.1 hG.2.2.2.2.1 hσ0 S
    rw [← hδdef, ← hc] at h'
    rcases h' with h | h
    · have hR := near_in hT hn hσ hP h
      have : rr S ^ D.l * Rf (S iy) ≤ -1 / 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_right this (by linarith : 0 ≤ rr S - 1)
      linarith
    · have hX3 : c * rr S ^ 3 ≤ X := by
        rcases h with h | h
        · have h1 : 1 / 4 * rr S ^ 3 ≤ rr S ^ 3 * D.Dis (σ ^ 2) δ S := by
            rw [mul_comm]; gcongr
          have h2 : c * rr S ^ 3 ≤ 1 / 4 * rr S ^ 3 := by gcongr
          have h3 : 0 ≤ W * (D.Ga S * S iZ ^ 8) := by positivity
          linarith
        · have h1 : c * rr S ^ 3 ≤ c * rr S ^ 4 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by norm_num)) hc0.le
          have h2 : D.Ga S * S iZ ^ 8 ≤ W * (D.Ga S * S iZ ^ 8) :=
            le_mul_of_one_le_left (by positivity) hW
          have h3 : 0 ≤ rr S ^ 3 * D.Dis (σ ^ 2) δ S := by positivity
          linarith
      refine far_arith hr hc0 hX1 hX3 ?_
      have a1 : rr S ^ D.l * Rf (S iy) ≤ rr S * 1 :=
        (mul_le_mul_of_nonneg_left (Rf_le_one _) (by positivity)).trans (by gcongr)
      have a2 := mul_le_mul_of_nonneg_right a1 (by linarith : 0 ≤ rr S - 1)
      have a3 : rr S * 1 * (rr S - 1) = rr S ^ 2 - rr S := by ring
      linarith
  have e2 : -(1 / (2 * W)) * (rr S + D.Psi (σ ^ 2) δ W S)
      = -(1 / (2 * W) * rr S) - 1 / 2 * (1 / W * D.Psi (σ ^ 2) δ W S) := by rw [← hβ2]; ring
  rw [e2]
  linarith

end NoiseWindows
