import NoiseWindows.OutPieces

/-! # The outward function when there is a solution -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Par J}

set_option maxHeartbeats 1600000 in
/-- **Outward function** when there is a solution. -/
theorem outward (hG : Good D) (h4 : 3 ≤ D.N4) (hT : Tuned D) {n : ℕ} (hn : 1 ≤ n) {σ : ℝ}
    (hσ : Win n σ) (hP : Zero D n) : ∃ V : St J → ℝ, ContDiff ℝ 2 V ∧ (∀ S, 0 < V S) ∧
      (∀ ε > 0, ∃ S, V S < ε) ∧ ∃ d > 0, ∀ S, V S < d →
        gen D.drift (σ ^ 2) V S ≤ -(rr S ^ D.l * (rr S)⁻¹) := by
  obtain ⟨m, hm0, hP⟩ := hP
  obtain ⟨hσ0, -, -, -, hσ1⟩ := hσ.bounds hn
  have hs : 0 ≤ σ ^ 2 := sq_nonneg _
  have hs2 : σ ^ 2 ≤ 2 := by nlinarith
  set s := σ ^ 2 with hsdef
  set δ := σ ^ 3 / 1000 with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨η, g₀, Λ₀, hη, hη1, hΛ₀, hnear⟩ := near_out hT hn hσ hm0 hP
  obtain ⟨W, C0, hW, hC0, hpen⟩ := hG.penalty h4 hs hδ
  have hW0 : 0 < W := by linarith
  set κ := 1 / η ^ 2 with hκ
  have hκ0 : 0 < κ := by positivity
  set k : ℝ := (Fintype.card J : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  set C1 := k * ((328 + 30 * s) * Λ₀ ^ 2) * Λ₀ with hC1
  have hC10 : 0 ≤ C1 := by positivity
  set A := κ * C1 + C0 + 1 with hA
  have hA0 : 0 < A := by positivity
  set c := δ ^ 4 / 1000 with hc
  have hc0 : 0 < c := by positivity
  set R1 := 32 + |g₀| * Λ₀ + (A * (164 + 4 * s) + κ * C1 + C0 + 1) / c with hR1
  have hR10 : 0 < R1 := by positivity
  refine ⟨D.Vout m A κ s δ W, ?_, fun S => ?_, fun ε hε => ?_, min (1 / 16) (A / R1),
    lt_min (by norm_num) (by positivity), fun S hV => ?_⟩
  · exact ((contDiff_const.mul PB_rinv.1).add (contDiff_const.mul (contDiff_hm m))).add
      (hG.contDiff_Psi hs hδ)
  · have h1 : 0 < (rr S)⁻¹ := inv_pos.2 (rr_pos S)
    have h2 : 0 ≤ hm m S := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h3 := D.Psi_nonneg s δ hW0.le S
    unfold Par.Vout; positivity
  · obtain ⟨S, h1, h2⟩ := exists_exact (D := D) m s δ W A κ (A / ε + 1) (by positivity)
    refine ⟨S, ?_⟩
    have hr := rr_pos S
    rw [h2, ← div_eq_mul_inv, div_lt_iff₀ hr]
    have : A / ε < rr S := by linarith
    rw [div_lt_iff₀ hε] at this; linarith
  · have hr := one_le_rr S
    have hr0 := rr_pos S
    have hV1 := hV.trans_le (min_le_left _ _)
    have hV2 := hV.trans_le (min_le_right _ _)
    have h1 : 0 < (rr S)⁻¹ := inv_pos.2 hr0
    have h2 : 0 ≤ hm m S := Finset.sum_nonneg fun j _ => sq_nonneg _
    have h3 := D.Psi_nonneg s δ hW0.le S
    have hPhi := D.Phi_nonneg s δ S
    have hZ : 0 ≤ S iZ ^ 8 := by positivity
    have ht := ty_nonneg S
    have ht4 : 0 ≤ ty S ^ 4 := by positivity
    have eV : D.Vout m A κ s δ W S = A * (rr S)⁻¹ + κ * hm m S + D.Psi s δ W S := rfl
    rw [eV] at hV1 hV2
    have q1 : 0 ≤ A * (rr S)⁻¹ := by positivity
    have q2 : 0 ≤ κ * hm m S := by positivity
    -- consequences of smallness
    have hrR : R1 < rr S := by
      have : A * (rr S)⁻¹ < A / R1 := by linarith
      rw [← div_eq_mul_inv] at this
      exact (div_lt_div_iff_of_pos_left hA0 hr0 hR10).1 this
    have hfreq : ∀ j, |lam j S - m j| ≤ η := by
      intro j
      have a1 : (lam j S - m j) ^ 2 ≤ hm m S :=
        Finset.single_le_sum (f := fun j => (lam j S - (m j : ℝ)) ^ 2) (fun j _ => sq_nonneg _)
          (Finset.mem_univ j)
      have a2 : κ * hm m S ≤ 1 := by linarith
      rw [hκ, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)] at a2
      exact abs_le_of_sq_le_sq (a1.trans a2) hη.le
    obtain ⟨hΛ, hR⟩ := hnear S hfreq
    have hPsi : D.Phi s δ S + W * (ty S ^ 4 + S iZ ^ 8) < 1 / 16 := by
      have : D.Psi s δ W S < 1 / 16 := by linarith
      exact this
    have ht1 : ty S ≤ 1 := by
      by_contra hc; push_neg at hc
      have : 1 ≤ ty S ^ 4 := one_le_pow₀ hc.le
      nlinarith
    have hR82 : |Rf (S iy)| ≤ 82 := (abs_Rf_le S).trans (by linarith)
    have hgr : (gg S)⁻¹ ≤ Λ₀ * (rr S)⁻¹ := by
      have : rr S * (gg S)⁻¹ ≤ Λ₀ := hΛ
      rw [← div_eq_mul_inv, le_div_iff₀ hr0]; linarith
    have hg0 : g₀ ≤ gg S := by
      have a1 : rr S ≤ Λ₀ * gg S := by
        have : rr S * (gg S)⁻¹ ≤ Λ₀ := hΛ
        rwa [← div_eq_mul_inv, div_le_iff₀ (gg_pos S)] at this
      have a2 : |g₀| * Λ₀ ≤ rr S := by
        have : 0 ≤ (A * (164 + 4 * s) + κ * C1 + C0 + 1) / c := by positivity
        linarith
      have a3 : |g₀| * Λ₀ ≤ gg S * Λ₀ := by linarith
      exact (le_abs_self _).trans (le_of_mul_le_mul_right a3 (by linarith))
    set ρ := rr S ^ D.l * (rr S)⁻¹ with hρ
    have hrl : 1 ≤ rr S ^ D.l := one_le_pow₀ hr
    have hrl2 : rr S ^ D.l ≤ rr S := by
      calc rr S ^ D.l ≤ rr S ^ 1 := pow_le_pow_right₀ hr hG.2.2.1
        _ = _ := pow_one _
    have hri : (rr S)⁻¹ ≤ ρ := le_mul_of_one_le_left h1.le hrl
    have hρ0 : 0 < ρ := by positivity
    have hρ1 : ρ ≤ 1 := by rw [hρ, ← div_eq_mul_inv, div_le_one hr0]; exact hrl2
    have hrr : rr S * (rr S)⁻¹ = 1 := mul_inv_cancel₀ hr0.ne'
    -- the four pieces
    have p2 : gen D.drift s (hm m) S ≤ C1 * ρ := by
      refine (gen_hm_le m hs hΛ₀ (fun j => (hfreq j).trans (by linarith)) hΛ hR82).trans ?_
      calc _ ≤ k * ((328 + 30 * s) * Λ₀ ^ 2) * rr S ^ D.l * (Λ₀ * (rr S)⁻¹) := by gcongr
        _ = _ := by rw [hC1, hρ]; ring
    have p3 := hpen S
    have hDis := D.Dis_nonneg s δ S
    have hGa := one_le_Ga (D := D) S
    have p4 : 0 ≤ rr S ^ 3 * D.Dis s δ S := by positivity
    have p5 : D.Ga S * S iZ ^ 8 ≤ W * (D.Ga S * S iZ ^ 8) :=
      le_mul_of_one_le_left (by positivity) hW
    have p6 : 0 ≤ D.Ga S * S iZ ^ 8 := by positivity
    have p7 : C0 * (rr S)⁻¹ ≤ C0 * ρ := by gcongr
    have p8 : κ * gen D.drift s (hm m) S ≤ κ * (C1 * ρ) := by gcongr
    -- the generator of `1/r`
    have gr : gen D.drift s (fun S => (rr S)⁻¹) S
        ≤ -(2 * Rf (S iy)) * ρ * (1 - (rr S)⁻¹) + 4 * s * (rr S)⁻¹ ^ 2 := by
      rw [gen_rinv]
      have e1 : -(2 * (rr S ^ D.l * Rf (S iy)) * (rr S - 1) + s * (2 + (Fintype.card J : ℝ)))
          * (rr S)⁻¹ ^ 2 + 4 * s * (rr S - 1) * (rr S)⁻¹ ^ 3
          = -(2 * Rf (S iy)) * ρ * (1 - (rr S)⁻¹) + 4 * s * (rr S)⁻¹ ^ 2
            - s * (2 + (Fintype.card J : ℝ)) * (rr S)⁻¹ ^ 2 - 4 * s * (rr S)⁻¹ ^ 3 := by
        rw [hρ]
        linear_combination (-(2 * (rr S ^ D.l * Rf (S iy))) * (rr S)⁻¹
          + 4 * s * (rr S)⁻¹ ^ 2) * hrr
      rw [e1]
      have : 0 ≤ s * (2 + (Fintype.card J : ℝ)) * (rr S)⁻¹ ^ 2 := by positivity
      have : 0 ≤ 4 * s * (rr S)⁻¹ ^ 3 := by positivity
      linarith
    have eg : gen D.drift s (D.Vout m A κ s δ W) S = A * gen D.drift s (fun S => (rr S)⁻¹) S
        + κ * gen D.drift s (hm m) S + gen D.drift s (D.Psi s δ W) S := by
      have e : D.Vout m A κ s δ W = fun S => (A • (rr S)⁻¹ + κ • hm m S) + D.Psi s δ W S := rfl
      rw [e, gen_add ((PB_rinv.1.const_smul A).add ((contDiff_hm m).const_smul κ))
        (hG.contDiff_Psi hs hδ), gen_add (PB_rinv.1.const_smul A) ((contDiff_hm m).const_smul κ),
        gen_const_smul PB_rinv.1, gen_const_smul (contDiff_hm m)]
      rfl
    rw [eg]
    have hri32 : (rr S)⁻¹ ≤ 1 / 32 := by
      rw [← one_div]; apply one_div_le_one_div_of_le (by norm_num)
      have : 0 ≤ |g₀| * Λ₀ := by positivity
      have : 0 ≤ (A * (164 + 4 * s) + κ * C1 + C0 + 1) / c := by positivity
      linarith
    have hsq : 4 * s * (rr S)⁻¹ ^ 2 ≤ 4 * s * ρ * (1 / 32) := by
      calc 4 * s * (rr S)⁻¹ ^ 2 = 4 * s * (rr S)⁻¹ * (rr S)⁻¹ := by ring
        _ ≤ _ := by gcongr
    have lt1 : ∀ {x : ℝ}, Gf (x ^ 2) < 1 / 16 → x ^ 2 < 1 := fun h => by
      by_contra hc; exact absurd (Gf_ge _ (not_lt.1 hc)) (not_le.2 h)
    have nz : ∀ j ∈ Finset.univ, 0 ≤ Gf (‖D.wz j S‖ ^ 2) := fun j _ => Gf_nonneg _
    have hW' : 0 ≤ W * (ty S ^ 4 + S iZ ^ 8) := by positivity
    have hPhi' : ∑ j, Gf (‖D.wz j S‖ ^ 2) + Gf (‖D.wu s δ S‖ ^ 2) + Gf (‖D.wy S‖ ^ 2) < 1 / 16 := by
      have : D.Phi s δ S < 1 / 16 := by linarith
      exact this
    have n1 := Finset.sum_nonneg nz
    have n2 := Gf_nonneg (‖D.wu s δ S‖ ^ 2)
    have n3 := Gf_nonneg (‖D.wy S‖ ^ 2)
    by_cases hK : D.K S * S iZ ^ 2 ≤ δ
    · have hset : Settled D σ S := settled_of (by have := hG.1; omega) hσ0
        (fun j => lt1 (by have := Finset.single_le_sum nz (Finset.mem_univ j); linarith))
        (lt1 (by linarith)) (lt1 (by linarith)) hK
      have hR' := hR hg0 hset
      have a1 : gen D.drift s (fun S => (rr S)⁻¹) S ≤ -ρ := by
        refine gr.trans ?_
        have b1 : 31 / 32 * ρ ≤ ρ * (1 - (rr S)⁻¹) := by
          rw [mul_comm]; gcongr; linarith
        have b2 : 8 / 5 * (31 / 32 * ρ) ≤ 2 * Rf (S iy) * (ρ * (1 - (rr S)⁻¹)) := by
          gcongr; linarith
        have b3 : 4 * s * ρ * (1 / 32) ≤ 4 * 2 * ρ * (1 / 32) := by gcongr
        nlinarith
      have a2 := mul_le_mul_of_nonneg_left a1 hA0.le
      have a3 : A * -ρ = -(κ * (C1 * ρ)) - C0 * ρ - ρ := by rw [hA]; ring
      linarith
    · have a0 := sensor_big hG.2.2.2.1 hG.2.2.2.2.1 hδ (not_le.1 hK)
      rw [← hc] at a0
      have a1 : gen D.drift s (fun S => (rr S)⁻¹) S ≤ (164 + 4 * s) * ρ := by
        refine gr.trans ?_
        have b1 : -(2 * Rf (S iy)) * ρ * (1 - (rr S)⁻¹) ≤ 164 * ρ * 1 := by
          have := abs_le.1 hR82
          calc _ ≤ 164 * ρ * (1 - (rr S)⁻¹) := by gcongr <;> linarith
            _ ≤ _ := by gcongr; linarith
        have : 0 ≤ s * ρ := by positivity
        linarith
      have a2 := mul_le_mul_of_nonneg_left a1 hA0.le
      set B := A * (164 + 4 * s) + κ * C1 + C0 + 1 with hB
      have hB0 : 0 ≤ B := by positivity
      have a3 : B ≤ c * rr S ^ 4 := by
        have : B / c ≤ rr S := by
          have : 0 ≤ |g₀| * Λ₀ := by positivity
          linarith
        rw [div_le_iff₀ hc0] at this
        have h5 : rr S ≤ rr S ^ 4 := le_self_pow₀ hr (by norm_num)
        have h6 : c * rr S ≤ c * rr S ^ 4 := by gcongr
        linarith
      have a4 : B * ρ ≤ B := mul_le_of_le_one_right hB0 hρ1
      have a5 : B * ρ = A * ((164 + 4 * s) * ρ) + κ * (C1 * ρ) + C0 * ρ + ρ := by rw [hB]; ring
      linarith

end NoiseWindows
