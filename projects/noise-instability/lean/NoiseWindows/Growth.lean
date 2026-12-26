import NoiseWindows.Inward
import NoiseWindows.ODE

/-! # The Lyapunov function `V = r + Ψ` is proper and has polynomial growth -/

noncomputable section

namespace NoiseWindows

open Complex St Filter Topology

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Par J}

lemma Gf_le_self {s : ℝ} (hs : 0 ≤ s) : Gf s ≤ s :=
  (Gf_le s).trans (mul_le_of_le_one_right hs (Gf1_le_one s))

/-- `|S|² ≤ C V^10`. -/
lemma norm_le_Vin (h0 : 2 ≤ D.c0) (h2 : D.N2 = 4) {s δ W : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hW : 1 ≤ W) : ∃ C, 0 < C ∧ ∀ S, ‖S‖ ^ 2 ≤ C * D.Vin s δ W S ^ 10 := by
  have hc : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  set k : ℝ := (Fintype.card J : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨7 + k * (12 + 2 * D.c0 ^ 2) + 3 * (6 * δ ^ 2 + 100 + s ^ 2), by positivity, fun S => ?_⟩
  have hr := one_le_rr S
  have hΦ : ∀ x, 0 ≤ Gf x := Gf_nonneg
  have hsum : ∀ j, Gf (‖D.wz j S‖ ^ 2) ≤ ∑ j, Gf (‖D.wz j S‖ ^ 2) := fun j =>
    Finset.single_le_sum (f := fun j => Gf (‖D.wz j S‖ ^ 2)) (fun _ _ => hΦ _) (Finset.mem_univ j)
  have hsum0 : 0 ≤ ∑ j, Gf (‖D.wz j S‖ ^ 2) := Finset.sum_nonneg fun _ _ => hΦ _
  have ht := ty_nonneg S
  have ht4 : 0 ≤ ty S ^ 4 := by positivity
  have hZ8 : 0 ≤ S iZ ^ 8 := by positivity
  set V := D.Vin s δ W S with hVdef
  have eV : V = rr S + ((∑ j, Gf (‖D.wz j S‖ ^ 2) + Gf (‖D.wu s δ S‖ ^ 2) + Gf (‖D.wy S‖ ^ 2))
    + W * (ty S ^ 4 + S iZ ^ 8)) := rfl
  have hW4 : ty S ^ 4 + S iZ ^ 8 ≤ W * (ty S ^ 4 + S iZ ^ 8) :=
    le_mul_of_one_le_left (by positivity) hW
  have n1 := hΦ (‖D.wu s δ S‖ ^ 2)
  have n2 := hΦ (‖D.wy S‖ ^ 2)
  have hrV : rr S ≤ V := by linarith
  have hV1 : 1 ≤ V := hr.trans hrV
  have hV0 : 0 ≤ V := by linarith
  have vp : ∀ n, n ≤ 10 → V ^ n ≤ V ^ 10 := fun n hn => pow_le_pow_right₀ hV1 hn
  have v0 : 1 ≤ V ^ 10 := one_le_pow₀ hV1
  have v1 : V ≤ V ^ 10 := by simpa using vp 1 (by norm_num)
  have v2 : V ^ 2 ≤ V ^ 10 := vp 2 (by norm_num)
  -- the coordinates
  have hz : ∀ j, ‖zc j S‖ ^ 2 ≤ (12 + 2 * D.c0 ^ 2) * V ^ 10 := by
    intro j
    have a1 : ‖D.wz j S‖ ^ 2 ≤ 4 * V + 2 := by
      have := le_Gf (‖D.wz j S‖ ^ 2); have := hsum j; linarith
    have a2 : ‖zc j S - D.zs j S‖ ^ 2 ≤ 4 * V + 2 := by
      refine le_trans ?_ a1
      rw [Par.wz, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
      exact le_mul_of_one_le_left (sq_nonneg _) (one_le_pow₀ (by linarith))
    have a3 : ‖D.zs j S‖ ≤ D.c0 * V := by
      refine (norm_zst_le hc j S).trans ?_
      unfold Lc
      have := ginv_mem S
      gcongr
      exact (mul_le_of_le_one_right (rr_pos S).le this.2).trans hrV
    have a4 : ‖zc j S‖ ≤ ‖zc j S - D.zs j S‖ + ‖D.zs j S‖ := by
      simpa using norm_add_le (zc j S - D.zs j S) (D.zs j S)
    calc ‖zc j S‖ ^ 2 ≤ (‖zc j S - D.zs j S‖ + ‖D.zs j S‖) ^ 2 := by gcongr
      _ ≤ 2 * ‖zc j S - D.zs j S‖ ^ 2 + 2 * ‖D.zs j S‖ ^ 2 := by
          nlinarith [sq_nonneg (‖zc j S - D.zs j S‖ - ‖D.zs j S‖)]
      _ ≤ 2 * (4 * V + 2) + 2 * (D.c0 * V) ^ 2 := by gcongr
      _ = 8 * V + 4 * 1 + 2 * D.c0 ^ 2 * V ^ 2 := by ring
      _ ≤ 8 * V ^ 10 + 4 * V ^ 10 + 2 * D.c0 ^ 2 * V ^ 10 := by gcongr
      _ = _ := by ring
  have hZ : S iZ ^ 2 ≤ V := by
    rcases le_total (S iZ ^ 2) 1 with h | h
    · linarith
    · have : S iZ ^ 2 ≤ (S iZ ^ 2) ^ 4 := le_self_pow₀ h (by norm_num)
      have e : (S iZ ^ 2) ^ 4 = S iZ ^ 8 := by ring
      linarith
  have hy : S iy ^ 2 ≤ 5 * V := by
    have a : S iy ^ 2 - 4 ≤ ty S := le_max_left _ _
    have b : ty S ≤ V := by
      rcases le_total (ty S) 1 with h | h
      · linarith
      · have : ty S ≤ ty S ^ 4 := le_self_pow₀ h (by norm_num); linarith
    linarith
  have hu : S iu ^ 2 ≤ 3 * (6 * δ ^ 2 + 100 + s ^ 2) * V ^ 10 := by
    have a1 : ‖D.wu s δ S‖ ^ 2 ≤ 6 * V := by
      have := le_Gf (‖D.wu s δ S‖ ^ 2); linarith
    have e : S iu = δ * D.wu s δ S - D.K S * S iZ ^ 2 + s := by
      unfold Par.wu; field_simp; ring
    have hK : D.K S * S iZ ^ 2 ≤ 10 * V ^ 5 := by
      rw [Par.K, h2]
      calc 10 * rr S ^ 4 * S iZ ^ 2 ≤ 10 * V ^ 4 * V := by gcongr
        _ = _ := by ring
    have hK0 : 0 ≤ D.K S * S iZ ^ 2 := by have := rr_pos S; unfold Par.K; positivity
    have h3 : S iu ^ 2 ≤ 3 * ((δ * D.wu s δ S) ^ 2 + (D.K S * S iZ ^ 2) ^ 2 + s ^ 2) := by
      rw [e]
      nlinarith [sq_nonneg (δ * D.wu s δ S + D.K S * S iZ ^ 2), sq_nonneg (δ * D.wu s δ S - s),
        sq_nonneg (D.K S * S iZ ^ 2 + s)]
    refine h3.trans ?_
    have b1 : (δ * D.wu s δ S) ^ 2 ≤ 6 * δ ^ 2 * V ^ 10 := by
      rw [mul_pow, ← sq_abs (D.wu s δ S), ← Real.norm_eq_abs]
      calc δ ^ 2 * ‖D.wu s δ S‖ ^ 2 ≤ δ ^ 2 * (6 * V ^ 10) := by gcongr; linarith
        _ = _ := by ring
    have b2 : (D.K S * S iZ ^ 2) ^ 2 ≤ 100 * V ^ 10 := by
      calc _ ≤ (10 * V ^ 5) ^ 2 := by gcongr
        _ = _ := by ring
    have b3 : s ^ 2 ≤ s ^ 2 * V ^ 10 := le_mul_of_one_le_right (sq_nonneg _) v0
    linarith
  have hzs := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hz j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hzs
  rw [norm_sq_split]
  linarith

lemma Vin_tendsto (h0 : 2 ≤ D.c0) (h2 : D.N2 = 4) {s δ W : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hW : 1 ≤ W) : Tendsto (D.Vin s δ W) (cocompact _) atTop := by
  obtain ⟨C, hC, h⟩ := norm_le_Vin (D := D) h0 h2 hs hδ hW
  rw [tendsto_atTop]
  intro M
  have h1 : Tendsto (fun S : St J => ‖S‖) (cocompact _) atTop := tendsto_norm_cocompact_atTop
  filter_upwards [h1.eventually (eventually_gt_atTop (1 + C * |M| ^ 10))] with S hS
  by_contra hc; push_neg at hc
  have hV0 : 0 ≤ D.Vin s δ W S := by
    have := D.Psi_nonneg s δ (by linarith : 0 ≤ W) S; have := rr_pos S
    unfold Par.Vin; linarith
  have h3 : D.Vin s δ W S ^ 10 ≤ |M| ^ 10 := by gcongr; exact hc.le.trans (le_abs_self M)
  have h4 : ‖S‖ ^ 2 ≤ C * |M| ^ 10 := (h S).trans (by gcongr)
  have h5 : 0 ≤ C * |M| ^ 10 := by positivity
  nlinarith

/-- `V ≤ C (1+|S|)^m`. -/
lemma Vin_le (h0 : 2 ≤ D.c0) (h2 : D.N2 = 4) {s δ W : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ)
    (hW : 1 ≤ W) : ∃ C, 0 ≤ C ∧ ∀ S, D.Vin s δ W S ≤ C * (1 + ‖S‖) ^ 20 := by
  have hc : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  set k : ℝ := (Fintype.card J : ℝ) with hk
  have hk0 : 0 ≤ k := Nat.cast_nonneg _
  refine ⟨1 + k * (D.c0 ^ 2 * (2 + 2 * D.c0 ^ 2)) + (δ⁻¹ * (11 + s)) ^ 2 + 400 + 2 * W,
    by positivity, fun S => ?_⟩
  set n := 1 + ‖S‖ with hn
  have hS0 := norm_nonneg S
  have hn1 : 1 ≤ n := by linarith
  have ci : ∀ i, |S i| ≤ n := fun i => by
    have := PiLp.norm_apply_le S i; rw [Real.norm_eq_abs] at this; linarith
  have ci2 : ∀ i, S i ^ 2 ≤ n ^ 2 := fun i => by rw [← sq_abs]; gcongr; exact ci i
  have hr : rr S ≤ n ^ 2 := (rr_le_norm S).trans (by nlinarith)
  have hr1 := one_le_rr S
  have np : ∀ m, m ≤ 20 → n ^ m ≤ n ^ 20 := fun m hm => pow_le_pow_right₀ hn1 hm
  have n0 : 1 ≤ n ^ 20 := one_le_pow₀ hn1
  have e1 : ∀ j, Gf (‖D.wz j S‖ ^ 2) ≤ D.c0 ^ 2 * (2 + 2 * D.c0 ^ 2) * n ^ 20 := by
    intro j
    refine (Gf_le_self (sq_nonneg _)).trans ?_
    rw [Par.wz, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, mul_assoc]
    gcongr
    have a1 : ‖zc j S‖ ≤ ‖S‖ := by
      have : ‖zc j S‖ ^ 2 ≤ ‖S‖ ^ 2 := by
        rw [norm_sq_split S]
        have := Finset.single_le_sum (f := fun j => ‖zc j S‖ ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ j)
        have := sq_nonneg (S iZ); have := sq_nonneg (S iu); have := sq_nonneg (S iy)
        linarith
      exact le_of_sq_le_sq this hS0
    have a2 : ‖D.zs j S‖ ≤ D.c0 * n ^ 2 := by
      refine (norm_zst_le hc j S).trans ?_
      unfold Lc
      have := ginv_mem S
      gcongr
      exact (mul_le_of_le_one_right (rr_pos S).le this.2).trans hr
    calc ‖zc j S - D.zs j S‖ ^ 2 ≤ (‖zc j S‖ + ‖D.zs j S‖) ^ 2 := by gcongr; exact norm_sub_le _ _
      _ ≤ 2 * ‖zc j S‖ ^ 2 + 2 * ‖D.zs j S‖ ^ 2 := by
          nlinarith [sq_nonneg (‖zc j S‖ - ‖D.zs j S‖)]
      _ ≤ 2 * n ^ 2 + 2 * (D.c0 * n ^ 2) ^ 2 := by gcongr; linarith
      _ = 2 * n ^ 2 + 2 * D.c0 ^ 2 * n ^ 4 := by ring
      _ ≤ 2 * n ^ 20 + 2 * D.c0 ^ 2 * n ^ 20 := by gcongr <;> first | exact hn1 | norm_num
      _ = _ := by ring
  have e2 : Gf (‖D.wu s δ S‖ ^ 2) ≤ (δ⁻¹ * (11 + s)) ^ 2 * n ^ 20 := by
    refine (Gf_le_self (sq_nonneg _)).trans ?_
    have hK : D.K S * S iZ ^ 2 ≤ 10 * n ^ 10 := by
      rw [Par.K, h2]
      calc 10 * rr S ^ 4 * S iZ ^ 2 ≤ 10 * (n ^ 2) ^ 4 * n ^ 2 :=
            mul_le_mul (by gcongr) (ci2 _) (sq_nonneg _) (by positivity)
        _ = _ := by ring
    have hK0 : 0 ≤ D.K S * S iZ ^ 2 := by have := rr_pos S; unfold Par.K; positivity
    have h10 : 1 ≤ n ^ 10 := one_le_pow₀ hn1
    have hn10 : n ≤ n ^ 10 := le_self_pow₀ hn1 (by norm_num)
    have h3 : ‖D.wu s δ S‖ ≤ δ⁻¹ * (11 + s) * n ^ 10 := by
      rw [Par.wu, norm_mul, Real.norm_of_nonneg (inv_pos.2 hδ).le, Real.norm_eq_abs, mul_assoc]
      gcongr
      have a1 := abs_le.1 (ci iu)
      have a2 : s ≤ s * n ^ 10 := le_mul_of_one_le_right hs h10
      rw [abs_le]; constructor <;> nlinarith
    calc ‖D.wu s δ S‖ ^ 2 ≤ (δ⁻¹ * (11 + s) * n ^ 10) ^ 2 := by gcongr
      _ = _ := by ring
  have e3 : Gf (‖D.wy S‖ ^ 2) ≤ 400 * n ^ 20 := by
    refine (Gf_le_self (sq_nonneg _)).trans ?_
    have h3 : ‖D.wy S‖ ≤ 20 * n := by
      have a1 := abs_le.1 (ci iy)
      have hf := f_mem D S
      rw [Par.wy, norm_mul, Real.norm_of_nonneg (by norm_num), Real.norm_eq_abs]
      have : |S iy - D.f S| ≤ 2 * n := by rw [abs_le]; constructor <;> linarith
      linarith
    calc ‖D.wy S‖ ^ 2 ≤ (20 * n) ^ 2 := by gcongr
      _ = 400 * n ^ 2 := by ring
      _ ≤ _ := by gcongr <;> first | exact hn1 | norm_num
  have e4 : ty S ^ 4 + S iZ ^ 8 ≤ 2 * n ^ 20 := by
    have a1 : ty S ≤ n ^ 2 := max_le (by linarith [ci2 iy]) (by positivity)
    have ht := ty_nonneg S
    have a2 : ty S ^ 4 ≤ (n ^ 2) ^ 4 := by gcongr
    have a3 : (S iZ ^ 2) ^ 4 ≤ (n ^ 2) ^ 4 := pow_le_pow_left₀ (sq_nonneg _) (ci2 _) 4
    have a4 : (n ^ 2) ^ 4 ≤ n ^ 20 := by rw [← pow_mul]; exact np 8 (by norm_num)
    have e : (S iZ ^ 2) ^ 4 = S iZ ^ 8 := by ring
    linarith
  have hs1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e1 j
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs1
  have e5 : W * (ty S ^ 4 + S iZ ^ 8) ≤ W * (2 * n ^ 20) := by gcongr
  have e6 : rr S ≤ n ^ 20 := hr.trans (np 2 (by norm_num))
  unfold Par.Vin Par.Psi Par.Phi
  linarith

end NoiseWindows
