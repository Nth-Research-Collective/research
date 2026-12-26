import NoiseWindows.Inward

/-! # Pieces of the outward function -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J] {D : Par J}

/-- Squared distance of the frequencies to the solution. -/
def hm (m : J → ℕ) (S : St J) : ℝ := ∑ j, (lam j S - m j) ^ 2

/-- **The outward function** `V = A/r + κ ∑ (λ_j - m_j)² + Ψ`. -/
def Par.Vout (D : Par J) (m : J → ℕ) (A κ s δ W : ℝ) (S : St J) : ℝ :=
  A * (rr S)⁻¹ + κ * hm m S + D.Psi s δ W S

omit [DecidableEq J] in
lemma contDiff_hm (m : J → ℕ) : ContDiff ℝ 2 (hm (J := J) m) :=
  ContDiff.sum fun j _ => ((PB_lam j).1.sub contDiff_const).pow 2

lemma gen_shift_sq (b : St J → St J) (s : ℝ) {F : St J → ℝ} (hF : ContDiff ℝ 2 F) (c : ℝ) (S : St J) :
    gen b s (fun S => (F S - c) ^ 2) S = 2 * (F S - c) * gen b s F S + s * ∑ i, pd i F S ^ 2 := by
  rw [gen_comp (g := fun t => (t - c) ^ 2) (g1 := fun t => 2 * (t - c)) (g2 := fun _ => 2) hF
    (fun t => HasDerivAt.congr_deriv (show HasDerivAt (fun t : ℝ => (t - c) ^ 2) _ t from
      ((hasDerivAt_id t).sub_const c).pow 2) (by simp))
    (fun t => by simpa using ((hasDerivAt_id t).sub_const c).const_mul 2)]
  ring

/-- Near a solution the frequencies move at speed `O(r^l/g)`. -/
lemma gen_hm_le (m : J → ℕ) {s Λ₀ : ℝ} (hs : 0 ≤ s) (hΛ : 1 ≤ Λ₀) {S : St J}
    (h1 : ∀ j, |lam j S - m j| ≤ 1) (hL : Lam S ≤ Λ₀) (hR : |Rf (S iy)| ≤ 82) :
    gen D.drift s (hm m) S
      ≤ Fintype.card J * ((328 + 30 * s) * Λ₀ ^ 2) * rr S ^ D.l * (gg S)⁻¹ := by
  have hr := one_le_rr S
  have g01 := ginv_mem S
  have hrl : 1 ≤ rr S ^ D.l := one_le_pow₀ hr
  have hd : ∀ j : J, ContDiff ℝ 2 fun S : St J => (lam j S - m j) ^ 2 := fun j =>
    ((PB_lam j).1.sub contDiff_const).pow 2
  have e : hm (J := J) m = fun S => ∑ j, (lam j S - m j) ^ 2 := rfl
  rw [e, gen_sum Finset.univ hd]
  have hb : ∀ j ∈ (Finset.univ : Finset J), gen D.drift s (fun S : St J => (lam j S - m j) ^ 2) S
      ≤ ((328 + 30 * s) * Λ₀ ^ 2) * rr S ^ D.l * (gg S)⁻¹ := by
    intro j _
    rw [gen_shift_sq _ _ (PB_lam j).1, gen_lam]
    have hl0 := lam_nonneg j S
    have hl1 : lam j S ≤ Λ₀ := by
      have := lam_le j S; have e : Lam S = rr S * (gg S)⁻¹ := rfl
      rw [← e] at this; linarith
    have hp := mul_le_mul_of_nonneg_left (sum_pd_lam_le j S) hs
    set L := lam j S
    set G := (gg S)⁻¹
    set ρ := rr S ^ D.l
    have hG0 : 0 ≤ G := g01.1.le
    have hΛp : 0 ≤ Λ₀ ^ 2 := sq_nonneg _
    have hL2 : L ^ 2 ≤ Λ₀ ^ 2 := by gcongr
    have hΛ2 : Λ₀ ≤ Λ₀ ^ 2 := by nlinarith
    have k1 : |2 * (ρ * Rf (S iy)) * L + s * (1 - 2 * L + 4 * L * (1 - G))|
        ≤ (164 * Λ₀ + 7 * s * Λ₀) * ρ := by
      have a1 : |2 * (ρ * Rf (S iy)) * L| ≤ 164 * Λ₀ * ρ := by
        rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos (by linarith : 0 < ρ), abs_of_nonneg hl0]
        calc 2 * (ρ * |Rf (S iy)|) * L ≤ 2 * (ρ * 82) * Λ₀ := by gcongr
          _ = _ := by ring
      have a2 : |s * (1 - 2 * L + 4 * L * (1 - G))| ≤ 7 * s * Λ₀ * ρ := by
        rw [abs_mul, abs_of_nonneg hs]
        have b0 : 0 ≤ L * G := mul_nonneg hl0 g01.1.le
        have b1 : L * G ≤ L := mul_le_of_le_one_right hl0 g01.2
        have b2 : |1 - 2 * L + 4 * L * (1 - G)| ≤ 7 * Λ₀ := by
          rw [abs_le]; constructor <;> nlinarith
        calc s * |1 - 2 * L + 4 * L * (1 - G)| ≤ s * (7 * Λ₀) * 1 := by rw [mul_one]; gcongr
          _ ≤ s * (7 * Λ₀) * ρ := by gcongr
          _ = _ := by ring
      exact (abs_add_le _ _).trans (by linarith)
    have k2 : 2 * (L - m j) * ((2 * (ρ * Rf (S iy)) * L + s * (1 - 2 * L + 4 * L * (1 - G))) * G)
        ≤ 2 * ((164 * Λ₀ + 7 * s * Λ₀) * ρ) * G := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_two, abs_of_pos g01.1]
      have hp0 : 0 ≤ (164 * Λ₀ + 7 * s * Λ₀) * ρ * G := by positivity
      calc _ ≤ 2 * 1 * ((164 * Λ₀ + 7 * s * Λ₀) * ρ * G) :=
            mul_le_mul (by linarith [h1 j]) (mul_le_mul_of_nonneg_right k1 hG0)
              (mul_nonneg (abs_nonneg _) hG0) (by norm_num)
        _ = _ := by ring
    have k3 : s * (8 * (L + L ^ 2) * G) ≤ 16 * s * Λ₀ ^ 2 * ρ * G := by
      calc s * (8 * (L + L ^ 2) * G) ≤ s * (8 * (Λ₀ ^ 2 + Λ₀ ^ 2) * G) * 1 := by
            rw [mul_one]; gcongr; exact hl1.trans hΛ2
        _ ≤ s * (8 * (Λ₀ ^ 2 + Λ₀ ^ 2) * G) * ρ := mul_le_mul_of_nonneg_left hrl (by positivity)
        _ = _ := by ring
    have k4 : 2 * ((164 * Λ₀ + 7 * s * Λ₀) * ρ) * G ≤ (328 + 14 * s) * Λ₀ ^ 2 * ρ * G := by
      calc _ = (328 + 14 * s) * Λ₀ * ρ * G := by ring
        _ ≤ _ := by gcongr
    have : (328 + 30 * s) * Λ₀ ^ 2 * ρ * G
        = (328 + 14 * s) * Λ₀ ^ 2 * ρ * G + 16 * s * Λ₀ ^ 2 * ρ * G := by ring
    rw [this]; linarith
  refine (Finset.sum_le_sum hb).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- `f` does not depend on `y`. -/
lemma f_congr {S S' : St J} (h : ∀ i, i ≠ iy → S i = S' i) : D.f S = D.f S' := by
  have hX : ∀ i, S (iX i) = S' (iX i) := fun i => h _ (by simp [iX])
  have hQ : ∀ i, D.Q i S = D.Q i S' := by
    rintro (i | j)
    · revert i; rw [Fin.forall_fin_two]
      refine ⟨?_, ?_⟩
      · simp only [Par.Q]; simp only [fun j => XF_lam j S S' hX]
      · simp only [Par.Q]; rw [XF_lam _ S S' hX, h iu (by simp)]
    · simp only [Par.Q]; rw [h (iz j 0) (by simp), h (iz j 1) (by simp)]
  simp only [Par.f, hQ, XF_gg S S' hX]

/-- Points far out where every filter is exactly at its target. -/
lemma exists_exact (m : J → ℕ) (s δ W A κ R : ℝ) (hR : 0 ≤ R) :
    ∃ S : St J, R ≤ rr S ∧ D.Vout m A κ s δ W S = A * (rr S)⁻¹ := by
  set x : J → ℝ := fun j => √(m j * (1 + R ^ 2)) with hx
  set S1 : St J := WithLp.toLp 2 fun i => match i with
    | .inl (.inl i) => if i = 0 then R else 0
    | .inl (.inr j) => x j
    | .inr _ => 0 with hS1
  set S2 : St J := WithLp.toLp 2 fun i => match i with
    | .inl i => S1 (.inl i)
    | .inr (.inl (j, i)) => if i = 0 then (D.zs j S1).re else (D.zs j S1).im
    | .inr (.inr i) => if i = 1 then s else 0 with hS2
  set S : St J := WithLp.toLp 2 fun i => if i = iy then D.f S2 else S2 i with hS
  have e12 : ∀ i, S (iX i) = S1 (iX i) := fun i => by simp [hS, hS2, iX]
  have a0 : S (iA 0) = R := by simp [hS, hS2, hS1]
  have a1 : S (iA 1) = 0 := by simp [hS, hS2, hS1]
  have ax : ∀ j, S (ix j) = x j := fun j => by simp [hS, hS2, hS1]
  have hg : gg S = 1 + R ^ 2 := by unfold gg; rw [a0, a1]; ring
  have hgp : (0 : ℝ) < 1 + R ^ 2 := by positivity
  have hlam : ∀ j, lam j S = m j := fun j => by
    unfold lam; rw [ax, hg, hx]; simp only
    rw [Real.sq_sqrt (by positivity)]; field_simp
  have hz : ∀ j, D.wz j S = 0 := fun j => by
    have h1 : D.zs j S = D.zs j S1 := XF_zst _ _ _ j S S1 e12
    have h2 : zc j S = D.zs j S1 := by
      have b0 : S (iz j 0) = (D.zs j S1).re := by simp [hS, hS2]
      have b1 : S (iz j 1) = (D.zs j S1).im := by simp [hS, hS2]
      unfold zc; rw [b0, b1, mul_comm I]; exact Complex.re_add_im _
    unfold Par.wz; rw [h1, h2, sub_self, smul_zero]
  have hZ : S iZ = 0 := by simp [hS, hS2]
  have hu : S iu = s := by simp [hS, hS2]
  have hy : S iy = D.f S := by
    have : D.f S = D.f S2 := f_congr fun i hi => by simp [hS, hi]
    rw [this]; simp [hS]
  have hwu : D.wu s δ S = 0 := by unfold Par.wu; rw [hZ, hu]; ring
  have hwy : D.wy S = 0 := by unfold Par.wy; rw [hy]; ring
  have ht : ty S = 0 := by
    have := f_mem D S
    unfold ty; rw [hy]; exact max_eq_right (by nlinarith)
  refine ⟨S, ?_, ?_⟩
  · have := gg_le_rr S; rw [hg] at this; nlinarith [sq_nonneg (R - 1)]
  · unfold Par.Vout hm Par.Psi Par.Phi
    simp only [hz, hwu, hwy, ht, hZ, hlam]
    simp [Gf_zero]

end NoiseWindows
