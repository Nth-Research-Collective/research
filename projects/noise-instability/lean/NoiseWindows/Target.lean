import NoiseWindows.Coord

/-! # The target `f` of the last filter is tame along the drift -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

lemma XF.along_const {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (D : Par J) (hl : D.l ≤ 1)
    {F : St J → V} (hX : XF F) (hd : Differentiable ℝ F) (S : St J)
    (hrot : fderiv ℝ F S (rotV S) = 0) {b : ℝ} (hb : ‖fderiv ℝ F S‖ ≤ b) :
    ‖fderiv ℝ F S (D.drift S)‖ ≤ 41 * b * rr S ^ 2 * (1 + ty S) := by
  have hr := one_le_rr S
  have ht := ty_nonneg S
  have hb0 : 0 ≤ b := (norm_nonneg _).trans hb
  rw [fderiv_drift_XF D hX hd, hrot, smul_zero, add_zero, norm_smul, norm_mul, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_pos (pow_pos (rr_pos S) _)]
  have hl' : rr S ^ D.l ≤ rr S := by
    calc rr S ^ D.l ≤ rr S ^ 1 := pow_le_pow_right₀ hr hl
      _ = _ := pow_one _
  calc rr S ^ D.l * |Rf (S iy)| * ‖fderiv ℝ F S (Xv S)‖
      ≤ rr S * (41 * (1 + ty S)) * (b * rr S) := by
        gcongr
        · exact abs_Rf_le S
        · exact (fderiv ℝ F S).le_of_opNorm_le_of_le hb (norm_Xv_le S)
    _ = _ := by ring

/-- `P(λ)` as a function of `X`. -/
def Pl (P : MvPolynomial J ℤ) (S : St J) : ℝ := MvPolynomial.aeval (fun j => lam j S) P

omit [DecidableEq J] in
lemma PB_Pl (P : MvPolynomial J ℤ) : PB rr (Pl P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    rw [show Pl (MvPolynomial.C a) = fun _ : St J => (a : ℝ) by funext S; simp [Pl]]
    exact PB.const _
  | add p q hp hq =>
    rw [show Pl (p + q) = fun S : St J => Pl p S + Pl q S by funext S; simp [Pl]]
    exact hp.add one_le_rr hq
  | mul_X p j hp =>
    rw [show Pl (p * MvPolynomial.X j) = fun S : St J => Pl p S * lam j S by funext S; simp [Pl]]
    exact hp.mul one_le_rr (PB_lam j)

lemma XF_Pl (P : MvPolynomial J ℤ) : XF (Pl P) := fun S S' h => by
  unfold Pl; rw [show (fun j => lam j S) = fun j => lam j S' from funext fun j => XF_lam j S S' h]

lemma Pl_rotC (P : MvPolynomial J ℤ) (S : St J) (θ : ℝ) : Pl P (rotC S θ) = Pl P S := by
  unfold Pl; simp only [lam_rotC]

/-- `Q` has derivatives of size `r^K (1+|Q|)`. -/
def Tame (Q : St J → ℝ) : Prop := ContDiff ℝ 2 Q ∧ ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧ ∀ S,
  ‖fderiv ℝ Q S‖ ≤ C * rr S ^ K * (1 + |Q S|) ∧
  ‖fderiv ℝ (fderiv ℝ Q) S‖ ≤ C * rr S ^ K * (1 + |Q S|)

omit [DecidableEq J] in
lemma Tame.of_PB {Q : St J → ℝ} (h : PB rr Q) : Tame Q := by
  obtain ⟨d, C, K, hC, h⟩ := h
  refine ⟨d, C, K, hC, fun S => ?_⟩
  have hr := one_le_rr S
  have : C * rr S ^ K ≤ C * rr S ^ K * (1 + |Q S|) :=
    le_mul_of_one_le_right (by positivity) (by linarith [abs_nonneg (Q S)])
  exact ⟨(h S).h1.trans this, (h S).h2.trans this⟩

omit [DecidableEq J] in
lemma JB_coord (i : Idx J) (S : St J) : JB (fun S : St J => S i) S |S i| 1 0 := by
  have e : fderiv ℝ (fun S : St J => S i) = fun _ => pr i := by funext S; exact (pr i).fderiv
  refine ⟨le_rfl, by rw [e]; exact norm_pr_le i, ?_⟩
  have h2 : fderiv ℝ (fderiv ℝ (fun S : St J => S i)) S = 0 := by rw [e]; exact fderiv_const_apply _
  rw [h2]; exact (norm_zero (E := St J →L[ℝ] St J →L[ℝ] ℝ)).le

/-- `M = 1 + λ_{j}`. -/
def Mj (j : J) (S : St J) : ℝ := 1 + lam j S

omit [DecidableEq J] in
lemma one_le_Mj (j : J) (S : St J) : 1 ≤ Mj j S := by have := lam_nonneg j S; unfold Mj; linarith

omit [DecidableEq J] in
lemma PB_Mj (j : J) : PB rr (Mj j) := (PB.const 1).add one_le_rr (PB_lam j)

lemma Q0_eq (D : Par J) : D.Q (.inl 0) = Pl D.P := rfl
lemma Q1_eq (D : Par J) (S : St J) : D.Q (.inl 1) S = Mj D.j0 S ^ 3 * S iu + (-1) * Mj D.j0 S := by
  simp only [Par.Q, Mj]; ring
lemma Qj_eq (D : Par J) (j : J) (S : St J) :
    D.Q (.inr j) S = S (iz j 0) * S (iz j 0) + S (iz j 1) * S (iz j 1) + (-1) := by
  simp only [Par.Q]; ring

omit [DecidableEq J] in
lemma tame_Q1 (j : J) : Tame fun S => Mj j S ^ 3 * S iu + (-1) * Mj j S := by
  obtain ⟨d3, C, K, hC, h⟩ := (PB_Mj j).pow one_le_rr 3
  obtain ⟨d1, C', K', hC', h'⟩ := (PB.const (r := rr (J := J)) (-1 : ℝ)).mul one_le_rr (PB_Mj j)
  have hb := PB_Mj j
  obtain ⟨-, C1, K1, hC1, h1⟩ := hb
  have du := contDiff_coord (J := J) iu
  refine ⟨(d3.mul du).add d1, C * (3 + C1) + C' , K + K' + K1, by positivity, fun S => ?_⟩
  set Q := Mj j S ^ 3 * S iu + (-1) * Mj j S with hQ
  have hr := one_le_rr S
  have hJ := ((h S).mul d3 du (JB_coord iu S)).add (d3.mul du) d1 (h' S)
  have hM := one_le_Mj j S
  have hMb : Mj j S ≤ C1 * rr S ^ K1 := (le_abs_self _).trans (h1 S).h0
  have hu : |S iu| ≤ |Q| + C1 * rr S ^ K1 := by
    have e : Mj j S ^ 3 * S iu = Q + Mj j S := by rw [hQ]; ring
    have h3 : 1 ≤ Mj j S ^ 3 := one_le_pow₀ hM
    calc |S iu| ≤ Mj j S ^ 3 * |S iu| := le_mul_of_one_le_left (abs_nonneg _) h3
      _ = |Q + Mj j S| := by rw [← e, abs_mul, abs_of_pos (by linarith : 0 < Mj j S ^ 3)]
      _ ≤ |Q| + |Mj j S| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_pos (by linarith : 0 < Mj j S)]; gcongr
  have p0 : 1 ≤ rr S ^ K := one_le_pow₀ hr
  have p1 : 1 ≤ rr S ^ K' := one_le_pow₀ hr
  have p2 : 1 ≤ rr S ^ K1 := one_le_pow₀ hr
  have hq := abs_nonneg Q
  have hub : 1 + |S iu| + 2 ≤ (3 + C1) * rr S ^ K1 * (1 + |Q|) := by
    have q1 : |Q| ≤ rr S ^ K1 * |Q| := le_mul_of_one_le_left hq p2
    have q2 : 0 ≤ C1 * rr S ^ K1 * |Q| := by positivity
    nlinarith
  have main : C * rr S ^ K * (1 + |S iu| + 2) + C' * rr S ^ K'
      ≤ (C * (3 + C1) + C') * rr S ^ (K + K' + K1) * (1 + |Q|) := by
    calc C * rr S ^ K * (1 + |S iu| + 2) + C' * rr S ^ K'
        ≤ C * rr S ^ K * ((3 + C1) * rr S ^ K1 * (1 + |Q|)) * rr S ^ K'
          + C' * rr S ^ K' * (rr S ^ K * rr S ^ K1 * (1 + |Q|)) := by
          refine add_le_add ((mul_le_mul_of_nonneg_left hub (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) p1)) (le_mul_of_one_le_right (by positivity) ?_)
          exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le p0 p2) (by linarith)
      _ = _ := by rw [pow_add, pow_add]; ring
  have p3 : 0 ≤ C * rr S ^ K := by positivity
  have p4 : 0 ≤ C * rr S ^ K * |S iu| := by positivity
  exact ⟨hJ.h1.trans (le_trans (by nlinarith) main), hJ.h2.trans (le_trans (by nlinarith) main)⟩

omit [DecidableEq J] in
lemma tame_Qj (j : J) : Tame fun S : St J =>
    S (iz j 0) * S (iz j 0) + S (iz j 1) * S (iz j 1) + (-1) := by
  have d0 := contDiff_coord (J := J) (iz j 0)
  have d1 := contDiff_coord (J := J) (iz j 1)
  have dc : ContDiff ℝ 2 fun _ : St J => (-1 : ℝ) := contDiff_const
  refine ⟨((d0.mul d0).add (d1.mul d1)).add dc, 6, 0, by norm_num, fun S => ?_⟩
  have hc : JB (fun _ : St J => (-1 : ℝ)) S 1 0 0 := by
    have h : fderiv ℝ (fun _ : St J => (-1 : ℝ)) = fun _ => 0 := by funext S; simp
    refine ⟨by simp, by simp, ?_⟩
    have h2 : fderiv ℝ (fderiv ℝ (fun _ : St J => (-1 : ℝ))) S = 0 := by
      rw [h]; exact fderiv_const_apply _
    rw [h2]; exact (norm_zero (E := St J →L[ℝ] St J →L[ℝ] ℝ)).le
  have hJ := (((JB_coord (iz j 0) S).mul d0 d0 (JB_coord (iz j 0) S)).add (d0.mul d0) (d1.mul d1)
    ((JB_coord (iz j 1) S).mul d1 d1 (JB_coord (iz j 1) S))).add ((d0.mul d0).add (d1.mul d1)) dc hc
  set Q := S (iz j 0) * S (iz j 0) + S (iz j 1) * S (iz j 1) + (-1) with hQ
  have a0 := sq_abs (S (iz j 0))
  have a1 := sq_abs (S (iz j 1))
  have hq := le_abs_self Q
  have hq0 := abs_nonneg Q
  have k0 := sq_nonneg (|S (iz j 0)| - 1)
  have k1 := sq_nonneg (|S (iz j 1)| - 1)
  exact ⟨hJ.h1.trans (by nlinarith), hJ.h2.trans (by nlinarith)⟩

lemma tame_Q (D : Par J) (i) : Tame (D.Q i) := by
  rcases i with i | j
  · revert i; rw [Fin.forall_fin_two]
    exact ⟨by rw [Q0_eq]; exact Tame.of_PB (PB_Pl _),
      by rw [show D.Q (.inl 1) = _ from funext (Q1_eq D)]; exact tame_Q1 _⟩
  · rw [show D.Q (.inr j) = _ from funext (Qj_eq D j)]; exact tame_Qj j

lemma PB_factor (D : Par J) (i) : PB rr (fun S => (1 + 100 * D.Q i S ^ 2)⁻¹) := by
  obtain ⟨d, C, K, hC, h⟩ := tame_Q D i
  exact PB.test one_le_rr d hC (fun S => (h S).1) (fun S => (h S).2)

lemma PB_onesub : PB rr (fun S : St J => 1 - (gg S)⁻¹) := by
  have := (PB.const (r := rr (J := J)) (1 : ℝ)).add one_le_rr
    ((PB.const (-1 : ℝ)).mul one_le_rr PB_ginv)
  convert this using 2; ring

lemma PB_f (D : Par J) : PB rr D.f :=
  PB_onesub.mul one_le_rr (PB.prod one_le_rr _ (PB_factor D))

end NoiseWindows
