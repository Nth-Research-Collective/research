import NoiseWindows.PenPointer
import NoiseWindows.PenSensor
import NoiseWindows.Tails
import NoiseWindows.Along

/-!
# The penalty function

`Ψ = ∑ⱼ G(|w_j|²) + G(w_u²) + G(w_y²) + W (t⁴ + Z⁸)` satisfies `L Ψ ≤ -Dis + C/r` on all of space,
for every `σ`, with `Dis` at least `r³` times the dissipation of each term.
-/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

/-- The dissipation of the flat profile: `G(s) ≤ s G'(s)`. -/
def dis (s : ℝ) : ℝ := s * Gf1 s

lemma dis_nonneg {s : ℝ} (hs : 0 ≤ s) : 0 ≤ dis s := mul_nonneg hs (Gf1_nonneg s)

namespace Par
variable (D : Par J)

/-- Sum of the flat profiles. -/
def Phi (s δ : ℝ) (S : St J) : ℝ :=
  ∑ j, Gf (‖D.wz j S‖ ^ 2) + Gf (‖D.wu s δ S‖ ^ 2) + Gf (‖D.wy S‖ ^ 2)
/-- **The penalty.** -/
def Psi (s δ W : ℝ) (S : St J) : ℝ := D.Phi s δ S + W * (ty S ^ 4 + S iZ ^ 8)
/-- Sum of the dissipations. -/
def Dis (s δ : ℝ) (S : St J) : ℝ :=
  ∑ j, dis (‖D.wz j S‖ ^ 2) + dis (‖D.wu s δ S‖ ^ 2) + dis (‖D.wy S‖ ^ 2) + ty S ^ 4

lemma Phi_nonneg (s δ : ℝ) (S : St J) : 0 ≤ D.Phi s δ S :=
  add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => Gf_nonneg _) (Gf_nonneg _)) (Gf_nonneg _)

lemma Psi_nonneg (s δ : ℝ) {W : ℝ} (hW : 0 ≤ W) (S : St J) : 0 ≤ D.Psi s δ W S := by
  have := D.Phi_nonneg s δ S; have := ty_nonneg S
  have : 0 ≤ S iZ ^ 8 := by positivity
  unfold Psi; positivity

lemma Dis_nonneg (s δ : ℝ) (S : St J) : 0 ≤ D.Dis s δ S := by
  have := ty_nonneg S
  exact add_nonneg (add_nonneg (add_nonneg (Finset.sum_nonneg fun _ _ => dis_nonneg (sq_nonneg _))
    (dis_nonneg (sq_nonneg _))) (dis_nonneg (sq_nonneg _))) (by positivity)

lemma Phi_le_Dis (s δ : ℝ) (S : St J) : D.Phi s δ S + ty S ^ 4 ≤ D.Dis s δ S := by
  unfold Phi Dis
  have h1 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => Gf_le (‖D.wz j S‖ ^ 2)
  have h2 := Gf_le (‖D.wu s δ S‖ ^ 2)
  have h3 := Gf_le (‖D.wy S‖ ^ 2)
  unfold dis; linarith

end Par

/-- The exponents are large enough, in the order in which they are chosen. -/
def Good (D : Par J) : Prop := 2 ≤ D.c0 ∧ 1 ≤ D.c1 ∧ D.l ≤ 1 ∧ D.N2 = 4 ∧ 20 ≤ D.N3 ∧
  (∀ j, ContDiff ℝ 2 (D.wz j)) ∧ ContDiff ℝ 2 D.wy ∧
  (∀ s δ, 0 ≤ s → 0 < δ → ContDiff ℝ 2 (D.wu s δ)) ∧
  ∀ s δ, 0 ≤ s → 0 < δ → ∃ C, 0 ≤ C ∧ ∀ S,
    gen D.drift s (D.Phi s δ) S ≤ -(rr S ^ 3) * (D.Dis s δ S - ty S ^ 4)
      + C * ((rr S)⁻¹ + ty S ^ 4 + D.Ga S * (S iZ ^ 2) ^ 4)

omit [DecidableEq J] in
lemma contDiff_Gfw {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] {w : St J → W}
    (h : ContDiff ℝ 2 w) : ContDiff ℝ 2 fun S => Gf (‖w S‖ ^ 2) := contDiff_Gf.comp (h.norm_sq ℝ)

/-- **Choice of the exponents.** For given `c₀, c₁, p, P, j₀, E₁, E₂, l` there are `N₁, …, N₄`
such that the penalty inequality holds for every `σ`. -/
theorem exists_good (D : Par J) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) (hl : D.l ≤ 1) :
    ∃ N1 N3 N4 : ℕ, 3 ≤ N1 ∧ 3 ≤ N4 ∧
      Good { D with N1 := N1, N2 := 4, N3 := N3, N4 := N4 } := by
  choose Cz Kz hCz hz using pen_pointer (J := J) D.c0 D.c1 D.p h0 h1
  obtain ⟨Cu, e, hCu, hu⟩ := pen_sensor (J := J) 4 (by norm_num)
  set N1 := 2 * (∑ j, Kz j) + 3 with hN1
  set N3 := 4 * e + 20 with hN3
  set D1 : Par J := { D with N1 := N1, N2 := 4, N3 := N3 } with hD1
  obtain ⟨Cy, Ky, hCy, hy⟩ := pen_target D1 hl h0 h1
  set N4 := 2 * Ky + 3 with hN4
  refine ⟨N1, N3, N4, by omega, by omega, ?_⟩
  set D2 : Par J := { D with N1 := N1, N2 := 4, N3 := N3, N4 := N4 } with hD2
  have hD21 : D1.setN N4 = D2 := rfl
  have hyy := hy N4 (by omega)
  rw [hD21] at hyy
  have hzz := fun j => hz j D2 rfl rfl rfl hl (by
    have : Kz j ≤ ∑ j, Kz j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    change 2 * Kz j + 1 ≤ N1; omega)
  have huu := hu D2 rfl hl
  refine ⟨h0, h1, hl, rfl, by change 20 ≤ N3; omega, fun j => (hzz j).1, hyy.1,
    fun s δ hs hδ => (huu s δ hs hδ).1, fun s δ hs hδ => ?_⟩
  set d := ((1 + s) * (δ⁻¹ + δ⁻¹ ^ 2)) ^ 2 with hd
  have hd0 : 0 ≤ d := sq_nonneg _
  have hs2 : 0 ≤ (1 + s) ^ 2 := sq_nonneg _
  have hS0 : 0 ≤ ∑ j, Cz j := Finset.sum_nonneg fun j _ => hCz j
  refine ⟨(∑ j, Cz j) * (1 + s) ^ 2 + Cu * d + Cy * (1 + s) ^ 2, by positivity, fun S => ?_⟩
  have hr := one_le_rr S
  have ht := ty_nonneg S
  have hr0 := rr_pos S
  have hri : 0 < (rr S)⁻¹ := inv_pos.2 hr0
  have hZ : 0 ≤ (S iZ ^ 2) ^ 4 := by positivity
  have hG : rr S ^ (4 * e) ≤ D2.Ga S := by
    have h : rr S ^ (4 * e) ≤ rr S ^ N3 := pow_le_pow_right₀ hr (by omega)
    have h2 : D2.Ga S = 18 * rr S ^ N3 := by
      change (10 + 2 * ((4 : ℕ) : ℝ)) * rr S ^ N3 = _; norm_num
    rw [h2]; have := pow_pos hr0 N3; linarith
  have hG1 : 1 ≤ D2.Ga S := (one_le_pow₀ hr).trans hG
  set X := (rr S)⁻¹ + ty S ^ 4 + D2.Ga S * (S iZ ^ 2) ^ 4 with hX
  have hX1 : (rr S)⁻¹ + ty S ^ 4 + (S iZ ^ 2) ^ 4 ≤ X := by
    rw [hX]; gcongr; exact le_mul_of_one_le_left hZ hG1
  have hX2 : (rr S)⁻¹ + ty S ^ 4 + rr S ^ (4 * e) * (S iZ ^ 2) ^ 4 ≤ X := by rw [hX]; gcongr
  -- the three groups of terms
  have r1 : rr S ^ 3 ≤ D2.rate S := (pow_le_pow_right₀ hr (by change 3 ≤ N1; omega)).trans
    (le_rate D2 h0 S)
  have r2 : rr S ^ 3 ≤ D2.K S := by
    have : rr S ^ 3 ≤ rr S ^ 4 := pow_le_pow_right₀ hr (by norm_num)
    change rr S ^ 3 ≤ 10 * rr S ^ 4; have := pow_pos hr0 4; linarith
  have r3 : rr S ^ 3 ≤ D2.Y S := pow_le_pow_right₀ hr (by change 3 ≤ N4; omega)
  have g1 : gen D2.drift s (fun S => ∑ j, Gf (‖D2.wz j S‖ ^ 2)) S
      ≤ -(rr S ^ 3) * ∑ j, dis (‖D2.wz j S‖ ^ 2) + (∑ j, Cz j) * (1 + s) ^ 2 * X := by
    rw [gen_sum Finset.univ (fun j => contDiff_Gfw (hzz j).1)]
    calc _ ≤ ∑ j, (-(rr S ^ 3) * dis (‖D2.wz j S‖ ^ 2) + Cz j * (1 + s) ^ 2 * X) := by
          refine Finset.sum_le_sum fun j _ => ((hzz j).2 s hs S).trans (add_le_add ?_ ?_)
          · have := dis_nonneg (sq_nonneg ‖D2.wz j S‖)
            have := mul_le_mul_of_nonneg_right r1 this
            unfold dis at *; linarith
          · exact mul_le_mul_of_nonneg_left hX1 (mul_nonneg (hCz j) hs2)
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  have g2 : gen D2.drift s (fun S => Gf (‖D2.wu s δ S‖ ^ 2)) S
      ≤ -(rr S ^ 3) * dis (‖D2.wu s δ S‖ ^ 2) + Cu * d * X := by
    refine ((huu s δ hs hδ).2 S).trans (add_le_add ?_ ?_)
    · have := mul_le_mul_of_nonneg_right r2 (dis_nonneg (sq_nonneg ‖D2.wu s δ S‖))
      unfold dis at *; linarith
    · exact mul_le_mul_of_nonneg_left hX2 (mul_nonneg hCu hd0)
  have g3 : gen D2.drift s (fun S => Gf (‖D2.wy S‖ ^ 2)) S
      ≤ -(rr S ^ 3) * dis (‖D2.wy S‖ ^ 2) + Cy * (1 + s) ^ 2 * X := by
    refine (hyy.2 s hs S).trans (add_le_add ?_ ?_)
    · have := mul_le_mul_of_nonneg_right r3 (dis_nonneg (sq_nonneg ‖D2.wy S‖))
      unfold dis at *; linarith
    · exact mul_le_mul_of_nonneg_left hX1 (mul_nonneg hCy hs2)
  have dz : ContDiff ℝ 2 fun S => ∑ j, Gf (‖D2.wz j S‖ ^ 2) :=
    ContDiff.sum fun j _ => contDiff_Gfw (hzz j).1
  have du := contDiff_Gfw (huu s δ hs hδ).1
  have eP : D2.Phi s δ = fun S => (∑ j, Gf (‖D2.wz j S‖ ^ 2) + Gf (‖D2.wu s δ S‖ ^ 2))
      + Gf (‖D2.wy S‖ ^ 2) := rfl
  rw [eP, gen_add (dz.add du) (contDiff_Gfw hyy.1), gen_add dz du]
  have eD : D2.Dis s δ S - ty S ^ 4 = ∑ j, dis (‖D2.wz j S‖ ^ 2) + dis (‖D2.wu s δ S‖ ^ 2)
      + dis (‖D2.wy S‖ ^ 2) := by unfold Par.Dis; ring
  rw [eD]; linarith

lemma Good.contDiff_Phi {D : Par J} (h : Good D) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    ContDiff ℝ 2 (D.Phi s δ) := by
  obtain ⟨-, -, -, -, -, hz, hy, hu, -⟩ := h
  exact ((ContDiff.sum fun j _ => contDiff_Gfw (hz j)).add (contDiff_Gfw (hu s δ hs hδ))).add
    (contDiff_Gfw hy)

omit [DecidableEq J] in
lemma contDiff_tail : ContDiff ℝ 2 fun S : St J => ty S ^ 4 + S iZ ^ 8 :=
  (contDiff_h4.comp (contDiff_coord iy)).add ((contDiff_coord iZ).pow 8)

lemma Good.contDiff_Psi {D : Par J} (h : Good D) {s δ W : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    ContDiff ℝ 2 (D.Psi s δ W) := (h.contDiff_Phi hs hδ).add (contDiff_const.mul contDiff_tail)

/-- **The penalty inequality.** -/
theorem Good.penalty {D : Par J} (h : Good D) (h4 : 3 ≤ D.N4) {s δ : ℝ} (hs : 0 ≤ s) (hδ : 0 < δ) :
    ∃ W C : ℝ, 1 ≤ W ∧ 0 ≤ C ∧ ∀ S,
      gen D.drift s (D.Psi s δ W) S
        ≤ -(rr S ^ 3) * D.Dis s δ S - W * (D.Ga S * S iZ ^ 8) + C * (rr S)⁻¹ := by
  have hΦ := h.contDiff_Phi hs hδ
  obtain ⟨-, -, -, -, hN3, -, -, -, hP⟩ := h
  obtain ⟨C, hC, hP⟩ := hP s δ hs hδ
  set Cs := (28 * s) ^ 4 + (96 * s) ^ 2 + (28 * s) ^ 4 with hCs
  have hCs0 : 0 ≤ Cs := by positivity
  refine ⟨1 + C, C + (1 + C) * Cs, by linarith, by positivity, fun S => ?_⟩
  have hr := one_le_rr S
  have hr0 := rr_pos S
  have ht : 0 ≤ ty S ^ 4 := pow_nonneg (ty_nonneg S) 4
  have hZ : 0 ≤ (S iZ ^ 2) ^ 4 := by positivity
  have hG : 0 < D.Ga S := by unfold Par.Ga; positivity
  have hY : rr S ^ 3 ≤ D.Y S := pow_le_pow_right₀ hr h4
  have hY1 : 1 ≤ rr S ^ 3 := one_le_pow₀ hr
  have dt : ContDiff ℝ 2 fun S : St J => ty S ^ 4 := contDiff_h4.comp (contDiff_coord iy)
  have dZ : ContDiff ℝ 2 fun S : St J => S iZ ^ 8 := (contDiff_coord iZ).pow 8
  have e : D.Psi s δ (1 + C) = fun S => D.Phi s δ S + (1 + C) • (ty S ^ 4 + S iZ ^ 8) := rfl
  rw [e, gen_add hΦ (contDiff_tail.const_smul _), gen_const_smul contDiff_tail, gen_add dt dZ]
  have k1 := gen_t4 D hs S
  have k2 := gen_Z8 D hs S
  have i3 : ∀ n, 1 ≤ n → (rr S ^ n)⁻¹ ≤ (rr S)⁻¹ := fun n hn => by
    refine inv_anti₀ hr0 ?_
    calc rr S = rr S ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ hr hn
  have k3 : gen D.drift s (fun S => ty S ^ 4) S + gen D.drift s (fun S => S iZ ^ 8) S
      ≤ -(2 * rr S ^ 3) * ty S ^ 4 - 7 * (D.Ga S * (S iZ ^ 2) ^ 4) + Cs * (rr S)⁻¹ := by
    have a1 : ((28 * s) ^ 4 + (96 * s) ^ 2) * (rr S ^ D.N4)⁻¹
        ≤ ((28 * s) ^ 4 + (96 * s) ^ 2) * (rr S)⁻¹ := by exact mul_le_mul_of_nonneg_left (i3 D.N4 (by omega)) (by positivity)
    have a2 : (28 * s) ^ 4 * (rr S ^ D.N3)⁻¹ ≤ (28 * s) ^ 4 * (rr S)⁻¹ := by
      exact mul_le_mul_of_nonneg_left (i3 D.N3 (by omega)) (by positivity)
    have a3 := mul_le_mul_of_nonneg_right hY ht
    rw [hCs]; linarith
  have k4 := hP S
  have e8 : S iZ ^ 8 = (S iZ ^ 2) ^ 4 := by ring
  have b1 : 0 ≤ D.Ga S * (S iZ ^ 2) ^ 4 := by positivity
  have b2 : ty S ^ 4 ≤ rr S ^ 3 * ty S ^ 4 := le_mul_of_one_le_left ht hY1
  have k5 := mul_le_mul_of_nonneg_left k3 (by linarith : 0 ≤ 1 + C)
  rw [smul_eq_mul, e8]
  have b3 := mul_le_mul_of_nonneg_left b2 hC
  have b4 := mul_nonneg hC b1
  have b5 : 0 ≤ C * (rr S ^ 3 * ty S ^ 4) := by positivity
  have b6 : 0 ≤ rr S ^ 3 * ty S ^ 4 := by positivity
  linarith

end NoiseWindows
