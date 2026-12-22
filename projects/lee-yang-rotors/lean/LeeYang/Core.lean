import LeeYang.PolyThm
import LeeYang.ExpApprox

/-! From polynomial factors to the Boltzmann weight. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

variable {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]

/-- Finite families of pair couplings `c s·diag(1,R)s'` and field directions `(1, iv)`. -/
structure CData (m : ℕ) (V B S : Type*) where
  a : B → V
  b : B → V
  c : B → ℝ
  R : B → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ
  x : S → V
  v : S → Fin (m + 1) → ℝ

structure CData.Good {B S : Type*} (d : CData m V B S) : Prop where
  hc : ∀ e, 0 ≤ d.c e
  hR : ∀ e, (d.R e).transpose * d.R e = 1
  hv : ∀ j, ∑ i, d.v j i ^ 2 ≤ 1

variable {B S : Type*} [Fintype B] [Fintype S]

/-- The exponent of the Boltzmann weight. -/
noncomputable def CData.H (d : CData m V B S) (ζ : S → ℂ) (s : V → Sph m) : ℂ :=
  ∑ e, d.c e * bform (d.R e) (cvec (s (d.a e))) (cvec (s (d.b e))) +
    ∑ j, ζ j * gform (d.v j) (cvec (s (d.x j)))

noncomputable def CData.Z (d : CData m V B S) (ζ : S → ℂ) : ℂ :=
  ∫ s : V → Sph m, Complex.exp (d.H ζ s) ∂(Measure.pi fun _ => sigma m)

/-- The polynomial approximation. -/
noncomputable def CData.P (d : CData m V B S) (M : ℕ) : PData m V B S :=
  ⟨d.a, d.b, fun e => d.c e / M, d.R, fun _ => M, d.x, d.v, fun _ => M⟩

noncomputable def CData.I (d : CData m V B S) (M : ℕ) (ζ : S → ℂ) : ℂ :=
  ∫ s : V → Sph m, (d.P M).G (fun j => ζ j / M) s ∂(Measure.pi fun _ => sigma m)

theorem sph_coord (s : Sph m) (j : Fin (m + 2)) : ‖cvec s j‖ ≤ 1 := by
  have h := s.2
  rw [mem_sphere_zero_iff_norm] at h
  have h1 := EuclideanSpace.real_norm_sq_eq (s : EuclideanSpace ℝ (Fin (m + 2)))
  rw [h, one_pow] at h1
  show ‖(((s : EuclideanSpace ℝ (Fin (m + 2))) j : ℝ) : ℂ)‖ ≤ 1
  rw [Complex.norm_real, Real.norm_eq_abs]
  apply abs_le_of_sq_le_sq _ zero_le_one |> id
  rw [one_pow, h1]
  exact single_le_sum (f := fun j => ((s : EuclideanSpace ℝ (Fin (m + 2))) j) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j)

theorem gform_bound {v : Fin (m + 1) → ℝ} (hv : ∑ i, v i ^ 2 ≤ 1) (s : Sph m) :
    ‖gform v (cvec s)‖ ≤ m + 2 := by
  refine (norm_add_le _ _).trans ?_
  have h1 : ‖∑ i : Fin (m + 1), Complex.I * v i * cvec s i.succ‖ ≤ ∑ _i : Fin (m + 1), (1 : ℝ) := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    have h2 : |v i| ≤ 1 := by
      apply abs_le_of_sq_le_sq _ zero_le_one |> id
      rw [one_pow]
      exact (single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans hv
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_one₀ h2 (norm_nonneg _) (sph_coord s _)
  have h3 := sph_coord s 0
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
  push_cast at h1
  linarith

theorem integrable_spins {F : (V → Sph m) → ℂ} (hF : Continuous F) :
    Integrable F (Measure.pi fun _ => sigma m) := by
  obtain ⟨K, hK⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  exact Integrable.of_bound hF.aestronglyMeasurable K (Eventually.of_forall fun s => hK s trivial)

theorem CData.H_cont (d : CData m V B S) (ζ : S → ℂ) : Continuous (d.H ζ) :=
  (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_bform _ _ _)).add
    (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_gform _ _))

/-- The size of the exponent. -/
noncomputable def CData.bd (d : CData m V B S) (ζ : S → ℂ) : ℝ :=
  ∑ e, d.c e + ∑ j, ‖ζ j‖ * (m + 2)

theorem CData.approx (d : CData m V B S) (hd : d.Good) (ζ : S → ℂ) {M : ℕ} (hM : 0 < M) :
    ‖d.I M ζ - d.Z ζ‖ ≤ d.bd ζ ^ 2 * Real.exp (2 * d.bd ζ) / M := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hb0 : 0 ≤ d.bd ζ := add_nonneg (sum_nonneg fun e _ => hd.hc e)
    (sum_nonneg fun j _ => by positivity)
  have hG : ∀ s, (d.P M).G (fun j => ζ j / M) s = ∏ k : B ⊕ S, (1 + (Sum.elim
      (fun e => d.c e * bform (d.R e) (cvec (s (d.a e))) (cvec (s (d.b e))))
      (fun j => ζ j * gform (d.v j) (cvec (s (d.x j)))) k) / (M : ℂ)) ^ M := by
    intro s
    rw [Fintype.prod_sum_type]
    simp only [PData.G, CData.P, Sum.elim_inl, Sum.elim_inr]
    congr 1
    · exact prod_congr rfl fun e _ => by push_cast; ring
    · exact prod_congr rfl fun e _ => by ring
  have hpt : ∀ s, ‖(d.P M).G (fun j => ζ j / M) s - Complex.exp (d.H ζ s)‖ ≤
      d.bd ζ ^ 2 * Real.exp (2 * d.bd ζ) / M := by
    intro s
    set w : B ⊕ S → ℂ := Sum.elim
      (fun e => d.c e * bform (d.R e) (cvec (s (d.a e))) (cvec (s (d.b e))))
      (fun j => ζ j * gform (d.v j) (cvec (s (d.x j)))) with hw
    have h1 : d.H ζ s = ∑ k, w k := by rw [Fintype.sum_sum_type]; rfl
    have h2 : ∑ k, ‖w k‖ ≤ d.bd ζ := by
      rw [Fintype.sum_sum_type]
      refine add_le_add (sum_le_sum fun e _ => ?_) (sum_le_sum fun j _ => ?_)
      · obtain ⟨b, hb, hb1⟩ := bform_real (hd.hR e) (s (d.a e)) (s (d.b e))
        rw [hw, Sum.elim_inl, hb, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (hd.hc e)]
        exact mul_le_of_le_one_right (hd.hc e) hb1
      · rw [hw, Sum.elim_inr, norm_mul]
        exact mul_le_mul_of_nonneg_left (gform_bound (hd.hv j) _) (norm_nonneg _)
    have h0 : 0 ≤ ∑ k, ‖w k‖ := sum_nonneg fun _ _ => norm_nonneg _
    rw [hG, h1]
    refine (prod_approx univ w hM).trans ?_
    rw [div_mul_eq_mul_div]
    refine div_le_div_of_nonneg_right ?_ hM'.le
    exact mul_le_mul (pow_le_pow_left₀ h0 h2 2) (Real.exp_le_exp.2 (by linarith))
      (Real.exp_pos _).le (by positivity)
  have hGc : Continuous fun s : V → Sph m => (d.P M).G (fun j => ζ j / M) s :=
    (continuous_finsetProd _ fun _ _ =>
      (continuous_const.add (continuous_const.mul (continuous_bform _ _ _))).pow _).mul
    (continuous_finsetProd _ fun _ _ =>
      (continuous_const.add (continuous_const.mul (continuous_gform _ _))).pow _)
  have hEc : Continuous fun s : V → Sph m => Complex.exp (d.H ζ s) :=
    Complex.continuous_exp.comp (d.H_cont ζ)
  rw [CData.I, CData.Z, ← integral_sub (integrable_spins hGc) (integrable_spins hEc)]
  refine (norm_integral_le_of_norm_le_const (Eventually.of_forall hpt)).trans ?_
  simp

/-- Locally uniform convergence from a bound of size `1/M`. -/
theorem tlu_of_bound {F : ℕ → ℂ → ℂ} {f : ℂ → ℂ} {h : ℝ → ℝ} (hh : Monotone h) (U : Set ℂ)
    (hF : ∀ M : ℕ, 0 < M → ∀ z, ‖F M z - f z‖ ≤ h ‖z‖ / M) :
    TendstoLocallyUniformlyOn F f atTop U := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε z₀ _
  refine ⟨Metric.ball z₀ 1, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds z₀ one_pos), ?_⟩
  have h1 : Tendsto (fun M : ℕ => h (‖z₀‖ + 1) / (M : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  filter_upwards [h1.eventually_lt_const hε, eventually_gt_atTop 0] with M h2 hM z hz
  rw [dist_comm, dist_eq_norm]
  refine ((hF M hM z).trans (div_le_div_of_nonneg_right (hh ?_) (Nat.cast_nonneg _))).trans_lt h2
  have h3 := norm_sub_norm_le z z₀
  rw [Metric.mem_ball, dist_eq_norm] at hz
  linarith

theorem CData.good_P (d : CData m V B S) (hd : d.Good) :
    ∀ᶠ M : ℕ in atTop, 0 < M ∧ (d.P M).Good := by
  have h1 : ∀ e, ∀ᶠ M : ℕ in atTop, d.c e ≤ M := fun e =>
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (d.c e)
  filter_upwards [eventually_all.2 h1, eventually_gt_atTop 0] with M h2 hM
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  exact ⟨hM, fun e => div_nonneg (hd.hc e) hM'.le, fun e => (div_le_one hM').2 (h2 e), hd.hR, hd.hv⟩

theorem CData.I_diff (d : CData m V B S) (M : ℕ) (ζ : S → ℂ) :
    Differentiable ℂ fun z : ℂ => d.I M fun j => z * ζ j := by
  have := (d.P M).g_diff (fun j => ζ j / M) 1
  have e : (fun z : ℂ => d.I M fun j => z * ζ j) = (d.P M).g (fun j => ζ j / M) 1 := by
    funext z
    rw [PData.g_one, CData.I]
    simp only [mul_div_assoc]
  rw [e]; exact this

theorem CData.I_ne (d : CData m V B S) {M : ℕ} (hM : 0 < M) (hP : (d.P M).Good) (ζ : S → ℂ)
    (hζ : ∀ j, 0 < (ζ j).re) : d.I M ζ ≠ 0 := by
  refine (d.P M).main hP _ fun j => ?_
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  rw [Complex.div_natCast_re]; exact div_pos (hζ j) hM'

theorem CData.tlu (d : CData m V B S) (hd : d.Good) (ζ : S → ℂ) (U : Set ℂ) :
    TendstoLocallyUniformlyOn (fun M z => d.I M fun j => z * ζ j) (fun z => d.Z fun j => z * ζ j)
      atTop U := by
  let h : ℝ → ℝ := fun r =>
    (∑ e, d.c e + |r| * ∑ j, ‖ζ j‖ * (m + 2)) ^ 2 *
      Real.exp (2 * (∑ e, d.c e + |r| * ∑ j, ‖ζ j‖ * (m + 2)))
  have hs : 0 ≤ ∑ e, d.c e := sum_nonneg fun e _ => hd.hc e
  have hs' : 0 ≤ ∑ j, ‖ζ j‖ * ((m : ℝ) + 2) := sum_nonneg fun j _ => by positivity
  let h' : ℝ → ℝ := fun r => h (max r 0)
  have hh : Monotone h' := by
    intro r r' hr
    have h1 : |max r 0| ≤ |max r' 0| := by
      rw [abs_of_nonneg (le_max_right _ _), abs_of_nonneg (le_max_right _ _)]
      exact max_le_max hr le_rfl
    have h2 := mul_le_mul_of_nonneg_right h1 hs'
    have h3 : 0 ≤ |max r 0| * ∑ j, ‖ζ j‖ * ((m : ℝ) + 2) := mul_nonneg (abs_nonneg _) hs'
    exact mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith) 2)
      (Real.exp_le_exp.2 (by linarith)) (Real.exp_pos _).le (by positivity)
  refine tlu_of_bound hh U fun M hM z => ?_
  have h1 := d.approx hd (fun j => z * ζ j) hM
  have h2 : d.bd (fun j => z * ζ j) = ∑ e, d.c e + |max ‖z‖ 0| * ∑ j, ‖ζ j‖ * (m + 2) := by
    rw [max_eq_left (norm_nonneg _), abs_of_nonneg (norm_nonneg _), CData.bd, mul_sum]
    congr 1; exact sum_congr rfl fun j _ => by rw [norm_mul]; ring
  rw [h2] at h1
  exact h1

theorem CData.Z_zero (d : CData m V B S) (hd : d.Good) : d.Z (fun _ => 0) ≠ 0 := by
  have h1 : ∀ s, Complex.exp (d.H (fun _ => 0) s) =
      ((Real.exp (∑ e, d.c e * (bform (d.R e) (cvec (s (d.a e))) (cvec (s (d.b e)))).re) : ℝ) : ℂ) := by
    intro s
    rw [Complex.ofReal_exp, CData.H]; congr 1
    simp only [zero_mul, sum_const_zero, add_zero]
    push_cast
    refine sum_congr rfl fun e _ => ?_
    obtain ⟨b, hb, _⟩ := bform_real (hd.hR e) (s (d.a e)) (s (d.b e))
    rw [hb, Complex.ofReal_re]
  have hc : Continuous fun s : V → Sph m =>
      Real.exp (∑ e, d.c e * (bform (d.R e) (cvec (s (d.a e))) (cvec (s (d.b e)))).re) :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun _ _ =>
      continuous_const.mul (Complex.continuous_re.comp (continuous_bform _ _ _)))
  have := integral_pos_spins (V := V) (m := m) _ hc (fun _ => (Real.exp_pos _).le) (fun _ => e1S m)
    (Real.exp_pos _).ne'
  rw [CData.Z]; simp only [h1]
  rw [integral_complex_ofReal]; exact_mod_cast this.ne'

/-- The partition function does not vanish when all `Re ζ > 0`. -/
theorem CData.main (d : CData m V B S) (hd : d.Good) (ζ : S → ℂ) (hζ : ∀ j, 0 < (ζ j).re) :
    d.Z ζ ≠ 0 := by
  have hU := isOpen_dir ζ
  have hlim := d.tlu hd ζ Set.univ
  have hdiff : Differentiable ℂ fun z => d.Z fun j => z * ζ j := by
    have := hlim.differentiableOn (Eventually.of_forall fun M => (d.I_diff M ζ).differentiableOn)
      isOpen_univ
    exact fun z => (this z trivial).differentiableAt univ_mem
  have h := dir_conclude ζ hζ hdiff.continuous (by simpa using d.Z_zero hd)
    (fun z₀ hz₀ h0 => hurwitz hU (convex_dir ζ).isPreconnected (d.tlu hd ζ _)
      (Eventually.of_forall fun M => (d.I_diff M ζ).differentiableOn)
      (by
        filter_upwards [d.good_P hd] with M hM z hz
        exact d.I_ne hM.1 hM.2 _ hz) hz₀ h0)
  simpa using h

end LeeYang
