import LeeYang.HeatThm
import LeeYang.Spectral
import LeeYang.Sphere

/-! The Grace-type theorem for spheres of all dimensions. -/

open MvPolynomial Finset Filter Topology Module MeasureTheory

set_option linter.unusedSimpArgs false

namespace LeeYang

variable {m : ℕ}

local notation "PolyS" m => MvPolynomial (Option (Fin (m + 2))) ℂ

/-! ### Means of eigenvectors -/

theorem mean_eig {N l : ℕ} (hl : 0 < l) {Z : PolyS m} (hZ : Z ∈ Eig m N l) : mean m Z = 0 := by
  have h1 := mean_lap Z
  rw [(mem_Eig.1 hZ).2, map_neg, map_smul, neg_eq_zero, smul_eq_mul] at h1
  have h2 : ev m l ≠ 0 := by have := ev_ne (m := m) hl; simpa [ev] using this
  exact (mul_eq_zero.1 h1).resolve_left h2

theorem mean_high {N k : ℕ} {Z : PolyS m} (hZ : Z ∈ High m N k) : mean m Z = 0 := by
  have : High m N k ≤ LinearMap.ker (mean m) :=
    iSup_le fun l Z hZ => LinearMap.mem_ker.2 (mean_eig (by have := l.2.1; omega) hZ)
  exact LinearMap.mem_ker.1 (this hZ)

theorem mean_linP {N : ℕ} (hN : 0 < N) (a : Fin (m + 2) → ℂ) : mean m (linP m N a) = 0 :=
  mean_eig (N := N) (l := 1) one_pos (mem_Eig.2 ⟨linP_homog hN a, lap_linP N a⟩)

/-! ### Decay of the higher eigenvectors -/

theorem emb_inj {N : ℕ} : Function.Injective (emb m N) := by
  intro x y h
  exact (coS m N).injective (Subtype.ext h)

theorem exp_eig {n : ℕ} (L : Co n →L[ℂ] Co n) (z : Co n) (c : ℂ) (h : L z = c • z) (t : ℝ) :
    NormedSpace.exp (t • L) z = Complex.exp (t * c) • z := by
  have h1 : ∀ k : ℕ, ((t • L) ^ k) z = ((t * c) ^ k) • z := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      show (t • L) (((t • L) ^ k) z) = _
      rw [ih, map_smul]
      show _ • (t • L z) = _
      rw [h, ← Complex.coe_smul, smul_smul, smul_smul, pow_succ]; congr 1; ring
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t • L)).mapL
    (ContinuousLinearMap.apply ℂ (Co n) z)
  have h3 : HasSum (fun k : ℕ => ((k.factorial : ℂ)⁻¹ • ((t * c) ^ k)) • z)
      (NormedSpace.exp (t * c : ℂ) • z) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) (t * c : ℂ)).smul_const z
  rw [← Complex.exp_eq_exp_ℂ] at h3
  refine h2.unique (h3.congr_fun ?_)
  intro k
  show (k.factorial : ℂ)⁻¹ • (((t • L) ^ k) z) = _
  rw [h1, smul_smul]; rfl

theorem high_decay {N k : ℕ} (L : Co (dimS m N) →L[ℂ] Co (dimS m N))
    (hL : ∀ w, emb m N (L w) = lap (emb m N w)) {Z : PolyS m} (hZ : Z ∈ High m N k) :
    ∃ z, emb m N z = Z ∧ Tendsto (fun t : ℝ => Complex.exp (t * ev m 1) •
      NormedSpace.exp (t • L) z) atTop (𝓝 0) := by
  induction hZ using Submodule.iSup_induction' with
  | mem l Z hZ =>
    obtain ⟨h1, h2⟩ := mem_Eig.1 hZ
    obtain ⟨z, rfl⟩ := emb_surj h1
    refine ⟨z, rfl, ?_⟩
    have h3 : L z = (-ev m l) • z := emb_inj (by rw [hL, h2, map_smul, neg_smul])
    simp only [exp_eig L z _ h3, smul_smul, ← Complex.exp_add]
    have h4 : ∃ δ : ℝ, 0 < δ ∧ ev m l - ev m 1 = δ := by
      refine ⟨((l : ℝ) - 1) * (l + 1 + m), ?_, ?_⟩
      · have : (2 : ℝ) ≤ l := by exact_mod_cast l.2.1
        have h3 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
        exact mul_pos (by linarith) (by linarith)
      · simp only [ev]; push_cast; ring
    obtain ⟨δ, hδ, h5⟩ := h4
    have h6 : ∀ t : ℝ, Complex.exp (t * ev m 1 + t * -ev m l) = ((Real.exp (-(δ * t)) : ℝ) : ℂ) := by
      intro t
      rw [Complex.ofReal_exp]; congr 1; push_cast; rw [← h5]; ring
    simp only [h6]
    have h7 : Tendsto (fun t : ℝ => Real.exp (-(δ * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
    have h8 := ((Complex.continuous_ofReal.tendsto 0).comp h7).smul_const z
    simpa using h8
  | zero => exact ⟨0, map_zero _, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨zx, h1, h2⟩ := hx
    obtain ⟨zy, h3, h4⟩ := hy
    refine ⟨zx + zy, by rw [map_add, h1, h3], ?_⟩
    simpa only [map_add, smul_add, add_zero] using h2.add h4

/-! ### Zeros of linear functions -/

theorem root_in_disc (c : ℂ) (hc : c.re ≠ 0) : ∃ ζ : ℂ, ‖ζ‖ < 1 ∧ 1 - ζ ^ 2 + 2 * c * ζ = 0 := by
  obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq (c ^ 2 + 1) (n := 2) two_pos
  have h1 : 1 - (c + w) ^ 2 + 2 * c * (c + w) = 0 := by linear_combination -hw
  have h2 : 1 - (c - w) ^ 2 + 2 * c * (c - w) = 0 := by linear_combination -hw
  have h3 : (c + w) * (c - w) = -1 := by linear_combination -hw
  by_cases h4 : ‖c + w‖ < 1
  · exact ⟨_, h4, h1⟩
  by_cases h5 : ‖c - w‖ < 1
  · exact ⟨_, h5, h2⟩
  exfalso
  have h6 : ‖c + w‖ * ‖c - w‖ = 1 := by rw [← norm_mul, h3]; simp
  have h7 : ‖c + w‖ = 1 := by nlinarith [not_lt.1 h4, not_lt.1 h5]
  have h8 : (c + w) * star (c + w) = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, h7]; simp
  have hne : c + w ≠ 0 := by intro h; rw [h] at h3; simp at h3
  have h9 : c - w = -star (c + w) := by
    apply mul_left_cancel₀ hne; rw [h3, mul_neg, h8]
  have h10 : 2 * c = (c + w) - star (c + w) := by rw [← sub_eq_add_neg _ _ |>.symm]; linear_combination h9
  have h11 := congrArg Complex.re h10
  simp at h11
  exact hc h11

theorem eval_linP (N : ℕ) (a : Fin (m + 2) → ℂ) (q : Fin (m + 1) → ℂ) :
    eval (Xq q) (linP m N a) = (1 + ∑ i, q i ^ 2) ^ (N - 1) *
      (a 0 * (1 - ∑ i, q i ^ 2) + ∑ i : Fin (m + 1), a i.succ * (2 * q i)) := by
  rw [linP, map_mul, map_pow, eval_X, Xq_none, map_sum,
    Fin.sum_univ_succ (f := fun j : Fin (m + 2) => eval (Xq q) (C (a j) * X (some j)))]
  simp only [map_mul, eval_C, eval_X, Xq_zero, Xq_succ]

theorem linP_zero (N : ℕ) (a : Fin (m + 2) → ℂ) (h0 : a 0 ≠ 0)
    (h1 : (a (Fin.succ 0) / a 0).re ≠ 0) :
    ∃ q : Fin (m + 1) → ℂ, Ball q ∧ eval (Xq q) (linP m N a) = 0 := by
  obtain ⟨ζ, hζ, hr⟩ := root_in_disc _ h1
  have e1 : ∀ i : Fin (m + 1), (Pi.single 0 ζ : Fin (m + 1) → ℂ) i = if i = 0 then ζ else 0 := by
    intro i; rw [Pi.single_apply]
  refine ⟨Pi.single 0 ζ, ⟨?_, ?_⟩, ?_⟩
  · simp only [e1, ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, if_true, norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hζ two_ne_zero
  · have : ∀ i : Fin (m + 1), ‖(Pi.single 0 ζ : Fin (m + 1) → ℂ) i‖ ^ 2 =
        if i = 0 then ‖ζ‖ ^ 2 else 0 := by intro i; rw [e1]; split_ifs <;> simp
    simp only [this]
    simp only [e1, ite_pow, zero_pow two_ne_zero, sum_ite_eq', mem_univ, if_true, norm_pow]
    have h2 : ‖ζ‖ ^ 2 < 1 := pow_lt_one₀ (norm_nonneg _) hζ two_ne_zero
    nlinarith [sq_nonneg (1 - ‖ζ‖ ^ 2), mul_pos (sub_pos.2 h2) (sub_pos.2 h2)]
  · rw [eval_linP]
    simp only [e1, ite_pow, zero_pow two_ne_zero, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
    have h2 : a 0 * (1 - ζ ^ 2) + a (Fin.succ 0) * (2 * ζ) = 0 := by
      have : a (Fin.succ 0) = (a (Fin.succ 0) / a 0) * a 0 := by field_simp
      rw [this]; linear_combination a 0 * hr
    rw [h2, mul_zero]

/-- Generic coefficients exist arbitrarily close to given ones. -/
theorem generic_lin (a : Fin (m + 2) → ℂ) : ∃ b : ℝ → Fin (m + 2) → ℂ, Tendsto b (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (a + b t) 0 ≠ 0 ∧ ((a + b t) (Fin.succ 0) / (a + b t) 0).re ≠ 0 := by
  classical
  let s : ℝ → ℝ := fun t => if (a (Fin.succ 0) / (a 0 + t)).re = 0 then t else 0
  refine ⟨fun t => Pi.single 0 (t : ℂ) + Pi.single (Fin.succ 0) (s t * (a 0 + t)), ?_, ?_⟩
  · have ht : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      simpa using this
    have hs : Tendsto (fun t : ℝ => (s t : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm (a := fun t : ℝ => ‖(t : ℂ)‖) (fun t => ?_) (by simpa using ht.norm)
      simp only [s]; split_ifs <;> simp
    have h2 : Tendsto (fun t : ℝ => (s t : ℂ) * (a 0 + t)) (𝓝[>] 0) (𝓝 0) := by
      have := hs.mul (ht.const_add (a 0)); simpa using this
    have h3 := ((continuous_single (A := fun _ : Fin (m + 2) => ℂ) 0).tendsto 0).comp ht
    have h4 := ((continuous_single (A := fun _ : Fin (m + 2) => ℂ) (Fin.succ 0)).tendsto 0).comp h2
    simpa using h3.add h4
  · have h1 : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a 0 + t ≠ 0 := by
      by_cases h0 : a 0 = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        rw [h0, zero_add]; exact Complex.ofReal_ne_zero.2 (ne_of_gt ht)
      · have hc : ContinuousAt (fun t : ℝ => a 0 + (t : ℂ)) 0 := by fun_prop
        exact (hc.eventually_ne (by simpa using h0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [h1, self_mem_nhdsWithin] with t ht hpos
    have hne : (Fin.succ 0 : Fin (m + 2)) ≠ 0 := Fin.succ_ne_zero _
    have e0 : (a + (Pi.single 0 (t : ℂ) + Pi.single (Fin.succ 0) (s t * (a 0 + t))) :
        Fin (m + 2) → ℂ) 0 =
        a 0 + t := by simp [Pi.single_apply, hne.symm]
    have e1 : (a + (Pi.single 0 (t : ℂ) + Pi.single (Fin.succ 0) (s t * (a 0 + t))) :
        Fin (m + 2) → ℂ)
        (Fin.succ 0) = a (Fin.succ 0) + s t * (a 0 + t) := by simp [Pi.single_apply]
    rw [e0, e1]
    refine ⟨ht, ?_⟩
    rw [add_div, mul_div_assoc, div_self ht, mul_one, Complex.add_re, Complex.ofReal_re]
    by_cases h2 : (a (Fin.succ 0) / (a 0 + t)).re = 0
    · simp only [s, if_pos h2, h2, zero_add]; exact ne_of_gt hpos
    · simp only [s, if_neg h2, add_zero]; exact h2

/-- **Grace-type theorem.**  If a homogeneous polynomial `P(X₀, X)` has no zero on the closed Lie
ball, then its mean over the real sphere is not zero. -/
theorem grace {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ} (hP : P.IsHomogeneous N)
    (hz : ∀ q : Fin (m + 1) → ℂ, lieNorm q ≤ 1 → eval (Xq q) P ≠ 0) :
    ∫ s : Sph m, eval (onSphere s) P ∂(sigma m) ≠ 0 := by
  rw [← mean_apply]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h2 : P = C (coeff 0 P) := totalDegree_eq_zero_iff_eq_C.1
      ((totalDegree_zero_iff_isHomogeneous _).2 hP)
    have h3 := hz 0 (by simp [lieNorm])
    rw [h2, eval_C] at h3
    rw [h2, mean_apply]; simpa using h3
  intro hmean
  obtain ⟨c, a, k, Z, hZ, hdec⟩ := decomp hN hP
  have hc : c = 0 := by
    rw [hdec, map_add, map_add, map_smul, mean_X0, mean_linP hN, mean_high hZ] at hmean
    simpa using hmean
  rw [hc, zero_smul, zero_add] at hdec
  obtain ⟨L, hL⟩ := exists_op (m := m) (N := N) (lapL m) (fun P hP => by
    rw [lapL_apply]; exact lap_homog hP)
  simp only [lapL_apply] at hL
  obtain ⟨z, hz1, hz2⟩ := high_decay L hL hZ
  -- the coordinates of linear functions
  let B : (Fin (m + 2) → ℂ) →ₗ[ℂ] Co (dimS m N) :=
    { toFun := fun a => (coS m N).symm ⟨linP m N a, (mem_homogeneousSubmodule _ _).2 (linP_homog hN a)⟩
      map_add' := by
        intro a b
        rw [← map_add]; congr 1; apply Subtype.ext
        show linP m N (a + b) = linP m N a + linP m N b
        simp only [linP, Pi.add_apply, C_add, add_mul, sum_add_distrib, mul_add]
      map_smul' := by
        intro c a
        rw [RingHom.id_apply, ← map_smul]; congr 1; apply Subtype.ext
        show linP m N (c • a) = c • linP m N a
        simp only [linP, Pi.smul_apply, smul_eq_mul, C_mul, smul_eq_C_mul, mul_assoc, ← mul_sum]
        ring }
  have hB : ∀ a, emb m N (B a) = linP m N a := by intro a; simp [B, emb]
  have hBc : Continuous B := LinearMap.continuous_of_finiteDimensional B
  have hP' : emb m N (B a + z) = P := by rw [map_add, hB, hz1, ← hdec]
  have h0 : ∀ q, CBall q → eval q (Phi m N (B a + z)) ≠ 0 := fun q hq => by
    rw [Phi_apply, eval_pull, hP']; exact hz q ((lieNorm_le_one_iff q).2 hq)
  obtain ⟨b, hb0, hbgen⟩ := generic_lin a
  have hbt : Tendsto (fun t => B (a + b t) + z) (𝓝[>] 0) (𝓝 (B a + z)) := by
    have h1 := ((hBc.tendsto _).comp (hb0.const_add a)).add_const z
    simpa using h1
  obtain ⟨t₀, hg, hgen0, hgen1⟩ := ((hbt.eventually (open_nonzero _ _ h0)).and hbgen).exists
  set a' := a + b t₀
  set w := B a' + z
  -- the flow of the perturbed polynomial
  have hflow : ∀ t : ℝ, 0 ≤ t → ∀ q, Ball q →
      eval q (Phi m N (NormedSpace.exp (t • L) w)) ≠ 0 := by
    intro t ht q hq
    have := heat_flow (emb_homog w) (fun q hq => by
      have := hg q ((lieNorm_le_one_iff q).1 hq)
      rwa [Phi_apply, eval_pull] at this) t ht q ((lieNorm_lt_one_iff q).2 hq)
    rwa [heat_eq L hL, ← eval_pull] at this
  have hLB : L (B a') = (-ev m 1) • B a' := emb_inj (by
    rw [hL, hB, lap_linP, map_smul, hB, neg_smul])
  have hlim : Tendsto (fun t : ℝ => Complex.exp (t * ev m 1) • NormedSpace.exp (t • L) w) atTop
      (𝓝 (B a')) := by
    have h1 : ∀ t : ℝ, Complex.exp (t * ev m 1) • NormedSpace.exp (t • L) w =
        B a' + Complex.exp (t * ev m 1) • NormedSpace.exp (t • L) z := by
      intro t
      rw [map_add, smul_add, exp_eig L _ _ hLB, smul_smul, ← Complex.exp_add,
        show (t : ℂ) * ev m 1 + t * -ev m 1 = 0 by ring, Complex.exp_zero, one_smul]
    simp only [h1]
    simpa using hz2.const_add (B a')
  obtain ⟨K, hK⟩ := totalDegree_phi_le (Phi m N)
  obtain ⟨q₀, hq₀, hq₀z⟩ := linP_zero N a' hgen0 hgen1
  have hzero := limit_ball (Phi m N) K hK _ _ hlim (by
    filter_upwards [eventually_ge_atTop 0] with t ht q hq
    rw [map_smul, smul_eval]
    exact mul_ne_zero (Complex.exp_ne_zero _) (hflow t ht q hq)) q₀ hq₀
    (by rw [Phi_apply, eval_pull, hB]; exact hq₀z)
  have h4 := congrArg (eval 0) hzero
  rw [Phi_apply, eval_pull, hB, eval_linP, map_zero] at h4
  simp at h4
  exact hgen0 h4

end LeeYang
