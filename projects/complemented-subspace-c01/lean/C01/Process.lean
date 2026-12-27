import C01.Mesh
import C01.Semigroup
import C01.Reflexive
set_option linter.all false

/-! # Lemma 12: the process on the interval -/

open Filter Topology Set MeasureTheory
open scoped unitInterval NNReal ComplexOrder

noncomputable section

namespace C01

variable {𝕜 : Type} [RCLike 𝕜]

/-! ### Unital contractions are positive -/

lemma nonneg_of_contraction {K : Type*} [TopologicalSpace K] [CompactSpace K] (φ : C(K, 𝕜) →L[𝕜] 𝕜)
    (h1 : φ 1 = 1) (hn : ∀ f, ‖φ f‖ ≤ ‖f‖) {f : C(K, 𝕜)} (hf : ∀ x, 0 ≤ f x) : 0 ≤ φ f := by
  have hf' : ∀ x, 0 ≤ RCLike.re (f x) ∧ RCLike.im (f x) = 0 := fun x => RCLike.nonneg_iff.1 (hf x)
  have hb : ∀ x, RCLike.re (f x) ≤ ‖f‖ := fun x => (RCLike.re_le_norm _).trans (f.norm_coe_le_norm x)
  have key : ∀ w : 𝕜, φ (f + w • 1) = φ f + w := fun w => by rw [map_add, map_smul, h1, smul_eq_mul, mul_one]
  have hM := norm_nonneg f
  refine RCLike.nonneg_iff.2 ⟨?_, ?_⟩
  · have h2 : ‖f + (-(‖f‖ : 𝕜)) • (1 : C(K, 𝕜))‖ ≤ ‖f‖ := (ContinuousMap.norm_le _ hM).2 fun x => by
      have h3 : (f + (-(‖f‖ : 𝕜)) • (1 : C(K, 𝕜))) x = ((RCLike.re (f x) - ‖f‖ : ℝ) : 𝕜) := by
        have := RCLike.re_add_im (f x)
        rw [(hf' x).2] at this
        rw [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply, ← this]
        simp; ring
      rw [h3, RCLike.norm_ofReal, abs_le]
      constructor <;> linarith [(hf' x).1, hb x]
    have h3 := (hn _).trans h2
    rw [key] at h3
    have h4 := (abs_le.1 ((RCLike.abs_re_le_norm _).trans h3)).1
    simp at h4; linarith
  · by_contra h0
    set j := RCLike.im (RCLike.I : 𝕜) with hj
    set b := RCLike.im (φ f) with hbdef
    have hbj : b * j = b := RCLike.I_im _
    have h2 : ∀ τ : ℝ, (b + τ * j) ^ 2 ≤ ‖f‖ ^ 2 + (τ * j) ^ 2 := fun τ => by
      have h3 : ‖f + ((τ : 𝕜) * RCLike.I) • (1 : C(K, 𝕜))‖ ≤ √(‖f‖ ^ 2 + (τ * j) ^ 2) :=
        (ContinuousMap.norm_le _ (Real.sqrt_nonneg _)).2 fun x => by
          refine Real.le_sqrt_of_sq_le ?_
          rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]
          have e1 : RCLike.re ((f + ((τ : 𝕜) * RCLike.I) • (1 : C(K, 𝕜))) x) = RCLike.re (f x) := by
            simp [RCLike.re_ofReal_mul]
          have e2 : RCLike.im ((f + ((τ : 𝕜) * RCLike.I) • (1 : C(K, 𝕜))) x) = τ * j := by
            simp [RCLike.im_ofReal_mul, (hf' x).2]; exact Or.inl hj.symm
          rw [e1, e2]
          nlinarith [(hf' x).1, hb x]
      have h4 := (hn _).trans h3
      rw [key] at h4
      have h5 := (RCLike.abs_im_le_norm _).trans h4
      have e3 : RCLike.im (φ f + (τ : 𝕜) * RCLike.I) = b + τ * j := by rw [map_add, RCLike.im_ofReal_mul]
      rw [e3] at h5
      have h6 := pow_le_pow_left₀ (abs_nonneg _) h5 2
      rwa [sq_abs, Real.sq_sqrt (by positivity)] at h6
    have h3 := h2 ((‖f‖ ^ 2 + 1) / b)
    have h4 : (‖f‖ ^ 2 + 1) / b * j * b = ‖f‖ ^ 2 + 1 := by
      rw [mul_assoc, mul_comm j b, hbj]; field_simp
    nlinarith [sq_nonneg b]

/-! ### Convergence of the stages -/

/-- The operators of all stages, with their properties. -/
structure Tower (F : Set I) (y l r : ℕ → I) (o : I) (S : ℕ → ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)) : Prop where
  gap : ∀ m, IsGap (stage F y m) (l (m + 1)) (r (m + 1))
  mid : ∀ m, (y (m + 1) : ℝ) = ((l (m + 1) : ℝ) + r (m + 1)) / 2
  filled : ∀ m, Filled (stage F y m)
  mesh : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ a b, IsGap (stage F y n) a b → (b : ℝ) - a < ε
  net : ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ z : I, ∃ p ∈ stage F y n, |(p : ℝ) - z| < ε
  isStage : ∀ m, Stage (stage F y m) o (S m)
  isStep : ∀ m, IsStep (S m) (S (m + 1)) (l (m + 1)) (r (m + 1)) (y (m + 1)) o (2 ^ (m + 1))

namespace Tower

variable {F : Set I} {y l r : ℕ → I} {o : I} {S : ℕ → ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (H : Tower F y l r o S)
include H

/-- Interpolation on the stages approximates each function. -/
lemma tendsto_init (h : C(I, 𝕜)) {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ n ≥ N, ‖S n 0 h - h‖ ≤ ε := by
  obtain ⟨δ, hδ, hu⟩ := Metric.uniformContinuous_iff.1 (CompactSpace.uniformContinuous_of_continuous h.continuous) ε hε
  obtain ⟨N, hN⟩ := H.mesh δ hδ
  refine ⟨N, fun n hn => (ContinuousMap.norm_le _ hε.le).2 fun x => ?_⟩
  rw [ContinuousMap.sub_apply]
  rcases H.filled n x with hx | ⟨a, b, hab, h1, h2⟩
  · rw [(H.isStage n).init h hx, sub_self, norm_zero]; exact hε.le
  have h1' : (a : ℝ) < x := h1
  have h2' : (x : ℝ) < b := h2
  have h3 := hN n hn a b hab
  have h4 := (H.isStage n).aff a b hab 0 h x h1.le h2.le
  rw [(H.isStage n).init h hab.1, (H.isStage n).init h hab.2.1] at h4
  have h5 : (((b : ℝ) - a : ℝ) : 𝕜) * (S n 0 h x - h x) =
      (((b : ℝ) - x : ℝ) : 𝕜) * (h a - h x) + (((x : ℝ) - a : ℝ) : 𝕜) * (h b - h x) := by
    push_cast at h4 ⊢; linear_combination h4
  have h6 : ‖h a - h x‖ ≤ ε := by
    rw [← dist_eq_norm]; exact (hu (by rw [Subtype.dist_eq, Real.dist_eq, abs_of_neg (by linarith)]; linarith)).le
  have h7 : ‖h b - h x‖ ≤ ε := by
    rw [← dist_eq_norm]; exact (hu (by rw [Subtype.dist_eq, Real.dist_eq, abs_of_pos (by linarith)]; linarith)).le
  have h8 : ((b : ℝ) - a) * ‖S n 0 h x - h x‖ ≤ ((b : ℝ) - a) * ε := by
    have h9 := congrArg norm h5
    rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (by linarith)] at h9
    rw [h9]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, RCLike.norm_ofReal, RCLike.norm_ofReal, abs_of_pos (by linarith), abs_of_pos (by linarith)]
    have e1 := mul_le_mul_of_nonneg_left h6 (by linarith : (0 : ℝ) ≤ b - x)
    have e2 := mul_le_mul_of_nonneg_left h7 (by linarith : (0 : ℝ) ≤ x - a)
    linarith
  exact le_of_mul_le_mul_left h8 (by linarith)

omit H in
/-- Averages over a short time have Lipschitz orbits. -/
lemma exists_average {K : Set I} {T : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (hT : Stage K o T) (h : C(I, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : C(I, 𝕜)) (L : ℝ), ‖g - T 0 h‖ ≤ ε ∧ 2 * ‖g‖ ≤ L ∧ T 0 g = g ∧ ∀ t : ℝ≥0, ‖T t g - g‖ ≤ L * t := by
  have hc : Continuous fun s : ℝ => T s.toNNReal h := (hT.cont h).comp continuous_real_toNNReal
  obtain ⟨δ, hδ, hd⟩ := Metric.continuousAt_iff.1 (hc.continuousAt (x := 0)) ε hε
  let η : ℝ := δ / 2
  have hη : 0 < η := by positivity
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun s : ℝ => T s.toNNReal h) volume a b := fun a b => hc.intervalIntegrable a b
  let G : C(I, 𝕜) := ∫ s in (0 : ℝ)..η, T s.toNNReal h
  let g : C(I, 𝕜) := (η⁻¹ : 𝕜) • G
  have hGt : ∀ t : ℝ≥0, T t G = ∫ s in (t : ℝ)..(η + t), T s.toNNReal h := fun t => by
    have h1 := (T t).intervalIntegral_comp_comm (hi 0 η)
    have h2 := intervalIntegral.integral_comp_add_right (a := 0) (b := η) (fun s : ℝ => T s.toNNReal h) t
    rw [zero_add] at h2
    rw [← h2, ← h1]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hη.le] at hs
    beta_reduce
    rw [hT.semi, Real.toNNReal_add hs.1 t.coe_nonneg, Real.toNNReal_coe, add_comm]
  have hsm : ∀ a b : ℝ, ‖∫ s in a..b, T s.toNNReal h‖ ≤ ‖h‖ * |b - a| := fun a b =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun s _ => hT.contr _ _
  have hηn : ‖(η⁻¹ : 𝕜)‖ = η⁻¹ := by rw [norm_inv, RCLike.norm_ofReal, abs_of_pos hη]
  have hlip : ∀ t : ℝ≥0, ‖T t g - g‖ ≤ 2 * ‖h‖ / η * t := fun t => by
    have h1 : T t g - g = (η⁻¹ : 𝕜) • (T t G - G) := by rw [map_smul, smul_sub]
    have h2 : T t G - G = (∫ s in η..(η + t), T s.toNNReal h) - ∫ s in (0 : ℝ)..t, T s.toNNReal h := by
      rw [hGt]
      have e1 := intervalIntegral.integral_add_adjacent_intervals (hi 0 t) (hi t (η + t))
      have e2 := intervalIntegral.integral_add_adjacent_intervals (hi 0 η) (hi η (η + t))
      rw [← e2] at e1
      rw [sub_eq_sub_iff_add_eq_add, add_comm, e1, add_comm]
    rw [h1, norm_smul, hηn, h2]
    have h3 := (norm_sub_le _ _).trans (add_le_add (hsm η (η + t)) (hsm 0 t))
    rw [add_sub_cancel_left, sub_zero, abs_of_nonneg t.coe_nonneg] at h3
    refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  refine ⟨g, max (2 * ‖g‖) (2 * ‖h‖ / η), ?_, le_max_left _ _, ?_, fun t =>
    (hlip t).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) t.coe_nonneg)⟩
  · have h1 : g - T 0 h = (η⁻¹ : 𝕜) • ∫ s in (0 : ℝ)..η, (T s.toNNReal h - T 0 h) := by
      rw [intervalIntegral.integral_sub (hi 0 η) intervalIntegrable_const, smul_sub, intervalIntegral.integral_const, sub_zero]
      congr 1
      rw [RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_smul, inv_mul_cancel₀ (by exact_mod_cast hη.ne'), one_smul]
    have h2 : ‖∫ s in (0 : ℝ)..η, (T s.toNNReal h - T 0 h)‖ ≤ ε * |η - 0| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun s hs => by
        rw [uIoc_of_le hη.le] at hs
        have h3 := hd (x := s) (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]; exact hs.2.trans_lt (half_lt_self hδ))
        rw [dist_eq_norm, Real.toNNReal_zero] at h3; exact h3.le
    rw [h1, norm_smul, hηn]
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    rw [sub_zero, abs_of_pos hη]; field_simp
  · have h1 := hlip 0
    rw [NNReal.coe_zero, mul_zero] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)

lemma nice_step {N : ℕ} {g : C(I, 𝕜)} {L : ℝ} (hL : 2 * ‖g‖ ≤ L) (h0 : S N 0 g = g) (hb : ∀ t : ℝ≥0, ‖S N t g - g‖ ≤ L * t)
    (n : ℕ) : S (N + n) 0 g = g ∧ ∀ t : ℝ≥0, ‖S (N + n) t g - g‖ ≤ L * t := by
  induction n with
  | zero => exact ⟨h0, hb⟩
  | succ n ih =>
    exact step_lipschitz (H.isStage (N + n)) (H.gap (N + n)) (H.mid (N + n)) (by positivity) (H.isStep (N + n)) hL ih.1 ih.2

/-- For functions with a Lipschitz orbit the stages converge geometrically. -/
lemma nice_cauchy {N : ℕ} {g : C(I, 𝕜)} {L : ℝ} (hL : 2 * ‖g‖ ≤ L) (h0 : S N 0 g = g) (hb : ∀ t : ℝ≥0, ‖S N t g - g‖ ≤ L * t)
    {k : ℕ} (hk : N ≤ k) (n : ℕ) (t : ℝ≥0) : ‖S (k + n) t g - S k t g‖ ≤ 2 * L * (1 / 2) ^ k * (1 - (1 / 2) ^ n) := by
  have hL0 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ 2 * ‖g‖).trans hL
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    have h1 := nice_step H hL h0 hb (i + n)
    rw [← add_assoc] at h1
    have h2 := step_change (H.isStage (N + i + n)) (H.gap _) (H.mid _) (by positivity) (H.isStep _) hL h1.2 t
    have h3 : 2 * L / (1 + 2 ^ (N + i + n + 1)) ≤ 2 * L * ((1 / 2) ^ (N + i) * ((1 / 2) ^ n * (1 / 2))) := by
      rw [← pow_succ, ← pow_add, ← add_assoc, one_div, inv_pow, ← div_eq_mul_inv]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h4 := norm_sub_le_norm_sub_add_norm_sub (S (N + i + n + 1) t g) (S (N + i + n) t g) (S (N + i) t g)
    rw [← add_assoc, pow_succ]
    linarith

lemma cauchy (h : C(I, 𝕜)) {ε : ℝ} (hε : 0 < ε) : ∃ N, ∀ k ≥ N, ∀ n (t : ℝ≥0), ‖S (k + n) t h - S k t h‖ ≤ ε := by
  obtain ⟨N, hN⟩ := H.tendsto_init h (show 0 < ε / 8 by positivity)
  obtain ⟨g, L, hg, hL, h0, hb⟩ := exists_average (H.isStage N) h (show 0 < ε / 8 by positivity)
  have hL0 : 0 ≤ L := (by positivity : (0 : ℝ) ≤ 2 * ‖g‖).trans hL
  have hgh : ‖h - g‖ ≤ ε / 4 := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub g (S N 0 h) h
    rw [norm_sub_rev]; linarith [hN N le_rfl]
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 / (2 * L + 1) by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N + j, fun k hk n t => ?_⟩
  have h1 := nice_cauchy H hL h0 hb (by omega : N ≤ k) n t
  have h2 : 2 * L * (1 / 2) ^ k * (1 - (1 / 2) ^ n) ≤ ε / 2 := by
    have h3 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ j := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    have h4 : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have h5 : (0 : ℝ) < (1 / 2) ^ k := by positivity
    have h6 : (2 * L + 1) * (1 / 2) ^ j ≤ ε / 2 := by
      rw [lt_div_iff₀ (by positivity)] at hj; linarith
    calc 2 * L * (1 / 2) ^ k * (1 - (1 / 2) ^ n) ≤ 2 * L * (1 / 2) ^ k * 1 := by gcongr; linarith
      _ ≤ (2 * L + 1) * (1 / 2) ^ j := by
        rw [mul_one]; exact mul_le_mul (by linarith) h3 h5.le (by positivity)
      _ ≤ _ := h6
  have h3 : S (k + n) t h - S k t h = S (k + n) t (h - g) + (S (k + n) t g - S k t g) - S k t (h - g) := by
    simp only [map_sub]; abel
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have h4 := (H.isStage (k + n)).contr t (h - g)
  have h5 := (H.isStage k).contr t (h - g)
  linarith [norm_add_le (S (k + n) t (h - g)) (S (k + n) t g - S k t g)]

/-- The limit process. -/
theorem exists_limit : ∃ P : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜),
    ∀ h, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t, ‖S k t h - P t h‖ ≤ ε := by
  have h1 : ∀ t h, ∃ p, Tendsto (fun k => S k t h) atTop (𝓝 p) := fun t h => by
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
    obtain ⟨N, hN⟩ := H.cauchy h (half_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [dist_eq_norm]; exact (hN N le_rfl n t).trans_lt (half_lt_self hε)
  choose p hp using h1
  let P : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜) := fun t => LinearMap.mkContinuous
    { toFun := p t
      map_add' := fun h g => tendsto_nhds_unique (hp t (h + g)) (by simpa only [map_add] using (hp t h).add (hp t g))
      map_smul' := fun c h => tendsto_nhds_unique (hp t (c • h)) (((hp t h).const_smul c).congr fun k => (map_smul (S k t) c h).symm) } 1
    fun h => by rw [one_mul]; exact le_of_tendsto (hp t h).norm (Eventually.of_forall fun k => (H.isStage k).contr t h)
  refine ⟨P, fun h ε hε => ?_⟩
  obtain ⟨N, hN⟩ := H.cauchy h hε
  refine ⟨N, fun k hk t => ?_⟩
  have h2 : Tendsto (fun n => ‖S k t h - S (k + n) t h‖) atTop (𝓝 ‖S k t h - P t h‖) :=
    (tendsto_const_nhds.sub ((hp t h).comp (tendsto_add_atTop_nat k |>.congr fun n => by rw [add_comm]))).norm
  exact le_of_tendsto h2 (Eventually.of_forall fun n => by rw [norm_sub_rev]; exact hN k hk n t)

end Tower

end C01
