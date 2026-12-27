import C01.Row
import C01.Bisect
import C01.Eigen
import C01.Main1
set_option linter.all false

/-! # Theorem 2 -/

open Filter Topology Set MeasureTheory
open scoped unitInterval NNReal

noncomputable section

namespace C01

variable {𝕜 : Type} [RCLike 𝕜]

/-! ### Reflexivity of a product -/

lemma IsReflexiveSpace.prod {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W] [NormedSpace 𝕜 W]
    (hV : IsReflexiveSpace 𝕜 V) (hW : IsReflexiveSpace 𝕜 W) : IsReflexiveSpace 𝕜 (V × W) := by
  intro z
  obtain ⟨v, hv⟩ := hV (z.comp ((ContinuousLinearMap.compL 𝕜 (V × W) V 𝕜).flip (ContinuousLinearMap.fst 𝕜 V W)))
  obtain ⟨w, hw⟩ := hW (z.comp ((ContinuousLinearMap.compL 𝕜 (V × W) W 𝕜).flip (ContinuousLinearMap.snd 𝕜 V W)))
  refine ⟨(v, w), ?_⟩
  ext φ
  have h1 : φ (v, 0) = z ((φ.comp (ContinuousLinearMap.inl 𝕜 V W)).comp (ContinuousLinearMap.fst 𝕜 V W)) :=
    congrArg (fun T => T (φ.comp (ContinuousLinearMap.inl 𝕜 V W))) hv
  have h2 : φ (0, w) = z ((φ.comp (ContinuousLinearMap.inr 𝕜 V W)).comp (ContinuousLinearMap.snd 𝕜 V W)) :=
    congrArg (fun T => T (φ.comp (ContinuousLinearMap.inr 𝕜 V W))) hw
  have h3 : (φ.comp (ContinuousLinearMap.inl 𝕜 V W)).comp (ContinuousLinearMap.fst 𝕜 V W) +
      (φ.comp (ContinuousLinearMap.inr 𝕜 V W)).comp (ContinuousLinearMap.snd 𝕜 V W) = φ := by
    ext q <;> simp <;> exact map_zero φ
  change φ (v, w) = z φ
  rw [← h3, map_add, ← h1, ← h2, h3, ← map_add]; simp

namespace Tower

variable {F : Set I} {y l r : ℕ → I} {o : I} {S : ℕ → ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (H : Tower F y l r o S)
  {P : ℝ≥0 → C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (hP : ∀ h, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t, ‖S k t h - P t h‖ ≤ ε)
include H

/-! ### Eigenvectors -/

lemma limit_eigen (hP : ∀ h, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t, ‖S k t h - P t h‖ ≤ ε) {h : C(I, 𝕜)} (ho : h o = 0)
    (h0 : ∀ t : ℝ≥0, S 0 t h = (Real.exp (-t) : 𝕜) • h) (t : ℝ≥0) : P t h = (Real.exp (-t) : 𝕜) • h := by
  have h1 : ∀ m, ∀ t : ℝ≥0, S m t h = (Real.exp (-t) : 𝕜) • h := fun m => by
    induction m with
    | zero => exact h0
    | succ m ih => exact step_eigen (H.isStage m) (H.gap m) (H.mid m) (by positivity) (H.isStep m) ho ih
  refine (eq_of_forall_norm_le fun ε hε => ?_).symm
  obtain ⟨N, hN⟩ := hP h ε hε
  have := hN N le_rfl t
  rwa [h1] at this

/-- An eigenvector that vanishes on `F` is zero. The equation is used for one time only. -/
lemma eigen_zero (hP : ∀ h, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t, ‖S k t h - P t h‖ ≤ ε) {t : ℝ≥0} (ht : 0 < t) {h : C(I, 𝕜)}
    (hh : P t h = (Real.exp (-t) : 𝕜) • h) (h0 : EqOn h 0 F) : h = 0 := by
  have h1 : ∀ m, EqOn h (0 : C(I, 𝕜)) (stage F y m) := fun m => by
    induction m with
    | zero => rw [stage_zero]; exact h0
    | succ m ih =>
      rw [stage_succ]
      rintro x (rfl | hx)
      · have h2 := H.limit_y hP m t h
        have h3 : ∀ s, S m s h = 0 := fun s => by rw [(H.isStage m).dep s h 0 ih, map_zero]
        have h4 : h o = 0 := ih (H.isStage m).mem
        rw [hh, vv] at h2
        simp only [h3, h4, ContinuousMap.zero_apply, mul_zero, add_zero, intervalIntegral.integral_zero,
          ContinuousMap.smul_apply, smul_eq_mul] at h2
        have h5 : ((Real.exp (-t) - Real.exp (-((1 + 2 ^ (m + 1)) * t)) : ℝ) : 𝕜) * h (y (m + 1)) = 0 := by
          rw [RCLike.ofReal_sub, sub_mul, h2, sub_self]
        have ht' : (0 : ℝ) < t := ht
        have h6 : Real.exp (-t) - Real.exp (-((1 + 2 ^ (m + 1)) * t)) ≠ 0 := by
          rw [sub_ne_zero]; intro h
          have := Real.exp_injective h
          have : (0 : ℝ) < 2 ^ (m + 1) * t := by positivity
          linarith
        exact (mul_eq_zero.1 h5).resolve_left (by exact_mod_cast h6)
      · exact ih hx
  refine eq_of_forall_norm_le fun ε hε => ?_
  obtain ⟨N, hN⟩ := H.tendsto_init h hε
  have := hN N le_rfl
  rwa [(H.isStage N).dep 0 h 0 (h1 N), map_zero, norm_sub_rev] at this

/-! ### The carrier -/

/-- A function that vanishes on `F_m` decays fast. -/
lemma decay (m : ℕ) {f : C(I, 𝕜)} (hf : EqOn f 0 (stage F y m)) (n : ℕ) :
    ∀ t : ℝ≥0, ‖S (m + n) t f‖ ≤ (2 - (1 / 2) ^ n) * Real.exp (-(2 ^ m / 2 * t)) * ‖f‖ := by
  induction n with
  | zero =>
    intro t
    rw [add_zero, (H.isStage m).dep t f 0 hf, map_zero, norm_zero]; positivity
  | succ n ih =>
    have hq : (0 : ℝ) < (1 / 2) ^ n := by positivity
    have hq1 : ((1 / 2 : ℝ)) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hq2 : (2 : ℝ) ^ n * (1 / 2) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hlam : (2 : ℝ) ^ m / 2 = 2 ^ (m + n + 1) * (1 / 2) ^ n / 4 := by
      rw [pow_succ, pow_add]; linear_combination (-(2 : ℝ) ^ m / 2) * hq2
    have hp : (0 : ℝ) < 2 ^ (m + n + 1) := by positivity
    refine step_decay (H.isStage (m + n)) (H.gap _) (H.mid _) hp.le (H.isStep (m + n)) (hf (H.isStage m).mem) ?_ ?_ ?_ ih ?_
    · rw [hlam]; nlinarith
    · rw [pow_succ]; linarith
    · rw [hlam, pow_succ (1 / 2 : ℝ)]
      nlinarith [mul_pos hp (mul_pos hq hq)]
    · rw [pow_succ]; linarith

lemma limit_decay (hP : ∀ h, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t, ‖S k t h - P t h‖ ≤ ε) (m : ℕ) {f : C(I, 𝕜)}
    (hf : EqOn f 0 (stage F y m)) (t : ℝ≥0) : ‖P t f‖ ≤ 2 * Real.exp (-(2 ^ m / 2 * t)) * ‖f‖ := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨N, hN⟩ := hP f ε hε
  have h1 := hN (m + N) (by omega) t
  have h2 := H.decay m hf N t
  have h3 := norm_sub_norm_le (P t f) (S (m + N) t f)
  rw [norm_sub_rev] at h1
  have h4 : (2 - (1 / 2) ^ N) * Real.exp (-(2 ^ m / 2 * t)) * ‖f‖ ≤ 2 * Real.exp (-(2 ^ m / 2 * t)) * ‖f‖ := by
    have : (0 : ℝ) < (1 / 2) ^ N := by positivity
    gcongr; linarith
  linarith

/-- If all rows of the stages are in `ℓ₁(D)`, then all functionals are in `ℓ₁(D)` after a positive time. -/
theorem limit_carrier (hP : ∀ h, ∀ ε : ℝ, 0 < ε → ∃ N, ∀ k ≥ N, ∀ t, ‖S k t h - P t h‖ ≤ ε) {D : Set I} (hD : D.Countable)
    (hrow : ∀ m t, 0 < t → ∀ x, (delta 𝕜 x).comp (S m t) ∈ ell 𝕜 D) {t : ℝ≥0} (ht : 0 < t) (φ : StrongDual 𝕜 C(I, 𝕜)) :
    φ.comp (P t) ∈ ell 𝕜 D := by
  have hM := H.isMarkov hP
  have hs : 0 < t / 2 := by positivity
  have hs' : (0 : ℝ) < (t / 2 : ℝ≥0) := hs
  have hcomp : φ.comp (P t) = (φ.comp (P (t / 2))).comp (P (t / 2)) := by
    rw [ContinuousLinearMap.comp_assoc, ← hM.add, add_halves]
  rw [hcomp]
  refine mem_ell_of_approx fun ε hε => ?_
  -- choose the stage
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖φ‖ * (2 * Real.exp (-(2 ^ m / 2 * (t / 2 : ℝ≥0)))) ≤ ε := by
    have h1 : Tendsto (fun m : ℕ => ‖φ‖ * (2 * Real.exp (-(2 ^ m / 2 * ((t / 2 : ℝ≥0) : ℝ))))) atTop (𝓝 (‖φ‖ * (2 * 0))) := by
      refine (Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_))).const_mul _
      exact ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).atTop_div_const (by norm_num)).atTop_mul_const hs'
    rw [mul_zero, mul_zero] at h1
    exact ((h1.eventually_lt_const hε).exists).imp fun _ h => h.le
  -- the functions that vanish on the stage
  let J : Submodule 𝕜 C(I, 𝕜) :=
    { carrier := {f | EqOn f 0 (stage F y m)}
      add_mem' := fun {f g} hf hg x hx => by
        change f x + g x = 0; rw [show f x = 0 from hf hx, show g x = 0 from hg hx, add_zero]
      zero_mem' := fun x _ => rfl
      smul_mem' := fun c f hf x hx => by change c * f x = 0; rw [show f x = 0 from hf hx, mul_zero] }
  let φ₁ : StrongDual 𝕜 C(I, 𝕜) := φ.comp (P (t / 2))
  obtain ⟨ψ, hψ, hψn⟩ := exists_extension_norm_eq J (φ₁.comp J.subtypeL)
  have hsmall : ‖ψ‖ ≤ ε := by
    rw [hψn]
    refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f => ?_).trans hm
    change ‖φ (P (t / 2) f)‖ ≤ _
    refine (φ.le_opNorm _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (H.limit_decay hP m f.2 _) (norm_nonneg _)
  refine ⟨(φ₁ - ψ).comp (S m (t / 2)), comp_mem_ell hD _ (hrow m _ hs) _, ?_⟩
  have h1 : φ₁.comp (P (t / 2)) - (φ₁ - ψ).comp (S m (t / 2)) = ψ.comp (P (t / 2)) := by
    ext h
    have h2 : P (t / 2) h - S m (t / 2) h ∈ J := fun x hx => by
      change P (t / 2) h x - S m (t / 2) h x = 0
      rw [H.limit_eqOn hP m _ h hx, sub_self]
    have h3 : ψ (P (t / 2) h - S m (t / 2) h) = φ₁ (P (t / 2) h - S m (t / 2) h) := hψ ⟨_, h2⟩
    rw [map_sub, map_sub] at h3
    change φ₁ (P (t / 2) h) - (φ₁ (S m (t / 2) h) - ψ (S m (t / 2) h)) = ψ (P (t / 2) h)
    linear_combination -h3
  rw [h1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) (hM.norm_le _)).trans hsmall)

end Tower

/-! ### The theorem -/

lemma not_finiteDimensional_prod : ¬ FiniteDimensional 𝕜 (E 𝕜 × E 𝕜) := fun h =>
  not_finiteDimensional_E 𝕜 (Module.Finite.of_surjective (LinearMap.fst 𝕜 (E 𝕜) (E 𝕜)) Prod.fst_surjective)

variable (𝕜) in
theorem theorem2 : Theorem2 𝕜 := by
  obtain ⟨ι, y, l, r, hB⟩ := exists_bisection
  let o : Omega := pt .empty trivial
  have ho : IsEmptyCode o := fun i => rfl
  have hfix : ∀ (t : ℝ≥0) (g : C(Omega, 𝕜)), treeOp 𝕜 t g o = g o := fun t g => treeOp_empty t g ho
  obtain ⟨S, H, hS0⟩ := exists_tower (𝕜 := 𝕜) hB isMarkovSemigroup_treeOp hfix
  obtain ⟨P, hP⟩ := H.exists_limit
  let D : Set I := ι '' (Df : Set Omega) ∪ range y
  have hDc : D.Countable := (countable_Df.image _).union (countable_range _)
  have hoD : ι o ∈ D := Or.inl ⟨o, ⟨.empty, trivial, rfl⟩, rfl⟩
  have hrow : ∀ m t, 0 < t → ∀ x, (delta 𝕜 x).comp (S m t) ∈ ell 𝕜 D := fun m => by
    induction m with
    | zero => intro t ht x; rw [hS0]; exact base_carrier hB (fun u hu => Or.inl ⟨u, hu, rfl⟩) t ht x
    | succ m ih => exact step_carrier (H.isStage m) (H.gap m) (H.mid m) (by positivity) (H.isStep m) hDc hoD (Or.inr ⟨_, rfl⟩) ih
  let Ψ : (E 𝕜 × E 𝕜) →L[𝕜] C(I, 𝕜) := ((hB.emb.extOp 𝕜).toContinuousLinearMap.comp (Y 𝕜).subtypeL).comp
    ((YequivE 𝕜).symm : (E 𝕜 × E 𝕜) →L[𝕜] Y 𝕜)
  obtain ⟨c, hc, hb⟩ := exists_lower_bound (YequivE 𝕜).symm
  have hΨ : ∀ q, c * ‖q‖ ≤ ‖Ψ q‖ := fun q => (hb q).trans (le_of_eq ((hB.emb.extOp 𝕜).norm_map _).symm)
  obtain ⟨hcl, ⟨e⟩⟩ := exists_equiv_range Ψ hc hΨ
  have hY := proposition11 𝕜 (treeOp 𝕜) isTreeSemigroup_treeOp
  have hmem : ∀ (t : ℝ≥0), 0 < t → ∀ g : C(Omega, 𝕜), g ∈ Y 𝕜 ↔ treeOp 𝕜 t g = (Real.exp (-t) : 𝕜) • g := fun t ht g => by
    rw [← hY.1 t ht, LinearMap.mem_ker]; exact sub_eq_zero
  have hY0 : ∀ g ∈ Y 𝕜, g o = 0 := fun g hg => by
    have h1 := hfix 1 g
    rw [(hmem 1 one_pos g).1 hg, ContinuousMap.smul_apply, smul_eq_mul] at h1
    have h2 : ((Real.exp (-(1 : ℝ≥0)) - 1 : ℝ) : 𝕜) * g o = 0 := by push_cast at h1 ⊢; linear_combination h1
    refine (mul_eq_zero.1 h2).resolve_left ?_
    have : Real.exp (-((1 : ℝ≥0) : ℝ)) < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 (by simp)
    exact_mod_cast (sub_neg.2 this).ne
  have hBY : ∀ g ∈ Y 𝕜, ∀ t, P t (hB.emb.extOp 𝕜 g) = (Real.exp (-t) : 𝕜) • hB.emb.extOp 𝕜 g := fun g hg t => by
    refine H.limit_eigen hP ((hB.emb.extOp_emb g o).trans (hY0 g hg)) (fun s => ?_) t
    rw [hS0, baseOp_apply, comp_extOp, ← RepS_eq_Y] at *
    rw [Rep.eigen s hg, map_smul]
  refine ⟨P, H.isMarkov hP, D, hDc, Ψ.toLinearMap.range, hcl, fun h => ?_, ?_, fun t ht => ⟨fun φ => ?_, ?_⟩⟩
  · exact not_finiteDimensional_prod (𝕜 := 𝕜) e.symm.toLinearEquiv.finiteDimensional
  · exact (IsReflexiveSpace.prod isReflexive_E isReflexive_E).of_equiv e
  · rw [carriedBy_iff hDc]; exact H.limit_carrier hP hDc hrow ht φ
  · ext h
    have h1 : h ∈ (P t - (Real.exp (-t) : 𝕜) • ContinuousLinearMap.id 𝕜 C(I, 𝕜)).toLinearMap.ker ↔
        P t h = (Real.exp (-t) : 𝕜) • h := by rw [LinearMap.mem_ker]; exact sub_eq_zero
    rw [h1]
    constructor
    · intro hh
      let g : C(Omega, 𝕜) := h.comp ⟨hB.emb, hB.emb.cont⟩
      have hg : g ∈ Y 𝕜 := by
        rw [hmem t ht]
        ext u
        have h2 : P t h (ι u) = treeOp 𝕜 t g u := by
          rw [H.limit_eqOn hP 0 t h (by rw [stage_zero]; exact ⟨u, rfl⟩), hS0, baseOp_apply]
          exact hB.emb.extOp_emb _ u
        rw [← h2, hh]; rfl
      have h3 : h - hB.emb.extOp 𝕜 g = 0 := by
        refine H.eigen_zero hP ht (by rw [map_sub, hh, hBY g hg, smul_sub]) ?_
        rintro _ ⟨u, rfl⟩
        change h (ι u) - hB.emb.extOp 𝕜 g (hB.emb u) = 0
        rw [IEmb.extOp_emb]; exact sub_self _
      exact ⟨YequivE 𝕜 ⟨g, hg⟩, by
        change hB.emb.extOp 𝕜 ((YequivE 𝕜).symm (YequivE 𝕜 ⟨g, hg⟩) : Y 𝕜) = h
        rw [ContinuousLinearEquiv.symm_apply_apply]; exact (sub_eq_zero.1 h3).symm⟩
    · rintro ⟨q, rfl⟩
      exact hBY _ ((YequivE 𝕜).symm q).2 t

end C01
