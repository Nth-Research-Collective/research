import C01.Integrate
import C01.Branch
import C01.Separate
import C01.Semigroup
set_option linter.all false

/-! # Lemma 7: the adjoint semigroup maps into `ℓ₁(D_f)` -/

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

noncomputable section

namespace C01

/-! ### `D_f` is countable -/

lemma mem_Df_iff (u : Omega) : u ∈ Df ↔ {i | (u : ℕ+ → Letter) i ≠ OnePoint.infty}.Finite := by
  constructor
  · rintro ⟨w, -, hw⟩
    refine w.finite_support.subset fun i hi => ?_
    rw [mem_setOf_eq, ← hw] at hi
    exact (Tree.code_ne_infty _ _).1 hi
  · intro h
    obtain ⟨w, hw, hc⟩ := exists_tree u.2 h.toFinset
    refine ⟨w, hw, hc.trans (funext fun i => ?_)⟩
    by_cases hi : (u : ℕ+ → Letter) i = OnePoint.infty
    · rw [restrictCode_apply_not (by simpa using hi), hi]
    · rw [restrictCode_apply (by simpa using hi)]

instance : Countable Letter := inferInstanceAs (Countable (Option Word))

theorem countable_Df : Df.Countable := by
  classical
  let g : (Σ J : Finset ℕ+, (J → Letter)) → ℕ+ → Letter :=
    fun x i => if h : i ∈ x.1 then x.2 ⟨i, h⟩ else OnePoint.infty
  have h1 : (range g).Countable := countable_range g
  refine (h1.preimage_of_injOn (f := fun u : Omega => (u : ℕ+ → Letter)) Subtype.val_injective.injOn).mono ?_
  intro u hu
  rw [mem_Df_iff] at hu
  refine ⟨⟨hu.toFinset, fun i => (u : ℕ+ → Letter) i⟩, funext fun i => ?_⟩
  by_cases hi : (u : ℕ+ → Letter) i = OnePoint.infty
  · simp [g, hi]
  · simp [g, hi]

/-! ### The transition measures -/

lemma treeOp_nonneg (t : ℝ≥0) {f : C(Omega, ℝ)} (hf : ∀ u, 0 ≤ f u) (u : Omega) : 0 ≤ treeOp ℝ t f u :=
  isMarkovSemigroup_treeOp.positive t f hf u

lemma treeOp_ofReal (𝕜 : Type) [RCLike 𝕜] (t : ℝ≥0) (g : C(Omega, ℝ)) (f : C(Omega, 𝕜)) (h : ∀ u, f u = (g u : 𝕜))
    (u : Omega) : treeOp 𝕜 t f u = (treeOp ℝ t g u : 𝕜) := by
  refine congrFun (eq_of_eq_codes (f := fun u => treeOp 𝕜 t f u) (g := fun u => ((treeOp ℝ t g u : ℝ) : 𝕜))
    (treeOp 𝕜 t f).continuous (RCLike.continuous_ofReal.comp (treeOp ℝ t g).continuous) fun w hw => ?_) u
  simp only [treeOp_pt]
  rw [Tree.expectation_eq, Tree.expectation_eq]
  have h1 := Chain.semi_comp_clm Tree.good (RCLike.ofRealCLM (K := 𝕜)) (h := onTrees g) (lbdd_onTrees g _) hw t
  have h2 : onTrees f = fun y => (RCLike.ofRealCLM (K := 𝕜)) (onTrees g y) := by
    funext y; unfold onTrees; split_ifs <;> simp [h]
  rw [h2, h1]; rfl

instance : MeasurableSpace Omega := borel Omega
instance : BorelSpace Omega := ⟨rfl⟩

/-- A positive functional on `C(K, ℝ)` is the integral against a finite measure. -/
lemma exists_measure_of_nonneg {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K] [MeasurableSpace K]
    [BorelSpace K] (φ : StrongDual ℝ C(K, ℝ)) (hφ : ∀ f : C(K, ℝ), (∀ x, 0 ≤ f x) → 0 ≤ φ f) :
    ∃ μ : Measure K, IsFiniteMeasure μ ∧ ∀ f : C(K, ℝ), φ f = ∫ x, f x ∂μ := by
  let Λ₀ : CompactlySupportedContinuousMap K ℝ →ₗ[ℝ] ℝ :=
    { toFun := fun f => φ f.toContinuousMap
      map_add' := fun f g => by rw [← map_add]; rfl
      map_smul' := fun a f => by rw [RingHom.id_apply, ← map_smul]; rfl }
  let Λ : CompactlySupportedContinuousMap K ℝ →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ Λ₀ fun f hf => hφ _ hf
  refine ⟨RealRMK.rieszMeasure Λ, ⟨isCompact_univ.measure_lt_top⟩, fun f => ?_⟩
  have h1 := RealRMK.integral_rieszMeasure Λ (CompactlySupportedContinuousMap.continuousMapEquiv f)
  exact h1.symm

/-! ### No absent index appears, and long branches die -/

/-- `F_i` as a continuous function. -/
def Fc (i : ℕ+) : C(Omega, ℝ) := ⟨fun u => coordF i u, continuous_coordF i⟩

@[simp] lemma Fc_apply (i : ℕ+) (u : Omega) : Fc i u = coordF i u := rfl

section Transition

variable {t : ℝ≥0} {u : Omega} {m : Measure Omega} [IsFiniteMeasure m]

lemma ae_absent (hm : ∀ f : C(Omega, ℝ), treeOp ℝ t f u = ∫ v, f v ∂m) {i : ℕ+}
    (hi : (u : ℕ+ → Letter) i = OnePoint.infty) : ∀ᵐ v : Omega ∂m, (v : ℕ+ → Letter) i = OnePoint.infty := by
  let f : C(Omega, ℝ) := ⟨fun v => |coordF i v|, (continuous_coordF i).abs⟩
  have hw : (Tree.empty).code = restrictCode {i} u := by
    funext k
    by_cases hk : k = i
    · subst hk; rw [restrictCode_apply (by simp), hi]; rfl
    · rw [restrictCode_apply_not (by simpa using hk)]; rfl
  have h1 : treeOp ℝ t f u = 0 := by
    rw [treeOp_apply, Ag_eq_of_depends f {i} (fun v v' h => by
      have := h i (by simp); simp only [f, ContinuousMap.coe_mk, coordF, this]) t u (w := .empty) trivial hw,
      Tree.expectation_eq, Chain.semi_congr Tree.good (h' := Tree.lin (fun _ k => if k = i then (1 : ℝ) else 0))
        (fun v hv => by rw [onTrees_pt _ hv]; exact Tree.abs_coordF_code i hv) (x := .empty) trivial,
      ← Tree.expectation_eq, Tree.expectation_lin _ (u := .empty) trivial]
    simp [Tree.lin]
  rw [hm] at h1
  have h2 := (integral_eq_zero_iff_of_nonneg (fun v => abs_nonneg _) (integrable_cont f m)).1 h1
  filter_upwards [h2] with v hv
  exact (coordF_eq_zero_iff i v).1 (abs_eq_zero.1 hv)

/-- Some index of `F` is present. -/
def present (F : Finset ℕ+) : Set Omega := {v | ∃ i ∈ F, (v : ℕ+ → Letter) i ≠ OnePoint.infty}

lemma measurableSet_present (F : Finset ℕ+) : MeasurableSet (present F) := by
  have : present F = ⋃ i ∈ F, {v : Omega | coordF i v = 0}ᶜ := by
    ext v; simp [present, coordF_eq_zero_iff]
  rw [this]
  exact F.measurableSet_biUnion fun i _ => (isClosed_eq (continuous_coordF i) continuous_const).measurableSet.compl

lemma measure_present_le (hm : ∀ f : C(Omega, ℝ), treeOp ℝ t f u = ∫ v, f v ∂m) {F : Finset ℕ+} {k : ℕ}
    (hF : ∀ w : Tree, w.Admissible → w.code = restrictCode F u → w.Thin k) :
    m (present F) ≤ ENNReal.ofReal (Tree.rho t ^ k) := by
  classical
  let h : ℕ → C(Omega, ℝ) := fun n =>
    ⟨fun v => min 1 (n * ∑ i ∈ F, |coordF i v|), continuous_const.min
      (continuous_const.mul (continuous_finset_sum _ fun i _ => (continuous_coordF i).abs))⟩
  have hS : ∀ v : Omega, 0 ≤ ∑ i ∈ F, |coordF i v| := fun v => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h01 : ∀ n v, 0 ≤ h n v ∧ h n v ≤ 1 := fun n v =>
    ⟨le_min zero_le_one (mul_nonneg n.cast_nonneg (hS v)), min_le_left _ _⟩
  have h0 : ∀ v ∉ present F, ∀ n, h n v = 0 := by
    intro v hv n
    have : ∑ i ∈ F, |coordF i v| = 0 := Finset.sum_eq_zero fun i hi => by
      rw [abs_eq_zero, coordF_eq_zero_iff]; by_contra h; exact hv ⟨i, hi, h⟩
    simp [h, this]
  -- the bound for the chain
  have h1 : ∀ n, ∫ v, h n v ∂m ≤ Tree.rho t ^ k := by
    intro n
    rw [← hm, treeOp_apply, Ag_eq_of_depends (h n) F (fun v v' hvv => by
      simp only [h, ContinuousMap.coe_mk]
      congr 2; exact Finset.sum_congr rfl fun i hi => by simp only [coordF, hvv i hi]) t u (tr_adm F u) (tr_code F u)]
    refine (Tree.expectation_le_sv (lbdd_onTrees _ _) (fun w hw => ?_) (fun w hw hs => ?_) (tr_adm F u) t.2).trans
      (Tree.sv_le_of_thin t.2 k _ (hF _ (tr_adm F u) (tr_code F u)))
    · rw [onTrees_pt _ hw]; exact (h01 n _).2
    · rw [onTrees_pt _ hw, h0]
      rintro ⟨i, -, hi⟩
      exact (Tree.code_ne_infty w i).1 hi |> fun h => by rw [hs] at h; exact h
  -- the limit
  have h2 : Tendsto (fun n => ∫ v, h n v ∂m) atTop (𝓝 (∫ v, (present F).indicator 1 v ∂m)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun n => (h n).continuous.aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall fun v => ?_) (Eventually.of_forall fun v => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (h01 n v).1]; exact (h01 n v).2
    · by_cases hv : v ∈ present F
      · rw [indicator_of_mem hv]
        have hpos : 0 < ∑ i ∈ F, |coordF i v| := by
          obtain ⟨i, hi, hvi⟩ := hv
          exact Finset.sum_pos' (fun _ _ => abs_nonneg _) ⟨i, hi, abs_pos.2 ((coordF_eq_zero_iff i v).not.2 hvi)⟩
        refine tendsto_const_nhds.congr' ?_
        have h3 : ∀ᶠ n : ℕ in atTop, 1 ≤ (n : ℝ) * ∑ i ∈ F, |coordF i v| :=
          (tendsto_natCast_atTop_atTop.atTop_mul_const hpos).eventually_ge_atTop 1
        filter_upwards [h3] with n hn
        simp [h, hn]
      · rw [indicator_of_notMem hv]
        exact tendsto_const_nhds.congr fun n => (h0 v hv n).symm
  have h4 := le_of_tendsto h2 (Eventually.of_forall h1)
  rw [integral_indicator_one (measurableSet_present F)] at h4
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal h4

/-- The transition measure is carried by the finite codes. -/
theorem measure_compl_Df (ht : 0 < t) (hm : ∀ f : C(Omega, ℝ), treeOp ℝ t f u = ∫ v, f v ∂m) : m (Dfᶜ : Set Omega) = 0 := by
  classical
  by_cases hfin : {i | (u : ℕ+ → Letter) i ≠ OnePoint.infty}.Finite
  · have h1 : ∀ᵐ v : Omega ∂m, ∀ i, (u : ℕ+ → Letter) i = OnePoint.infty → (v : ℕ+ → Letter) i = OnePoint.infty :=
      ae_all_iff.2 fun i => by
        by_cases hi : (u : ℕ+ → Letter) i = OnePoint.infty
        · filter_upwards [ae_absent hm hi] with v hv _ using hv
        · exact Eventually.of_forall fun v h => absurd h hi
    have h2 : ∀ᵐ v : Omega ∂m, v ∈ Df := by
      filter_upwards [h1] with v hv
      exact (mem_Df_iff v).2 (hfin.subset fun i hi h => hi (hv i h))
    exact h2
  · have key : ∀ k : ℕ, m (Dfᶜ : Set Omega) ≤ ENNReal.ofReal (Tree.rho t ^ k) := by
      intro k
      obtain ⟨π, N, hπ, hN⟩ := exists_prefix u.2 hfin k
      let F : ℕ → Finset ℕ+ := fun M => Finset.Ioc N (N + M.succPNat)
      have hF : Monotone F := fun a b hab => Finset.Ioc_subset_Ioc_right (by
        gcongr)
      have hsub : (Dfᶜ : Set Omega) ⊆ ⋃ M, present (F M) := by
        intro v hv
        rw [mem_compl_iff, mem_Df_iff] at hv
        obtain ⟨i, hi, hiN⟩ := (show Set.Infinite _ from hv).exists_gt N
        refine mem_iUnion.2 ⟨i, i, Finset.mem_Ioc.2 ⟨hiN, ?_⟩, hi⟩
        rw [← PNat.coe_le_coe]; simp; omega
      refine (measure_mono hsub).trans ?_
      have hmono : Monotone fun M => present (F M) := fun a b hab v ⟨i, hi, h⟩ => ⟨i, hF hab hi, h⟩
      refine le_of_tendsto (tendsto_measure_iUnion_atTop hmono) (Eventually.of_forall fun M => ?_)
      refine measure_present_le hm fun w hw hc => ?_
      rw [← hπ]
      refine Tree.thin_of_prefix π w hw fun i w' hi => ?_
      rw [hc] at hi
      by_cases hiF : i ∈ F M
      · rw [restrictCode_apply hiF] at hi
        exact hN i (Finset.mem_Ioc.1 hiF).1 w' hi
      · rw [restrictCode_apply_not hiF] at hi
        exact absurd hi (OnePoint.infty_ne_coe _)
    have h1 : Tendsto (fun k : ℕ => ENNReal.ofReal (Tree.rho t ^ k)) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one (Tree.rho_pos t).le
        (Tree.rho_lt_one (NNReal.coe_pos.2 ht)))
      simpa using this
    exact le_antisymm (ge_of_tendsto h1 (Eventually.of_forall key)) (zero_le)

end Transition

/-! ### The general statement -/

variable {𝕜 : Type} [RCLike 𝕜]

lemma row_mem_ell {t : ℝ≥0} (ht : 0 < t) (u : Omega) : (delta 𝕜 u).comp (treeOp 𝕜 t) ∈ ell 𝕜 Df := by
  obtain ⟨m, hfin, hm⟩ := exists_measure_of_nonneg ((delta ℝ u).comp (treeOp ℝ t))
    fun f hf => treeOp_nonneg t hf u
  have h0 := measure_compl_Df ht hm
  have h1 : ∀ f : C(Omega, 𝕜), ((delta 𝕜 u).comp (treeOp 𝕜 t)) f = ∫ v, f v * 1 ∂m := by
    intro f
    let a : C(Omega, ℝ) := ⟨fun v => RCLike.re (f v), RCLike.continuous_re.comp f.continuous⟩
    let b : C(Omega, ℝ) := ⟨fun v => RCLike.im (f v), RCLike.continuous_im.comp f.continuous⟩
    let a' : C(Omega, 𝕜) := ⟨fun v => (a v : 𝕜), RCLike.continuous_ofReal.comp a.continuous⟩
    let b' : C(Omega, 𝕜) := ⟨fun v => (b v : 𝕜), RCLike.continuous_ofReal.comp b.continuous⟩
    have hf : f = a' + (RCLike.I : 𝕜) • b' := by
      ext v; simp only [a', b', a, b, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.coe_mk, smul_eq_mul]
      rw [mul_comm]; exact (RCLike.re_add_im (f v)).symm
    have h2 : treeOp 𝕜 t f u = (∫ v, a v ∂m : ℝ) + RCLike.I * ((∫ v, b v ∂m : ℝ) : 𝕜) := by
      conv_lhs => rw [hf]
      rw [map_add, map_smul, ContinuousMap.add_apply, ContinuousMap.smul_apply,
        treeOp_ofReal 𝕜 t a a' fun _ => rfl, treeOp_ofReal 𝕜 t b b' fun _ => rfl, smul_eq_mul]
      rw [← hm a, ← hm b]; rfl
    simp only [mul_one]
    change treeOp 𝕜 t f u = _
    rw [h2, ← integral_re_add_im (integrable_cont f m), mul_comm]
    rfl
  have h2 := represents_withDensityᵥ (integrable_const (1 : 𝕜)) h1
  refine mem_ell_of_carriedBy' countable_Df h2 ?_
  rw [Measure.variation_withDensityᵥ (integrable_const (1 : 𝕜))]
  exact withDensity_absolutelyContinuous _ _ h0

/-- Lemma 7. -/
theorem lemma7 : Lemma7 𝕜 :=
  ⟨countable_Df, fun A hA t ht μ => by
    rw [hA.eq, carriedBy_iff countable_Df]
    exact comp_mem_ell countable_Df _ (fun u => row_mem_ell ht u) μ⟩

end C01
