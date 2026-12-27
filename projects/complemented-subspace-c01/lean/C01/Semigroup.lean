import C01.Feller
set_option linter.all false

/-! # Lemma 6: construction of the semigroup -/

open Filter Topology Set
open scoped NNReal ComplexOrder

noncomputable section

namespace C01

open Tree

variable {𝕜 : Type} [RCLike 𝕜]

/-- A continuous function on `Ω` is uniformly close to functions of finitely many words. -/
lemma exists_J (h : C(Omega, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ J0 : Finset ℕ+, ∀ J, J0 ⊆ J → ∀ v : Omega, ‖h v - h (restr J v)‖ ≤ ε := by
  by_contra hc
  push Not at hc
  choose K hK v hv using hc
  set 𝒰 : Ultrafilter (Finset ℕ+) := Ultrafilter.of atTop
  have h𝒰 : (𝒰 : Filter (Finset ℕ+)) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨x, _, hx⟩ := isCompact_univ.ultrafilter_le_nhds (𝒰.map v) (by simp)
  have h1 : Tendsto v 𝒰 (𝓝 x) := hx
  have h2 : Tendsto (fun J0 => restr (K J0) (v J0)) 𝒰 (𝓝 x) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro i
    have h3 : Tendsto (fun J0 => (v J0 : ℕ+ → Letter) i) 𝒰 (𝓝 ((x : ℕ+ → Letter) i)) :=
      (((continuous_apply i).comp continuous_subtype_val).tendsto x).comp h1
    refine h3.congr' ?_
    filter_upwards [h𝒰 (eventually_ge_atTop {i})] with J0 hJ0
    exact (restrictCode_apply (hK J0 (hJ0 (Finset.mem_singleton_self i)))).symm
  have h4 := (((h.continuous.tendsto x).comp h1).sub ((h.continuous.tendsto x).comp h2)).norm
  rw [sub_self, norm_zero] at h4
  obtain ⟨J0, hJ0⟩ := (h4.eventually (gt_mem_nhds hε)).exists
  exact absurd hJ0 (not_lt.2 (hv J0).le)

lemma Gf_sub_Gf_le (h : C(Omega, 𝕜)) {ε : ℝ} {J0 J : Finset ℕ+} (hJ : J0 ⊆ J)
    (hv : ∀ v : Omega, ‖h v - h (restr J0 v)‖ ≤ ε) {t : ℝ} (ht : 0 ≤ t) (u : Omega) :
    ‖Gf J t h u - Gf J0 t h u‖ ≤ ε := by
  have h1 : Gf J0 t h u = expectation t (fun v => onTrees h (v.restrict J0)) (tr J u) := by
    rw [expectation_restrict, Gf]
    refine expectation_congr h (tr_adm _ _) ((tr_adm _ _).restrict _) ?_ t
    rw [code_restrict J0 (tr_adm J u), tr_code, tr_code]
    funext i
    by_cases hi : i ∈ J0
    · rw [restrictCode_apply hi, restrictCode_apply hi, restrictCode_apply (hJ hi)]
    · rw [restrictCode_apply_not hi, restrictCode_apply_not hi]
  rw [h1, Gf, expectation_eq, expectation_eq, ← Chain.semi_sub good (lbdd_onTrees h _)
    (Chain.LBdd.of_le fun v _ => norm_onTrees_le h _) (tr_adm J u)]
  refine Chain.norm_semi_le good (fun v hv' => ?_) (tr_adm J u) ht
  have h2 := hv (pt v hv')
  have h3 : restr J0 (pt v hv') = pt (v.restrict J0) (Admissible.restrict _ hv') :=
    Subtype.ext (code_restrict J0 hv').symm
  rwa [h3, ← onTrees_pt, ← onTrees_pt] at h2

/-- The limit over the finite lists of indices. -/
def Ag (t : ℝ≥0) (h : C(Omega, 𝕜)) (u : Omega) : 𝕜 := limUnder atTop fun J => Gf J t h u

lemma tendsto_Ag (t : ℝ≥0) (h : C(Omega, 𝕜)) (u : Omega) :
    Tendsto (fun J => Gf J t h u) atTop (𝓝 (Ag t h u)) := by
  refine CauchySeq.tendsto_limUnder (Metric.cauchySeq_iff'.2 fun ε hε => ?_)
  obtain ⟨J0, hJ0⟩ := exists_J h (half_pos hε)
  exact ⟨J0, fun J hJ => by
    rw [dist_eq_norm]
    exact (Gf_sub_Gf_le h hJ (hJ0 J0 subset_rfl) t.2 u).trans_lt (half_lt_self hε)⟩

lemma Ag_sub_le (h : C(Omega, 𝕜)) {ε : ℝ} {J0 : Finset ℕ+}
    (hv : ∀ v : Omega, ‖h v - h (restr J0 v)‖ ≤ ε) (t : ℝ≥0) (u : Omega) :
    ‖Ag t h u - Gf J0 t h u‖ ≤ ε :=
  le_of_tendsto ((tendsto_Ag t h u).sub_const _).norm
    ((eventually_ge_atTop J0).mono fun J hJ => Gf_sub_Gf_le h hJ hv t.2 u)

lemma continuous_Ag (h : C(Omega, 𝕜)) : Continuous fun x : ℝ≥0 × Omega => Ag x.1 h x.2 := by
  refine continuous_of_uniform_approx_of_continuous fun U hU => ?_
  obtain ⟨ε, hε, hU'⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨J0, hJ0⟩ := exists_J h (half_pos hε)
  exact ⟨_, continuous_Gf h J0, fun x => hU' (by
    rw [dist_eq_norm]
    exact (Ag_sub_le h (hJ0 J0 subset_rfl) x.1 x.2).trans_lt (half_lt_self hε))⟩

/-- Marginals. -/
lemma Ag_eq_of_depends (h : C(Omega, 𝕜)) (J : Finset ℕ+)
    (hd : ∀ v v' : Omega, (∀ i ∈ J, (v : ℕ+ → Letter) i = (v' : ℕ+ → Letter) i) → h v = h v')
    (t : ℝ≥0) (u : Omega) {w : Tree} (hw : w.Admissible) (hc : w.code = restrictCode J u) :
    Ag t h u = expectation t (onTrees h) w := by
  have h1 : ∀ v : Omega, ‖h v - h (restr J v)‖ ≤ 0 := fun v => by
    rw [hd v (restr J v) fun i hi => (restrictCode_apply hi).symm, sub_self, norm_zero]
  have h2 := Ag_sub_le h h1 t u
  rw [norm_le_zero_iff, sub_eq_zero] at h2
  rw [h2, Gf]
  exact expectation_congr h (tr_adm J u) hw (by rw [tr_code, hc]) _

lemma Ag_pt (t : ℝ≥0) (h : C(Omega, 𝕜)) {u : Tree} (hu : u.Admissible) :
    Ag t h (pt u hu) = expectation t (onTrees h) u := by
  refine tendsto_nhds_unique (tendsto_Ag t h (pt u hu)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop u.finite_support.toFinset] with J hJ
  refine (expectation_congr h (tr_adm J _) hu ?_ t).symm
  rw [tr_code]; funext i
  change restrictCode J u.code i = u.code i
  by_cases hi : i ∈ J
  · rw [restrictCode_apply hi]
  · rw [restrictCode_apply_not hi]
    exact ((code_eq_infty _ _).2 fun h' => hi (hJ (by simpa using h'))).symm

lemma onTrees_add (h g : C(Omega, 𝕜)) : onTrees (h + g) = fun v => onTrees h v + onTrees g v := by
  funext v; simp only [onTrees]; split_ifs <;> simp

lemma onTrees_smul (a : 𝕜) (h : C(Omega, 𝕜)) :
    onTrees (a • h) = fun v => ContinuousLinearMap.mul ℝ 𝕜 a (onTrees h v) := by
  funext v; simp only [onTrees]; split_ifs <;> simp

attribute [irreducible] Ag

lemma continuous_Ag_right (t : ℝ≥0) (h : C(Omega, 𝕜)) : Continuous (Ag t h) := by
  have h1 : Continuous fun u : Omega => ((t, u) : ℝ≥0 × Omega) := Continuous.prodMk_right t
  have h2 := (continuous_Ag h).comp h1
  simpa only [Function.comp_def] using h2

/-- `A_t h` as a continuous function. -/
def Agc (t : ℝ≥0) (h : C(Omega, 𝕜)) : C(Omega, 𝕜) := ⟨Ag t h, continuous_Ag_right t h⟩

lemma Agc_pt (t : ℝ≥0) (h : C(Omega, 𝕜)) {u : Tree} (hu : u.Admissible) :
    Agc t h (pt u hu) = expectation t (onTrees h) u := Ag_pt t h hu

lemma ext_codes {f g : C(Omega, 𝕜)} (h : ∀ u (hu : u.Admissible), f (pt u hu) = g (pt u hu)) : f = g :=
  ContinuousMap.ext fun u => congrFun (eq_of_eq_codes f.continuous g.continuous h) u

lemma Agc_add (t : ℝ≥0) (h g : C(Omega, 𝕜)) : Agc t (h + g) = Agc t h + Agc t g := by
  refine ext_codes fun u hu => ?_
  rw [ContinuousMap.add_apply, Agc_pt, Agc_pt, Agc_pt, onTrees_add]
  exact Chain.semi_add_fun good (lbdd_onTrees h _) (lbdd_onTrees g _) hu _

lemma Agc_smul (t : ℝ≥0) (a : 𝕜) (h : C(Omega, 𝕜)) : Agc t (a • h) = a • Agc t h := by
  refine ext_codes fun u hu => ?_
  rw [ContinuousMap.smul_apply, Agc_pt, Agc_pt, onTrees_smul]
  exact Chain.semi_comp_clm good _ (lbdd_onTrees h _) hu _

lemma norm_Agc_le (t : ℝ≥0) (h : C(Omega, 𝕜)) : ‖Agc t h‖ ≤ ‖h‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  exact fun u => le_of_tendsto (tendsto_Ag t h u).norm (Eventually.of_forall fun J =>
    Chain.norm_semi_le good (fun v _ => norm_onTrees_le h v) (tr_adm J u) t.2)

variable (𝕜) in
/-- The operator `A_t` on `C(Ω)`. -/
def treeOp (t : ℝ≥0) : C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜) :=
  LinearMap.mkContinuous { toFun := Agc t, map_add' := Agc_add t, map_smul' := Agc_smul t } 1
    fun h => by rw [one_mul]; exact norm_Agc_le t h

lemma treeOp_apply (t : ℝ≥0) (h : C(Omega, 𝕜)) (u : Omega) : treeOp 𝕜 t h u = Ag t h u := rfl

lemma treeOp_pt (t : ℝ≥0) (h : C(Omega, 𝕜)) {u : Tree} (hu : u.Admissible) :
    treeOp 𝕜 t h (pt u hu) = expectation t (onTrees h) u := Ag_pt t h hu

lemma isTreeSemigroup_treeOp : IsTreeSemigroup (treeOp 𝕜) := fun t h u hu => by
  rw [onTrees_pt _ hu, treeOp_pt]

/-- Uniqueness of the extension. -/
lemma IsTreeSemigroup.eq {A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜)} (hA : IsTreeSemigroup A) :
    A = treeOp 𝕜 := by
  funext t; ext1 h
  refine ext_codes fun u hu => ?_
  rw [treeOp_pt, ← onTrees_pt, hA t h u hu]

lemma onTrees_one {u : Tree} (hu : u.Admissible) : onTrees (1 : C(Omega, 𝕜)) u = 1 := by
  rw [onTrees_pt _ hu]; rfl

theorem isMarkovSemigroup_treeOp : IsMarkovSemigroup (treeOp 𝕜) where
  zero := by
    ext1 h
    refine ext_codes fun u hu => ?_
    rw [treeOp_pt, NNReal.coe_zero, expectation_eq, Chain.semi_zero, onTrees_pt _ hu]; rfl
  add s t := by
    ext1 h
    refine ext_codes fun u hu => ?_
    rw [ContinuousLinearMap.comp_apply, treeOp_pt, treeOp_pt, NNReal.coe_add, expectation_eq, expectation_eq,
      Chain.semi_add good (fun v _ => norm_onTrees_le h v) hu s.coe_nonneg t.coe_nonneg]
    exact Chain.semi_congr good (fun v hv => by rw [onTrees_pt _ hv, treeOp_pt]; rfl) hu _
  norm_le t := LinearMap.mkContinuous_norm_le _ zero_le_one _
  continuous h := by
    exact ContinuousMap.continuous_of_continuous_uncurry (fun t : ℝ≥0 => Agc t h) (continuous_Ag h)
  unital t := by
    refine ext_codes fun u hu => ?_
    rw [treeOp_pt, expectation_eq, Chain.semi_congr good (h' := fun _ => (1 : 𝕜))
      (fun v hv => onTrees_one hv) hu, Chain.semi_const good _ hu]; rfl
  positive t h hh := by
    have h1 : ∀ v : Omega, 0 ≤ RCLike.re (h v) ∧ RCLike.im (h v) = 0 := fun v => RCLike.nonneg_iff.1 (hh v)
    have hre : ∀ u (hu : u.Admissible), 0 ≤ RCLike.re (treeOp 𝕜 t h (pt u hu)) ∧
        RCLike.im (treeOp 𝕜 t h (pt u hu)) = 0 := by
      intro u hu
      have h2 := Chain.semi_comp_clm good (RCLike.reCLM : 𝕜 →L[ℝ] ℝ) (lbdd_onTrees h _) hu t
      have h3 := Chain.semi_comp_clm good (RCLike.imCLM : 𝕜 →L[ℝ] ℝ) (lbdd_onTrees h _) hu t
      rw [treeOp_pt, expectation_eq]
      constructor
      · rw [← RCLike.reCLM_apply, ← h2]
        refine Chain.semi_nonneg good (Chain.LBdd.of_le (M := ‖(RCLike.reCLM : 𝕜 →L[ℝ] ℝ)‖ * ‖h‖) fun v _ =>
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left (norm_onTrees_le h v) (norm_nonneg _)))
          (fun v hv => ?_) hu t.2
        rw [onTrees_pt _ hv]; exact (h1 _).1
      · rw [← RCLike.imCLM_apply, ← h3, Chain.semi_congr good (h' := fun _ => (0 : ℝ))
          (fun v hv => by rw [onTrees_pt _ hv]; exact (h1 _).2) hu, Chain.semi_const good _ hu]
    intro x
    rw [RCLike.nonneg_iff]
    have hc : IsClosed {x : Omega | 0 ≤ RCLike.re (treeOp 𝕜 t h x) ∧ RCLike.im (treeOp 𝕜 t h x) = 0} :=
      (isClosed_le continuous_const (RCLike.continuous_re.comp (treeOp 𝕜 t h).continuous)).inter
        (isClosed_eq (RCLike.continuous_im.comp (treeOp 𝕜 t h).continuous) continuous_const)
    exact hc.closure_subset_iff.2 (by rintro _ ⟨u, rfl⟩; exact hre u.1 u.2) (dense_codes x)

/-- Lemma 6. -/
theorem lemma6 : Lemma6 𝕜 :=
  ⟨treeOp 𝕜, isTreeSemigroup_treeOp, fun _ h => h.eq, isMarkovSemigroup_treeOp, fun u J =>
    ⟨exists_tree u.2 J, fun _ hw hc t h hd => Ag_eq_of_depends h J hd t u hw hc⟩⟩

end C01
