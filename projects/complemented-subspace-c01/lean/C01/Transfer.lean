import C01.Interp
import C01.Matrix
set_option linter.all false

/-! # Lemma 4: transfer to the interval -/

open Filter Topology Set
open scoped unitInterval NNReal ZeroAtInfty

noncomputable section

namespace C01

/-! ### Embeddings in the interval -/

/-- A compact space with a countable separating clopen family embeds in `[1/3, 2/3]`. -/
lemma exists_interval_embedding {X ι : Type*} [TopologicalSpace X] [CompactSpace X] [Countable ι] (U : ι → Set X)
    (hU : ∀ i, IsClopen (U i)) (hsep : ∀ x y, (∀ i, x ∈ U i ↔ y ∈ U i) → x = y) :
    ∃ f : X → I, Continuous f ∧ Function.Injective f ∧ ∀ x, 0 < f x ∧ f x < 1 := by
  classical
  obtain ⟨g, hg⟩ := exists_surjective_nat (Option ι)
  let V : Option ι → Set X := fun o => o.elim univ U
  have hV : ∀ o, IsClopen (V o) := by rintro (_ | i); exacts [isClopen_univ, hU i]
  let χ : X → ℕ → Bool := fun x n => (V (g n)).boolIndicator x
  have hc : Continuous χ := continuous_pi fun n => (continuous_boolIndicator_iff_isClopen _).2 (hV _)
  have hi : Function.Injective χ := fun x y hxy => hsep x y fun i => by
    obtain ⟨n, hn⟩ := hg (some i)
    have h1 : (V (g n)).boolIndicator x = (V (g n)).boolIndicator y := congrFun hxy n
    rw [hn] at h1
    change x ∈ V (some i) ↔ y ∈ V (some i)
    rw [mem_iff_boolIndicator, mem_iff_boolIndicator, h1]
  let κ : X → ℝ := fun x => (cantorSetHomeomorphNatToBool.symm (χ x) : ℝ)
  have hκ : Continuous κ := continuous_subtype_val.comp (cantorSetHomeomorphNatToBool.symm.continuous.comp hc)
  have hκi : Function.Injective κ := Subtype.val_injective.comp (cantorSetHomeomorphNatToBool.symm.injective.comp hi)
  have hκ01 : ∀ x, 0 ≤ κ x ∧ κ x ≤ 1 := fun x => cantorSet_subset_unitInterval (cantorSetHomeomorphNatToBool.symm (χ x)).2
  have hmem : ∀ x, (1 + κ x) / 3 ∈ Set.Icc (0 : ℝ) 1 := fun x => by
    have h := hκ01 x; exact ⟨by linarith [h.1], by linarith [h.2]⟩
  let f : X → I := fun x => ⟨(1 + κ x) / 3, hmem x⟩
  have hf : Continuous f := Continuous.subtype_mk ((continuous_const.add hκ).div_const 3) hmem
  refine ⟨f, hf, fun x y hxy => hκi ?_, fun x => ?_⟩
  · have h : (1 + κ x) / 3 = (1 + κ y) / 3 := congrArg Subtype.val hxy
    linarith
  · have h := hκ01 x
    constructor
    · rw [← Subtype.coe_lt_coe]; change (0 : ℝ) < (1 + κ x) / 3; linarith [h.1]
    · rw [← Subtype.coe_lt_coe]; change (1 + κ x) / 3 < (1 : ℝ); linarith [h.2]

/-- Add the two endpoints. -/
def addEnds {X : Type*} [TopologicalSpace X] (f : X → I) (hf : Continuous f) (hi : Function.Injective f)
    (h : ∀ x, 0 < f x ∧ f x < 1) : IEmb (X ⊕ Bool) where
  toFun := Sum.elim f fun b => if b then 1 else 0
  cont := continuous_sum_dom.2 ⟨hf, continuous_of_discreteTopology⟩
  inj := by
    rintro (x | a) (y | b) hxy
    · exact congrArg _ (hi hxy)
    · have h1 := h x
      cases b <;> simp at hxy <;> simp [hxy] at h1
    · have h1 := h y
      cases a <;> simp at hxy <;> simp [← hxy] at h1
    · cases a <;> cases b <;> simp at hxy ⊢
  zero := ⟨Sum.inr false, rfl⟩
  one := ⟨Sum.inr true, rfl⟩

/-- A compact metrizable space with a clopen basis has a countable separating clopen family. -/
lemma exists_separating {Ω : Type*} [TopologicalSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    (hb : TopologicalSpace.IsTopologicalBasis {s : Set Ω | IsClopen s}) :
    ∃ U : ℕ → Set Ω, (∀ i, IsClopen (U i)) ∧
      ∀ x y, (∀ i, x ∈ U i ↔ y ∈ U i) → x = y := by
  classical
  have hB := TopologicalSpace.isBasis_countableBasis Ω
  let ι := {q : TopologicalSpace.countableBasis Ω × TopologicalSpace.countableBasis Ω //
    ∃ C : Set Ω, IsClopen C ∧ (q.1 : Set Ω) ⊆ C ∧ (q.2 : Set Ω) ⊆ Cᶜ}
  haveI : Countable (TopologicalSpace.countableBasis Ω) := TopologicalSpace.countable_countableBasis Ω
  obtain ⟨g, hg⟩ := exists_surjective_nat (Option ι)
  refine ⟨fun n => (g n).elim univ fun q => q.2.choose, fun n => ?_, fun x y h' => ?_⟩
  · beta_reduce
    rcases g n with _ | q
    · exact (isClopen_univ : IsClopen (univ : Set Ω))
    · exact q.2.choose_spec.1
  have h : ∀ q : ι, x ∈ q.2.choose ↔ y ∈ q.2.choose := fun q => by
    obtain ⟨n, hn⟩ := hg (some q)
    have := h' n; beta_reduce at this; rw [hn] at this; exact this
  by_contra hxy
  obtain ⟨C, hC, hxC, hCy⟩ := hb.exists_subset_of_mem_open (show x ∈ ({y}ᶜ : Set Ω) from hxy) isOpen_compl_singleton
  have hC : IsClopen C := hC
  have hyC : y ∈ Cᶜ := fun h' => hCy h' rfl
  obtain ⟨U, hU, hxU, hUC⟩ := hB.exists_subset_of_mem_open hxC hC.2
  obtain ⟨V, hV, hyV, hVC⟩ := hB.exists_subset_of_mem_open hyC hC.compl.2
  let q : ι := ⟨(⟨U, hU⟩, ⟨V, hV⟩), C, hC, hUC, hVC⟩
  have h1 : x ∈ q.2.choose := q.2.choose_spec.2.1 hxU
  exact q.2.choose_spec.2.2 hyV ((h q).1 h1)

/-- `(ℤ × Ω) ∪ {∞}` embeds in the open interval. -/
lemma exists_copies {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω] [SecondCountableTopology Ω]
    (hb : TopologicalSpace.IsTopologicalBasis {s : Set Ω | IsClopen s}) :
    ∃ f : OnePoint (ℤ × Ω) → I, Continuous f ∧ Function.Injective f ∧ ∀ x, 0 < f x ∧ f x < 1 := by
  obtain ⟨U, hU, hsep⟩ := exists_separating hb
  let V : ℤ × Option ℕ → Set (ℤ × Ω) := fun q => {q.1} ×ˢ (q.2.elim univ U)
  have hV : ∀ q, IsClopen (V q) ∧ IsCompact (V q) := by
    rintro ⟨j, o⟩
    have h1 : IsClopen (o.elim univ U : Set Ω) := by rcases o with _ | i; exacts [isClopen_univ, hU i]
    exact ⟨(isClopen_discrete {j}).prod h1, isCompact_singleton.prod h1.1.isCompact⟩
  refine exists_interval_embedding (fun q => (fun x : ℤ × Ω => (x : OnePoint (ℤ × Ω))) '' V q)
    (fun q => ⟨((hV q).2.image OnePoint.continuous_coe).isClosed, OnePoint.isOpenEmbedding_coe.isOpenMap _ (hV q).1.2⟩) ?_
  have hcoe : ∀ (w : ℤ × Ω) q, (w : OnePoint (ℤ × Ω)) ∈ (fun x : ℤ × Ω => (x : OnePoint (ℤ × Ω))) '' V q ↔ w ∈ V q :=
    fun w q => by simp [OnePoint.coe_injective.eq_iff]
  have hinf : ∀ q, (OnePoint.infty : OnePoint (ℤ × Ω)) ∉ (fun x : ℤ × Ω => (x : OnePoint (ℤ × Ω))) '' V q :=
    fun q => OnePoint.infty_notMem_image_coe
  intro a b h
  induction a using OnePoint.rec with
  | infty =>
    induction b using OnePoint.rec with
    | infty => rfl
    | coe w => exact absurd ((h (w.1, none)).2 ((hcoe _ _).2 ⟨rfl, trivial⟩)) (hinf _)
  | coe v =>
    induction b using OnePoint.rec with
    | infty => exact absurd ((h (v.1, none)).1 ((hcoe _ _).2 ⟨rfl, trivial⟩)) (hinf _)
    | coe w =>
      simp only [hcoe] at h
      have h1 : w.1 = v.1 := ((h (v.1, none)).1 ⟨rfl, trivial⟩).1
      have h2 : v.2 = w.2 := hsep _ _ fun i => by
        have h3 := h (v.1, some i)
        simp only [V, mem_prod, mem_singleton_iff, h1, true_and] at h3
        exact h3
      rw [Prod.ext h1.symm h2]

/-! ### The two maps -/

section Maps

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]

/-- `h ↦ h_j(u)` as a function on `(ℤ × Ω) ∪ {∞}`, zero at infinity. -/
def glueFun (h : C₀(ℤ, C(Ω, 𝕜))) : C(OnePoint (ℤ × Ω), 𝕜) :=
  OnePoint.continuousMapMk ⟨fun q => h q.1 q.2, by
    refine continuous_prod_of_discrete_left.2 fun j => (h j).continuous⟩ 0 (by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have h1 := (Metric.tendsto_nhds.1 (zero_at_infty h) ε hε)
    rw [cocompact_eq_cofinite, eventually_cofinite] at h1
    rw [eventually_iff, Filter.coclosedCompact_eq_cocompact, Filter.mem_cocompact]
    refine ⟨{j | ¬ dist (h j) 0 < ε} ×ˢ univ, h1.isCompact.prod isCompact_univ, ?_⟩
    rintro ⟨j, u⟩ hj
    have h2 : dist (h j) 0 < ε := by
      by_contra h3; exact hj ⟨h3, trivial⟩
    rw [dist_zero_right] at h2
    change dist (h j u) 0 < ε
    rw [dist_zero_right]
    exact ((h j).norm_coe_le_norm u).trans_lt h2)

lemma glueFun_coe (h : C₀(ℤ, C(Ω, 𝕜))) (j : ℤ) (u : Ω) : glueFun h ((j, u) : ℤ × Ω) = h j u := rfl
lemma glueFun_infty (h : C₀(ℤ, C(Ω, 𝕜))) : glueFun h OnePoint.infty = 0 := rfl

variable (𝕜 Ω) in
/-- Extended by zero at the two endpoints. -/
def glue : C₀(ℤ, C(Ω, 𝕜)) →ₗᵢ[𝕜] C(OnePoint (ℤ × Ω) ⊕ Bool, 𝕜) where
  toFun h := ⟨Sum.elim (glueFun h) fun _ => 0, continuous_sum_dom.2 ⟨(glueFun h).continuous, continuous_const⟩⟩
  map_add' h g := by
    ext x; rcases x with x | b
    · induction x using OnePoint.rec with
      | infty => simp [glueFun_infty]
      | coe q => rfl
    · simp
  map_smul' a h := by
    ext x; rcases x with x | b
    · induction x using OnePoint.rec with
      | infty => simp [glueFun_infty]
      | coe q => rfl
    · simp
  norm_map' h := by
    refine le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).2 fun x => ?_)
      ((BoundedContinuousFunction.norm_le (f := h.toBCF) (norm_nonneg _)).2 fun j => ?_)
    · rcases x with x | b
      · induction x using OnePoint.rec with
        | infty => simp [glueFun_infty]
        | coe q => exact ((h q.1).norm_coe_le_norm q.2).trans (norm_apply_le h q.1)
      · simp
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun u => ?_
      exact ContinuousMap.norm_coe_le_norm (⟨Sum.elim (glueFun h) fun _ => 0, _⟩ : C(OnePoint (ℤ × Ω) ⊕ Bool, 𝕜))
        (Sum.inl ((j, u) : ℤ × Ω))

variable {ι : OnePoint (ℤ × Ω) → I} (hι : Continuous ι)

include hι in
lemma continuous_copy (j : ℤ) : Continuous fun u : Ω => ι ((j, u) : ℤ × Ω) :=
  hι.comp (OnePoint.continuous_coe.comp (by fun_prop))

/-- `(L f)_j(u) = f(ι(j,u)) - f(ι(∞))`. -/
def cutFun (f : C(I, 𝕜)) (j : ℤ) : C(Ω, 𝕜) :=
  ⟨fun u => f (ι ((j, u) : ℤ × Ω)) - f (ι OnePoint.infty), (f.continuous.comp (continuous_copy hι j)).sub continuous_const⟩

lemma cutFun_tendsto (f : C(I, 𝕜)) : Tendsto (cutFun hι f) (cocompact ℤ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 := (OnePoint.continuous_iff _).1 (f.continuous.comp hι) |>.1
  have h2 := Metric.tendsto_nhds.1 h1 (ε / 2) (by positivity)
  rw [eventually_iff, Filter.coclosedCompact_eq_cocompact, Filter.mem_cocompact] at h2
  obtain ⟨S, hS, hS2⟩ := h2
  have h3 : (Prod.fst '' S).Finite := (hS.image continuous_fst).finite_of_discrete
  rw [cocompact_eq_cofinite]
  filter_upwards [h3.compl_mem_cofinite] with j hj
  rw [dist_zero_right]
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (by positivity : (0 : ℝ) ≤ ε / 2)).2 fun u => ?_) (half_lt_self hε)
  have h4 : ((j, u) : ℤ × Ω) ∈ Sᶜ := fun h => hj ⟨_, h, rfl⟩
  have h5 := hS2 h4
  rw [mem_setOf_eq, dist_eq_norm] at h5
  exact h5.le

variable (𝕜) in
/-- The left inverse `L`. -/
def cut : C(I, 𝕜) →L[𝕜] C₀(ℤ, C(Ω, 𝕜)) :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨⟨cutFun hι f, continuous_of_discreteTopology⟩, cutFun_tendsto hι f⟩
      map_add' := fun f g => by ext j u; change (f _ + g _) - (f _ + g _) = (f _ - f _) + (g _ - g _); ring
      map_smul' := fun a f => by ext j u; change a * f _ - a * f _ = a * (f _ - f _); ring } 2
    fun f => by
      refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun j => (ContinuousMap.norm_le _ (by positivity)).2 fun u => ?_
      change ‖f _ - f _‖ ≤ _
      have := (norm_sub_le (f (ι ((j, u) : ℤ × Ω))) (f (ι OnePoint.infty))).trans
        (add_le_add (f.norm_coe_le_norm _) (f.norm_coe_le_norm _))
      linarith

lemma cut_apply (f : C(I, 𝕜)) (j : ℤ) (u : Ω) : cut 𝕜 hι f j u = f (ι ((j, u) : ℤ × Ω)) - f (ι OnePoint.infty) := rfl

end Maps

/-! ### The carrier -/

lemma hasSum_eval {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ψ : ι → StrongDual 𝕜 X}
    {Φ : StrongDual 𝕜 X} (h : HasSum ψ Φ) (f : X) : HasSum (fun i => ψ i f) (Φ f) :=
  h.mapL (ContinuousLinearMap.apply 𝕜 𝕜 f)

lemma summable_dual {𝕜 X ι : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X] {ψ : ι → StrongDual 𝕜 X}
    {g : ι → ℝ} (hg : Summable g) (h : ∀ i, ‖ψ i‖ ≤ g i) : Summable ψ := Summable.of_norm_bounded hg h

lemma tsum_mem_ell {𝕜 K ι : Type*} [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K] {D : Set K}
    {ψ : ι → StrongDual 𝕜 C(K, 𝕜)} (hs : Summable ψ) (h : ∀ i, ψ i ∈ ell 𝕜 D) : ∑' i, ψ i ∈ ell 𝕜 D :=
  (isClosed_ell D).mem_of_tendsto hs.hasSum (Eventually.of_forall fun s => Submodule.sum_mem _ fun k _ => h k)

lemma delta_sub_mem_ell {𝕜 K : Type*} [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K] {D : Set K} {x y : K}
    (hx : x ∈ D) (hy : y ∈ D) : delta 𝕜 x - delta 𝕜 y ∈ ell 𝕜 D := Submodule.sub_mem _ (delta_mem hx) (delta_mem hy)

/-- Composition with an operator whose rows over `D` lie in `ℓ₁(D')`. -/
lemma comp_mem_ell_of_rows {𝕜 K K' : Type*} [RCLike 𝕜] [TopologicalSpace K] [CompactSpace K] [TopologicalSpace K']
    [CompactSpace K'] {D : Set K} {D' : Set K'} (T : C(K', 𝕜) →L[𝕜] C(K, 𝕜))
    (h : ∀ x ∈ D, (delta 𝕜 x).comp T ∈ ell 𝕜 D') {φ : StrongDual 𝕜 C(K, 𝕜)} (hφ : φ ∈ ell 𝕜 D) : φ.comp T ∈ ell 𝕜 D' :=
  map_ell_le (S := ell 𝕜 D') ((ContinuousLinearMap.compL 𝕜 C(K', 𝕜) C(K, 𝕜) 𝕜).flip T) (isClosed_ell D') h hφ

section Carrier

variable {𝕜 : Type*} [RCLike 𝕜] {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [T2Space Ω]
  {A : ℝ≥0 → C(Ω, 𝕜) →L[𝕜] C(Ω, 𝕜)} (hA : IsContractionSemigroup A) {Df : Set Ω}
  (hD : ∀ s : ℝ≥0, 0 < s → ∀ μ : StrongDual 𝕜 C(Ω, 𝕜), μ.comp (A s) ∈ ell 𝕜 Df)
include hD

/-- `T_j^* μ ∈ ℓ₁(D_f)`. -/
lemma cumul_mem_ell {t : ℝ≥0} (ht : 0 < t) (μ : StrongDual 𝕜 C(Ω, 𝕜)) : μ.comp (cumul A hA t) ∈ ell 𝕜 Df := by
  refine Metric.mem_of_closed' (isClosed_ell Df) |>.2 fun ε hε => ?_
  let r : ℝ≥0 := min t (Real.toNNReal (ε / (2 * (‖μ‖ + 1))))
  have hr : 0 < r := lt_min ht (Real.toNNReal_pos.2 (by positivity))
  have hrt : r + (t - r) = t := add_tsub_cancel_of_le (min_le_left _ _)
  refine ⟨(μ.comp (cumul A hA (t - r))).comp (A r), hD r hr _, ?_⟩
  have h1 : μ.comp (cumul A hA t) - (μ.comp (cumul A hA (t - r))).comp (A r) = μ.comp (cumul A hA r) := by
    ext x
    have h2 := cumul_add hA (t - r) r x
    rw [hrt] at h2
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.comp_apply, h2, map_add]
    ring
  rw [dist_eq_norm, h1]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans_lt ?_
  have h3 : (r : ℝ) ≤ ε / (2 * (‖μ‖ + 1)) := by
    have : (r : ℝ) ≤ (Real.toNNReal (ε / (2 * (‖μ‖ + 1))) : ℝ) := by exact_mod_cast min_le_right _ _
    rwa [Real.coe_toNNReal _ (by positivity)] at this
  have h4 : ‖μ‖ * ‖cumul A hA r‖ ≤ ‖μ‖ * (ε / (2 * (‖μ‖ + 1))) :=
    mul_le_mul_of_nonneg_left ((norm_cumul_le hA r).trans h3) (norm_nonneg _)
  refine h4.trans_lt ?_
  rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg μ]

lemma Qm_mem_ell (j k : ℤ) (μ : StrongDual 𝕜 C(Ω, 𝕜)) : μ.comp (Qm hA j k) ∈ ell 𝕜 Df := by
  have h1 : μ.comp (Qm hA j k) = (((√((2 : ℝ) ^ j / (2 : ℝ) ^ k) : ℝ) : 𝕜) * (((2 : ℝ) ^ j)⁻¹ : 𝕜)) •
      (μ.comp (halfOp A k)).comp (cumul A hA ((2 : ℝ≥0) ^ j)) := by
    ext x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply]
    rw [Qm_apply, avg_half_comm, avgOp]
    simp only [ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul, mul_assoc]
  rw [h1]
  exact Submodule.smul_mem _ _ (cumul_mem_ell hA hD (by positivity) _)

variable {ι : OnePoint (ℤ × Ω) → I} (hι : Continuous ι)

/-- The carrier of the paper. -/
def carrierSet (ι : OnePoint (ℤ × Ω) → I) (Df : Set Ω) : Set I :=
  insert (ι OnePoint.infty) ((fun q : ℤ × Ω => ι (q : OnePoint (ℤ × Ω))) '' ((univ : Set ℤ) ×ˢ Df))

omit hD in
lemma inf_mem_carrier (ι : OnePoint (ℤ × Ω) → I) (Df : Set Ω) : ι OnePoint.infty ∈ carrierSet ι Df := mem_insert _ _

omit hD in
lemma copy_mem_carrier (ι : OnePoint (ℤ × Ω) → I) {Df : Set Ω} (k : ℤ) {v : Ω} (hv : v ∈ Df) :
    ι ((k, v) : ℤ × Ω) ∈ carrierSet ι Df := mem_insert_of_mem _ ⟨(k, v), ⟨trivial, hv⟩, rfl⟩

omit hD in
variable (𝕜) in
/-- One coordinate of `L`. -/
def cutAt (k : ℤ) : C(I, 𝕜) →L[𝕜] C(Ω, 𝕜) := LinearMap.mkContinuous
    { toFun := fun f => cut 𝕜 hι f k, map_add' := fun f g => by rw [map_add]; rfl, map_smul' := fun a f => by rw [map_smul]; rfl }
    2 fun f => (norm_apply_le _ k).trans ((cut 𝕜 hι).le_of_opNorm_le (LinearMap.mkContinuous_norm_le _ (by norm_num) _) f)

omit hD in
lemma norm_cutAt_le (k : ℤ) : ‖cutAt 𝕜 hι k‖ ≤ 2 := LinearMap.mkContinuous_norm_le _ (by norm_num) _

/-- One entry of the matrix. -/
def rowFun (j : ℤ) (u : Ω) (k : ℤ) : StrongDual 𝕜 C(I, 𝕜) := ((delta 𝕜 u).comp (Qm hA j k)).comp (cutAt 𝕜 hι k)

omit hD in
lemma norm_rowFun_le (j : ℤ) (u : Ω) (k : ℤ) : ‖rowFun hA hι j u k‖ ≤ wt (j - k) * 2 := by
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul ?_ (norm_cutAt_le hι k) (norm_nonneg _) (wt_nonneg _))
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_delta_le u)).trans ?_
  exact ContinuousLinearMap.opNorm_le_bound _ (wt_nonneg _) (norm_Qm_le hA j k)

omit hD in
lemma delta_cutAt (k : ℤ) (v : Ω) :
    (delta 𝕜 v).comp (cutAt 𝕜 hι k) = delta 𝕜 (ι ((k, v) : ℤ × Ω)) - delta 𝕜 (ι OnePoint.infty) := by ext f; rfl

omit hD in
lemma cutAt_rows (k : ℤ) (v : Ω) (hv : v ∈ Df) : (delta 𝕜 v).comp (cutAt 𝕜 hι k) ∈ ell 𝕜 (carrierSet ι Df) := by
  rw [delta_cutAt]
  exact delta_sub_mem_ell (copy_mem_carrier ι k hv) (inf_mem_carrier ι Df)

lemma rowFun_mem (j : ℤ) (u : Ω) (k : ℤ) : rowFun hA hι j u k ∈ ell 𝕜 (carrierSet ι Df) := by
  have h1 : (delta 𝕜 u).comp (Qm hA j k) ∈ ell 𝕜 Df := Qm_mem_ell hA hD j k (delta 𝕜 u)
  exact comp_mem_ell_of_rows (cutAt 𝕜 hι k) (cutAt_rows hι k) h1

omit hD in
lemma rowFun_hasSum (j : ℤ) (u : Ω) (f : C(I, 𝕜)) :
    HasSum (fun k => rowFun hA hι j u k f) (Qop hA (cut 𝕜 hι f) j u) := by
  have h2 := (matOp_hasSum _ (norm_Qm_le hA) (cut 𝕜 hι f) j).mapL (delta 𝕜 u)
  exact h2

lemma row_mem_carrier (j : ℤ) (u : Ω) :
    ∃ ψ ∈ ell 𝕜 (carrierSet ι Df), ∀ f : C(I, 𝕜), ψ f = Qop hA (cut 𝕜 hι f) j u := by
  have hs : Summable (rowFun hA hι j u) := 
    summable_dual (summable_wt_sub j 2) fun k => norm_rowFun_le hA hι j u k
  refine ⟨∑' k, rowFun hA hι j u k, tsum_mem_ell hs (rowFun_mem hA hD hι j u), fun f => ?_⟩
  have h1 : HasSum (fun k => rowFun hA hι j u k f) ((∑' k, rowFun hA hι j u k) f) := hasSum_eval hs.hasSum f
  have h2 := rowFun_hasSum hA hι j u f
  exact h1.unique h2

end Carrier

universe u

theorem lemma4 (𝕜 : Type) [RCLike 𝕜] : Lemma4.{u} 𝕜 := by
  intro Ω _ _ _ _ hb A hA Df hDf hD Q hQ
  letI := TopologicalSpace.metrizableSpaceMetric Ω
  haveI : SecondCountableTopology Ω := inferInstance
  obtain rfl := (isAverageMatrix_iff hA).1 hQ
  simp only [carriedBy_iff hDf] at hD
  obtain ⟨ι, hι, hinj, h01⟩ := exists_copies hb
  let e : IEmb (OnePoint (ℤ × Ω) ⊕ Bool) := addEnds ι hι hinj h01
  let J₀ : C₀(ℤ, C(Ω, 𝕜)) →ₗᵢ[𝕜] C(I, 𝕜) := (e.extOp 𝕜).comp (glue 𝕜 Ω)
  have hLJ : ∀ h, cut 𝕜 hι (J₀ h) = h := by
    intro h; ext j u
    rw [cut_apply]
    have h1 : J₀ h (ι ((j, u) : ℤ × Ω)) = h j u := e.extOp_emb (glue 𝕜 Ω h) (Sum.inl ((j, u) : ℤ × Ω))
    have h2 : J₀ h (ι OnePoint.infty) = 0 := e.extOp_emb (glue 𝕜 Ω h) (Sum.inl OnePoint.infty)
    rw [h1, h2, sub_zero]
  have hQQ : ∀ h, Qop hA (Qop hA h) = Qop hA h := fun h => congrArg (fun T => T h) (Qop_idem hA)
  let P : C(I, 𝕜) →L[𝕜] C(I, 𝕜) := (J₀.toContinuousLinearMap.comp (Qop hA)).comp (cut 𝕜 hι)
  have hP : ∀ f, P f = J₀ (Qop hA (cut 𝕜 hι f)) := fun _ => rfl
  have hDc : (carrierSet ι Df).Countable :=
    (((countable_univ.prod hDf)).image _).insert _
  refine ⟨J₀.comp (Submodule.subtypeₗᵢ _), P, ?_, ?_, carrierSet ι Df, hDc, fun φ => ?_⟩
  · ext1 f; rw [ContinuousLinearMap.comp_apply, hP (P f), hP f, hLJ, hQQ]
  · ext g; constructor
    · rintro ⟨f, rfl⟩; exact ⟨⟨_, ⟨cut 𝕜 hι f, rfl⟩⟩, rfl⟩
    · rintro ⟨⟨_, ⟨h, rfl⟩⟩, rfl⟩
      refine ⟨J₀ (Qop hA h), ?_⟩
      change P (J₀ (Qop hA h)) = J₀ (Qop hA h)
      rw [hP, hLJ, hQQ]
  · rw [carriedBy_iff hDc]
    refine comp_mem_ell hDc P (fun x => ?_) φ
    have key : ∀ y : OnePoint (ℤ × Ω) ⊕ Bool, ((delta 𝕜 y).comp (glue 𝕜 Ω).toContinuousLinearMap).comp
        ((Qop hA).comp (cut 𝕜 hι)) ∈ ell 𝕜 (carrierSet ι Df) := by
      rintro (y | b)
      · induction y using OnePoint.rec with
        | infty =>
          convert Submodule.zero_mem _ using 1
          ext f; exact glueFun_infty (Qop hA (cut 𝕜 hι f))
        | coe q =>
          obtain ⟨ψ, hψ, h⟩ := row_mem_carrier hA hD hι q.1 q.2
          convert hψ using 1
          ext f; exact (h f).symm
      · convert Submodule.zero_mem _ using 1
        ext f; rfl
    have h1 : (delta 𝕜 x).comp P = ((1 - e.θ x : ℝ) : 𝕜) • ((delta 𝕜 (e.l x)).comp (glue 𝕜 Ω).toContinuousLinearMap).comp
        ((Qop hA).comp (cut 𝕜 hι)) + ((e.θ x : ℝ) : 𝕜) • ((delta 𝕜 (e.r x)).comp (glue 𝕜 Ω).toContinuousLinearMap).comp
        ((Qop hA).comp (cut 𝕜 hι)) := by ext f; rfl
    rw [h1]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (key _)) (Submodule.smul_mem _ _ (key _))

end C01
