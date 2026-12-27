import C01.Carry
import C01.Blocks
set_option linter.all false

/-! # Proposition 8: the coordinate functions form a shrinking and boundedly complete basis -/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace C01

variable {𝕜 : Type} [RCLike 𝕜]

/-! ### The coordinate functions and the truncations -/

variable (𝕜) in
/-- `F_i` in `C(Ω, 𝕜)`. -/
def Fk (i : ℕ+) : C(Omega, 𝕜) := ⟨fun u => (coordF i u : 𝕜), RCLike.continuous_ofReal.comp (continuous_coordF i)⟩

@[simp] lemma Fk_apply (i : ℕ+) (u : Omega) : Fk 𝕜 i u = (coordF i u : 𝕜) := rfl

variable (𝕜) in
lemma E_eq : E 𝕜 = (Submodule.span 𝕜 (range (Fk 𝕜))).topologicalClosure := by
  rw [E]; congr 2; ext h
  exact ⟨fun ⟨i, hi⟩ => ⟨i, ContinuousMap.ext fun u => (hi u).symm⟩, fun ⟨i, hi⟩ => ⟨i, fun u => by rw [← hi]; rfl⟩⟩

lemma Fk_mem (i : ℕ+) : Fk 𝕜 i ∈ E 𝕜 := by
  rw [E_eq]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)

variable (𝕜) in
lemma isClosed_E : IsClosed (E 𝕜 : Set C(Omega, 𝕜)) := Submodule.isClosed_topologicalClosure _

instance : CompleteSpace (E 𝕜) := (isClosed_E 𝕜).completeSpace_coe

/-- To check that a closed subspace contains `E`, check the coordinate functions. -/
lemma E_le {S : Submodule 𝕜 C(Omega, 𝕜)} (hS : IsClosed (S : Set C(Omega, 𝕜))) (h : ∀ i, Fk 𝕜 i ∈ S) : E 𝕜 ≤ S := by
  rw [E_eq]
  refine Submodule.topologicalClosure_minimal _ ?_ hS
  rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact h i

/-- Two operators that agree on the coordinate functions agree on `E`. -/
lemma eqOn_E {W : Type*} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {S T : C(Omega, 𝕜) →L[𝕜] W}
    (h : ∀ i, S (Fk 𝕜 i) = T (Fk 𝕜 i)) {x : C(Omega, 𝕜)} (hx : x ∈ E 𝕜) : S x = T x :=
  E_le (S := LinearMap.eqLocus S.toLinearMap T.toLinearMap) (isClosed_eq S.continuous T.continuous) h hx

variable (𝕜) in
/-- Composition with a continuous map of compact spaces. -/
def compOp {K K' : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace K'] [CompactSpace K'] (ψ : C(K', K)) :
    C(K, 𝕜) →L[𝕜] C(K', 𝕜) :=
  LinearMap.mkContinuous { toFun := fun f => f.comp ψ, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } 1
    fun f => by
      rw [one_mul]; exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun u => f.norm_coe_le_norm _

variable (𝕜) in
/-- Deletion of the coordinates outside `J`. -/
def trunc (J : Finset ℕ+) : C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜) := compOp 𝕜 ⟨restr J, continuous_restr J⟩

lemma trunc_apply (J : Finset ℕ+) (h : C(Omega, 𝕜)) (u : Omega) : trunc 𝕜 J h u = h (restr J u) := rfl

lemma norm_trunc_le (J : Finset ℕ+) (h : C(Omega, 𝕜)) : ‖trunc 𝕜 J h‖ ≤ ‖h‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun u => h.norm_coe_le_norm (restr J u)

lemma coordF_restr (J : Finset ℕ+) (i : ℕ+) (u : Omega) : coordF i (restr J u) = if i ∈ J then coordF i u else 0 := by
  change coordF i (restrictCode J u) = _
  split_ifs with h
  · simp only [coordF, restrictCode_apply h]
  · simp [coordF, restrictCode_apply_not h]

lemma trunc_Fk (J : Finset ℕ+) (i : ℕ+) : trunc 𝕜 J (Fk 𝕜 i) = if i ∈ J then Fk 𝕜 i else 0 := by
  ext u; rw [trunc_apply, Fk_apply, coordF_restr]; split_ifs <;> simp

/-- The code of the leaf `e_i^*`. -/
def leafPt (i : ℕ+) : Omega := pt (.leaf true i) trivial

lemma coordF_leaf (i k : ℕ+) : coordF k (leafPt i) = if i = k then 1 else 0 := by
  change coordF k (Tree.leaf true i).code = _
  rw [Tree.coordF_code k (u := .leaf true i) trivial]; simp [Tree.lin]

lemma norm_Fk (i : ℕ+) : ‖Fk 𝕜 i‖ = 1 := by
  refine le_antisymm ((ContinuousMap.norm_le _ zero_le_one).2 fun u => ?_) ?_
  · rw [Fk_apply, RCLike.norm_ofReal]; exact Tree.abs_coordF_le_one i u
  · have := (Fk 𝕜 i).norm_coe_le_norm (leafPt i)
    simpa [coordF_leaf] using this

/-- On `E` the truncation is the partial sum. -/
lemma trunc_eq_sum (J : Finset ℕ+) {h : C(Omega, 𝕜)} (hh : h ∈ E 𝕜) :
    trunc 𝕜 J h = ∑ i ∈ J, h (leafPt i) • Fk 𝕜 i := by
  have := eqOn_E (S := trunc 𝕜 J) (T := ∑ i ∈ J, (delta 𝕜 (leafPt i)).smulRight (Fk 𝕜 i)) (fun k => ?_) hh
  · simpa using this
  · rw [trunc_Fk]
    simp [coordF_leaf]

lemma trunc_mem (J : Finset ℕ+) {h : C(Omega, 𝕜)} (hh : h ∈ E 𝕜) : trunc 𝕜 J h ∈ E 𝕜 := by
  rw [trunc_eq_sum J hh]; exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Fk_mem i)

/-- For contractions the set of points of convergence to the identity is closed. -/
lemma isClosed_conv {X ι : Type*} [PseudoMetricSpace X] {l : Filter ι} {T : ι → X → X}
    (hT : ∀ i x y, dist (T i x) (T i y) ≤ dist x y) : IsClosed {x | Tendsto (fun i => T i x) l (𝓝 x)} := by
  refine isClosed_of_closure_subset fun h hh => ?_
  rw [mem_setOf_eq, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨g, hg, hgh⟩ := Metric.mem_closure_iff.1 hh (ε / 3) (by positivity)
  filter_upwards [Metric.tendsto_nhds.1 hg (ε / 3) (by positivity)] with J hJ
  have h1 := hT J h g
  have h2 := dist_triangle4 (T J h) (T J g) g h
  rw [dist_comm g h] at h2
  linarith

/-- The truncations converge to the identity on `E`. -/
lemma tendsto_trunc {h : C(Omega, 𝕜)} (hh : h ∈ E 𝕜) : Tendsto (fun J => trunc 𝕜 J h) atTop (𝓝 h) := by
  let S : Submodule 𝕜 C(Omega, 𝕜) :=
    { carrier := {h | Tendsto (fun J => trunc 𝕜 J h) atTop (𝓝 h)}
      add_mem' := fun {a b} ha hb => by simpa using ha.add hb
      zero_mem' := by simp
      smul_mem' := fun c a ha => by simpa using ha.const_smul c }
  refine E_le (S := S) ?_ (fun i => ?_) hh
  · exact isClosed_conv (T := fun J h => trunc 𝕜 J h) fun J h g => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]; exact norm_trunc_le J _
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop {i}] with J hJ
    rw [trunc_Fk, if_pos (Finset.singleton_subset_iff.1 hJ)]

variable (𝕜) in
/-- The basis of `E`. -/
def Ebasis : UnconditionalSchauderBasis ℕ+ 𝕜 (E 𝕜) where
  basis i := ⟨Fk 𝕜 i, Fk_mem i⟩
  coord i := (delta 𝕜 (leafPt i)).comp (E 𝕜).subtypeL
  ortho i j := by simp [coordF_leaf, Pi.single_apply]
  expansion x := by
    have h1 : Tendsto (fun J => trunc 𝕜 J (x : C(Omega, 𝕜))) atTop (𝓝 x) := tendsto_trunc x.2
    change Tendsto _ _ _
    rw [SummationFilter.unconditional_filter, tendsto_subtype_rng]
    refine h1.congr fun J => ?_
    rw [trunc_eq_sum J x.2]; simp

lemma Ebasis_coe (i : ℕ+) : ((Ebasis 𝕜 i : E 𝕜) : C(Omega, 𝕜)) = Fk 𝕜 i := rfl

/-! ### The norm -/

lemma norm_sum_Fk (x : ℕ+ →₀ ℝ) : ‖x.sum fun i a => a • Fk ℝ i‖ = treeNorm x := by
  have h1 : ∀ v : Omega, (x.sum fun i a => a • Fk ℝ i) v = x.sum fun i a => a * coordF i v := by
    intro v; simp [Finsupp.sum]
  haveI : Nonempty {u : Tree // u.Admissible} := ⟨⟨.empty, trivial⟩⟩
  refine le_antisymm ((ContinuousMap.norm_le _ ?_).2 fun v => ?_) (ciSup_le fun u => ?_)
  · exact (abs_nonneg _).trans (Tree.abs_eval_le_norm x (u := .empty) trivial)
  · have hc : IsClosed {v : Omega | ‖(x.sum fun i a => a • Fk ℝ i) v‖ ≤ treeNorm x} :=
      isClosed_le (x.sum fun i a => a • Fk ℝ i).continuous.norm continuous_const
    refine hc.closure_subset_iff.2 ?_ (dense_codes v)
    rintro _ ⟨u, rfl⟩
    rw [mem_setOf_eq, h1]
    exact (le_of_eq (by rw [Tree.eval_eq_sum x u.2]; rfl)).trans (Tree.abs_eval_le_norm x u.2)
  · refine le_trans (le_of_eq ?_) ((x.sum fun i a => a • Fk ℝ i).norm_coe_le_norm (pt u.1 u.2))
    rw [h1, Tree.eval_eq_sum x u.2]; rfl

theorem coordinateNorm : CoordinateNorm := ⟨Fk ℝ, fun _ _ => rfl, norm_sum_Fk⟩

lemma treeNorm_mono {x y : ℕ+ →₀ ℝ} (h : ∀ i, |x i| ≤ |y i|) : treeNorm x ≤ treeNorm y := by
  haveI : Nonempty {u : Tree // u.Admissible} := ⟨⟨.empty, trivial⟩⟩
  refine ciSup_le fun u => (Tree.abs_eval_le_val x u.2).trans (le_trans ?_ (Tree.val_le_norm y u.2))
  obtain ⟨u, hu⟩ := u
  induction u with
  | empty => exact le_rfl
  | leaf s i => exact h i
  | node p n c ih =>
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => ih j (hu.2.2.1 j)) (slotWeight_nonneg p n)

/-! ### Bounded completeness -/

/-- The partial sums. -/
def psum (a : ℕ+ → 𝕜) (n : ℕ+) : C(Omega, 𝕜) := ∑ i ∈ Finset.Iic n, a i • Fk 𝕜 i

lemma psum_real_cauchy {a : ℕ+ → ℝ} {M : ℝ} (hM : ∀ n, ‖psum a n‖ ≤ M) : CauchySeq (psum a) := by
  classical
  by_contra hC
  rw [Metric.cauchySeq_iff'] at hC
  push Not at hC
  obtain ⟨δ, hδ, hC⟩ := hC
  choose f hf hfd using hC
  -- successive intervals
  let m : ℕ → ℕ+ := fun k => Nat.rec 1 (fun _ q => f q) k
  have hm : ∀ k, m (k + 1) = f (m k) := fun _ => rfl
  have hle : ∀ k, m k ≤ m (k + 1) := fun k => hf (m k)
  let ind : Finset ℕ+ → ℕ+ →₀ ℝ := fun J => Finsupp.onFinset J (fun i => if i ∈ J then a i else 0) fun i hi => by
    by_contra h; simp [h] at hi
  have hind : ∀ J i, ind J i = if i ∈ J then a i else 0 := fun _ _ => rfl
  have hindsum : ∀ J, (ind J).sum (fun i a => a • Fk ℝ i) = ∑ i ∈ J, a i • Fk ℝ i := fun J => by
    rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (by simp)]
    exact Finset.sum_congr rfl fun i hi => by rw [hind, if_pos hi]
  let v : ℕ → ℕ+ →₀ ℝ := fun k => ind (Finset.Ioc (m k) (m (k + 1)))
  have hv : ∀ k, δ ≤ treeNorm (v k) := by
    intro k
    rw [← norm_sum_Fk, hindsum]
    refine (hfd (m k)).trans (le_of_eq ?_)
    rw [dist_eq_norm]
    congr 1
    rw [← hm, psum, psum, sub_eq_iff_eq_add, ← Finset.sum_union]
    · congr 1; ext i; simp only [Finset.mem_union, Finset.mem_Ioc, Finset.mem_Iic]
      have := hle k
      constructor
      · intro h; rcases le_or_gt i (m k) with h1 | h1
        · exact Or.inr h1
        · exact Or.inl ⟨h1, h⟩
      · rintro (h | h)
        · exact h.2
        · exact h.trans this
    · rw [Finset.disjoint_left]; intro i hi hi'
      exact absurd (Finset.mem_Iic.1 hi') (not_le.2 (Finset.mem_Ioc.1 hi).1)
  have hsmul : ∀ (c : ℝ) (x : ℕ+ →₀ ℝ), treeNorm (c • x) = |c| * treeNorm x := by
    intro c x
    rw [← norm_sum_Fk, ← norm_sum_Fk, ← Real.norm_eq_abs, ← norm_smul]
    congr 1
    rw [Finsupp.sum_smul_index' (by simp), Finsupp.smul_sum]
    exact Finsupp.sum_congr fun i _ => by rw [smul_assoc]
  let x : ℕ → ℕ+ →₀ ℝ := fun k => (treeNorm (v k))⁻¹ • v k
  have hx1 : ∀ k, treeNorm (x k) = 1 := fun k => by
    have := hδ.trans_le (hv k)
    rw [hsmul, abs_of_pos (inv_pos.2 this), inv_mul_cancel₀ this.ne']
  have hsupp : ∀ k, ∀ i ∈ (x k).support, m k < i ∧ i ≤ m (k + 1) := by
    intro k i hi
    have h1 : v k i ≠ 0 := fun h => by simp [x, h] at hi
    rw [hind] at h1
    by_contra h; exact h1 (if_neg (by simpa using h))
  obtain ⟨S, hS⟩ := lemma5 x hx1 (fun k i hi i' hi' => (hsupp k i hi).2.trans_lt (hsupp (k + 1) i' hi').1) (M / δ)
  -- a subsum is a coordinate multiplier of a partial sum
  obtain ⟨N, hN⟩ : ∃ N, ∀ k ∈ S, m (k + 1) ≤ N := by
    refine ⟨S.sup' ?_ fun k => m (k + 1), fun k hk => Finset.le_sup' (fun k => m (k + 1)) hk⟩
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : treeNorm (0 : ℕ+ →₀ ℝ) = 0 := by rw [← norm_sum_Fk]; simp
    rw [h, Finset.sum_empty, h0] at hS
    have : 0 ≤ M := (norm_nonneg _).trans (hM 1)
    exact absurd hS (not_lt.2 (by positivity))
  have hmono : Monotone m := monotone_nat_of_le_succ hle
  have hcoef : ∀ i, |(∑ k ∈ S, x k) i| ≤ |(δ⁻¹ • ind (Finset.Iic N)) i| := by
    intro i
    rw [Finsupp.finset_sum_apply]
    by_cases hex : ∃ k ∈ S, x k i ≠ 0
    · obtain ⟨k, hk, hki⟩ := hex
      have h1 := hsupp k i (Finsupp.mem_support_iff.2 hki)
      rw [Finset.sum_eq_single k]
      · have h2 : i ∈ Finset.Iic N := Finset.mem_Iic.2 (h1.2.trans (hN k hk))
        have h3 : i ∈ Finset.Ioc (m k) (m (k + 1)) := Finset.mem_Ioc.2 h1
        simp only [x, v, Finsupp.smul_apply, hind, if_pos h2, if_pos h3, smul_eq_mul, abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [abs_of_pos (inv_pos.2 hδ), abs_of_pos (inv_pos.2 (hδ.trans_le (hv k)))]
        exact inv_anti₀ hδ (hv k)
      · intro l _ hlk
        by_contra h
        have h4 := hsupp l i (Finsupp.mem_support_iff.2 h)
        rcases lt_or_gt_of_ne hlk with h5 | h5
        · exact absurd (h4.2.trans (hmono h5)) (not_le.2 h1.1)
        · exact absurd (h1.2.trans (hmono h5)) (not_le.2 h4.1)
      · exact fun h => absurd hk h
    · push Not at hex
      rw [Finset.sum_eq_zero hex, abs_zero]; exact abs_nonneg _
  have h1 := treeNorm_mono hcoef
  rw [hsmul, abs_of_pos (inv_pos.2 hδ), ← norm_sum_Fk (ind _), hindsum] at h1
  have h2 : δ⁻¹ * ‖∑ i ∈ Finset.Iic N, a i • Fk ℝ i‖ ≤ M / δ := by
    rw [div_eq_inv_mul]; exact mul_le_mul_of_nonneg_left (hM N) (inv_pos.2 hδ).le
  linarith

lemma psum_cauchy {a : ℕ+ → 𝕜} {M : ℝ} (hM : ∀ n, ‖psum a n‖ ≤ M) : CauchySeq (psum a) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 1)
  have hre : ∀ n u, psum (fun i => RCLike.re (a i)) n u = RCLike.re (psum a n u) := fun n u => by
    simp [psum, RCLike.mul_re]
  have him : ∀ n u, psum (fun i => RCLike.im (a i)) n u = RCLike.im (psum a n u) := fun n u => by
    simp [psum, RCLike.mul_im]
  obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (psum_real_cauchy (a := fun i => RCLike.re (a i)) (M := M) fun n =>
    (ContinuousMap.norm_le _ hM0).2 fun u => by
      rw [hre]; exact (RCLike.abs_re_le_norm _).trans (((psum a n).norm_coe_le_norm u).trans (hM n)))
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (psum_real_cauchy (a := fun i => RCLike.im (a i)) (M := M) fun n =>
    (ContinuousMap.norm_le _ hM0).2 fun u => by
      rw [him]; exact (RCLike.abs_im_le_norm _).trans (((psum a n).norm_coe_le_norm u).trans (hM n)))
  let Φ : C(Omega, ℝ) →L[ℝ] C(Omega, 𝕜) := (RCLike.ofRealCLM (K := 𝕜)).compLeftContinuous ℝ Omega
  have h1 := ((Φ.continuous.tendsto f).comp hf).add (((Φ.continuous.tendsto g).comp hg).const_smul (RCLike.I : 𝕜))
  refine (h1.congr fun n => ?_).cauchySeq
  ext u
  change ((psum (fun i => RCLike.re (a i)) n u : ℝ) : 𝕜) + RCLike.I * ((psum (fun i => RCLike.im (a i)) n u : ℝ) : 𝕜) = _
  rw [hre, him, mul_comm]; exact RCLike.re_add_im _

lemma psum_eq (a : ℕ+ → 𝕜) (n : ℕ+) : ((∑ i ∈ Finset.Iic n, a i • Ebasis 𝕜 i : E 𝕜) : C(Omega, 𝕜)) = psum a n := by
  simp [psum, Ebasis_coe]

theorem isBoundedlyComplete_E : IsBoundedlyComplete (Ebasis 𝕜) := by
  rintro a ⟨M, hM⟩
  have h1 : CauchySeq (psum a) := psum_cauchy (M := M) fun n => by rw [← psum_eq]; exact hM n
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete h1
  have hxE : x ∈ E 𝕜 := (isClosed_E 𝕜).mem_of_tendsto hx (Eventually.of_forall fun n => by
    rw [← psum_eq]; exact Submodule.coe_mem _)
  exact ⟨⟨x, hxE⟩, tendsto_subtype_rng.2 (hx.congr fun n => (psum_eq a n).symm)⟩

/-! ### Shrinking -/

/-- `A_t = e^{-t}` on `E`. -/
lemma treeOp_E (t : ℝ≥0) {h : C(Omega, 𝕜)} (hh : h ∈ E 𝕜) : treeOp 𝕜 t h = (Real.exp (-t) : 𝕜) • h := by
  refine eqOn_E (S := treeOp 𝕜 t) (T := (Real.exp (-t) : 𝕜) • ContinuousLinearMap.id 𝕜 _) (fun i => ?_) hh
  ext u
  rw [treeOp_ofReal 𝕜 t (Fc i) (Fk 𝕜 i) (fun _ => rfl)]
  have h1 : treeOp ℝ t (Fc i) = Real.exp (-t) • Fc i := by
    refine ext_codes fun w hw => ?_
    rw [treeOp_pt, Tree.expectation_eq, Chain.semi_congr Tree.good
      (h' := Tree.lin (fun s k => if k = i then (if s then (1 : ℝ) else -1) else 0))
      (fun v hv => by rw [onTrees_pt _ hv]; exact Tree.coordF_code i hv) hw, ← Tree.expectation_eq,
      Tree.expectation_lin _ hw, ← Tree.coordF_code i hw]; rfl
  rw [h1]; simp

/-- A functional in `ℓ₁(D_f)` is the norm limit of its truncations. -/
lemma tendsto_comp_trunc {φ : StrongDual 𝕜 C(Omega, 𝕜)} (hφ : φ ∈ ell 𝕜 Df) :
    Tendsto (fun n : ℕ+ => φ.comp (trunc 𝕜 (Finset.Iic n))) atTop (𝓝 φ) := by
  have hT : ∀ J, ‖trunc 𝕜 J‖ ≤ 1 := fun J =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun h => by rw [one_mul]; exact norm_trunc_le J h
  let S : Submodule 𝕜 (StrongDual 𝕜 C(Omega, 𝕜)) :=
    { carrier := {φ | Tendsto (fun n : ℕ+ => φ.comp (trunc 𝕜 (Finset.Iic n))) atTop (𝓝 φ)}
      add_mem' := fun {a b} ha hb => (ha.add hb).congr fun n => (ContinuousLinearMap.add_comp _ _ _).symm
      zero_mem' := tendsto_const_nhds.congr fun n => (ContinuousLinearMap.zero_comp _).symm
      smul_mem' := fun c a ha => (ha.const_smul c).congr fun n => (ContinuousLinearMap.smul_comp _ _ _).symm }
  have hS : IsClosed (S : Set (StrongDual 𝕜 C(Omega, 𝕜))) :=
    isClosed_conv (T := fun (n : ℕ+) (φ : StrongDual 𝕜 C(Omega, 𝕜)) => φ.comp (trunc 𝕜 (Finset.Iic n))) fun J h g => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.sub_comp]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_of_le_one_right (norm_nonneg _) (hT _))
  have h1 : ell 𝕜 Df ≤ S := by
    refine Submodule.topologicalClosure_minimal _ ?_ hS
    rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    have hfin := (mem_Df_iff v).1 hv
    obtain ⟨N, hN⟩ := hfin.bddAbove
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    ext h
    change h v = h (restr (Finset.Iic n) v)
    congr 1
    refine Subtype.ext (funext fun i => ?_)
    change _ = restrictCode (Finset.Iic n) v i
    by_cases hi : (v : ℕ+ → Letter) i = OnePoint.infty
    · by_cases hin : i ∈ Finset.Iic n
      · rw [restrictCode_apply hin]
      · rw [restrictCode_apply_not hin, hi]
    · rw [restrictCode_apply (Finset.mem_Iic.2 ((hN hi).trans hn))]
  exact h1 hφ

lemma coord_sum_eq (lam : StrongDual 𝕜 (E 𝕜)) (n : ℕ+) (h : E 𝕜) :
    (∑ i ∈ Finset.Iic n, lam (Ebasis 𝕜 i) • (Ebasis 𝕜).coord i) h =
      lam ⟨trunc 𝕜 (Finset.Iic n) (h : C(Omega, 𝕜)), trunc_mem _ h.2⟩ := by
  have h1 : (⟨trunc 𝕜 (Finset.Iic n) (h : C(Omega, 𝕜)), trunc_mem _ h.2⟩ : E 𝕜) =
      ∑ i ∈ Finset.Iic n, (h : C(Omega, 𝕜)) (leafPt i) • Ebasis 𝕜 i := by
    refine Subtype.ext ?_
    rw [Submodule.coe_sum]; exact trunc_eq_sum _ h.2
  rw [h1, map_sum]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, map_smul, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- Every functional on `E` is the restriction of an element of `ℓ₁(D_f)`. -/
lemma exists_ell_extension (lam : StrongDual 𝕜 (E 𝕜)) : ∃ φ ∈ ell 𝕜 Df, φ.comp (E 𝕜).subtypeL = lam := by
  obtain ⟨g, hg, -⟩ := exists_extension_norm_eq (E 𝕜) lam
  refine ⟨((Real.exp 1 : ℝ) : 𝕜) • g.comp (treeOp 𝕜 1), Submodule.smul_mem _ _ ?_, ?_⟩
  · exact comp_mem_ell countable_Df _ (fun u => row_mem_ell one_pos u) g
  · ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply, Submodule.subtypeL_apply]
    rw [treeOp_E 1 h.2, map_smul, hg, smul_smul, ← RCLike.ofReal_mul, ← Real.exp_add]
    simp

theorem isShrinking_E : IsShrinking (Ebasis 𝕜) := by
  intro lam
  obtain ⟨φ, hφ, rfl⟩ := exists_ell_extension lam
  have h1 := tendsto_comp_trunc hφ
  have h2 := (((ContinuousLinearMap.compL 𝕜 (E 𝕜) C(Omega, 𝕜) 𝕜).flip (E 𝕜).subtypeL).continuous.tendsto φ).comp h1
  refine h2.congr fun n => ?_
  ext h
  rw [coord_sum_eq]; rfl

/-! ### Reflexivity -/

theorem isReflexive_E : IsReflexiveSpace 𝕜 (E 𝕜) := by
  intro z
  let α : ℕ+ → 𝕜 := fun i => z ((Ebasis 𝕜).coord i)
  let s : ℕ+ → E 𝕜 := fun n => ∑ i ∈ Finset.Iic n, α i • Ebasis 𝕜 i
  have h1 : ∀ (lam : StrongDual 𝕜 (E 𝕜)) n, lam (s n) = z (∑ i ∈ Finset.Iic n, lam (Ebasis 𝕜 i) • (Ebasis 𝕜).coord i) := by
    intro lam n
    simp only [s, map_sum, map_smul, smul_eq_mul, α]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have h2 : ∀ (lam : StrongDual 𝕜 (E 𝕜)) n, ‖∑ i ∈ Finset.Iic n, lam (Ebasis 𝕜 i) • (Ebasis 𝕜).coord i‖ ≤ ‖lam‖ := by
    intro lam n
    refine ContinuousLinearMap.opNorm_le_bound _ (ContinuousLinearMap.opNorm_nonneg lam) fun h => ?_
    rw [coord_sum_eq]
    exact (lam.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_trunc_le _ _) (norm_nonneg _))
  have h3 : ∀ n, ‖s n‖ ≤ ‖z‖ := by
    intro n
    refine NormedSpace.norm_le_dual_bound 𝕜 (s n) (ContinuousLinearMap.opNorm_nonneg z) fun lam => ?_
    rw [h1]
    exact (z.le_opNorm _).trans (mul_le_mul_of_nonneg_left (h2 lam n) (norm_nonneg _))
  obtain ⟨x, hx⟩ := isBoundedlyComplete_E α ⟨‖z‖, h3⟩
  refine ⟨x, ?_⟩
  ext lam
  rw [NormedSpace.dual_def]
  refine tendsto_nhds_unique ((lam.continuous.tendsto x).comp hx) ?_
  refine ((z.continuous.tendsto lam).comp (isShrinking_E lam)).congr fun n => ?_
  exact (h1 lam n).symm

theorem proposition8 : Proposition8 𝕜 :=
  ⟨Ebasis 𝕜, fun _ _ => rfl, norm_Fk, isShrinking_E, isBoundedlyComplete_E, isReflexive_E⟩

end C01
