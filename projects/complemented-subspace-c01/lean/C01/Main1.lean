import C01.Transfer
import C01.Countable
set_option linter.all false

/-! # Theorem 1 -/

open Filter Topology Set
open scoped unitInterval NNReal ZeroAtInfty

noncomputable section

namespace C01

/-! ### Transfer along isomorphisms -/

section Iso

variable {𝕜 : Type*} [RCLike 𝕜] {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V] [NormedAddCommGroup W]
  [NormedSpace 𝕜 W]

lemma exists_equiv_range [CompleteSpace V] [CompleteSpace W] (Φ : V →L[𝕜] W) {c : ℝ} (hc : 0 < c) (h : ∀ x, c * ‖x‖ ≤ ‖Φ x‖) :
    IsClosed (Φ.toLinearMap.range : Set W) ∧ Nonempty (V ≃L[𝕜] Φ.toLinearMap.range) := by
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) Φ := Φ.antilipschitz_of_bound fun x => by
    rw [Real.coe_toNNReal _ (by positivity), ← div_eq_inv_mul, le_div_iff₀ hc, mul_comm]; exact h x
  have h1 : IsClosed (range Φ) := hanti.isClosed_range Φ.uniformContinuous
  exact ⟨h1, ⟨Φ.equivRange hanti.injective h1⟩⟩

lemma IsReflexiveSpace.of_equiv (e : V ≃L[𝕜] W) (h : IsReflexiveSpace 𝕜 V) : IsReflexiveSpace 𝕜 W := by
  intro z
  obtain ⟨x, hx⟩ := h (z.comp ((ContinuousLinearMap.compL 𝕜 W V 𝕜).flip (e.symm : W →L[𝕜] V)))
  refine ⟨e x, ?_⟩
  ext φ
  have h1 := congrArg (fun T => T (φ.comp (e : V →L[𝕜] W))) hx
  simp only [NormedSpace.dual_def] at h1 ⊢
  have h2 : (φ.comp (e : V →L[𝕜] W)).comp (e.symm : W →L[𝕜] V) = φ := by ext y; simp
  have h3 : (z.comp ((ContinuousLinearMap.compL 𝕜 W V 𝕜).flip (e.symm : W →L[𝕜] V))) (φ.comp (e : V →L[𝕜] W)) =
      z ((φ.comp (e : V →L[𝕜] W)).comp (e.symm : W →L[𝕜] V)) := rfl
  rw [h3, h2] at h1
  exact h1

/-- An unconditional basis moves along an isomorphism and a change of the index set. -/
def basisOfEquiv {β γ : Type*} (b : UnconditionalSchauderBasis β 𝕜 V) (e : V ≃L[𝕜] W) (s : γ ≃ β) :
    UnconditionalSchauderBasis γ 𝕜 W where
  basis i := e (b (s i))
  coord i := (b.coord (s i)).comp (e.symm : W →L[𝕜] V)
  ortho i j := by
    have := b.ortho (s i) (s j)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply]
    rw [this]
    classical
    by_cases h : i = j
    · subst h; simp
    · have h' : s i ≠ s j := fun h' => h (s.injective h')
      simp [Pi.single_apply, h, h']
  expansion y := by
    have h1 := (b.expansion (e.symm y)).mapL (e : V →L[𝕜] W)
    have h2 := (s.hasSum_iff (f := fun i => e (b.coord i (e.symm y) • b i))).2 h1
    rw [show (e : V →L[𝕜] W) (e.symm y) = y from e.apply_symm_apply y] at h2
    exact h2.congr_fun fun i => (map_smul (e : V →L[𝕜] W) _ _).symm

end Iso

/-! ### Point evaluations and countability -/

section Points

variable {𝕜 : Type*} [RCLike 𝕜] {K : Type*} [TopologicalSpace K] [CompactSpace K] [T2Space K]

/-- Distinct point evaluations are at distance at least one. -/
lemma one_le_dist_delta {x y : K} (hxy : x ≠ y) : 1 ≤ dist (delta 𝕜 x) (delta 𝕜 y) := by
  classical
  obtain ⟨f, hf1, hf⟩ := exists_interp (𝕜 := 𝕜) (Finset.univ : Finset Bool) (x := fun b => if b then x else y)
    (by intro a b h; cases a <;> cases b <;> simp_all [eq_comm]) (fun b => if b then 1 else 0) (by intro b; cases b <;> simp)
  have hx : f x = 1 := by simpa using hf true (Finset.mem_univ _)
  have hy : f y = 0 := by simpa using hf false (Finset.mem_univ _)
  have h1 := (delta 𝕜 x - delta 𝕜 y).le_opNorm f
  have h2 : (delta 𝕜 x - delta 𝕜 y) f = 1 := by simp [hx, hy]
  rw [h2, norm_one] at h1
  rw [dist_eq_norm]
  have h3 : ‖f‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 hf1
  nlinarith [norm_nonneg (delta 𝕜 x - delta 𝕜 y)]

/-- If `C(K)*` is separable then `K` is countable. -/
lemma countable_of_separable_dual [TopologicalSpace.SeparableSpace (StrongDual 𝕜 C(K, 𝕜))] : Countable K := by
  refine Pairwise.countable_of_isOpen_disjoint (s := fun x : K => Metric.ball (delta 𝕜 x) (1 / 2)) (fun x y hxy => ?_)
    (fun x => Metric.isOpen_ball) fun x => ⟨delta 𝕜 x, Metric.mem_ball_self (by norm_num)⟩
  exact Metric.ball_disjoint_ball (by have := one_le_dist_delta (𝕜 := 𝕜) hxy; linarith)

end Points

lemma HasSeparableDual.of_equiv {𝕜 : Type*} [RCLike 𝕜] {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (e : V ≃L[𝕜] W) (h : HasSeparableDual 𝕜 V) : HasSeparableDual 𝕜 W := by
  haveI : TopologicalSpace.SeparableSpace (StrongDual 𝕜 V) := h
  let T : StrongDual 𝕜 V →L[𝕜] StrongDual 𝕜 W := (ContinuousLinearMap.compL 𝕜 W V 𝕜).flip (e.symm : W →L[𝕜] V)
  have hT : Function.Surjective T := fun φ => ⟨φ.comp (e : V →L[𝕜] W), by ext y; simp [T]⟩
  exact hT.denseRange.separableSpace T.continuous

/-- The dual of `V` is separable if every functional on `V` is the restriction of an element of a separable set. -/
lemma hasSeparableDual_of_restrict {𝕜 : Type*} [RCLike 𝕜] {V W : Type*} [NormedAddCommGroup V] [NormedSpace 𝕜 V]
    [NormedAddCommGroup W] [NormedSpace 𝕜 W] (j : V →L[𝕜] W) {S : Set (StrongDual 𝕜 W)}
    (hS : TopologicalSpace.IsSeparable S) (h : ∀ μ : StrongDual 𝕜 V, ∃ φ ∈ S, φ.comp j = μ) : HasSeparableDual 𝕜 V := by
  let R : StrongDual 𝕜 W →L[𝕜] StrongDual 𝕜 V := (ContinuousLinearMap.compL 𝕜 V W 𝕜).flip j
  have h1 : TopologicalSpace.IsSeparable (R '' S) := hS.image R.continuous
  have h2 : R '' S = univ := eq_univ_of_forall fun μ => by
    obtain ⟨φ, hφ, h⟩ := h μ; exact ⟨φ, hφ, h⟩
  rw [h2] at h1
  exact TopologicalSpace.isSeparable_univ_iff.1 h1

/-! ### `Ω` satisfies the hypotheses of Lemma 4 -/

instance : TotallyDisconnectedSpace Omega := by
  obtain ⟨χ, hχ⟩ := exists_cantor_embedding
  exact ⟨isTotallyDisconnected_of_image hχ.continuous.continuousOn hχ.injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩

lemma clopen_basis_Omega : TopologicalSpace.IsTopologicalBasis {s : Set Omega | IsClopen s} := isTopologicalBasis_isClopen

instance : TopologicalSpace.MetrizableSpace Omega := inferInstance

variable (𝕜 : Type) [RCLike 𝕜]

lemma not_finiteDimensional_E : ¬ FiniteDimensional 𝕜 (E 𝕜) := by
  intro h
  have := (Ebasis 𝕜).linearIndependent.finite
  exact not_finite ℕ+

/-- The separable dual: `Z* ` is a continuous image of `ℓ₁(D)`. -/
lemma separable_dual_of_carrier {P : C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (hP : P.comp P = P) {D : Set I} (hD : D.Countable)
    (h : ∀ φ : StrongDual 𝕜 C(I, 𝕜), CarriedBy D (φ.comp P)) : HasSeparableDual 𝕜 P.toLinearMap.range := by
  refine hasSeparableDual_of_restrict P.toLinearMap.range.subtypeL (isSeparable_ell hD) fun μ => ?_
  let π : C(I, 𝕜) →L[𝕜] P.toLinearMap.range := P.codRestrict _ fun f => ⟨f, rfl⟩
  refine ⟨(μ.comp π).comp P, (carriedBy_iff hD).1 (h _), ?_⟩
  have h3 : ∀ g, P (P g) = P g := fun g => congrArg (fun T => T g) hP
  ext ⟨x, hx⟩
  change μ (π (P x)) = μ ⟨x, hx⟩
  congr 1
  refine Subtype.ext ?_
  obtain ⟨f, rfl⟩ := hx
  change P (P (P f)) = P f
  rw [h3, h3]

universe u

/-- The assembly, for an abstract projection `Q`. -/
theorem assemble {W : Type} [NormedAddCommGroup W] [NormedSpace 𝕜 W] {R F : Submodule 𝕜 W} (hF : F ≤ R)
    (e : E 𝕜 ≃L[𝕜] F) (J : R →ₗᵢ[𝕜] C(I, 𝕜)) {P : C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (hPP : P.comp P = P)
    (hrange : P.toLinearMap.range = J.toLinearMap.range) {D : Set I} (hD : D.Countable)
    (hcar : ∀ φ : StrongDual 𝕜 C(I, 𝕜), CarriedBy D (φ.comp P)) : IsMainProjection.{u} P ∧
    ∃ (Φ : E 𝕜 →L[𝕜] P.toLinearMap.range) (c : ℝ), 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖Φ x‖ := by
  obtain ⟨c, hc, hb⟩ := exists_lower_bound e
  -- the copy of `E`
  let Ψ : E 𝕜 →L[𝕜] C(I, 𝕜) := (J.toContinuousLinearMap.comp ((F.subtypeL).codRestrict R fun y => hF y.2)).comp
    (e : E 𝕜 →L[𝕜] F)
  have hΨ : ∀ x, c * ‖x‖ ≤ ‖Ψ x‖ := fun x => (hb x).trans (le_of_eq (J.norm_map ⟨_, hF (e x).2⟩).symm)
  have hΨr : ∀ x, Ψ x ∈ P.toLinearMap.range := fun x => by rw [hrange]; exact ⟨⟨_, hF (e x).2⟩, rfl⟩
  obtain ⟨hcl, ⟨e'⟩⟩ := exists_equiv_range Ψ hc hΨ
  have hsep := separable_dual_of_carrier 𝕜 hPP hD hcar
  refine ⟨⟨hPP, ⟨D, hD, hcar⟩, ⟨Ψ.toLinearMap.range, ?_, hcl, ?_, isReflexive_E.of_equiv e', ⟨?_⟩⟩, hsep, ?_⟩,
    Ψ.codRestrict _ hΨr, c, hc, hΨ⟩
  · rintro _ ⟨x, rfl⟩; exact hΨr x
  · intro h; exact not_finiteDimensional_E 𝕜 (e'.symm.toLinearEquiv.finiteDimensional)
  · exact basisOfEquiv (Ebasis 𝕜) e' Equiv.pnatEquivNat.symm
  · intro K _ _ _
    refine ⟨fun ψ => ?_⟩
    haveI : TopologicalSpace.SeparableSpace (StrongDual 𝕜 C(K, 𝕜)) := HasSeparableDual.of_equiv ψ hsep
    haveI := countable_of_separable_dual (𝕜 := 𝕜) (K := K)
    obtain ⟨c', hc', hb'⟩ := exists_lower_bound (𝕜 := 𝕜) (V := P.toLinearMap.range) (W := C(K, 𝕜)) ψ
    refine no_embedding ((ψ : _ →L[𝕜] C(K, 𝕜)).comp (Ψ.codRestrict _ hΨr)) (mul_pos hc' hc) fun x => ?_
    refine le_trans ?_ (hb' (Ψ.codRestrict _ hΨr x))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hΨ x) hc'.le

/-- The projection from the proof of Theorem 1 exists. -/
theorem exists_constructed : ∃ P : C(I, 𝕜) →L[𝕜] C(I, 𝕜), IsConstructedProjection P := by
  have hA : IsContractionSemigroup (treeOp 𝕜) := isMarkovSemigroup_treeOp.toIsContractionSemigroup
  have hQ : IsAverageMatrix (treeOp 𝕜) (Qop hA) := (isAverageMatrix_iff hA).2 rfl
  obtain ⟨J, P, h⟩ := lemma4 𝕜 Omega clopen_basis_Omega (treeOp 𝕜) hA Df countable_Df
    (fun s hs μ => lemma7.2 (treeOp 𝕜) isTreeSemigroup_treeOp s hs μ) (Qop hA) hQ
  exact ⟨P, treeOp 𝕜, isTreeSemigroup_treeOp, Qop hA, hQ, J, h⟩

/-- It has the properties of Theorem 1, and its range contains a copy of `E`. -/
theorem main_of_constructed {P : C(I, 𝕜) →L[𝕜] C(I, 𝕜)} (hP : IsConstructedProjection P) :
    IsMainProjection.{u} P ∧ ∃ (Φ : E 𝕜 →L[𝕜] P.toLinearMap.range) (c : ℝ), 0 < c ∧ ∀ x, c * ‖x‖ ≤ ‖Φ x‖ := by
  obtain ⟨A, hT, Q, hQ, J, hPP, hrange, D, hD, hcar⟩ := hP
  obtain rfl : A = treeOp 𝕜 := hT.eq
  have hA : IsContractionSemigroup (treeOp 𝕜) := isMarkovSemigroup_treeOp.toIsContractionSemigroup
  obtain rfl := (isAverageMatrix_iff hA).1 hQ
  obtain ⟨F, hF, ⟨e⟩⟩ := exists_copy hA (E 𝕜) (isClosed_E 𝕜) fun s x hx => treeOp_E s hx
  exact assemble 𝕜 hF e J hPP hrange hD hcar

/-- Theorem 1. -/
theorem theorem1 : Theorem1.{u} 𝕜 := (exists_constructed 𝕜).imp fun _ h => (main_of_constructed 𝕜 h).1

end C01
