import C01.Main2
import C01.Bisect
import C01.Cor10
set_option linter.all false

/-! # Each list of hypotheses in `Challenge.lean` has an example -/

open Set Finset Topology
open scoped unitInterval NNReal ZeroAtInfty

noncomputable section

namespace C01

section
variable (𝕜 : Type) [RCLike 𝕜]

/-- Proposition 3: a contraction semigroup on a Banach space `B` with a closed subspace `E ≠ 0` on which `A_s = e^{-s}`. -/
theorem example_proposition3 : ∃ A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜), IsContractionSemigroup A ∧
    ∃ E' : Submodule 𝕜 C(Omega, 𝕜), IsClosed (E' : Set C(Omega, 𝕜)) ∧ ¬ FiniteDimensional 𝕜 E' ∧
      ∀ s : ℝ≥0, ∀ x ∈ E', A s x = (Real.exp (-s) : 𝕜) • x :=
  ⟨treeOp 𝕜, isMarkovSemigroup_treeOp.toIsContractionSemigroup, E 𝕜, isClosed_E 𝕜, not_finiteDimensional_E 𝕜,
    fun s _ hx => treeOp_E s hx⟩

/-- Lemma 4: a space, a semigroup, a countable set and a matrix with all the properties. -/
theorem example_lemma4 : CompactSpace Omega ∧ TopologicalSpace.MetrizableSpace Omega ∧ Nonempty Omega ∧
    TopologicalSpace.IsTopologicalBasis {s : Set Omega | IsClopen s} ∧
    ∃ A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜), IsContractionSemigroup A ∧ Df.Countable ∧
      (∀ s : ℝ≥0, 0 < s → ∀ μ : StrongDual 𝕜 C(Omega, 𝕜), CarriedBy Df (μ.comp (A s))) ∧
      ∃ Q : C₀(ℤ, C(Omega, 𝕜)) →L[𝕜] C₀(ℤ, C(Omega, 𝕜)), IsAverageMatrix A Q :=
  have hA := (isMarkovSemigroup_treeOp (𝕜 := 𝕜)).toIsContractionSemigroup
  ⟨inferInstance, inferInstance, inferInstance, clopen_basis_Omega, treeOp 𝕜, hA, countable_Df,
    fun s hs μ => lemma7.2 (treeOp 𝕜) isTreeSemigroup_treeOp s hs μ, Qop hA, (isAverageMatrix_iff hA).2 rfl⟩

/-- Lemma 7, Proposition 11 and Lemma 12: the tree semigroup exists. -/
theorem example_treeSemigroup : ∃ A : ℝ≥0 → C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜), IsTreeSemigroup A :=
  ⟨treeOp 𝕜, isTreeSemigroup_treeOp⟩

/-- Lemma 9: an infinite countable compact Hausdorff space. -/
example : ¬ ∃ F : Submodule 𝕜 C(OnePoint ℕ, 𝕜), Nonempty (E 𝕜 ≃L[𝕜] F) := lemma9 (OnePoint ℕ)

end

/-- Lemma 12: an embedding with a bisection, and the code of the empty tree. -/
theorem example_lemma12 : (∃ (ι : C(Omega, I)) (y l r : ℕ → I), IsBisection ι y l r) ∧ ∃ o : Omega, IsEmptyCode o := by
  obtain ⟨ι, y, l, r, h⟩ := exists_bisection
  exact ⟨⟨⟨ι, h.continuous⟩, y, l, r, h⟩, pt .empty trivial, fun _ => rfl⟩

/-- Lemma 5: the coordinate vectors are successive normalized blocks. -/
theorem example_lemma5 : ∃ x : ℕ → ℕ+ →₀ ℝ, (∀ k, treeNorm (x k) = 1) ∧
    ∀ k, ∀ i ∈ (x k).support, ∀ i' ∈ (x (k + 1)).support, i < i' := by
  refine ⟨fun k => Finsupp.single k.succPNat 1, fun k => ?_, fun k i hi i' hi' => ?_⟩
  · obtain ⟨F, hF, h1⟩ := coordinateNorm
    obtain ⟨b, hb, hb1, -⟩ := proposition8 (𝕜 := ℝ)
    have h2 : (Finsupp.single k.succPNat (1 : ℝ)).sum (fun i a => a • F i) = F k.succPNat := by
      rw [Finsupp.sum_single_index (h := fun i a => a • F i) (zero_smul _ _), one_smul]
    rw [← h1]
    refine (congrArg norm h2).trans ?_
    rw [← hb1 k.succPNat]
    exact congrArg norm (ContinuousMap.ext fun u => by rw [hF]; exact (hb _ u).symm)
  · rw [Finsupp.support_single_ne_zero _ one_ne_zero, Finset.mem_singleton] at hi hi'
    subst hi; subst hi'
    exact Nat.succPNat_lt_succPNat.2 (Nat.lt_succ_self k)

instance : HasSolidNorm C(I, ℝ) := ⟨fun f g h => (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t =>
  (show |f t| ≤ |g t| from h t).trans (g.norm_coe_le_norm t)⟩

/-- Corollary 10: `C[0,1]` is a Banach lattice in the sense of the statement. -/
example : ∃ P : C(I, ℝ) →L[ℝ] C(I, ℝ), IsMainProjection.{0} P ∧ IsEmpty (P.toLinearMap.range ≃L[ℝ] C(I, ℝ)) :=
  corollary10.{0}.1.imp fun P h => ⟨(corollary10.{0}.2 P h).1, (corollary10.{0}.2 P h).2 C(I, ℝ)⟩

end C01
