import FanMap
import Geometry
import ExamplesLine
import MinNorm

/-!
# Basic facts about the definitions of `Challenge.lean`

These facts are not used in the main proofs. They show that definitions which Mathlib does not have
agree with other forms in the literature.
-/

universe u v

open scoped TensorProduct ComplexOrder

namespace PropA.Definitions

section MinimalTensor

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} {σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)}

/-- Each pair of faithful representations gives the minimal norm. This is the usual definition of
the spatial norm. -/
theorem minNorm_eq_of_faithful [PartialOrder A] [StarOrderedRing A] [PartialOrder B]
    [StarOrderedRing B] (hρ : Function.Injective ρ) (hσ : Function.Injective σ) (t : A ⊗[ℂ] B) :
    minNorm t = ‖repTensor ρ σ t‖ := by
  refine le_antisymm (minNorm_le_of_injective hρ (norm_nonneg _) fun K' _ _ _ σ' => ?_)
    (norm_rep_le_minNorm ρ σ t)
  have h1 : ‖repTensor ρ σ' t‖ ≤ ‖repTensor σ' ρ (TensorProduct.comm ℂ A B t)‖ := by
    simpa using norm_rep_comm_le σ' ρ (TensorProduct.comm ℂ A B t)
  refine h1.trans (norm_rep_le_of_slices σ' ρ (norm_nonneg _) fun n e he =>
    norm_le_of_form_of_injective hσ _ (norm_nonneg _) fun v w =>
      (norm_form_slice_le σ ρ he _ v w).trans ?_)
  gcongr
  exact norm_rep_comm_le ρ σ t

/-- The minimal norm is a cross norm. -/
theorem minNorm_tmul (hρ : Function.Injective ρ) (hσ : Function.Injective σ) (a : A) (b : B) :
    minNorm (a ⊗ₜ[ℂ] b) = ‖a‖ * ‖b‖ := by
  refine le_antisymm (minNorm_le fun _ _ _ _ _ _ _ _ ρ σ => ?_) ?_
  · refine (TensorProduct.norm_mapL_le (ρ a) (σ b)).trans ?_
    gcongr
    exacts [NonUnitalStarAlgHom.norm_apply_le ρ a, NonUnitalStarAlgHom.norm_apply_le σ b]
  have h : ∀ x y, ‖ρ a x‖ * ‖σ b y‖ ≤ minNorm (a ⊗ₜ[ℂ] b) * ‖x‖ * ‖y‖ := fun x y => by
    have h1 := (repTensor ρ σ (a ⊗ₜ[ℂ] b)).le_opNorm (x ⊗ₜ y)
    rw [repTensor_tmul, TensorProduct.norm_tmul, TensorProduct.norm_tmul] at h1
    refine h1.trans ((mul_le_mul_of_nonneg_right (norm_rep_le_minNorm ρ σ _)
      (by positivity)).trans_eq (mul_assoc _ _ _).symm)
  have h0 := minNorm_nonneg (a ⊗ₜ[ℂ] b)
  rw [← NonUnitalStarAlgHom.norm_map ρ hρ a, ← NonUnitalStarAlgHom.norm_map σ hσ b]
  have h2 : ∀ y, ‖ρ a‖ * ‖σ b y‖ ≤ minNorm (a ⊗ₜ[ℂ] b) * ‖y‖ := fun y => by
    have := ContinuousLinearMap.opNorm_le_bound ((‖σ b y‖ : ℂ) • ρ a)
      (M := minNorm (a ⊗ₜ[ℂ] b) * ‖y‖) (by positivity) fun x => by
      rw [smul_apply, norm_smul, Complex.norm_real, norm_norm, mul_comm]
      exact (h x y).trans_eq (mul_right_comm _ _ _)
    rwa [norm_smul, Complex.norm_real, norm_norm, mul_comm] at this
  have := ContinuousLinearMap.opNorm_le_bound ((‖ρ a‖ : ℂ) • σ b) h0 fun y => by
    rw [smul_apply, norm_smul, Complex.norm_real, norm_norm]
    exact h2 y
  rwa [norm_smul, Complex.norm_real, norm_norm] at this

end MinimalTensor

/-- Coarse injectivity, defined with the injective hull, is coarse hyperconvexity. -/
theorem coarselyInjective_iff_hyperconvex (X : Type u) [MetricSpace X] [Nonempty X] :
    CoarselyInjective X ↔ ∃ δ : ℝ, 0 ≤ δ ∧ Hyperconvex X δ := coarselyInjective_iff

/-- A `CAT(0)` space is Busemann convex. -/
theorem cat0_busemann (X : Type u) [MetricSpace X] (h : IsCAT0 X) : BusemannConvex X :=
  h.busemannConvex

/-- For a bounded degree graph the Helly property for finite families gives the full Helly
property. -/
theorem finitelyHelly_helly {V : Type u} (G : SimpleGraph V) (hD : BoundedDegree G)
    (h : IsFinitelyHellyGraph G) : IsHellyGraph G := h.isHellyGraph hD

/-- Trees are systolic complexes and quadric complexes. -/
theorem tree_systolic_quadric {V : Type u} (G : SimpleGraph V) (hG : G.IsTree) :
    IsSystolic (Examples.graphSimplicial G) ∧ (Examples.graphComplex G).IsQuadric :=
  ⟨Examples.graphSimplicial_isSystolic hG, Examples.graphComplex_isQuadric hG⟩

/-- The disk of three polygons is a disk diagram. Its centre is an interior vertex of degree
three. -/
theorem fan_centre (m : ZMod 3 → ℕ) (hm : ∀ i, 0 < m i) : (Fan.disk hm).IsInterior none ∧
    Nat.card {d // (Fan.disk hm).cx.src d = none} = 3 := by
  refine ⟨fun d hd hs => ?_, Fan.card_none hm⟩
  obtain ⟨e, rfl⟩ := (Fan.not_side_iff d).1 ((Fan.outer_iff hm d).2 hs)
  exact Option.some_ne_none _ hd

/-- A jasmine with three petals in `X` is a disk diagram over `X`: a map from the disk of three
polygons to `X` that sends the internal edges to the spokes and the polygons to the petals. -/
theorem jasmine_three {V : Type u} {X : TwoComplex V} (J : X.Jasmine 3) :
    ∃ (m : ZMod 3 → ℕ) (hm : ∀ i, 0 < m i) (Φ : ComplexMap (Fan.disk hm).cx X),
      (∀ i, Φ.onD (Sum.inl (i, true)) = J.spoke i) ∧ ∀ i, Φ.onF i = (J.petal i).1 := by
  have hl : ∀ i, X.len (J.petal i).1 = (X.len (J.petal i).1 - 2) + 2 := fun i => by
    have := J.rest i; omega
  have hp : ∀ i, 0 < X.len (J.petal i).1 - 2 := fun i => by have := J.rest i; omega
  have hs : ∀ i, X.src (J.spoke (i + 1)) = X.src (J.spoke i) := fun i => by
    rw [← J.leave i, X.path_succ, J.enter i, ← X.src_rev, X.rev_rev]
  have h0 : ∀ i, X.src (J.spoke i) = X.src (J.spoke 0) := by
    have h1 := hs 0
    have h2 := hs 1
    intro i
    fin_cases i
    exacts [rfl, h1, h2.trans h1]
  exact ⟨fun i => X.len (J.petal i).1 - 2, hp,
    Fan.toMap _ (fun i j => (h0 i).trans (h0 j).symm) J.enter J.leave hl, fun _ => rfl, fun _ => rfl⟩

#print axioms minNorm_eq_of_faithful
#print axioms minNorm_tmul
#print axioms coarselyInjective_iff_hyperconvex
#print axioms finitelyHelly_helly
#print axioms tree_systolic_quadric
#print axioms jasmine_three

end PropA.Definitions
