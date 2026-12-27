import Amplify
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.Analysis.Normed.Group.HomCompletion
import Mathlib.Analysis.Normed.Group.ControlledClosure

/-!
# The minimal tensor norm

Slices reduce the norm of `(ρ ⊗ σ)(t)` to norms of matrices over one factor. This proves that an
injective representation of a factor gives the minimal norm, and that `id ⊗ φ` is isometric for
an injective `φ`.
-/

open scoped TensorProduct ComplexOrder

universe u v w

namespace PropA

variable {A : Type u} {B : Type v} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K))

@[simp] lemma repTensor_tmul (a : A) (b : B) (x : H) (y : K) :
    repTensor ρ σ (a ⊗ₜ b) (x ⊗ₜ y) = ρ a x ⊗ₜ σ b y := rfl

lemma norm_rep_le_minNorm (t : A ⊗[ℂ] B) : ‖repTensor ρ σ t‖ ≤ minNorm t :=
  le_csSup (repNorms_bddAbove t) ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩

lemma minNorm_le {t : A ⊗[ℂ] B} {C : ℝ}
    (h : ∀ (H : Type u) (K : Type v) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)), ‖repTensor ρ σ t‖ ≤ C) :
    minNorm t ≤ C :=
  csSup_le (repNorms_nonempty t) (by rintro _ ⟨H, K, _, _, _, _, _, _, ρ, σ, rfl⟩; exact h H K ρ σ)

lemma minNorm_nonneg (t : A ⊗[ℂ] B) : 0 ≤ minNorm t :=
  (norm_nonneg _).trans
    (norm_rep_le_minNorm (H := PUnit) (K := PUnit) (0 : A →⋆ₙₐ[ℂ] _) (0 : B →⋆ₙₐ[ℂ] _) t)

/-! ### Slices -/

/-- The slice `a ⊗ b ↦ ⟪x, σ(b) y⟫ a`. -/
noncomputable def slice (x y : K) : A ⊗[ℂ] B →ₗ[ℂ] A :=
  TensorProduct.lift (LinearMap.mk₂ ℂ (fun a b => inner ℂ x (σ b y) • a)
    (fun _ _ _ => smul_add _ _ _) (fun _ _ _ => smul_comm _ _ _)
    (fun _ _ _ => by simp [add_smul])
    (fun _ _ _ => by simp [mul_smul]))

@[simp] lemma slice_tmul (x y : K) (a : A) (b : B) :
    slice σ x y (a ⊗ₜ b) = inner ℂ x (σ b y) • a := rfl

/-- The matrix of slices for a finite family of vectors. -/
noncomputable def sliceMat {n : ℕ} (e : Fin n → K) (t : A ⊗[ℂ] B) :
    CStarMatrix (Fin n) (Fin n) A :=
  CStarMatrix.ofMatrix fun i j => slice σ (e i) (e j) t

lemma sliceMat_apply {n : ℕ} (e : Fin n → K) (t : A ⊗[ℂ] B) (i j : Fin n) :
    sliceMat σ e t i j = slice σ (e i) (e j) t := rfl

/-- The vector `∑ v_i ⊗ e_i`. -/
noncomputable def tv {n : ℕ} (e : Fin n → K) (v : HSum H (Fin n)) : H ⊗[ℂ] K :=
  ∑ i, v i ⊗ₜ[ℂ] e i

omit [CompleteSpace H] [CompleteSpace K] in
lemma norm_tv {n : ℕ} {e : Fin n → K} (he : Orthonormal ℂ e) (v : HSum H (Fin n)) :
    ‖tv e v‖ = ‖v‖ := by
  have h : ‖tv e v‖ ^ 2 = ‖v‖ ^ 2 := by
    have h1 : (inner ℂ (tv e v) (tv e v) : ℂ) = inner ℂ v v := by
      simp only [tv, sum_inner, inner_sum, TensorProduct.inner_tmul, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [he.1 i]
      · intro j _ hj; simp [orthonormal_iff_ite.1 he, hj]
      · simp
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h1
    exact_mod_cast h1
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h

omit [CompleteSpace H] [CompleteSpace K] in
/-- Two tensors have a common finite orthonormal family in the second factor. -/
lemma exists_tv (x y : H ⊗[ℂ] K) : ∃ (n : ℕ) (e : Fin n → K), Orthonormal ℂ e ∧
    ∃ v w : HSum H (Fin n), x = tv e v ∧ y = tv e w := by
  obtain ⟨S, hS, hx⟩ := TensorProduct.exists_finite_submodule_right_of_setFinite
    (R := ℂ) (M := H) (N := K) {x, y} (Set.toFinite _)
  have : FiniteDimensional ℂ S := hS
  let b := stdOrthonormalBasis ℂ S
  refine ⟨_, fun i => (b i : K), b.orthonormal.comp_linearIsometry S.subtypeₗᵢ, ?_⟩
  have key : ∀ z ∈ LinearMap.range (S.subtype.lTensor H),
      ∃ v : HSum H (Fin (Module.finrank ℂ S)), z = tv (fun i => (b i : K)) v := by
    rintro _ ⟨z, rfl⟩
    induction z with
    | tmul h s =>
      refine ⟨WithLp.toLp 2 fun i => inner ℂ (b i) s • h, ?_⟩
      rw [LinearMap.lTensor_tmul, Submodule.subtype_apply]
      conv_lhs => rw [← b.sum_repr s]
      simp [tv, TensorProduct.tmul_sum, TensorProduct.smul_tmul', b.repr_apply_apply]
    | add z z' hz hz' =>
      obtain ⟨v, hv⟩ := hz
      obtain ⟨v', hv'⟩ := hz'
      exact ⟨v + v', by simp [hv, hv', tv, TensorProduct.add_tmul, Finset.sum_add_distrib]⟩
  obtain ⟨v, hv⟩ := key x (hx (by simp))
  obtain ⟨w, hw⟩ := key y (hx (by simp))
  exact ⟨v, w, hv, hw⟩

lemma inner_tv_rep {n : ℕ} (e : Fin n → K) (t : A ⊗[ℂ] B) (v w : HSum H (Fin n)) :
    inner ℂ (tv e w) (repTensor ρ σ t (tv e v)) = form ρ (sliceMat σ e t) v w := by
  induction t with
  | tmul a b =>
    simp only [tv, map_sum, repTensor_tmul, form, sliceMat_apply, sum_inner, inner_sum,
      TensorProduct.inner_tmul, slice_tmul, map_smul, smul_apply,
      inner_smul_right]
    first
    | exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    | (rw [Finset.sum_comm]
       exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _)
  | add s t hs ht =>
    rw [map_add, add_apply, inner_add_right, hs, ht]
    simp only [form, sliceMat_apply, map_add,
      add_apply, inner_add_right, Finset.sum_add_distrib]

variable [PartialOrder A] [StarOrderedRing A]

lemma norm_rep_le_of_slices {t : A ⊗[ℂ] B} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (n : ℕ) (e : Fin n → K), Orthonormal ℂ e → ‖sliceMat σ e t‖ ≤ C) :
    ‖repTensor ρ σ t‖ ≤ C := by
  refine opNorm_le_of_inner _ hC fun x y => ?_
  obtain ⟨n, e, he, v, w, rfl, rfl⟩ := exists_tv x y
  rw [inner_tv_rep, norm_tv he, norm_tv he]
  refine (norm_form_le ρ _ v w).trans ?_
  gcongr
  exact h n e he

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_form_slice_le {n : ℕ} {e : Fin n → K} (he : Orthonormal ℂ e) (t : A ⊗[ℂ] B)
    (v w : HSum H (Fin n)) :
    ‖form ρ (sliceMat σ e t) v w‖ ≤ ‖repTensor ρ σ t‖ * ‖v‖ * ‖w‖ := by
  rw [← inner_tv_rep, ← norm_tv he v, ← norm_tv he w]
  calc _ ≤ ‖tv e w‖ * ‖repTensor ρ σ t (tv e v)‖ := norm_inner_le_norm _ _
    _ ≤ ‖tv e w‖ * (‖repTensor ρ σ t‖ * ‖tv e v‖) := by
      gcongr; exact ContinuousLinearMap.le_opNorm _ _
    _ = _ := by ring

lemma norm_sliceMat_le_minNorm {n : ℕ} {e : Fin n → K} (he : Orthonormal ℂ e) (t : A ⊗[ℂ] B) :
    ‖sliceMat σ e t‖ ≤ minNorm t :=
  norm_le_of_form _ (minNorm_nonneg t) fun H _ _ _ ρ v w =>
    (norm_form_slice_le ρ σ he t v w).trans (by gcongr; exact norm_rep_le_minNorm ρ σ t)

/-- An injective representation of the first factor gives the minimal norm. -/
theorem minNorm_le_of_injective {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    {t : A ⊗[ℂ] B} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (K : Type v) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
      (σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)), ‖repTensor ρ σ t‖ ≤ C) : minNorm t ≤ C :=
  minNorm_le fun _ K _ _ _ _ _ _ ρ' σ => norm_rep_le_of_slices ρ' σ hC fun n e he =>
    norm_le_of_form_of_injective hρ _ hC fun v w =>
      (norm_form_slice_le ρ σ he t v w).trans (by gcongr; exact h K σ)

/-! ### Exchange of the factors -/

omit [PartialOrder A] [StarOrderedRing A] in
lemma norm_rep_comm_le (t : A ⊗[ℂ] B) :
    ‖repTensor σ ρ (TensorProduct.comm ℂ A B t)‖ ≤ ‖repTensor ρ σ t‖ := by
  have h : ∀ x : H ⊗[ℂ] K, repTensor σ ρ (TensorProduct.comm ℂ A B t)
      (TensorProduct.commIsometry ℂ H K x) =
        TensorProduct.commIsometry ℂ H K (repTensor ρ σ t x) := by
    intro x
    induction t with
    | tmul a b =>
      induction x with
      | tmul h k => simp
      | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
    | add s t hs ht =>
      rw [map_add, map_add, add_apply, hs, ht, map_add,
        add_apply, map_add]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y => ?_
  obtain ⟨x, rfl⟩ := (TensorProduct.commIsometry ℂ H K).surjective y
  rw [h, LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
  exact ContinuousLinearMap.le_opNorm _ _

omit [PartialOrder A] [StarOrderedRing A] in
lemma minNorm_comm_le (t : A ⊗[ℂ] B) : minNorm (TensorProduct.comm ℂ A B t) ≤ minNorm t :=
  minNorm_le fun _ _ _ _ _ _ _ _ σ ρ => (norm_rep_comm_le ρ σ t).trans (norm_rep_le_minNorm ρ σ t)

/-! ### Functoriality -/

variable {C : Type v} [NonUnitalCStarAlgebra C]

variable (A) in
/-- The algebraic map `id ⊗ φ`. -/
noncomputable def idTensor (φ : B →⋆ₙₐ[ℂ] C) : A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℂ] C :=
  TensorProduct.map (LinearMap.id : A →ₗ[ℂ] A) (φ : B →ₗ[ℂ] C)

omit [PartialOrder A] [StarOrderedRing A] in
@[simp] lemma idTensor_tmul (φ : B →⋆ₙₐ[ℂ] C) (a : A) (b : B) :
    idTensor A φ (a ⊗ₜ b) = a ⊗ₜ φ b := rfl

omit [PartialOrder A] [StarOrderedRing A] in
lemma repTensor_idTensor (φ : B →⋆ₙₐ[ℂ] C) (σ : C →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (t : A ⊗[ℂ] B) :
    repTensor ρ σ (idTensor A φ t) = repTensor ρ (σ.comp φ) t := by
  induction t with
  | tmul a b => rfl
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

omit [PartialOrder A] [StarOrderedRing A] in
/-- `id ⊗ φ` is contractive. -/
lemma minNorm_idTensor_le (φ : B →⋆ₙₐ[ℂ] C) (t : A ⊗[ℂ] B) :
    minNorm (idTensor A φ t) ≤ minNorm t :=
  minNorm_le fun _ _ _ _ _ _ _ _ ρ σ => by
    rw [repTensor_idTensor]; exact norm_rep_le_minNorm _ _ t

omit [PartialOrder A] [StarOrderedRing A] in
/-- `id ⊗ φ` is isometric if `φ` is injective. -/
theorem minNorm_idTensor [PartialOrder B] [StarOrderedRing B] [PartialOrder C]
    [StarOrderedRing C] {φ : B →⋆ₙₐ[ℂ] C} (hφ : Function.Injective φ) (t : A ⊗[ℂ] B) :
    minNorm (idTensor A φ t) = minNorm t := by
  refine le_antisymm (minNorm_idTensor_le φ t) (minNorm_le fun H K _ _ _ _ _ _ ρ σ => ?_)
  have h1 : ‖repTensor ρ σ t‖ ≤ ‖repTensor σ ρ (TensorProduct.comm ℂ A B t)‖ := by
    have := norm_rep_comm_le σ ρ (TensorProduct.comm ℂ A B t)
    rwa [← TensorProduct.comm_symm, LinearEquiv.symm_apply_apply] at this
  refine h1.trans (norm_rep_le_of_slices σ ρ (minNorm_nonneg _) fun n e he => ?_)
  -- apply `φ` to the entries of the matrix of slices
  have hinj : Function.Injective (CStarMatrix.mapₙₐ (n := Fin n) φ) := fun M N hMN => by
    ext i j
    exact hφ (congrFun (congrFun hMN i) j)
  rw [← NonUnitalStarAlgHom.norm_map (CStarMatrix.mapₙₐ (n := Fin n) φ) hinj]
  have h2 : CStarMatrix.mapₙₐ (n := Fin n) φ (sliceMat ρ e (TensorProduct.comm ℂ A B t)) =
      sliceMat ρ e (TensorProduct.comm ℂ A C (idTensor A φ t)) := by
    ext i j
    show φ (slice ρ (e i) (e j) (TensorProduct.comm ℂ A B t)) =
      slice ρ (e i) (e j) (TensorProduct.comm ℂ A C (idTensor A φ t))
    clear h1
    induction t with
    | tmul a b => simp
    | add s t hs ht => simp only [map_add, hs, ht]
  rw [h2]
  exact (norm_sliceMat_le_minNorm ρ he _).trans (minNorm_comm_le _)

/-! ### The completed maps -/

variable (A) in
/-- `id ⊗ φ` on the normed algebraic tensor products. -/
noncomputable def algMap (φ : B →⋆ₙₐ[ℂ] C) : NormedAddGroupHom (AlgTensor A B) (AlgTensor A C) :=
  AddMonoidHom.mkNormedAddGroupHom (idTensor A φ).toAddMonoidHom 1 fun t => by
    rw [one_mul]; exact minNorm_idTensor_le φ t

omit [PartialOrder A] [StarOrderedRing A] in
lemma minTensorMap_eq (φ : B →⋆ₙₐ[ℂ] C) (x : MinTensor A B) :
    MinTensor.map A φ x = (algMap A φ).completion x := rfl

omit [PartialOrder A] [StarOrderedRing A] in
lemma minTensorMap_coe (φ : B →⋆ₙₐ[ℂ] C) (t : AlgTensor A B) :
    MinTensor.map A φ (t : MinTensor A B) = ((algMap A φ t : AlgTensor A C) : MinTensor A C) := by
  rw [minTensorMap_eq, NormedAddGroupHom.completion_coe]

omit [PartialOrder A] [StarOrderedRing A] in
lemma isometry_minTensorMap [PartialOrder B] [StarOrderedRing B] [PartialOrder C]
    [StarOrderedRing C] {φ : B →⋆ₙₐ[ℂ] C} (hφ : Function.Injective φ) :
    Isometry (MinTensor.map A φ) := by
  refine AddMonoidHomClass.isometry_of_norm (algMap A φ).completion fun x => ?_
  induction x using UniformSpace.Completion.induction_on with
  | hp => apply isClosed_eq <;> fun_prop
  | ih t =>
    rw [NormedAddGroupHom.completion_coe, UniformSpace.Completion.norm_coe,
      UniformSpace.Completion.norm_coe]
    exact minNorm_idTensor hφ t

omit [PartialOrder A] [StarOrderedRing A] in
/-- The algebraic estimate that gives exactness of the completed sequence. -/
theorem exact_of_lift {J Q : Type v} [NonUnitalCStarAlgebra J] [NonUnitalCStarAlgebra Q]
    {ι : J →⋆ₙₐ[ℂ] B} {π : B →⋆ₙₐ[ℂ] Q} (hι : Function.Injective ι)
    (hex : ∀ b, π b = 0 ↔ b ∈ Set.range ι) (hπ : Function.Surjective π)
    (h : ∀ t : A ⊗[ℂ] B, ∀ ε > 0, ∃ s : A ⊗[ℂ] J,
      minNorm (t - idTensor A ι s) ≤ minNorm (idTensor A π t) + ε) :
    Function.Injective (MinTensor.map A ι) ∧
      (∀ x, MinTensor.map A π x = 0 ↔ x ∈ Set.range (MinTensor.map A ι)) ∧
      Function.Surjective (MinTensor.map A π) := by
  let _ := CStarAlgebra.spectralOrder J
  have _ := CStarAlgebra.spectralOrderedRing J
  let _ := CStarAlgebra.spectralOrder B
  have _ := CStarAlgebra.spectralOrderedRing B
  have hiso := isometry_minTensorMap (A := A) hι
  have hcomp : ∀ s : A ⊗[ℂ] J, idTensor A π (idTensor A ι s) = 0 := fun s => by
    induction s with
    | tmul a j => simp [(hex (ι j)).2 ⟨j, rfl⟩]
    | add s t hs ht => rw [map_add, map_add, hs, ht, add_zero]
  refine ⟨hiso.injective, fun x => ⟨fun hx => ?_, ?_⟩, fun y => ?_⟩
  · -- the range is closed, and `x` is a limit of points of the range
    refine hiso.isClosedEmbedding.isClosed_range.closure_eq ▸ Metric.mem_closure_iff.2 ?_
    intro ε hε
    obtain ⟨_, ⟨t, rfl⟩, ht⟩ := Metric.mem_closure_iff.1
      (UniformSpace.Completion.denseRange_coe (α := AlgTensor A B) x) (ε / 4) (by positivity)
    have h1 : minNorm (idTensor A π t) ≤ ε / 4 := by
      have h2 : ‖MinTensor.map A π (t : MinTensor A B)‖ ≤ ε / 4 := by
        have h3 : MinTensor.map A π (t : MinTensor A B) =
            (algMap A π).completion ((t : MinTensor A B) - x) := by
          rw [map_sub, ← minTensorMap_eq, ← minTensorMap_eq, hx, sub_zero]
        rw [h3]
        have h4 : ‖(algMap A π).completion‖ ≤ 1 := by
          rw [NormedAddGroupHom.norm_completion]
          exact AddMonoidHom.mkNormedAddGroupHom_norm_le _ zero_le_one _
        calc _ ≤ ‖(algMap A π).completion‖ * ‖(t : MinTensor A B) - x‖ :=
              NormedAddGroupHom.le_opNorm _ _
          _ ≤ 1 * (ε / 4) := by
              gcongr; rw [← dist_eq_norm, dist_comm]; exact ht.le
          _ = ε / 4 := one_mul _
      rwa [minTensorMap_coe, UniformSpace.Completion.norm_coe] at h2
    obtain ⟨s, hs⟩ := h t (ε / 4) (by positivity)
    let s' : AlgTensor A J := s
    refine ⟨_, ⟨(s' : MinTensor A J), rfl⟩, ?_⟩
    have h5 : dist (t : MinTensor A B) (MinTensor.map A ι (s' : MinTensor A J)) ≤
        ε / 4 + ε / 4 := by
      rw [minTensorMap_coe, UniformSpace.Completion.dist_eq, dist_eq_norm]
      exact hs.trans (by gcongr)
    calc _ ≤ _ := dist_triangle x (t : MinTensor A B) _
      _ < ε := by linarith
  · rintro ⟨z, rfl⟩
    rw [minTensorMap_eq, minTensorMap_eq]
    induction z using UniformSpace.Completion.induction_on with
    | hp => apply isClosed_eq <;> fun_prop
    | ih s =>
      rw [NormedAddGroupHom.completion_coe, NormedAddGroupHom.completion_coe]
      have h1 : algMap A π (algMap A ι s) = 0 := hcomp s
      rw [h1, UniformSpace.Completion.coe_zero]
  · -- lifts with norm control, then a series
    have hsurjalg : ∀ t : A ⊗[ℂ] Q, ∃ s : A ⊗[ℂ] B, idTensor A π s = t := fun t => by
      induction t with
      | tmul a q => obtain ⟨b, rfl⟩ := hπ q; exact ⟨a ⊗ₜ b, rfl⟩
      | add s t hs ht =>
        obtain ⟨s', rfl⟩ := hs
        obtain ⟨t', rfl⟩ := ht
        exact ⟨s' + t', map_add _ _ _⟩
    let T : AddSubgroup (MinTensor A Q) :=
      (UniformSpace.Completion.toCompl : AlgTensor A Q →+ MinTensor A Q).range
    have hT : (algMap A π).completion.SurjectiveOnWith T 2 := by
      rintro _ ⟨t, rfl⟩
      rcases (norm_nonneg t).eq_or_lt with h0 | h0
      · refine ⟨0, ?_, by simp⟩
        rw [map_zero]
        exact (norm_eq_zero.1 ((UniformSpace.Completion.norm_coe t).trans h0.symm)).symm
      · obtain ⟨s, hs⟩ := hsurjalg t
        obtain ⟨j, hj⟩ := h s ‖t‖ h0
        have h1 : algMap A π (show AlgTensor A B from s - idTensor A ι j) = t := by
          show idTensor A π (s - idTensor A ι j) = t
          rw [map_sub, hcomp, sub_zero, hs]
        let u : AlgTensor A B := s - idTensor A ι j
        refine ⟨(u : MinTensor A B), ?_, ?_⟩
        · rw [NormedAddGroupHom.completion_coe, h1]; rfl
        · have h2 : ‖UniformSpace.Completion.toCompl t‖ = ‖t‖ := UniformSpace.Completion.norm_coe t
          rw [h2, UniformSpace.Completion.norm_coe]
          rw [hs] at hj
          calc _ ≤ _ := hj
            _ = 2 * ‖t‖ := by rw [two_mul]; rfl
    have hdense : y ∈ T.topologicalClosure :=
      UniformSpace.Completion.denseRange_coe (α := AlgTensor A Q) y
    obtain ⟨x, hx, -⟩ := controlled_closure_of_complete two_pos one_pos hT y hdense
    exact ⟨x, hx⟩

end PropA
