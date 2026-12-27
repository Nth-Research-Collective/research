import Challenge
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.lpSpace
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Amplifications of representations, and norms in matrix algebras

For a representation `ρ` of `A` on `H`, the matrix algebra `M_n(A)` acts on `H^n`. This gives two
facts: the form `∑ ⟪w i, ρ (M i j) (v j)⟫` is bounded by `‖M‖ ‖v‖ ‖w‖`, and `‖M‖` is the best such
bound if `ρ` is injective, or if all representations are used.
-/

open ContinuousLinearMap
open scoped InnerProduct ENNReal ComplexOrder

universe u v w

namespace PropA

section Amp

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] {H : Type w} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {n : Type v} [Fintype n] [DecidableEq n]

variable (H n) in
/-- The Hilbert sum `H^n`. -/
abbrev HSum := PiLp 2 fun _ : n => H

/-- The operator on `H^n` of a matrix over `A`. -/
noncomputable def ampFun (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n A) :
    HSum H n →L[ℂ] HSum H n :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : n => H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => ∑ j, ρ (M i j) ∘L PiLp.proj 2 (fun _ : n => H) j

omit [PartialOrder A] [StarOrderedRing A] [DecidableEq n] in
lemma ampFun_apply (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n A) (v : HSum H n) (i : n) :
    ampFun ρ M v i = ∑ j, ρ (M i j) (v j) := by
  simp [ampFun]

/-- The amplification `M_n(A) → B(H^n)` as a `*`-homomorphism. -/
noncomputable def amp (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) :
    CStarMatrix n n A →⋆ₙₐ[ℂ] (HSum H n →L[ℂ] HSum H n) where
  toFun := ampFun ρ
  map_smul' c M := by ext v i; simp [ampFun_apply, Finset.smul_sum]
  map_zero' := by ext v i; simp [ampFun_apply]
  map_add' M N := by ext v i; simp [ampFun_apply, Finset.sum_add_distrib]
  map_mul' M N := by
    ext v i
    simp only [ampFun_apply, CStarMatrix.mul_apply, map_sum, map_mul,
      mul_apply_eq_comp, sum_apply]
    rw [Finset.sum_comm]
  map_star' M := by
    refine (eq_adjoint_iff _ _).2 fun v w => ?_
    simp only [PiLp.inner_apply, ampFun_apply, sum_inner, inner_sum, CStarMatrix.star_apply,
      map_star, star_eq_adjoint, adjoint_inner_left]
    rw [Finset.sum_comm]

omit [PartialOrder A] [StarOrderedRing A] [DecidableEq n] in
lemma amp_apply (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n A) (v : HSum H n) (i : n) :
    amp ρ M v i = ∑ j, ρ (M i j) (v j) := ampFun_apply ρ M v i

/-- The form of a matrix over `A` in the representation `ρ`. -/
noncomputable def form (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n A) (v w : HSum H n) : ℂ :=
  ∑ i, ∑ j, inner ℂ (w i) (ρ (M i j) (v j))

omit [PartialOrder A] [StarOrderedRing A] [DecidableEq n] in
lemma form_eq (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n A) (v w : HSum H n) :
    form ρ M v w = inner ℂ w (amp ρ M v) := by
  simp [form, PiLp.inner_apply, amp_apply]

omit [DecidableEq n] in
/-- The form is bounded by the C*-norm of the matrix. -/
lemma norm_form_le (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n A) (v w : HSum H n) :
    ‖form ρ M v w‖ ≤ ‖M‖ * ‖v‖ * ‖w‖ := by
  rw [form_eq]
  calc ‖inner ℂ w (amp ρ M v)‖ ≤ ‖w‖ * ‖amp ρ M v‖ := norm_inner_le_norm _ _
    _ ≤ ‖w‖ * (‖amp ρ M‖ * ‖v‖) := by gcongr; exact le_opNorm _ _
    _ ≤ ‖w‖ * (‖M‖ * ‖v‖) := by gcongr; exact NonUnitalStarAlgHom.norm_apply_le (amp ρ) M
    _ = ‖M‖ * ‖v‖ * ‖w‖ := by ring

lemma opNorm_le_of_inner {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] (T : E →L[ℂ] F) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v w, ‖inner ℂ w (T v)‖ ≤ C * ‖v‖ * ‖w‖) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun v => ?_
  have h1 := h v (T v)
  rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm] at h1
  rcases (norm_nonneg (T v)).eq_or_lt with h0 | h0
  · rw [← h0]; positivity
  · nlinarith

omit [PartialOrder A] [StarOrderedRing A] [DecidableEq n] in
lemma norm_amp_le_of_form (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n A) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ v w, ‖form ρ M v w‖ ≤ C * ‖v‖ * ‖w‖) : ‖amp ρ M‖ ≤ C :=
  opNorm_le_of_inner _ hC fun v w => by rw [← form_eq]; exact h v w

omit [PartialOrder A] [StarOrderedRing A] in
lemma amp_single (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (M : CStarMatrix n n A) (i j : n) (x : H) :
    amp ρ M (WithLp.toLp 2 (Pi.single j x)) i = ρ (M i j) x := by
  rw [amp_apply, Finset.sum_eq_single j]
  · simp
  · intro k _ hk; simp [hk]
  · simp

/-- For an injective `ρ`, a bound for the form bounds the C*-norm. -/
lemma norm_le_of_form_of_injective {ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)} (hρ : Function.Injective ρ)
    (M : CStarMatrix n n A) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ v w, ‖form ρ M v w‖ ≤ C * ‖v‖ * ‖w‖) : ‖M‖ ≤ C := by
  have hinj : Function.Injective (amp (n := n) ρ) := fun M N hMN => by
    ext i j
    refine hρ (ContinuousLinearMap.ext fun x => ?_)
    rw [← amp_single, ← amp_single, hMN]
  rw [← NonUnitalStarAlgHom.norm_map (amp (n := n) ρ) hinj]
  exact norm_amp_le_of_form ρ M hC h

end Amp

section Separation

variable {A : Type u} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- Positive functionals separate a nonzero positive element from zero. -/
lemma exists_positive_functional {x : A} (hx : 0 ≤ x)
    (hx0 : x ≠ 0) : ∃ f : A →ₚ[ℂ] ℂ, f x ≠ 0 := by
  have hconv : Convex ℝ {a : A | 0 ≤ a} := fun a ha b hb s t hs ht _ =>
    add_nonneg (smul_nonneg hs ha) (smul_nonneg ht hb)
  have hnot : -x ∉ {a : A | 0 ≤ a} := fun h =>
    hx0 (le_antisymm (neg_nonneg.1 h) hx)
  obtain ⟨f, r, h1, h2⟩ := RCLike.geometric_hahn_banach_point_closed (𝕜 := ℂ) hconv
    CStarAlgebra.isClosed_nonneg hnot
  have hr : r < 0 := by simpa using h2 0 (le_refl (0 : A))
  -- the functional is nonnegative on the cone
  have hpos : ∀ a : A, 0 ≤ a → 0 ≤ (f a).re := by
    intro a ha
    by_contra hneg
    push Not at hneg
    have hs : 0 ≤ r / (f a).re := div_nonneg_of_nonpos hr.le hneg.le
    have h3 := h2 ((r / (f a).re) • a) (smul_nonneg hs ha)
    have h4 : f ((r / (f a).re) • a) = ((r / (f a).re : ℝ) : ℂ) * f a := by
      rw [← Complex.coe_smul, map_smul, smul_eq_mul]
    rw [h4] at h3
    simp only [RCLike.re_eq_complex_re, Complex.re_ofReal_mul] at h3
    rw [div_mul_cancel₀ _ hneg.ne] at h3
    exact lt_irrefl _ h3
  -- symmetrize: `F a = (f a + conj (f a*)) / 2`
  let F : A →ₗ[ℂ] ℂ :=
    { toFun := fun a => (f a + star (f (star a))) / 2
      map_add' := fun a b => by simp only [star_add, map_add]; ring
      map_smul' := fun c a => by
        simp only [star_smul, map_smul, smul_eq_mul, star_mul', star_star, RingHom.id_apply]
        ring }
  have hF : ∀ a : A, 0 ≤ a → F a = ((f a).re : ℂ) := fun a ha => by
    have hsa : star a = a := (IsSelfAdjoint.of_nonneg ha).star_eq
    show (f a + star (f (star a))) / 2 = _
    rw [hsa, Complex.star_def, Complex.add_conj]
    push_cast; ring
  refine ⟨PositiveLinearMap.mk₀ F fun a ha => ?_, ?_⟩
  · rw [hF a ha]
    exact Complex.zero_le_real.2 (hpos a ha)
  · show F x ≠ 0
    rw [hF x hx]
    have h3 : (f (-x)).re < 0 := lt_trans h1 hr
    rw [map_neg, Complex.neg_re] at h3
    exact_mod_cast (by linarith : (0 : ℝ) < (f x).re).ne'

/-- The GNS representations separate the points. -/
lemma exists_gns_ne_zero {a : A} (ha : a ≠ 0) :
    ∃ f : A →ₚ[ℂ] ℂ, f.gnsNonUnitalStarAlgHom a ≠ 0 := by
  -- use a functional that does not vanish on `(a a*)* (a a*)`
  set y := a * star a
  have hy : star y * y ≠ 0 := by
    rw [Ne, CStarRing.star_mul_self_eq_zero_iff, CStarRing.mul_star_self_eq_zero_iff]
    exact ha
  obtain ⟨f, hf⟩ := exists_positive_functional (star_mul_self_nonneg y) hy
  refine ⟨f, fun h0 => hf ?_⟩
  have h1 : f.gnsNonUnitalStarAlgHom a (f.toPreGNS (star a) : f.PreGNS) = 0 := by rw [h0]; rfl
  rw [f.gnsNonUnitalStarAlgHom_apply_coe] at h1
  have h2 : ‖f.leftMulMapPreGNS a (f.toPreGNS (star a))‖ = 0 := by
    rw [← UniformSpace.Completion.norm_coe, h1, norm_zero]
  have h3 := f.preGNS_norm_sq (f.leftMulMapPreGNS a (f.toPreGNS (star a)))
  rw [h2] at h3
  simpa [y] using h3.symm

/-- A jointly injective family of `*`-homomorphisms attains the norm. -/
lemma norm_le_of_family {D : Type*} [NonUnitalCStarAlgebra D] {ι : Type*} {E : ι → Type*}
    [∀ i, NonUnitalCStarAlgebra (E i)] (φ : ∀ i, D →⋆ₙₐ[ℂ] E i)
    (hinj : ∀ x, (∀ i, φ i x = 0) → x = 0) {C : ℝ} (hC : 0 ≤ C) (x : D)
    (h : ∀ i, ‖φ i x‖ ≤ C) : ‖x‖ ≤ C := by
  have hmem : ∀ y : D, Memℓp (fun i => φ i y) ∞ := fun y =>
    memℓp_infty ⟨‖y‖, by rintro _ ⟨i, rfl⟩; exact NonUnitalStarAlgHom.norm_apply_le (φ i) y⟩
  let Ψ : D →⋆ₙₐ[ℂ] lp E ∞ :=
    { toFun := fun y => ⟨fun i => φ i y, hmem y⟩
      map_smul' := fun c y => by ext1; funext i; exact map_smul (φ i) c y
      map_zero' := by ext1; funext i; exact map_zero (φ i)
      map_add' := fun y z => by ext1; funext i; exact map_add (φ i) y z
      map_mul' := fun y z => by ext1; funext i; exact map_mul (φ i) y z
      map_star' := fun y => by ext1; funext i; exact map_star (φ i) y }
  have hΨ : Function.Injective Ψ := by
    rw [injective_iff_map_eq_zero]
    exact fun y hy => hinj y fun i => congrFun (congrArg Subtype.val hy) i
  rw [← NonUnitalStarAlgHom.norm_map Ψ hΨ]
  exact lp.norm_le_of_forall_le hC h

variable {n : Type v} [Fintype n] [DecidableEq n]

/-- A bound for the forms in all representations bounds the C*-norm of a matrix. -/
lemma norm_le_of_form (M : CStarMatrix n n A) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (ρ : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)) (v w : HSum H n), ‖form ρ M v w‖ ≤ C * ‖v‖ * ‖w‖) :
    ‖M‖ ≤ C := by
  refine norm_le_of_family (fun f : A →ₚ[ℂ] ℂ => amp (n := n) f.gnsNonUnitalStarAlgHom)
    (fun N hN => ?_) hC M fun f => norm_amp_le_of_form _ M hC (h _ f.gnsNonUnitalStarAlgHom)
  ext i j
  by_contra hij
  obtain ⟨f, hf⟩ := exists_gns_ne_zero hij
  refine hf (ContinuousLinearMap.ext fun x => ?_)
  have h2 := amp_single f.gnsNonUnitalStarAlgHom N i j x
  rw [hN f] at h2
  exact h2.symm

end Separation

end PropA
