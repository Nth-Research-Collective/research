import Lift

/-!
# Exactness of the reduced group C*-algebra from finite-propagation kernels

This is the direction of Ozawa's criterion that the paper uses. A `KernelData` for `G` gives, for
each finite set and tolerance, unit vectors `ξ_s` whose inner products are close to one along the
finite set, and whose supports meet only at bounded distance. The kernel `⟨ξ_r, ξ_s⟩` cuts an
element of `ℂ[G] ⊗ B` into compressions to translates of one finite set `E`, and all these
compressions have the same matrix.
-/

open Finset
open scoped TensorProduct ComplexOrder

universe u v w

namespace PropA

/-- The kernels that Ozawa's criterion needs, written through unit vectors. -/
def KernelData (G : Type u) [Group G] : Prop :=
  ∀ (F : Finset G) (ε : ℝ), 0 < ε → ∃ (I : Type u) (ξ : G → I →₀ ℝ) (E : Finset G),
    (∀ s, ∑ z ∈ (ξ s).support, ξ s z ^ 2 = 1) ∧
    (∀ z r s, ξ r z ≠ 0 → ξ s z ≠ 0 → r * s⁻¹ ∈ E) ∧
    ∀ g ∈ F, ∀ s, |1 - ∑ z ∈ (ξ s).support, ξ (g * s) z * ξ s z| ≤ ε

section Form

variable {G : Type u} [Group G] {B : Type v} [NonUnitalCStarAlgebra B] {K : Type v}
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  (σ : B →⋆ₙₐ[ℂ] (K →L[ℂ] K)) (b : G → B)

/-- The form of `∑ λ_g ⊗ b_g` on vectors supported in the finite set `S`. -/
noncomputable def gform (S : Finset G) (k l : G → K) : ℂ :=
  ∑ r ∈ S, ∑ s ∈ S, inner ℂ (l r) (σ (b (r * s⁻¹)) (k s))

/-- The matrix `[b_{e e'⁻¹}]` over a finite set `E`. -/
def gmat (E : Finset G) : CStarMatrix E E B :=
  CStarMatrix.ofMatrix fun e e' => b (e * (e' : G)⁻¹)

omit [NonUnitalCStarAlgebra B] in
lemma gmat_apply (E : Finset G) (e e' : E) : gmat b E e e' = b (e * (e' : G)⁻¹) := rfl

/-- The square norm of a vector on `S`. -/
noncomputable def sqn (S : Finset G) (k : G → K) : ℝ := ∑ s ∈ S, ‖k s‖ ^ 2

omit [Group G] [InnerProductSpace ℂ K] [CompleteSpace K] in
lemma sqn_nonneg (S : Finset G) (k : G → K) : 0 ≤ sqn S k :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Sums over `S` move to sums over `E`, if the terms live on `E s₀`. -/
lemma sum_translate [DecidableEq G] {M : Type*} [AddCommMonoid M] (S E : Finset G) (s₀ : G)
    (f : G → M) (h : ∀ s ∈ S, f s ≠ 0 → s * s₀⁻¹ ∈ E) :
    ∑ s ∈ S, f s = ∑ e : E, if (e : G) * s₀ ∈ S then f (e * s₀) else 0 := by
  rw [Finset.sum_coe_sort E fun e => if e * s₀ ∈ S then f (e * s₀) else 0, ← Finset.sum_filter]
  symm
  refine Finset.sum_bij_ne_zero (fun e _ _ => e * s₀) (fun e he _ => (Finset.mem_filter.1 he).2)
    (fun _ _ _ _ _ _ h => mul_right_cancel h) (fun s hs hne => ?_) fun _ _ _ => rfl
  exact ⟨s * s₀⁻¹, by simp [h s hs hne, hs], by simpa using hne, by simp⟩

variable [PartialOrder B] [StarOrderedRing B]

/-- Vectors supported in one translate of `E` see only the matrix over `E`. -/
lemma norm_gform_le_of_translate [DecidableEq G] (S E : Finset G) (s₀ : G) (k l : G → K)
    (hk : ∀ s ∈ S, k s ≠ 0 → s * s₀⁻¹ ∈ E) (hl : ∀ s ∈ S, l s ≠ 0 → s * s₀⁻¹ ∈ E) :
    ‖gform σ b S k l‖ ≤ ‖gmat b E‖ * √(sqn S k) * √(sqn S l) := by
  let v : (G → K) → HSum K E := fun k =>
    WithLp.toLp 2 fun e => if (e : G) * s₀ ∈ S then k (e * s₀) else 0
  have hnorm : ∀ k : G → K, (∀ s ∈ S, k s ≠ 0 → s * s₀⁻¹ ∈ E) → ‖v k‖ = √(sqn S k) := by
    intro k hk
    rw [PiLp.norm_eq_of_L2]
    congr 1
    rw [sqn, sum_translate S E s₀ (fun s => ‖k s‖ ^ 2) fun s hs h => hk s hs (by
      rintro h0; exact h (by simp [h0]))]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [v]; split_ifs <;> simp
  have hform : gform σ b S k l = form σ (gmat b E) (v k) (v l) := by
    unfold gform form
    rw [sum_translate S E s₀ (fun r => ∑ s ∈ S, inner ℂ (l r) (σ (b (r * s⁻¹)) (k s)))
      fun r hr h => hl r hr (by rintro h0; exact h (by simp [h0]))]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs with he
    · rw [sum_translate S E s₀ (fun s => inner ℂ (l (e * s₀)) (σ (b (e * s₀ * s⁻¹)) (k s)))
        fun r hr h => hk r hr (by rintro h0; exact h (by simp [h0]))]
      refine Finset.sum_congr rfl fun e' _ => ?_
      simp only [v, he, ite_true, gmat_apply]
      split_ifs <;> simp
    · simp [v, he]
  rw [hform, ← hnorm k hk, ← hnorm l hl]
  exact norm_form_le σ _ _ _

omit [PartialOrder B] [StarOrderedRing B] in
omit [InnerProductSpace ℂ K] [CompleteSpace K] in
/-- The Schur test for a kernel that depends only on `r s⁻¹`. -/
lemma sum_conv_le [DecidableEq G] (S F : Finset G) (c : G → ℝ) (hc : ∀ g, 0 ≤ c g)
    (hF : ∀ g ∉ F, c g = 0) (k l : G → K) :
    ∑ r ∈ S, ∑ s ∈ S, c (r * s⁻¹) * (‖l r‖ * ‖k s‖) ≤
      (∑ g ∈ F, c g) * √(sqn S k) * √(sqn S l) := by
  let P : G → Finset (G × G) := fun g => (S ×ˢ S).filter fun p => p.1 * p.2⁻¹ = g
  have hP : ∀ g, ∑ p ∈ P g, ‖l p.1‖ * ‖k p.2‖ ≤ √(sqn S k) * √(sqn S l) := fun g => by
    have h1 : ∑ p ∈ P g, ‖l p.1‖ ^ 2 ≤ sqn S l := by
      rw [← Finset.sum_image (f := fun r => ‖l r‖ ^ 2) (g := Prod.fst)]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => sq_nonneg _
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
        exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).1
      · intro p hp q hq hpq
        have hp' := (Finset.mem_filter.1 hp).2
        have hq' := (Finset.mem_filter.1 hq).2
        refine Prod.ext hpq ?_
        rw [← hq', hpq] at hp'
        exact inv_injective (mul_left_cancel hp')
    have h2 : ∑ p ∈ P g, ‖k p.2‖ ^ 2 ≤ sqn S k := by
      rw [← Finset.sum_image (f := fun r => ‖k r‖ ^ 2) (g := Prod.snd)]
      · refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) fun _ _ _ => sq_nonneg _
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hr
        exact (Finset.mem_product.1 (Finset.mem_filter.1 hp).1).2
      · intro p hp q hq hpq
        have hp' := (Finset.mem_filter.1 hp).2
        have hq' := (Finset.mem_filter.1 hq).2
        refine Prod.ext ?_ hpq
        rw [← hq', hpq] at hp'
        exact mul_right_cancel hp'
    calc ∑ p ∈ P g, ‖l p.1‖ * ‖k p.2‖
        ≤ √(∑ p ∈ P g, ‖l p.1‖ ^ 2) * √(∑ p ∈ P g, ‖k p.2‖ ^ 2) :=
          Real.sum_mul_le_sqrt_mul_sqrt _ _ _
      _ ≤ √(sqn S l) * √(sqn S k) := by gcongr
      _ = _ := mul_comm _ _
  have hc' : ∀ h : G, c h = ∑ g ∈ F, if h = g then c g else 0 := fun h => by
    rw [Finset.sum_ite_eq]
    split_ifs with hh
    · rfl
    · exact hF h hh
  calc ∑ r ∈ S, ∑ s ∈ S, c (r * s⁻¹) * (‖l r‖ * ‖k s‖)
      = ∑ p ∈ S ×ˢ S, ∑ g ∈ F, if p.1 * p.2⁻¹ = g then c g * (‖l p.1‖ * ‖k p.2‖) else 0 := by
        rw [← Finset.sum_product' (f := fun r s => c (r * s⁻¹) * (‖l r‖ * ‖k s‖))]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [hc', Finset.sum_mul]
        exact Finset.sum_congr rfl fun g _ => by rw [ite_mul, zero_mul]
    _ = ∑ g ∈ F, c g * ∑ p ∈ P g, ‖l p.1‖ * ‖k p.2‖ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum]
    _ ≤ ∑ g ∈ F, c g * (√(sqn S k) * √(sqn S l)) :=
        Finset.sum_le_sum fun g _ => mul_le_mul_of_nonneg_left (hP g) (hc g)
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

/-- The kernel estimate: up to a small multiple of `∑ ‖b_g‖`, the form is bounded by the norm of
one finite matrix. -/
lemma norm_gform_le [DecidableEq G] (F : Finset G) (hF : ∀ g ∉ F, b g = 0) {ε : ℝ} (hε : 0 ≤ ε)
    {I : Type u} (ξ : G → I →₀ ℝ) (E : Finset G) (h1 : ∀ s, ∑ z ∈ (ξ s).support, ξ s z ^ 2 = 1)
    (h2 : ∀ z r s, ξ r z ≠ 0 → ξ s z ≠ 0 → r * s⁻¹ ∈ E)
    (h3 : ∀ g ∈ F, ∀ s, |1 - ∑ z ∈ (ξ s).support, ξ (g * s) z * ξ s z| ≤ ε)
    (S : Finset G) (k l : G → K) :
    ‖gform σ b S k l‖ ≤ (‖gmat b E‖ + ε * ∑ g ∈ F, ‖b g‖) * √(sqn S k) * √(sqn S l) := by
  classical
  let W : Finset I := S.biUnion fun s => (ξ s).support
  have hW : ∀ s ∈ S, (ξ s).support ⊆ W := fun s hs =>
    Finset.subset_biUnion_of_mem (fun s => (ξ s).support) hs
  let u : G → G → ℝ := fun r s => ∑ z ∈ W, ξ r z * ξ s z
  have hu : ∀ r, ∀ s ∈ S, u r s = ∑ z ∈ (ξ s).support, ξ r z * ξ s z := fun r s hs => by
    refine (Finset.sum_subset (hW s hs) fun z _ hz => ?_).symm
    rw [Finsupp.notMem_support_iff.1 hz, mul_zero]
  have hone : ∀ s ∈ S, ∑ z ∈ W, ξ s z ^ 2 = 1 := fun s hs => by
    rw [← h1 s]
    refine (Finset.sum_subset (hW s hs) fun z _ hz => ?_).symm
    rw [Finsupp.notMem_support_iff.1 hz]; norm_num
  -- split `1 = u + (1 - u)`
  have hsplit : gform σ b S k l =
      ∑ z ∈ W, gform σ b S (fun s => (ξ s z : ℂ) • k s) (fun s => (ξ s z : ℂ) • l s) +
        ∑ r ∈ S, ∑ s ∈ S, ((1 - u r s : ℝ) : ℂ) * inner ℂ (l r) (σ (b (r * s⁻¹)) (k s)) := by
    have e1 : ∑ z ∈ W, gform σ b S (fun s => (ξ s z : ℂ) • k s) (fun s => (ξ s z : ℂ) • l s) =
        ∑ r ∈ S, ∑ s ∈ S, (u r s : ℂ) * inner ℂ (l r) (σ (b (r * s⁻¹)) (k s)) := by
      unfold gform
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [u, Complex.ofReal_sum, Finset.sum_mul, map_smul, inner_smul_left,
        inner_smul_right, Complex.conj_ofReal, Complex.ofReal_mul, mul_assoc]
      exact Finset.sum_congr rfl fun z _ => by ring
    rw [e1, gform, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    push_cast; ring
  -- the compressions
  have hsq : ∀ k : G → K, ∑ z ∈ W, sqn S (fun s => (ξ s z : ℂ) • k s) = sqn S k := fun k => by
    unfold sqn
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    calc ∑ z ∈ W, ‖(ξ s z : ℂ) • k s‖ ^ 2 = ∑ z ∈ W, ξ s z ^ 2 * ‖k s‖ ^ 2 := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [norm_smul, Complex.norm_real, mul_pow, Real.norm_eq_abs, sq_abs]
      _ = ‖k s‖ ^ 2 := by rw [← Finset.sum_mul, hone s hs, one_mul]
  have hA : ‖∑ z ∈ W, gform σ b S (fun s => (ξ s z : ℂ) • k s) (fun s => (ξ s z : ℂ) • l s)‖ ≤
      ‖gmat b E‖ * (√(sqn S k) * √(sqn S l)) := by
    calc _ ≤ ∑ z ∈ W, ‖gform σ b S (fun s => (ξ s z : ℂ) • k s) fun s => (ξ s z : ℂ) • l s‖ :=
          norm_sum_le _ _
      _ ≤ ∑ z ∈ W, ‖gmat b E‖ * (√(sqn S (fun s => (ξ s z : ℂ) • k s)) *
            √(sqn S (fun s => (ξ s z : ℂ) • l s))) := by
          refine Finset.sum_le_sum fun z hz => ?_
          obtain ⟨s₀, _, hs₀⟩ := Finset.mem_biUnion.1 hz
          have hz0 := Finsupp.mem_support_iff.1 hs₀
          have hsupp : ∀ k : G → K, ∀ s ∈ S, (ξ s z : ℂ) • k s ≠ 0 → s * s₀⁻¹ ∈ E :=
            fun k s _ hne => h2 z s s₀ (fun h0 => hne (by simp [h0])) hz0
          rw [← mul_assoc]
          exact norm_gform_le_of_translate σ b S E s₀ _ _ (hsupp k) (hsupp l)
      _ ≤ ‖gmat b E‖ * (√(sqn S k) * √(sqn S l)) := by
          rw [← Finset.mul_sum, ← hsq k, ← hsq l]
          gcongr
          exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => sqn_nonneg _ _) fun _ => sqn_nonneg _ _
  have hBd : ‖∑ r ∈ S, ∑ s ∈ S, ((1 - u r s : ℝ) : ℂ) *
      inner ℂ (l r) (σ (b (r * s⁻¹)) (k s))‖ ≤
        (∑ g ∈ F, ε * ‖b g‖) * √(sqn S k) * √(sqn S l) := by
    refine le_trans ?_ (sum_conv_le S F (fun g => ε * ‖b g‖) (fun g => by positivity)
      (fun g hg => by simp [hF g hg]) k l)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s hs => ?_)
    by_cases hg : r * s⁻¹ ∈ F
    · have h4 : |1 - u r s| ≤ ε := by
        have := h3 _ hg s
        rw [hu r s hs]
        simpa using this
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
      refine mul_le_mul h4 ?_ (norm_nonneg _) hε
      calc ‖(inner ℂ (l r) (σ (b (r * s⁻¹)) (k s)) : ℂ)‖
          ≤ ‖l r‖ * ‖σ (b (r * s⁻¹)) (k s)‖ := norm_inner_le_norm _ _
        _ ≤ ‖l r‖ * (‖b (r * s⁻¹)‖ * ‖k s‖) := by
            gcongr
            refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
            gcongr
            exact NonUnitalStarAlgHom.norm_apply_le σ _
        _ = ‖b (r * s⁻¹)‖ * (‖l r‖ * ‖k s‖) := by ring
    · rw [hF _ hg]; simp
  rw [hsplit]
  refine (norm_add_le _ _).trans ((add_le_add hA hBd).trans (le_of_eq ?_))
  rw [← Finset.mul_sum]; ring

end Form

end PropA
