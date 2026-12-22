import LeeYang.Core
import LeeYang.Decomp

/-! The Lee-Yang theorem for rotors (Theorems 1.1 and 1.2) and Corollary 5.2. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

universe u

variable {m : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- The partition function (1.1) of the `D`-rotor model, `D = m + 2`.  The sum over unordered pairs
`{x, y}` is written as half the sum over ordered pairs with `x ≠ y`; `J` is symmetric. -/
noncomputable def Zrot (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) : ℂ :=
  ∫ s : V → Sph m, Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * dot (cvec (s x)) (cvec (s y))) +
      ∑ x, dot (h x) (cvec (s x))) ∂(Measure.pi fun _ => sigma m)

/-- The partition function with the couplings `J s₁ s₁' + s_⊥·K s_⊥'` of Theorem 1.2. -/
noncomputable def Zan (J : V → V → ℝ) (K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (h : V → Fin (m + 2) → ℂ) : ℂ :=
  ∫ s : V → Sph m, Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else aform (J x y) (K x y) (cvec (s x)) (cvec (s y))) +
      ∑ x, dot (h x) (cvec (s x))) ∂(Measure.pi fun _ => sigma m)

/-- The couplings as a finite family of orthogonal pair couplings. -/
theorem exists_bonds (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hK : ∀ x y (u : Fin (m + 1) → ℝ), ∑ i, ((K x y).mulVec u) i ^ 2 ≤ J x y ^ 2 * ∑ i, u i ^ 2) :
    ∃ (B : Type u) (_ : Fintype B) (a b : B → V) (c : B → ℝ)
      (R : B → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), (∀ e, 0 ≤ c e) ∧
      (∀ e, (R e).transpose * R e = 1) ∧ ∀ s : V → Sph m,
        1 / 2 * ∑ x, ∑ y, (if x = y then 0 else aform (J x y) (K x y) (cvec (s x)) (cvec (s y))) =
          ∑ e, (c e : ℂ) * bform (R e) (cvec (s (a e))) (cvec (s (b e))) := by
  choose ι hι θ R h1 h2 h3 using fun x y => coupling_decomp (hJ x y) (K x y) (hK x y)
  refine ⟨(p : V × V) × ι p.1 p.2, inferInstance, fun e => e.1.1, fun e => e.1.2,
    fun e => if e.1.1 = e.1.2 then 0 else 1 / 2 * θ e.1.1 e.1.2 e.2, fun e => R e.1.1 e.1.2 e.2,
    fun e => ?_, fun e => h2 _ _ _, fun s => ?_⟩
  · show 0 ≤ (if e.1.1 = e.1.2 then (0 : ℝ) else 1 / 2 * θ e.1.1 e.1.2 e.2)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (h1 _ _ _)
  · rw [Fintype.sum_sigma, Fintype.sum_prod_type, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases h : x = y
    · simp [h]
    · simp only [if_neg h, h3, mul_sum]
      exact sum_congr rfl fun i _ => by push_cast; ring

/-- **Theorem 1.2**, first statement. -/
theorem aniso_ne_zero (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hK : ∀ x y (u : Fin (m + 1) → ℝ), ∑ i, ((K x y).mulVec u) i ^ 2 ≤ J x y ^ 2 * ∑ i, u i ^ 2)
    (h : V → Fin (m + 2) → ℂ) (hh : ∀ x, h x ∈ Omega m) : Zan J K h ≠ 0 := by
  obtain ⟨B, hB, a, b, c, R, h1, h2, h3⟩ := exists_bonds J hJ K hK
  choose ζ v h4 h5 h6 using fun x => tube_decomp (hh x)
  let d : CData m V B (V × DIdx m) := ⟨a, b, c, R, fun p => p.1, fun p => v p.1 p.2⟩
  have hd : d.Good := ⟨h1, h2, fun p => h5 _ _⟩
  have := d.main hd (fun p => ζ p.1 p.2) fun p => h4 _ _
  convert this using 1
  unfold Zan CData.Z
  congr 1; funext s; congr 1
  rw [h3, CData.H]
  congr 1
  rw [Fintype.sum_prod_type]
  exact sum_congr rfl fun x _ => h6 x _

/-! ### Symmetries -/

theorem spins_map (U : (EuclideanSpace ℝ (Fin (m + 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (m + 2))))
    {F : (V → Sph m) → ℂ} (hF : Continuous F) :
    ∫ s : V → Sph m, F (fun x => sphMap U (s x)) ∂(Measure.pi fun _ => sigma m) =
      ∫ s : V → Sph m, F s ∂(Measure.pi fun _ => sigma m) := by
  have h := measurePreserving_pi (fun _ : V => sigma m) (fun _ : V => sigma m)
    (f := fun _ => sphMap U) fun _ => sigma_invariant U
  conv_rhs => rw [← h.map_eq]
  rw [integral_map h.measurable.aemeasurable hF.aestronglyMeasurable]

theorem cvec_neg (s : Sph m) :
    cvec (sphMap (LinearIsometryEquiv.neg ℝ) s) = fun j => -cvec s j := by
  funext j
  show (((-(s : EuclideanSpace ℝ (Fin (m + 2)))) j : ℝ) : ℂ) = -(((s : EuclideanSpace ℝ (Fin (m + 2))) j : ℝ) : ℂ)
  simp

theorem dot_neg_neg (s s' : Fin (m + 2) → ℂ) : dot (fun j => -s j) (fun j => -s' j) = dot s s' := by
  simp [dot]

theorem dot_neg_right (s s' : Fin (m + 2) → ℂ) : dot s (fun j => -s' j) = -dot s s' := by
  simp [dot]

theorem aform_neg (J : ℝ) (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s s' : Fin (m + 2) → ℂ) :
    aform J K (fun j => -s j) (fun j => -s' j) = aform J K s s' := by simp [aform]

theorem continuous_dot (h : Fin (m + 2) → ℂ) (x : V) :
    Continuous fun s : V → Sph m => dot h (cvec (s x)) := by
  unfold dot
  exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_cvec_apply x j)

theorem continuous_aform (J : ℝ) (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (x y : V) :
    Continuous fun s : V → Sph m => aform J K (cvec (s x)) (cvec (s y)) := by
  unfold aform
  exact (continuous_const.mul ((continuous_cvec_apply x 0).mul (continuous_cvec_apply y 0))).add
    (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      (continuous_cvec_apply x _).mul (continuous_const.mul (continuous_cvec_apply y _)))

theorem Zan_cont (J : V → V → ℝ) (K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (h : V → Fin (m + 2) → ℂ) : Continuous fun s : V → Sph m => Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else aform (J x y) (K x y) (cvec (s x)) (cvec (s y))) +
      ∑ x, dot (h x) (cvec (s x))) := by
  refine Complex.continuous_exp.comp ((continuous_const.mul (continuous_finsetSum _ fun x _ =>
    continuous_finsetSum _ fun y _ => ?_)).add (continuous_finsetSum _ fun x _ => continuous_dot _ x))
  split_ifs
  · exact continuous_const
  · exact continuous_aform _ _ x y

theorem Zan_neg (J : V → V → ℝ) (K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (h : V → Fin (m + 2) → ℂ) : Zan J K (fun x j => -h x j) = Zan J K h := by
  unfold Zan
  rw [← spins_map (LinearIsometryEquiv.neg ℝ) (Zan_cont J K fun x j => -h x j)]
  congr 1; funext s
  simp only [cvec_neg, aform_neg, dot_neg_neg]

/-- **Theorem 1.2**, second statement: in the field `z c_x e₁`, `c_x ≥ 0`, every zero is purely
imaginary. -/
theorem aniso_zeros (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y)
    (K : V → V → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hK : ∀ x y (u : Fin (m + 1) → ℝ), ∑ i, ((K x y).mulVec u) i ^ 2 ≤ J x y ^ 2 * ∑ i, u i ^ 2)
    (c : V → ℝ) (hc : ∀ x, 0 ≤ c x) (z : ℂ)
    (hz : Zan J K (fun x j => z * c x * (if j = 0 then 1 else 0)) = 0) : z.re = 0 := by
  classical
  have key : ∀ z : ℂ, 0 < z.re → Zan J K (fun x j => z * c x * (if j = 0 then 1 else 0)) ≠ 0 := by
    intro z hz
    obtain ⟨B, hB, a, b, cc, R, h1, h2, h3⟩ := exists_bonds J hJ K hK
    let d : CData m V B {x // 0 < c x} := ⟨a, b, cc, R, fun p => p.1, fun _ _ => 0⟩
    have hd : d.Good := ⟨h1, h2, fun p => by simp [d]⟩
    have := d.main hd (fun p => z * c p.1) fun p => by
      rw [mul_comm, Complex.re_ofReal_mul]; exact mul_pos p.2 hz
    convert this using 1
    unfold Zan CData.Z
    congr 1; funext s; congr 1
    rw [h3, CData.H]
    congr 1
    have e1 : ∀ x, dot (fun j => z * c x * (if j = 0 then 1 else 0)) (cvec (s x)) =
        z * c x * cvec (s x) 0 := by intro x; simp [dot]
    simp only [e1, d, gform]
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x => 0 < c x) fun x => z * c x * cvec (s x) 0]
    rw [sum_eq_zero (s := (univ : Finset {x // ¬ 0 < c x})), add_zero]
    · exact sum_congr rfl fun x _ => by simp
    · intro x _
      have : c x.1 = 0 := le_antisymm (not_lt.1 x.2) (hc _)
      simp [this]
  rcases lt_trichotomy z.re 0 with h | h | h
  · exfalso
    refine key (-z) (by simpa using h) ?_
    refine Eq.trans ?_ hz
    rw [← Zan_neg]
    congr 1; funext x j; ring
  · exact h
  · exact absurd hz (key z h)

/-! ### The isotropic model -/

theorem dot_eq_aform (J : ℝ) (s s' : Fin (m + 2) → ℂ) :
    J * dot s s' = aform J (J • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) s s' := by
  rw [dot, aform, Fin.sum_univ_succ, mul_add, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ hj => by simp [Matrix.one_apply_ne hj.symm]) (by simp)]
  simp; ring

theorem Zrot_eq (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) :
    Zrot J h = Zan J (fun x y => J x y • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) h := by
  simp only [Zrot, Zan, dot_eq_aform]

theorem iso_norm (J : ℝ) (u : Fin (m + 1) → ℝ) :
    ∑ i, ((J • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)).mulVec u) i ^ 2 ≤
      J ^ 2 * ∑ i, u i ^ 2 := by
  simp [Matrix.smul_mulVec, mul_pow, ← mul_sum]

/-- **Theorem 1.1**, first statement: the partition function of the `D`-rotor model on any finite
graph with ferromagnetic couplings does not vanish when all fields are in `Ω`. -/
theorem main_ne_zero (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (h : V → Fin (m + 2) → ℂ)
    (hh : ∀ x, h x ∈ Omega m) : Zrot J h ≠ 0 := by
  rw [Zrot_eq]; exact aniso_ne_zero J hJ _ (fun x y u => iso_norm _ u) h hh

theorem dot_isometry (U : (EuclideanSpace ℝ (Fin (m + 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (m + 2))))
    (x y : EuclideanSpace ℝ (Fin (m + 2))) :
    ∑ j, ((U x j : ℝ) : ℂ) * ((U y j : ℝ) : ℂ) = ∑ j, ((x j : ℝ) : ℂ) * ((y j : ℝ) : ℂ) := by
  have h := U.inner_map_map y x
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at h
  exact_mod_cast h

theorem Zrot_cont (J : V → V → ℝ) (h : V → Fin (m + 2) → ℂ) :
    Continuous fun s : V → Sph m => Complex.exp
    (1 / 2 * ∑ x, ∑ y, (if x = y then 0 else J x y * dot (cvec (s x)) (cvec (s y))) +
      ∑ x, dot (h x) (cvec (s x))) := by
  simp only [dot_eq_aform]
  exact Zan_cont J (fun x y => J x y • (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) h

/-- Rotation invariance for fields that are complex multiples of real vectors. -/
theorem Zrot_rot (J : V → V → ℝ)
    (U : (EuclideanSpace ℝ (Fin (m + 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (m + 2))))
    (w : V → ℂ) (e : EuclideanSpace ℝ (Fin (m + 2))) :
    Zrot J (fun x j => w x * ((U e j : ℝ) : ℂ)) = Zrot J (fun x j => w x * ((e j : ℝ) : ℂ)) := by
  unfold Zrot
  rw [← spins_map U (Zrot_cont J fun x j => w x * ((U e j : ℝ) : ℂ))]
  congr 1; funext s
  have h1 : ∀ x y, dot (cvec (sphMap U (s x))) (cvec (sphMap U (s y))) =
      dot (cvec (s x)) (cvec (s y)) := fun x y => dot_isometry U _ _
  have h2 : ∀ x, dot (fun j => w x * ((U e j : ℝ) : ℂ)) (cvec (sphMap U (s x))) =
      dot (fun j => w x * ((e j : ℝ) : ℂ)) (cvec (s x)) := by
    intro x
    simp only [dot, mul_assoc, ← mul_sum]
    congr 1
    exact dot_isometry U _ _
  simp only [h1, h2]

/-- An isometry that maps a unit vector to `e₁`. -/
theorem exists_iso (e : EuclideanSpace ℝ (Fin (m + 2))) (he : ‖e‖ = 1) :
    ∃ U : (EuclideanSpace ℝ (Fin (m + 2))) ≃ₗᵢ[ℝ] (EuclideanSpace ℝ (Fin (m + 2))),
      ∀ j, U e j = if j = 0 then 1 else 0 := by
  classical
  have h1 : Orthonormal ℝ (({0} : Set (Fin (m + 2))).restrict fun _ => e) := by
    refine ⟨fun _ => he, ?_⟩
    rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
    exact absurd (Subtype.ext ((Set.mem_singleton_iff.1 hi).trans (Set.mem_singleton_iff.1 hj).symm)) hij
  obtain ⟨b, hb⟩ := h1.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨b.repr, fun j => ?_⟩
  have h2 : e = b 0 := (hb 0 rfl).symm
  rw [h2, b.repr_self, PiLp.single_apply]

/-- **Theorem 1.1**, second statement: in the field `z c_x e` with `c_x ≥ 0` and a real unit vector
`e`, every zero of `z ↦ Z` is purely imaginary. -/
theorem main_zeros (J : V → V → ℝ) (hJ : ∀ x y, 0 ≤ J x y) (c : V → ℝ) (hc : ∀ x, 0 ≤ c x)
    (e : EuclideanSpace ℝ (Fin (m + 2))) (he : ‖e‖ = 1) (z : ℂ)
    (hz : Zrot J (fun x j => z * c x * ((e j : ℝ) : ℂ)) = 0) : z.re = 0 := by
  obtain ⟨U, hU⟩ := exists_iso e he
  rw [← Zrot_rot J U (fun x => z * c x) e, Zrot_eq] at hz
  refine aniso_zeros (m := m) J hJ (fun x y => J x y • 1) (fun x y u => iso_norm _ u) c hc z ?_
  refine Eq.trans ?_ hz
  congr 1; funext x j; rw [hU]; split_ifs <;> simp

/-! ### Corollary 5.2 -/

/-- **Corollary 5.2.**  For a finite family of pairs, all zeros of
`z ↦ ∫ ∏ (1 + ε s·s')^m ∏ (1 + z c_x s_{x,1})^{k_x}` are purely imaginary. -/
theorem finite_zeros {B : Type*} [Fintype B] (a b : B → V) (ε : B → ℝ) (hε0 : ∀ e, 0 ≤ ε e)
    (hε1 : ∀ e, ε e ≤ 1) (k : B → ℕ) (c : V → ℝ) (hc : ∀ x, 0 ≤ c x) (l : V → ℕ) (z : ℂ)
    (hz : ∫ s : V → Sph m, (∏ e, (1 + ε e * dot (cvec (s (a e))) (cvec (s (b e)))) ^ k e) *
      ∏ x, (1 + z * c x * cvec (s x) 0) ^ l x ∂(Measure.pi fun _ => sigma m) = 0) : z.re = 0 := by
  classical
  have hb1 : ∀ s s' : Fin (m + 2) → ℂ, bform 1 s s' = dot s s' := by
    intro s s'
    have := dot_eq_aform (m := m) 1 s s'
    rw [Complex.ofReal_one, one_mul, one_smul] at this
    rw [this, bform_eq, aform, Complex.ofReal_one, one_mul]
  have key : ∀ z : ℂ, 0 < z.re →
      ∫ s : V → Sph m, (∏ e, (1 + ε e * dot (cvec (s (a e))) (cvec (s (b e)))) ^ k e) *
        ∏ x, (1 + z * c x * cvec (s x) 0) ^ l x ∂(Measure.pi fun _ => sigma m) ≠ 0 := by
    intro z hz
    have := poly_ne_zero (m := m) a b ε hε0 hε1 (fun _ => 1) (fun _ => by simp) k
      (S := {x // 0 < c x}) (fun p => p.1) (fun _ _ => 0) (fun _ => by simp) (fun p => l p.1)
      (fun p => z * c p.1) (fun p => by
        rw [mul_comm, Complex.re_ofReal_mul]; exact mul_pos p.2 hz)
    convert this using 1
    congr 1; funext s
    simp only [hb1, gform]
    congr 1
    rw [← Fintype.prod_subtype_mul_prod_subtype (fun x => 0 < c x)
      fun x => (1 + z * c x * cvec (s x) 0) ^ l x]
    rw [prod_eq_one (s := (univ : Finset {x // ¬ 0 < c x})), mul_one]
    · exact prod_congr rfl fun x _ => by simp
    · intro x _
      have : c x.1 = 0 := le_antisymm (not_lt.1 x.2) (hc _)
      simp [this]
  rcases lt_trichotomy z.re 0 with h | h | h
  · exfalso
    refine key (-z) (by simpa using h) ?_
    refine Eq.trans ?_ hz
    rw [← spins_map (V := V) (m := m) (LinearIsometryEquiv.neg ℝ) (F := fun s =>
      (∏ e, (1 + ε e * dot (cvec (s (a e))) (cvec (s (b e)))) ^ k e) *
        ∏ x, (1 + z * c x * cvec (s x) 0) ^ l x)]
    · congr 1; funext s
      simp only [cvec_neg, dot_neg_neg]
      congr 1
      exact prod_congr rfl fun x _ => by ring
    · refine (continuous_finsetProd _ fun e _ => ?_).mul (continuous_finsetProd _ fun x _ => ?_)
      · simp only [← hb1]
        exact (continuous_const.add (continuous_const.mul (continuous_bform _ _ _))).pow _
      · exact (continuous_const.add (continuous_const.mul (continuous_cvec_apply x 0))).pow _
  · exact h
  · exact absurd hz (key z h)

end LeeYang
