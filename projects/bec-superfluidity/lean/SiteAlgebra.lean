import PhysicalPhase
import Cone

/-! Site operators: commutation, particle number and entries. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker
open Matrix Challenge

namespace Bec.SiteAlgebra

open LocalFold ProductFold OccupationFold PhysicalPhase Cone

variable {X : Type} [Fintype X] [DecidableEq X]

/-- One copy placed in the first slot of the rung space. -/
def emb : Challenge.Op X →+* ProductFold.Op X := (toRung.toRingEquiv.toRingHom).comp leftK

theorem emb_annihilate (x : X) : emb (annihilate x) = atSite x b₁ := reindex_b₁ x

theorem emb_star (A : Challenge.Op X) : emb Aᴴ = (emb A)ᴴ := by
  change toRung (Aᴴ ⊗ₖ 1) = (toRung (A ⊗ₖ 1))ᴴ
  rw [← toRung_star, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem emb_injective : Function.Injective (emb : Challenge.Op X → ProductFold.Op X) := by
  intro A B h
  have h' : A ⊗ₖ (1 : Challenge.Op X) = B ⊗ₖ 1 := toRung.injective h
  ext p q
  have := congrFun (congrFun h' (p, p)) (q, p)
  simpa [Matrix.kroneckerMap_apply] using this

theorem atSite_commute (x y : X) (h : x ≠ y) (A B : Rung) :
    atSite x A * atSite y B = atSite y B * atSite x A := by
  simp only [atSite, tensorAll_mul]
  congr 1
  funext z
  by_cases hx : z = x
  · subst z
    simp [Function.update_of_ne h]
  · simp [Function.update_of_ne hx]

theorem annihilate_comm (x y : X) (h : x ≠ y) :
    annihilate x * (annihilate y)ᴴ = hop y x := by
  apply emb_injective
  rw [hop, map_mul, map_mul, emb_star, emb_annihilate, emb_annihilate, atSite_star]
  exact atSite_commute x y h _ _

theorem annihilate_anti (x : X) : annihilate x * (annihilate x)ᴴ = 1 - hop x x := by
  apply emb_injective
  rw [hop, map_sub, map_one, map_mul, map_mul, emb_star, emb_annihilate, atSite_star, atSite_mul,
    atSite_mul]
  have h : (1 : ProductFold.Op X) = atSite x 1 := by
    unfold atSite
    rw [Function.update_eq_self_iff.mpr rfl]
    exact tensorAll_one.symm
  have hs : b₁ᴴ = !![0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [b₁, Matrix.conjTranspose_apply]
  have h' : b₁ * b₁ᴴ + b₁ᴴ * b₁ = 1 := by
    rw [hs]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [b₁, Matrix.mul_apply, Fin.sum_univ_four, Matrix.one_apply]
  rw [eq_sub_iff_add_eq, ← atSite_add, h', h]

/-! ### Entries -/

theorem annihilate_nn (x : X) : Nn (annihilate x) := fun p q => by
  unfold annihilate
  split_ifs
  · exact zero_le_one
  · exact le_rfl

omit [DecidableEq X] [Fintype X] in
theorem nn_star {T : Matrix (Config X) (Config X) ℂ} (h : Nn T) : Nn Tᴴ := fun p q => by
  rw [Matrix.conjTranspose_apply]
  exact star_nonneg_iff.mpr (h q p)

theorem hop_nn (x y : X) : Nn (hop x y) := (nn_star (annihilate_nn x)).mul (annihilate_nn y)

theorem annihilate_transpose (x : X) : (annihilate x)ᵀ = (annihilate x)ᴴ := by
  ext p q
  simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply, annihilate]
  split_ifs <;> simp

theorem hop_star (x y : X) : (hop x y)ᴴ = hop y x := by
  simp [hop, Matrix.conjTranspose_mul]

theorem hop_transpose (x y : X) : (hop x y)ᵀ = hop y x := by
  unfold hop
  rw [Matrix.transpose_mul, annihilate_transpose, ← annihilate_transpose x,
    Matrix.transpose_transpose]

theorem hop_apply (x y : X) (p q : Config X) :
    hop x y p q = if p x = true ∧ q y = true ∧
      Function.update p x false = Function.update q y false then 1 else 0 := by
  rw [hop, Matrix.mul_apply, Finset.sum_eq_single (Function.update p x false)]
  · simp only [Matrix.conjTranspose_apply, annihilate]
    by_cases h₁ : p x = true <;> by_cases h₂ : q y = true <;> simp [h₁, h₂]
  · intro r _ hr
    simp only [Matrix.conjTranspose_apply, annihilate]
    rw [if_neg (fun h => hr h.2)]
    simp
  · simp

theorem hop_self (x : X) :
    hop x x = Matrix.diagonal fun p : Config X => (((if p x then 1 else 0 : ℝ)) : ℂ) := by
  ext p q
  rw [hop_apply, Matrix.diagonal_apply]
  by_cases h : p = q
  · subst q
    by_cases hp : p x = true <;> simp [hp]
  · rw [if_neg h, if_neg]
    rintro ⟨h₁, h₂, h₃⟩
    apply h
    funext z
    by_cases hz : z = x
    · subst z
      rw [h₁, h₂]
    · simpa [Function.update_of_ne hz] using congrFun h₃ z

/-! ### Particle number -/

def cnt (p : Config X) : ℤ := ∑ x, if p x then 1 else 0

/-- The operator raises the particle number by `k`. -/
def Charge (k : ℤ) (T : Challenge.Op X) : Prop := ∀ p q, T p q ≠ 0 → cnt p = cnt q + k

theorem charge_annihilate (x : X) : Charge (-1) (annihilate x) := by
  intro p q h
  unfold annihilate at h
  split_ifs at h with hc
  · obtain ⟨hx, rfl⟩ := hc
    unfold cnt
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
      ← Finset.add_sum_erase _ (fun z => if q z then (1 : ℤ) else 0) (Finset.mem_univ x)]
    have : ∑ z ∈ Finset.univ.erase x, (if Function.update q x false z then (1 : ℤ) else 0) =
        ∑ z ∈ Finset.univ.erase x, if q z then (1 : ℤ) else 0 :=
      Finset.sum_congr rfl fun z hz => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hz)]
    rw [this]
    simp [hx]
  · exact absurd rfl h

theorem Charge.star {k : ℤ} {T : Challenge.Op X} (h : Charge k T) : Charge (-k) Tᴴ := by
  intro p q hn
  rw [Matrix.conjTranspose_apply] at hn
  have := h q p (star_ne_zero.mp hn)
  omega

theorem Charge.mul {k l : ℤ} {S T : Challenge.Op X} (hS : Charge k S) (hT : Charge l T) :
    Charge (k + l) (S * T) := by
  intro p q hn
  rw [Matrix.mul_apply] at hn
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  have h₁ := hS p r (left_ne_zero_of_mul hr)
  have h₂ := hT r q (right_ne_zero_of_mul hr)
  omega

theorem charge_hop (x y : X) : Charge 0 (hop x y) := by
  have h := (charge_annihilate x).star.mul (charge_annihilate y)
  rw [neg_neg, add_neg_cancel] at h
  exact h

theorem charge_one : Charge 0 (1 : Challenge.Op X) := by
  intro p q h
  by_cases he : p = q
  · simp [he]
  · exact absurd (Matrix.one_apply_ne he) h

theorem Charge.add {k : ℤ} {S T : Challenge.Op X} (hS : Charge k S) (hT : Charge k T) :
    Charge k (S + T) := by
  intro p q hn
  by_cases h : S p q = 0
  · refine hT p q fun h' => hn ?_
    rw [Matrix.add_apply, h, h', add_zero]
  · exact hS p q h

theorem Charge.smul {R : Type*} [SMulZeroClass R ℂ] {k : ℤ} {T : Challenge.Op X} (hT : Charge k T)
    (c : R) : Charge k (c • T) := fun p q hn => hT p q fun h => hn (by
      rw [Matrix.smul_apply, h, smul_zero])

theorem charge_zero (k : ℤ) : Charge k (0 : Challenge.Op X) := fun _ _ h => absurd rfl h

theorem Charge.sum {ι : Type*} (s : Finset ι) {k : ℤ} {T : ι → Challenge.Op X}
    (h : ∀ i, Charge k (T i)) : Charge k (∑ i ∈ s, T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using charge_zero k
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a).add ih

theorem Charge.pow {T : Challenge.Op X} (hT : Charge 0 T) (k : ℕ) : Charge 0 (T ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact charge_one
  | succ k ih => rw [pow_succ]; simpa using ih.mul hT

theorem Charge.exp {T : Challenge.Op X} (hT : Charge 0 T) : Charge 0 (NormedSpace.exp T) := by
  intro p q hn
  by_contra hc
  apply hn
  have h := exp_entry_hasSum T p q
  have hz : (fun k : ℕ => (k.factorial⁻¹ : ℂ) * (T ^ k) p q) = fun _ => 0 := by
    funext k
    have : (T ^ k) p q = 0 := by
      by_contra h'
      exact hc (hT.pow k p q h')
    rw [this, mul_zero]
  rw [hz] at h
  exact h.unique hasSum_zero

theorem Charge.trace_eq_zero {k : ℤ} (hk : k ≠ 0) {T : Challenge.Op X} (hT : Charge k T) :
    trace T = 0 :=
  Finset.sum_eq_zero fun p _ => by
    by_contra h
    have := hT p p h
    omega

end Bec.SiteAlgebra

#print axioms Bec.SiteAlgebra.annihilate_comm
#print axioms Bec.SiteAlgebra.annihilate_anti
#print axioms Bec.SiteAlgebra.Charge.exp
