import Challenge
import ProductFold

/-! Identify the two occupation copies with the product rung basis. -/

noncomputable section

open scoped BigOperators Matrix Kronecker

namespace Bec.OccupationFold

open LocalFold ProductFold

def rungIndex : Bool × Bool ≃ Fin 4 where
  toFun p := if p.2 then if p.1 then 3 else 2 else if p.1 then 1 else 0
  invFun i := (i = 1 || i = 3, i = 2 || i = 3)
  left_inv := by decide
  right_inv := by decide

def occupationIndex (X : Type) : Challenge.Config X × Challenge.Config X ≃ Spin X where
  toFun p x := rungIndex (p.1 x, p.2 x)
  invFun p := (fun x => (rungIndex.symm (p x)).1, fun x => (rungIndex.symm (p x)).2)
  left_inv p := by
    apply Prod.ext <;> funext x <;> simp
  right_inv p := by
    funext x
    exact rungIndex.apply_symm_apply (p x)

variable {X : Type} [Fintype X] [DecidableEq X]

private theorem b₁_entry (p q : Bool × Bool) :
    b₁ (rungIndex p) (rungIndex q) =
      if q.1 = true ∧ p.1 = false ∧ p.2 = q.2 then 1 else 0 := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem b₂_entry (p q : Bool × Bool) :
    b₂ (rungIndex p) (rungIndex q) =
      if q.2 = true ∧ p.2 = false ∧ p.1 = q.1 then 1 else 0 := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

private theorem spectators (x : X) (p q : Challenge.Config X × Challenge.Config X) :
    (∏ z ∈ Finset.univ.erase x, (1 : Rung) (occupationIndex X p z) (occupationIndex X q z)) =
      if ∀ z, z ≠ x → p.1 z = q.1 z ∧ p.2 z = q.2 z then 1 else 0 := by
  classical
  simp [Matrix.one_apply, occupationIndex, Prod.mk.injEq,
    Finset.prod_ite_zero]

omit [Fintype X] in
private theorem update_eq_iff (p q : Challenge.Config X) (x : X) :
    p = Function.update q x false ↔ p x = false ∧ (∀ z, z ≠ x → p z = q z) := by
  constructor
  · rintro rfl
    exact ⟨by simp, fun z h => Function.update_of_ne h _ _⟩
  · rintro ⟨hx, h⟩
    funext z
    by_cases hzx : z = x
    · subst z
      simpa using hx
    · simpa [Function.update_of_ne hzx] using h z hzx

theorem occupation_b₁ (x : X) (p q : Challenge.Config X × Challenge.Config X) :
    atSite x b₁ (occupationIndex X p) (occupationIndex X q) =
      Challenge.tensor (Challenge.annihilate x) 1 p q := by
  classical
  rw [atSite_apply, spectators]
  change b₁ (rungIndex (p.1 x, p.2 x)) (rungIndex (q.1 x, q.2 x)) * _ = _
  rw [b₁_entry]
  simp only [Challenge.tensor, Challenge.annihilate, Matrix.one_apply, update_eq_iff,
    ite_mul, zero_mul, one_mul, ← ite_and]
  congr 1
  apply propext
  simp only [funext_iff, and_assoc]
  constructor
  · intro ⟨ht, hf, he, hh⟩
    exact ⟨ht, hf, fun z hz => (hh z hz).1, fun z => by
      by_cases hz : z = x
      · simpa [hz] using he
      · exact (hh z hz).2⟩
  · intro ⟨ht, hf, hh, he⟩
    exact ⟨ht, hf, he x, fun z hz => ⟨hh z hz, he z⟩⟩

theorem occupation_b₂ (x : X) (p q : Challenge.Config X × Challenge.Config X) :
    atSite x b₂ (occupationIndex X p) (occupationIndex X q) =
      Challenge.tensor 1 (Challenge.annihilate x) p q := by
  classical
  rw [atSite_apply, spectators]
  change b₂ (rungIndex (p.1 x, p.2 x)) (rungIndex (q.1 x, q.2 x)) * _ = _
  rw [b₂_entry]
  simp only [Challenge.tensor, Challenge.annihilate, Matrix.one_apply, update_eq_iff,
    ite_mul, zero_mul, one_mul, ← ite_and]
  congr 1
  apply propext
  simp only [funext_iff, and_assoc]
  constructor
  · intro ⟨ht, hf, he, hh⟩
    exact ⟨(fun z => by
      by_cases hz : z = x
      · simpa [hz] using he
      · exact (hh z hz).1), ht, hf, fun z hz => (hh z hz).2⟩
  · intro ⟨he, ht, hf, hh⟩
    exact ⟨ht, hf, he x, fun z hz => ⟨he z, hh z hz⟩⟩

#print axioms occupation_b₁
#print axioms occupation_b₂

def toRung : Challenge.DoubleOp X ≃ₐ[ℂ] ProductFold.Op X :=
  Matrix.reindexAlgEquiv ℂ ℂ (occupationIndex X)

theorem reindex_b₁ (x : X) :
    toRung (Challenge.tensor (Challenge.annihilate x) 1) = atSite x b₁ := by
  ext p q
  simpa [toRung, Matrix.reindex_apply] using
    (occupation_b₁ x ((occupationIndex X).symm p) ((occupationIndex X).symm q)).symm

theorem reindex_b₂ (x : X) :
    toRung (Challenge.tensor 1 (Challenge.annihilate x)) = atSite x b₂ := by
  ext p q
  simpa [toRung, Matrix.reindex_apply] using
    (occupation_b₂ x ((occupationIndex X).symm p) ((occupationIndex X).symm q)).symm

theorem toRung_star (O : Challenge.DoubleOp X) : toRung Oᴴ = (toRung O)ᴴ := by
  ext p q
  rfl

theorem reindex_doubleHop (x y : X) :
    toRung (Challenge.doubleHop x y) =
      (atSite x b₁)ᴴ * atSite y b₁ + (atSite x b₂)ᴴ * atSite y b₂ := by
  change toRung (Challenge.hop x y ⊗ₖ 1 + 1 ⊗ₖ Challenge.hop x y) = _
  have h₁ : Challenge.hop x y ⊗ₖ (1 : Challenge.Op X) =
      (Challenge.annihilate x ⊗ₖ 1)ᴴ * (Challenge.annihilate y ⊗ₖ 1) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul, Challenge.hop]
  have h₂ : (1 : Challenge.Op X) ⊗ₖ Challenge.hop x y =
      (1 ⊗ₖ Challenge.annihilate x)ᴴ * (1 ⊗ₖ Challenge.annihilate y) := by
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, one_mul, Challenge.hop]
  rw [h₁, h₂]
  simp only [map_add, map_mul, toRung_star]
  change (toRung (Challenge.tensor (Challenge.annihilate x) 1))ᴴ *
    toRung (Challenge.tensor (Challenge.annihilate y) 1) +
    (toRung (Challenge.tensor 1 (Challenge.annihilate x)))ᴴ *
    toRung (Challenge.tensor 1 (Challenge.annihilate y)) = _
  rw [reindex_b₁, reindex_b₁, reindex_b₂, reindex_b₂]

theorem fold_physical_hop (x y : X) (h : x ≠ y) :
    fold (toRung (Challenge.doubleHop x y)) =
      (atSite x cLadder)ᴴ * atSite y cLadder + (atSite x sLadder)ᴴ * atSite y sLadder := by
  rw [reindex_doubleHop, product_fold_hop_sum x y h]

theorem fold_physical_number (x : X) :
    fold (toRung (Challenge.doubleHop x x)) = atSite x (Matrix.diagonal ![0, 1, 1, 2]) := by
  rw [reindex_doubleHop, product_fold_number]

#print axioms fold_physical_hop
#print axioms fold_physical_number

end Bec.OccupationFold
