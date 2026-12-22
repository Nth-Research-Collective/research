import Corr

/-! A reflection comparison: correlations do not increase across a reflection plane. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.Reflect

open LocalFold ProductFold OccupationFold SiteAlgebra Cone Gibbs PhysicalPhase Pairing Corr

variable {X : Type} [Fintype X] [DecidableEq X]

/-- An involution with a half `A`, its mirror and the fixed sites. -/
structure Mirror (w : X → X → ℝ) (v : X → ℝ) where
  θ : X → X
  A : X → Prop
  invol : ∀ x, θ (θ x) = x
  weight : ∀ x y, w (θ x) (θ y) = w x y
  energy : ∀ x, v (θ x) = v x
  disjoint : ∀ x, A x → ¬A (θ x)
  cover : ∀ x, A x ∨ A (θ x) ∨ θ x = x
  bridge : ∀ x y, A x → A (θ y) → w x y ≠ 0 → y = θ x

variable {w : X → X → ℝ} {v : X → ℝ} (R : Mirror w v)

open Classical in
/-- Put the mirror site of each `x` in `A` on the second slot of the rung `x`. -/
def swapE : Config X × Config X → Config X × Config X := fun p =>
  (fun y => if R.A (R.θ y) then p.2 (R.θ y) else p.1 y,
   fun y => if R.A y then p.1 (R.θ y) else p.2 y)

omit [Fintype X] [DecidableEq X] in
theorem swapE_invol (p : Config X × Config X) : swapE R (swapE R p) = p := by
  apply Prod.ext <;> funext y <;> simp only [swapE, R.invol] <;> split_ifs <;>
    first | rfl | (exfalso; simp_all [R.invol])

def swapEquiv : (Config X × Config X) ≃ (Config X × Config X) :=
  ⟨swapE R, swapE R, swapE_invol R, swapE_invol R⟩

def swapAlg : DoubleOp X →ₐ[ℂ] DoubleOp X := (Matrix.reindexAlgEquiv ℂ ℂ (swapEquiv R)).toAlgHom

omit [DecidableEq X] in
theorem swapAlg_apply [DecidableEq X] (T : DoubleOp X) (p q : Config X × Config X) :
    swapAlg R T p q = T (swapE R p) (swapE R q) := rfl

theorem left_apply (x : X) (p q : Config X × Config X) :
    tensor (annihilate x) 1 p q =
      if q.1 x = true ∧ p = (Function.update q.1 x false, q.2) then 1 else 0 := by
  simp only [tensor, annihilate, Matrix.one_apply, ← ite_and, ite_mul, zero_mul, one_mul,
    Prod.ext_iff, and_assoc]

theorem right_apply (x : X) (p q : Config X × Config X) :
    tensor 1 (annihilate x) p q =
      if q.2 x = true ∧ p = (q.1, Function.update q.2 x false) then 1 else 0 := by
  simp only [tensor, annihilate, Matrix.one_apply, ← ite_and, ite_mul, zero_mul, one_mul,
    Prod.ext_iff]
  congr 1
  apply propext
  tauto

omit [Fintype X] [DecidableEq X] in
theorem swapE_eq_iff (p q : Config X × Config X) : swapE R p = q ↔ p = swapE R q :=
  ⟨fun h => by rw [← h, swapE_invol], fun h => by rw [h, swapE_invol]⟩

omit [Fintype X] in
theorem swap_update_left (x : X) (h : ¬R.A (R.θ x)) (q : Config X × Config X) :
    swapE R (Function.update (swapE R q).1 x false, (swapE R q).2) =
      (Function.update q.1 x false, q.2) := by
  have hq := swapE_invol R q
  apply Prod.ext <;> funext y
  · have h₁ := congrFun (congrArg Prod.fst hq) y
    by_cases hy : y = x
    · subst y
      simp [swapE, h]
    · simp only [swapE, Function.update_of_ne hy] at h₁ ⊢
      exact h₁
  · have h₁ := congrFun (congrArg Prod.snd hq) y
    by_cases hA : R.A y
    · have hy : R.θ y ≠ x := by
        rintro rfl
        exact h (by rwa [R.invol])
      simp only [swapE, if_pos hA, Function.update_of_ne hy] at h₁ ⊢
      exact h₁
    · simp only [swapE, if_neg hA] at h₁ ⊢

omit [Fintype X] in
theorem swap_update_right (x : X) (h : R.A (R.θ x)) (q : Config X × Config X) :
    swapE R (Function.update (swapE R q).1 x false, (swapE R q).2) =
      (q.1, Function.update q.2 (R.θ x) false) := by
  have hq := swapE_invol R q
  apply Prod.ext <;> funext y
  · have h₁ := congrFun (congrArg Prod.fst hq) y
    by_cases hA : R.A (R.θ y)
    · simp only [swapE, if_pos hA] at h₁ ⊢
      exact h₁
    · have hy : y ≠ x := by
        rintro rfl
        exact hA h
      simp only [swapE, if_neg hA, Function.update_of_ne hy] at h₁ ⊢
  · have h₁ := congrFun (congrArg Prod.snd hq) y
    by_cases hy : y = R.θ x
    · subst y
      simp [swapE, h, R.invol]
    · change _ = Function.update q.2 (R.θ x) false y
      rw [Function.update_of_ne hy]
      by_cases hA : R.A y
      · have hy' : R.θ y ≠ x := by
          rintro rfl
          exact hy (R.invol y).symm
        simp only [swapE, if_pos hA, Function.update_of_ne hy'] at h₁ ⊢
        exact h₁
      · simp only [swapE, if_neg hA] at h₁ ⊢

theorem swap_left (x : X) (h : ¬R.A (R.θ x)) :
    swapAlg R (tensor (annihilate x) 1) = tensor (annihilate x) 1 := by
  ext p q
  have : (swapE R q).1 x = q.1 x := by simp [swapE, h]
  simp only [swapAlg_apply, left_apply, swapE_eq_iff, swap_update_left R x h, this]

theorem swap_right (x : X) (h : R.A (R.θ x)) :
    swapAlg R (tensor (annihilate x) 1) = tensor 1 (annihilate (R.θ x)) := by
  ext p q
  have : (swapE R q).1 x = q.2 (R.θ x) := by simp [swapE, h]
  simp only [swapAlg_apply, left_apply, right_apply, swapE_eq_iff, swap_update_right R x h, this]

end Bec.Reflect
