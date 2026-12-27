import Challenge
import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Two more examples

The examples for systolic complexes and for Artin groups in the other files have no triangle and no
relator. Here are a full simplex, and the Artin group of two commuting generators.
-/

universe u

namespace PropA.Examples

/-! ### The full simplex is systolic -/

/-- All nonempty finite sets of vertices. For three vertices this is a triangle. -/
def fullSimplex (V : Type u) : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty}
  isRelLowerSet_faces := fun _ hs => ⟨hs, fun _ _ ht => ht⟩
  singleton_mem v := Finset.singleton_nonempty v

lemma fullSimplex_adj {V : Type u} {a b : V} (h : a ≠ b) :
    (oneSkeleton (fullSimplex V)).Adj a b := ⟨h, by simp [fullSimplex]⟩

theorem fullSimplex_isSystolic (V : Type u) [Nonempty V] : IsSystolic (fullSimplex V) := by
  classical
  refine ⟨⟨⟨fun a b => ?_⟩, fun v p => ?_⟩, fun σ _ => ⟨fun s hs h => ?_, fun n hn _ c hc h => ?_⟩⟩
  · by_cases h : a = b
    · subst h; exact ⟨.nil⟩
    · exact ⟨.cons (fullSimplex_adj h) .nil⟩
  · -- a closed path becomes shorter through a triangle or a backtrack
    induction hn : p.length using Nat.strong_induction_on generalizing p with
    | _ n ih =>
      subst hn
      match p with
      | .nil => exact .refl _
      | .cons h .nil => exact absurd rfl h.1
      | .cons (v := b) h (.cons (v := c) h' r) =>
        by_cases hc : v = c
        · subst hc
          exact (EdgeHomotopic.backtrack h r).trans (ih _ (by simp) r rfl)
        · exact (EdgeHomotopic.triangle h h' (fullSimplex_adj hc) r (by simp [fullSimplex])).trans
            (ih _ (by simp) (.cons (fullSimplex_adj hc) r) rfl)
  · refine ⟨hs, Finset.disjoint_left.2 fun a ha hs' => ?_, hs.mono Finset.subset_union_right⟩
    exact Finset.disjoint_left.1 (h a hs' a hs').2.1 ha (by simp)
  · have : NeZero n := ⟨by omega⟩
    have : Fact (1 < n) := ⟨by omega⟩
    have h2 : (2 : ZMod n) ≠ 0 := fun e => by
      have := (ZMod.natCast_eq_zero_iff 2 n).1 (by exact_mod_cast e)
      exact absurd (Nat.le_of_dvd two_pos this) (by omega)
    have h3 : (3 : ZMod n) ≠ 0 := fun e => by
      have := (ZMod.natCast_eq_zero_iff 3 n).1 (by exact_mod_cast e)
      exact absurd (Nat.le_of_dvd three_pos this) (by omega)
    refine ⟨0, 2, h2, fun e => ?_, fun e => h3 ?_, ⟨by simp, ?_, by simp [fullSimplex]⟩⟩
    · exact one_ne_zero (α := ZMod n) (by linear_combination e)
    · linear_combination -e
    · refine Finset.disjoint_left.2 fun a ha h' => ?_
      have h4 : ∀ i, c i ∉ σ := fun i hi =>
        Finset.disjoint_left.1 (h i).2.1 hi (by simp)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h'
      rcases h' with rfl | rfl
      exacts [h4 _ ha, h4 _ ha]

/-- The triangle is systolic, and it has a face with three vertices. -/
theorem triangle_example : IsSystolic (fullSimplex (Fin 3)) ∧
    Finset.univ ∈ (fullSimplex (Fin 3)).faces :=
  ⟨fullSimplex_isSystolic _, Finset.univ_nonempty⟩

/-! ### Two commuting generators -/

/-- A Coxeter group is finite if it has finitely many generators, and they commute. -/
lemma finite_coxeter_of_commuting {B : Type u} [Finite B] (M : CoxeterMatrix B)
    (hM : ∀ i j, M i j ∣ 2) : Finite M.Group := by
  set cs := M.toCoxeterSystem
  have h1 : ∀ i j, cs.simple i * cs.simple j = cs.simple j * cs.simple i := fun i j => by
    obtain ⟨k, hk⟩ := hM i j
    have h2 : (cs.simple i * cs.simple j) ^ 2 = 1 := by
      rw [hk, pow_mul, cs.simple_mul_simple_pow, one_pow]
    rw [pow_two] at h2
    rw [eq_inv_of_mul_eq_one_left h2, mul_inv_rev, cs.inv_simple, cs.inv_simple]
  have h2 : ∀ (i : B) (w : M.Group), cs.simple i * w = w * cs.simple i := fun i w => by
    induction w using cs.simple_induction_left with
    | one => simp
    | mul_simple_left w j hw => rw [← mul_assoc, h1, mul_assoc, hw, mul_assoc]
  have h3 : ∀ v w : M.Group, v * w = w * v := fun v w => by
    induction v using cs.simple_induction_left with
    | one => simp
    | mul_simple_left v j hv => rw [mul_assoc, hv, ← mul_assoc, h2, mul_assoc]
  let _ : CommGroup M.Group := { (inferInstance : Group M.Group) with mul_comm := h3 }
  have h4 : ∀ w : M.Group, w ^ 2 = 1 := fun w => by
    induction w using cs.simple_induction_left with
    | one => simp
    | mul_simple_left w j hw => rw [mul_pow, hw, mul_one, pow_two, cs.simple_mul_simple_self]
  have : Group.FG M.Group := Group.fg_iff.2
    ⟨Set.range cs.simple, cs.subgroup_closure_range_simple, Set.finite_range _⟩
  exact CommGroup.finite_of_fg_isMulTorsion _ fun w =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, h4 w⟩

/-- The Coxeter matrix with two generators and the label `2`. -/
def commMatrix : CoxeterMatrix (Fin 2) where
  M := !![1, 2; 2, 1]
  isSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  diagonal i := by fin_cases i <;> rfl
  off_diagonal i j h := by fin_cases i <;> fin_cases j <;> simp at h ⊢

lemma commMatrix_dvd : ∀ i j, commMatrix i j ∣ 2 := by
  intro i j
  fin_cases i <;> fin_cases j
  exacts [one_dvd 2, dvd_refl 2, dvd_refl 2, one_dvd 2]

/-- The Artin group of two commuting generators is of type FC. -/
theorem isTypeFC_commMatrix : IsTypeFC commMatrix := fun T _ =>
  finite_coxeter_of_commuting (restrictMatrix commMatrix T) fun i j => commMatrix_dvd i j

/-- It has a relator. -/
theorem artinRelators_commMatrix : (artinRelators commMatrix).Nonempty :=
  ⟨_, 0, 1, by decide, by show (2 : ℕ) ≠ 0; norm_num, rfl⟩

#print axioms triangle_example
#print axioms isTypeFC_commMatrix
#print axioms artinRelators_commMatrix

end PropA.Examples
