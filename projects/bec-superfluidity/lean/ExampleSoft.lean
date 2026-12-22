import SoftLemmas

/-! Nondegenerate examples for the statements with soft sites. -/

noncomputable section

open scoped BigOperators ENNReal

namespace Bec.ExampleSoft

open Challenge (Torus profile normSq)

/-- One hard-core site and two soft sites on a triangle. -/
def hard (x : Fin 3) : Bool := x = 0
def w (x y : Fin 3) : ℝ := if x = y then 0 else 1
/-- The circulation around the triangle. -/
def aZ (x y : Fin 3) : ℤ := if y = x + 1 then 1 else if x = y + 1 then -1 else 0
def a (x y : Fin 3) : ℝ := aZ x y

theorem a_antisymm : ChallengeSoft.IsAntisymm a := by
  have h : ∀ x y, aZ y x = -aZ x y := by decide
  intro x y
  rw [a, a, h, Int.cast_neg]

theorem connected (x y : Fin 3) : Relation.ReflTransGen (fun a b => 0 < w a b) x y := by
  by_cases h : x = y
  · rw [h]
  · exact Relation.ReflTransGen.single (by unfold w; rw [if_neg h]; exact one_pos)

theorem pairing : ∑ _u : Fin 3, ∑ x, ∑ y, a x y * a x y = 18 := by
  have h : ∑ _u : Fin 3, ∑ x, ∑ y, aZ x y * aZ x y = 18 := by decide
  unfold a
  exact_mod_cast h

/-- Proposition 3.1 on a graph with soft and hard-core sites and a flow with nonzero pairing. -/
theorem mixed_example (v : Fin 3 → ℝ) (β : ℝ) (hβ : 0 < β) :
    (∃ x, hard x = true) ∧ (∃ x, hard x = false) ∧
      648 ≤ ChallengeSoft.curvature hard w (fun _ => 1) v a β *
        ChallengeSoft.flowCost hard w (fun _ => 1) v β fun _ => a := by
  refine ⟨⟨0, by decide⟩, ⟨1, by decide⟩, ?_⟩
  have h := (Bec.Soft.folding (Fin 3) hard w (fun _ => 1) v β hβ (fun _ => one_pos)
    (fun x y => by unfold w; split_ifs <;> norm_num)
    (fun x y => by unfold w; exact if_congr eq_comm rfl rfl) (fun x => if_pos rfl) connected
    a (fun _ => a) a_antisymm (fun _ => a_antisymm)
    (fun _ x y hxy => by
      by_cases e : x = y
      · subst e
        have h : ∀ x, aZ x x = 0 := by decide
        rw [a, h, Int.cast_zero]
      · unfold w at hxy; rw [if_neg e] at hxy; exact absurd hxy one_ne_zero)
    (fun _ x => by
      have h : ∀ x, ∑ y, aZ x y = 0 := by decide
      unfold a
      exact_mod_cast h x)).2
  rw [pairing] at h
  norm_num at h ⊢
  exact h

/-- In dimension at least two there is a nonzero transverse wave vector with a nonzero profile. -/
theorem transverse_profile (d L : ℕ) : ∃ q : Torus (d + 1) L, q 0 = 0 ∧ q ≠ 0 ∧
    0 < normSq (profile q 0) := by
  refine ⟨Pi.single 1 1, Pi.single_eq_of_ne (by simp [Fin.ext_iff]) _, fun h => ?_, ?_⟩
  · have := congrFun h 1
    rw [Pi.single_eq_same, Pi.zero_apply] at this
    exact one_ne_zero this
  · unfold normSq
    refine Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨0, Finset.mem_univ _, ?_⟩
    simp [profile]

/-- The minimum in Theorem 2 runs over a nonempty set, so it is less than `∞`. -/
theorem minStiffness_lt_top (d L : ℕ) (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (β : ℝ≥0∞) :
    ChallengeLimit.minStiffness d L t U μ β < ⊤ := by
  have h : 0 < normSq (profile (0 : Torus d L) 0) := by
    unfold normSq
    refine Finset.sum_pos' (fun x _ => sq_nonneg _) ⟨0, Finset.mem_univ _, ?_⟩
    simp [profile]
  exact (iInf_le _ ⟨(0, 0), rfl, h⟩).trans_lt (EReal.coe_lt_top _)

end Bec.ExampleSoft

#print axioms Bec.ExampleSoft.mixed_example
#print axioms Bec.ExampleSoft.transverse_profile
#print axioms Bec.ExampleSoft.minStiffness_lt_top
