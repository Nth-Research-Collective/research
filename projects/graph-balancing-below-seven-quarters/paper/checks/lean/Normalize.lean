import Challenge
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

open scoped BigOperators
open Challenge

namespace GraphBalancing

variable {m n : ℕ}

def normalize (g : Instance m n) (T : ℚ) : Instance m n :=
  ⟨g.endpoint, fun i => g.weight i / T⟩

@[simp] theorem fractionAt_normalize (g : Instance m n) (T : ℚ) (x : Fraction n)
    (v : Fin m) (i : Fin n) : fractionAt (normalize g T) x v i = fractionAt g x v i := rfl

theorem feasible_normalize {g : Instance m n} {T : ℚ} {x : Fraction n}
    (hT : 0 < T) (hf : feasible g T x) : feasible (normalize g T) 1 x := by
  rcases hf with ⟨_, hw, hx, hl, hload, hbig, hp⟩
  refine ⟨zero_le_one, ?_, hx, hl, ?_, ?_, ?_⟩
  · intro i
    change 0 ≤ g.weight i / T ∧ g.weight i / T ≤ 1
    exact ⟨div_nonneg (hw i).1 hT.le, (div_le_iff₀ hT).2 (by simpa using (hw i).2)⟩
  · intro v
    change (∑ i, g.weight i / T * fractionAt g x v i) ≤ 1
    calc
      (∑ i, g.weight i / T * fractionAt g x v i) =
          (∑ i, g.weight i * fractionAt g x v i) / T := by
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl (fun i _ => div_mul_eq_mul_div ..)
      _ ≤ 1 := (div_le_iff₀ hT).2 (by simpa using hload v)
  · intro v
    change (∑ i, if 1 < 2 * (g.weight i / T) then fractionAt g x v i else 0) ≤ 1
    convert hbig v using 2
    rename_i i _
    have he : 1 < 2 * (g.weight i / T) ↔ T < 2 * g.weight i := by
      rw [← mul_div_assoc, lt_div_iff₀ hT, one_mul]
    simp only [he]
  · intro v i j hij hi hj hpij
    change 1 < g.weight i / T + g.weight j / T at hpij
    rw [← add_div, lt_div_iff₀ hT, one_mul] at hpij
    exact hp v i j hij hi hj hpij

theorem load_normalize (g : Instance m n) (T : ℚ) (σ : Schedule n) (v : Fin m) :
    load (normalize g T) σ v = load g σ v / T := by
  rw [load, load, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : g.endpoint i (σ i) = v <;> simp [normalize, h]

theorem unscale_bound {g : Instance m n} {T : ℚ} {σ : Schedule n} {v : Fin m}
    (hT : 0 < T) (h : load (normalize g T) σ v ≤ ratio) : load g σ v ≤ ratio * T := by
  rw [load_normalize, div_le_iff₀ hT] at h
  exact h

theorem zero_bound {g : Instance m n} {x : Fraction n} (hf : feasible g 0 x)
    (σ : Schedule n) (v : Fin m) : load g σ v ≤ ratio * 0 := by
  have hw : ∀ i, g.weight i = 0 := fun i => le_antisymm (hf.2.1 i).2 (hf.2.1 i).1
  simp [load, hw]

#print axioms feasible_normalize
#print axioms unscale_bound
#print axioms zero_bound

end GraphBalancing
