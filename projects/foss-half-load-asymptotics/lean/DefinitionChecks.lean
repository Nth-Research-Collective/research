import Fluid
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Topology.Order.IntermediateValue

namespace FossHalfLoad

theorem level_of_positive_fill (ρ t : ℝ) (w : List ℝ) (y : ℝ)
    (hpos : 0 < ρ * t) (hy : fillWork w y = ρ * t) : waterLevel ρ t w = y := by
  apply IsLeast.csInf_eq
  refine ⟨le_of_eq hy.symm, ?_⟩
  intro x hx
  change ρ * t ≤ fillWork w x at hx
  by_contra! hxy
  suffices h : fillWork w x < fillWork w y by linarith
  have haux : ∀ l : List ℝ,
      fillWork l x ≤ fillWork l y ∧ (0 < fillWork l y → fillWork l x < fillWork l y) := by
    intro l
    induction l with
    | nil => simp [fillWork]
    | cons u l ih =>
      have hle : max 0 (x - u) ≤ max 0 (y - u) := max_le_max le_rfl (by linarith)
      refine ⟨?_, ?_⟩
      · simpa [fillWork] using add_le_add hle ih.1
      · change 0 < max 0 (y - u) + fillWork l y →
          max 0 (x - u) + fillWork l x < max 0 (y - u) + fillWork l y
        intro hp
        by_cases hu : 0 < y - u
        · have hlt : max 0 (x - u) < max 0 (y - u) := by
            rw [max_eq_right hu.le]
            exact max_lt hu (by linarith)
          exact add_lt_add_of_lt_of_le hlt ih.1
        · rw [max_eq_left (le_of_not_gt hu), zero_add] at hp
          exact add_lt_add_of_le_of_lt hle (ih.2 hp)
  exact (haux w).2 (hy ▸ hpos)

theorem fillWork_continuous (w : List ℝ) : Continuous (fillWork w) := by
  induction w with
  | nil => exact (continuous_const : Continuous fun _ : ℝ => (0 : ℝ))
  | cons u l ih =>
    change Continuous (fun y => max 0 (y - u) + fillWork l y)
    exact (continuous_const.max (continuous_id.sub continuous_const)).add ih

theorem fillWork_nonnegative (w : List ℝ) (y : ℝ) : 0 ≤ fillWork w y := by
  induction w with
  | nil => simp [fillWork]
  | cons u l ih => exact add_nonneg (le_max_left 0 (y - u)) ih

theorem fillWork_zero_of_lower (w : List ℝ) (y : ℝ) (h : ∀ u ∈ w, y ≤ u) :
    fillWork w y = 0 := by
  induction w with
  | nil => simp [fillWork]
  | cons u l ih =>
    change max 0 (y - u) + fillWork l y = 0
    rw [max_eq_left (sub_nonpos.mpr (h u (by simp))),
      ih (fun v hv => h v (List.mem_cons_of_mem u hv)), add_zero]

/-- For a nonempty list, the defined level fills exactly the required work. -/
theorem fillWork_waterLevel (ρ t : ℝ) (w : List ℝ) (hne : w ≠ [])
    (hp : 0 < ρ * t) : fillWork w (waterLevel ρ t w) = ρ * t := by
  have lower : ∀ l : List ℝ, ∃ y : ℝ, ∀ u ∈ l, y ≤ u := by
    intro l
    induction l with
    | nil => exact ⟨0, by simp⟩
    | cons u l ih =>
      obtain ⟨y, hy⟩ := ih
      refine ⟨min u y, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hy v hv)
  obtain ⟨a, ha⟩ := lower w
  cases w with
  | nil => exact False.elim (hne rfl)
  | cons u l =>
    let b := u + ρ * t
    have hab : a ≤ b := (ha u (by simp)).trans (by dsimp [b]; linarith)
    have hb : ρ * t ≤ fillWork (u :: l) b := by
      change ρ * t ≤ max 0 (b - u) + fillWork l b
      have hbu : b - u = ρ * t := by dsimp [b]; ring
      rw [hbu, max_eq_right hp.le]
      exact le_add_of_nonneg_right (fillWork_nonnegative l b)
    have htarget : ρ * t ∈ Set.Icc (fillWork (u :: l) a) (fillWork (u :: l) b) := by
      exact ⟨(fillWork_zero_of_lower _ _ ha).symm ▸ hp.le, hb⟩
    obtain ⟨y, _, hy⟩ := intermediate_value_Icc hab (fillWork_continuous (u :: l)).continuousOn htarget
    rw [level_of_positive_fill ρ t (u :: l) y hp hy]
    exact hy

theorem fluid_control : fluidAdvance (3 / 2) 2 [0, 0, 4] = [0, 0, 2] := by
  have h : waterLevel (3 / 2) 2 [0, 0, 4] = 3 / 2 := by
    apply level_of_positive_fill <;> norm_num [fillWork, max_def]
  simp only [fluidAdvance, h, List.map_cons, List.map_nil]
  norm_num [max_def]

theorem fluid_control_negative : fluidAdvance (3 / 2) 2 [0, 0, 4] ≠ [1, 1, 2] := by
  rw [fluid_control]
  norm_num

theorem fluid_control_affine : fluidAdvance (5 / 2) 2 [0, 0, 4] = [1 / 2, 1 / 2, 2] := by
  have h : waterLevel (5 / 2) 2 [0, 0, 4] = 5 / 2 := by
    apply level_of_positive_fill <;> norm_num [fillWork, max_def]
  simp only [fluidAdvance, h, List.map_cons, List.map_nil]
  norm_num [max_def]

#print axioms fillWork_waterLevel

end FossHalfLoad
