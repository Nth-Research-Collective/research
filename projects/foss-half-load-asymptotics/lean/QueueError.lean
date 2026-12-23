import QueueOrder

namespace FossHalfLoad

private theorem abs_pair_of_bounds (e : ℝ) {v w : List ℝ}
    (h : List.Forall₂ (fun x y => x ≤ y + e) v w)
    (h' : List.Forall₂ (fun x y => y ≤ x + e) v w) :
    List.Forall₂ (fun x y => |x - y| ≤ e) v w := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih =>
    cases h' with
    | cons hyx htail => exact .cons (abs_le.mpr ⟨by linarith, by linarith⟩) (ih htail)

private theorem insertionSort_add_bound (e : ℝ) {v w : List ℝ}
    (h : List.Forall₂ (fun x y => x ≤ y + e) v w) :
    List.Forall₂ (fun x y => x ≤ y + e) (v.insertionSort (· ≤ ·)) (w.insertionSort (· ≤ ·)) := by
  rw [← List.forall₂_map_right_iff (f := fun y : ℝ => y + e)] at h ⊢
  rw [List.map_insertionSort (· ≤ ·) (· ≤ ·) (fun y : ℝ => y + e) w]
  · exact insertionSort_mono h
  · intro a _ b _
    constructor <;> intro hab <;> linarith

private theorem insertionSort_abs_bound (e : ℝ) {v w : List ℝ}
    (h : List.Forall₂ (fun x y => |x - y| ≤ e) v w) :
    List.Forall₂ (fun x y => |x - y| ≤ e) (v.insertionSort (· ≤ ·)) (w.insertionSort (· ≤ ·)) := by
  apply abs_pair_of_bounds
  · apply insertionSort_add_bound
    exact h.imp fun x y hxy => by have := (abs_le.mp hxy).2; linarith
  · have hrev : List.Forall₂ (fun x y : ℝ => y ≤ x + e) v w :=
      h.imp fun x y hxy => by have := (abs_le.mp hxy).1; linarith
    have hswap : List.Forall₂ (fun x y : ℝ => x ≤ y + e) w v := List.Forall₂.flip hrev
    exact List.Forall₂.flip (insertionSort_add_bound e hswap)

private theorem clip_bound (a e : ℝ) (he : 0 ≤ e) {x y : ℝ} (h : x ≤ y + e) :
    max 0 (x - a) ≤ max 0 (y - a) + e := by
  apply max_le
  · exact add_nonneg (le_max_left _ _) he
  · have hmax := le_max_right 0 (y - a)
    linarith

/-- Applying the same service and gap does not increase the largest
    coordinate error. -/
theorem queueStep_abs_bound (b a e : ℝ) (he : 0 ≤ e) {v w : List ℝ}
    (h : List.Forall₂ (fun x y => |x - y| ≤ e) v w) :
    List.Forall₂ (fun x y => |x - y| ≤ e) (queueStep b a v) (queueStep b a w) := by
  cases h with
  | nil => exact .nil
  | @cons x y v w hxy htail =>
    change List.Forall₂ _
      ((((x + b) :: v).map (fun u => max 0 (u - a))).insertionSort (· ≤ ·))
      ((((y + b) :: w).map (fun u => max 0 (u - a))).insertionSort (· ≤ ·))
    apply insertionSort_abs_bound
    rw [List.forall₂_map_right_iff, List.forall₂_map_left_iff]
    have hb : |(x + b) - (y + b)| ≤ e := by rwa [add_sub_add_right_eq_sub]
    have hpre : List.Forall₂ (fun x y => |x - y| ≤ e) ((x + b) :: v) ((y + b) :: w) :=
      .cons hb htail
    apply hpre.imp
    intro x y hxy
    obtain ⟨lo, hi⟩ := abs_le.mp hxy
    have h₁ := clip_bound a e he (show x ≤ y + e by linarith)
    have h₂ := clip_bound a e he (show y ≤ x + e by linarith)
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Carry one bound through any finite list of common service-gap pairs. -/
theorem queueFold_abs_bound (e : ℝ) (he : 0 ≤ e) (inputs : List (ℝ × ℝ))
    {v w : List ℝ} (h : List.Forall₂ (fun x y => |x - y| ≤ e) v w) :
    List.Forall₂ (fun x y => |x - y| ≤ e)
      (inputs.foldl (fun v p => queueStep p.1 p.2 v) v)
      (inputs.foldl (fun w p => queueStep p.1 p.2 w) w) := by
  induction inputs generalizing v w with
  | nil => exact h
  | cons p tail ih => exact ih (queueStep_abs_bound p.1 p.2 e he h)

/-- A strict contraction would fail on this single-server update. -/
theorem queue_error_one_server_control :
    |(queueStep (2 : ℝ) 0 [0]).headD 0 - (queueStep (2 : ℝ) 0 [1]).headD 0| = 1 := by
  norm_num [queueStep, List.insertionSort, List.orderedInsert, max_def]

#print axioms queueStep_abs_bound
#print axioms queueFold_abs_bound

end FossHalfLoad
