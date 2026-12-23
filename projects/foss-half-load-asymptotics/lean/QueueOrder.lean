import Correspondence
import Mathlib.Data.List.Forall2

namespace FossHalfLoad

private noncomputable def countBelow (t : ℝ) (w : List ℝ) : ℕ :=
  (w.filter (fun u => decide (u ≤ t))).length

private theorem countBelow_cons (t u : ℝ) (w : List ℝ) :
    countBelow t (u :: w) = countBelow t w + (if u ≤ t then 1 else 0) := by
  by_cases h : u ≤ t <;> simp [countBelow, h]

private theorem countBelow_zero (t : ℝ) (w : List ℝ) (h : ∀ u ∈ w, t < u) :
    countBelow t w = 0 := by
  have hf : w.filter (fun u => decide (u ≤ t)) = [] :=
    List.filter_eq_nil_iff.mpr (fun u hu => by simpa using (not_le_of_gt (h u hu)))
  simp [countBelow, hf]

private theorem countBelow_antitone {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w)
    (t : ℝ) : countBelow t w ≤ countBelow t v := by
  induction h with
  | nil => exact le_rfl
  | @cons u x v w hux _ ih =>
    simp only [countBelow_cons]
    by_cases hxt : x ≤ t
    · simp [hxt, hux.trans hxt, ih]
    · simp only [hxt, if_false]
      split <;> omega

/-- On sorted lists of equal length, all threshold counts determine the
    coordinatewise order. The direction reverses for these lower counts. -/
private theorem forall₂_of_countBelow {v w : List ℝ}
    (hv : v.Pairwise (· ≤ ·)) (hw : w.Pairwise (· ≤ ·))
    (hlen : v.length = w.length) (hc : ∀ t, countBelow t w ≤ countBelow t v) :
    List.Forall₂ (· ≤ ·) v w := by
  induction v generalizing w with
  | nil =>
    have : w = [] := List.length_eq_zero_iff.mp hlen.symm
    subst w
    exact .nil
  | cons u v ih =>
    cases w with
    | nil => simp at hlen
    | cons x w =>
      obtain ⟨hu, hv⟩ := List.pairwise_cons.mp hv
      obtain ⟨hx, hw⟩ := List.pairwise_cons.mp hw
      have hux : u ≤ x := by
        by_contra! hxu
        have hz := countBelow_zero x v (fun a ha => hxu.trans_le (hu a ha))
        have h := hc x
        simp [countBelow_cons, hxu.not_ge, hz] at h
      refine .cons hux (ih hv hw (by simpa using hlen) ?_)
      intro t
      by_cases hxt : x ≤ t
      · have h := hc t
        simp only [countBelow_cons, hxt, hux.trans hxt, if_true] at h
        omega
      · rw [countBelow_zero t w (fun a ha => (lt_of_not_ge hxt).trans_le (hx a ha))]
        exact Nat.zero_le _

theorem insertionSort_mono {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w) :
    List.Forall₂ (· ≤ ·) (v.insertionSort (· ≤ ·)) (w.insertionSort (· ≤ ·)) := by
  have pv := List.perm_insertionSort (· ≤ ·) v
  have pw := List.perm_insertionSort (· ≤ ·) w
  apply forall₂_of_countBelow (List.pairwise_insertionSort _ _) (List.pairwise_insertionSort _ _)
  · exact pv.length_eq.trans (h.length_eq.trans pw.length_eq.symm)
  · intro t
    have hv := (pv.filter (fun u => decide (u ≤ t))).length_eq
    have hw := (pw.filter (fun u => decide (u ≤ t))).length_eq
    change countBelow t (v.insertionSort (· ≤ ·)) = countBelow t v at hv
    change countBelow t (w.insertionSort (· ≤ ·)) = countBelow t w at hw
    rw [hv, hw]
    exact countBelow_antitone h t

private theorem map_forall₂_mono (f : ℝ → ℝ) (hf : Monotone f) {v w : List ℝ}
    (h : List.Forall₂ (· ≤ ·) v w) : List.Forall₂ (· ≤ ·) (v.map f) (w.map f) := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons (hf hxy) ih

theorem queueStep_mono (b a : ℝ) {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w) :
    List.Forall₂ (· ≤ ·) (queueStep b a v) (queueStep b a w) := by
  cases h with
  | nil => exact .nil
  | cons hxy htail =>
    apply insertionSort_mono
    exact map_forall₂_mono _ (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h a))
      (.cons (add_le_add hxy (le_refl b)) htail)

theorem queueStep_length (b a : ℝ) (w : List ℝ) : (queueStep b a w).length = w.length := by
  cases w with
  | nil => rfl
  | cons x xs =>
    change ((((x + b) :: xs).map (fun u => max 0 (u - a))).insertionSort (· ≤ ·)).length = _
    rw [(List.perm_insertionSort (· ≤ ·) _).length_eq, List.length_map]
    rfl

theorem queueStep_nonnegative (b a : ℝ) (w : List ℝ) {x : ℝ} (hx : x ∈ queueStep b a w) :
    0 ≤ x := by
  cases w with
  | nil => simp [queueStep] at hx
  | cons u w =>
    change x ∈ (((u + b) :: w).map (fun x => max 0 (x - a))).insertionSort (· ≤ ·) at hx
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ((List.perm_insertionSort (· ≤ ·) _).mem_iff.mp hx)
    exact le_max_left 0 (y - a)

@[simp] theorem fromEmpty_zero (s : ℕ) (A B : ℤ → ℝ) :
    fromEmpty s 0 A B = List.replicate s 0 := rfl

theorem fromEmpty_length (s n : ℕ) (A B : ℤ → ℝ) : (fromEmpty s n A B).length = s := by
  induction n generalizing A B with
  | zero => simp
  | succ n ih => rw [fromEmpty_succ_shift, queueStep_length, ih]

private theorem zeros_below (w : List ℝ) (h : ∀ x ∈ w, 0 ≤ x) :
    List.Forall₂ (· ≤ ·) (List.replicate w.length 0) w := by
  induction w with
  | nil => exact .nil
  | cons x w ih => exact .cons (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

theorem fromEmpty_succ_mono (s n : ℕ) (A B : ℤ → ℝ) :
    List.Forall₂ (· ≤ ·) (fromEmpty s n A B) (fromEmpty s (n + 1) A B) := by
  induction n generalizing A B with
  | zero =>
    rw [fromEmpty_zero]
    have hzero := zeros_below (fromEmpty s 1 A B) (fun x hx => by
      rw [fromEmpty_succ_shift] at hx
      exact queueStep_nonnegative _ _ _ hx)
    simpa only [fromEmpty_length] using hzero
  | succ n ih =>
    rw [fromEmpty_succ_shift s (n + 1) A B, fromEmpty_succ_shift s n A B]
    exact queueStep_mono _ _ (ih _ _)

theorem fromEmpty_wait_mono (s : ℕ) (A B : ℤ → ℝ) :
    Monotone (fun n => (fromEmpty s n A B).headD 0) := by
  apply monotone_nat_of_le_succ
  have head_mono : ∀ {v w : List ℝ}, List.Forall₂ (· ≤ ·) v w → v.headD 0 ≤ w.headD 0 := by
    intro v w h
    cases h with
    | nil => exact le_rfl
    | cons hxy _ => exact hxy
  exact fun n => head_mono (fromEmpty_succ_mono s n A B)

/-- Without the length check, counts can compare lists that have no
    coordinatewise pairing. -/
theorem unequal_length_control :
    (∀ t, countBelow t [1] ≤ countBelow t [0, 0]) ∧
      ¬ List.Forall₂ (· ≤ ·) ([0, 0] : List ℝ) [1] := by
  constructor
  · intro t
    by_cases h : (1 : ℝ) ≤ t
    · have h' : (0 : ℝ) ≤ t := (by norm_num : (0 : ℝ) ≤ 1).trans h
      simp [countBelow, h, h']
    · simp [countBelow, h]
  · intro h
    have hl := h.length_eq
    simp at hl

#print axioms queueStep_mono
#print axioms fromEmpty_succ_mono
#print axioms fromEmpty_wait_mono

end FossHalfLoad
