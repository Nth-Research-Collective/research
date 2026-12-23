import RankComparison
import DefinitionChecks

namespace FossHalfLoad

open Filter
open scoped BigOperators Topology

section ScalingAndOrder

private lemma queueStep_scale {c : ℝ} (hc : 0 < c) (b a : ℝ) (w : List ℝ) :
    queueStep (b / c) (a / c) (w.map (· / c)) = (queueStep b a w).map (· / c) := by
  cases w with
  | nil => rfl
  | cons x xs =>
    simp only [List.map_cons]
    rw [queueStep_eq_map_insertionSort, queueStep_eq_map_insertionSort]
    have hmono : Monotone (fun u : ℝ => u / c) := fun _ _ h => div_le_div_of_nonneg_right h hc.le
    have hmap : ((x / c + b / c) :: xs.map (· / c)) = ((x + b) :: xs).map (· / c) := by
      simp [add_div]
    rw [hmap, insertionSort_map_of_monotone hmono, List.map_map, List.map_map]
    apply List.map_congr_left
    intro u _
    simp only [Function.comp_apply]
    calc
      max 0 (u / c - a / c) = max (0 / c) ((u - a) / c) := by rw [zero_div, sub_div]
      _ = max 0 (u - a) / c := max_div_div_right hc.le 0 (u - a)

/-- Positive rescaling commutes with `runFrom`. -/
theorem runFrom_scale {c : ℝ} (hc : 0 < c) (A B : ℕ → ℝ) (w : List ℝ) (n : ℕ) :
    runFrom (fun i => A i / c) (fun i => B i / c) (w.map (· / c)) n =
      (runFrom A B w n).map (· / c) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [runFrom, ih]
    exact queueStep_scale hc (B k) (A k) (runFrom A B w k)

private lemma forall₂_map_mono' {f : ℝ → ℝ} (hf : Monotone f) {v w : List ℝ}
    (h : List.Forall₂ (· ≤ ·) v w) : List.Forall₂ (· ≤ ·) (v.map f) (w.map f) := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons (hf hxy) ih

private lemma queueStep_mono_b {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (a : ℝ) (w : List ℝ) :
    List.Forall₂ (· ≤ ·) (queueStep b₁ a w) (queueStep b₂ a w) := by
  cases w with
  | nil => exact .nil
  | cons x xs =>
    rw [queueStep_eq_map_insertionSort, queueStep_eq_map_insertionSort]
    have hmono : Monotone (fun u : ℝ => max 0 (u - a)) :=
      fun _ _ h => max_le_max le_rfl (sub_le_sub_right h a)
    have hbase : List.Forall₂ (· ≤ ·) ((x + b₁) :: xs) ((x + b₂) :: xs) :=
      .cons (by linarith) (List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => le_rfl⟩)
    exact forall₂_map_mono' hmono (insertionSort_mono hbase)

private lemma forall₂_trans' {u v w : List ℝ}
    (h1 : List.Forall₂ (· ≤ ·) u v) (h2 : List.Forall₂ (· ≤ ·) v w) :
    List.Forall₂ (· ≤ ·) u w := by
  induction h1 generalizing w with
  | nil => cases h2; exact .nil
  | cons hxy _ ih =>
    cases h2 with
    | cons hyz htail => exact .cons (hxy.trans hyz) (ih htail)

private lemma runFrom_nonneg {A B : ℕ → ℝ} {w₀ : List ℝ}
    (hw₀ : ∀ u ∈ w₀, 0 ≤ u) (n : ℕ) {x : ℝ} (hx : x ∈ runFrom A B w₀ n) : 0 ≤ x := by
  cases n with
  | zero => exact hw₀ x hx
  | succ k => exact queueStep_nonnegative (B k) (A k) (runFrom A B w₀ k) hx

private lemma headD_nonneg_of_runFrom {A B : ℕ → ℝ} {w₀ : List ℝ}
    (hw₀ : ∀ u ∈ w₀, 0 ≤ u) (n : ℕ) : 0 ≤ (runFrom A B w₀ n).headD 0 := by
  cases h : runFrom A B w₀ n with
  | nil => exact le_rfl
  | cons x xs => exact runFrom_nonneg hw₀ n (by rw [h]; simp)

/-- Dropping all services gives a coordinatewise lower bound `max 0 (w₀ - T n) ≤ runFrom A B w₀ n`. -/
theorem runFrom_ge_zero_service (A B : ℕ → ℝ) (w₀ : List ℝ)
    (hw_sorted : w₀.Pairwise (· ≤ ·)) (hw_nn : ∀ u ∈ w₀, 0 ≤ u)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (n : ℕ) :
    List.Forall₂ (· ≤ ·)
      (w₀.map (fun u => max 0 (u - ∑ i ∈ Finset.range n, A i)))
      (runFrom A B w₀ n) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, runFrom]
    have hmap : w₀.map (fun u => max 0 u) = w₀ := by
      simpa using List.map_congr_left (fun u hu => max_eq_right (hw_nn u hu))
    rw [hmap]
    exact List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => le_rfl⟩
  | succ k ih =>
    have hsorted_lhs : (w₀.map (fun u => max 0 (u - ∑ i ∈ Finset.range k, A i))).Pairwise (· ≤ ·) :=
      hw_sorted.map _ (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h _))
    have hstep1 : List.Forall₂ (· ≤ ·)
        (queueStep 0 (A k) (w₀.map (fun u => max 0 (u - ∑ i ∈ Finset.range k, A i))))
        (queueStep 0 (A k) (runFrom A B w₀ k)) :=
      queueStep_mono 0 (A k) ih
    have hstep2 : List.Forall₂ (· ≤ ·)
        (queueStep 0 (A k) (runFrom A B w₀ k))
        (queueStep (B k) (A k) (runFrom A B w₀ k)) :=
      queueStep_mono_b (hB k) (A k) (runFrom A B w₀ k)
    have hlhs : queueStep 0 (A k) (w₀.map (fun u => max 0 (u - ∑ i ∈ Finset.range k, A i))) =
        w₀.map (fun u => max 0 (u - ∑ i ∈ Finset.range (k + 1), A i)) := by
      rw [queueStep_zero_eq_map_of_sorted hsorted_lhs (A k), List.map_map]
      apply List.map_congr_left
      intro u _
      simp only [Function.comp_apply, Finset.sum_range_succ]
      have hres : ∀ z : ℝ, max 0 (max 0 z - A k) = max 0 (z - A k) := by
        intro z
        by_cases hz : z ≤ 0
        · rw [max_eq_left hz, max_eq_left (by linarith [hA k]),
            max_eq_left (by linarith [hA k])]
        · rw [max_eq_right (le_of_lt (lt_of_not_ge hz))]
      rw [hres]
      congr 1; ring
    rw [← hlhs]
    exact forall₂_trans' hstep1 hstep2

/-- Lower half of the coordinate sandwich: every terminal coordinate is at least
    `max u v - T N` where `v = (runFrom ... N).headD 0 + T N`. -/
theorem runFrom_ge_avail_level (A B : ℕ → ℝ) (w₀ : List ℝ)
    (hw_sorted : w₀.Pairwise (· ≤ ·)) (hw_nn : ∀ u ∈ w₀, 0 ≤ u)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (N : ℕ) :
    let T := ∑ i ∈ Finset.range N, A i
    let v := (runFrom A B w₀ N).headD 0 + T
    List.Forall₂ (· ≤ ·) (w₀.map (fun u => max u v - T)) (runFrom A B w₀ N) := by
  intro T v
  have hbase := runFrom_ge_zero_service A B w₀ hw_sorted hw_nn hA hB N
  have hsortedN : (runFrom A B w₀ N).Pairwise (· ≤ ·) := runFrom_sorted A B w₀ hw_sorted N
  have hhead_le : ∀ x ∈ runFrom A B w₀ N, (runFrom A B w₀ N).headD 0 ≤ x := by
    cases h : runFrom A B w₀ N with
    | nil => intro x hx; simp at hx
    | cons hd tl =>
      intro x hx
      rw [h] at hsortedN
      rcases List.mem_cons.mp hx with rfl | htl
      · exact le_rfl
      · exact (List.pairwise_cons.mp hsortedN).1 x htl
  rw [List.forall₂_iff_get] at hbase ⊢
  refine ⟨by simpa using hbase.1, fun i hi₁ hi₂ => ?_⟩
  have h1 := hbase.2 i (by simpa using hi₁) hi₂
  have h2 := hhead_le ((runFrom A B w₀ N).get ⟨i, hi₂⟩) (List.get_mem _ _)
  have hi0 : i < w₀.length := by simpa using hi₁
  simp only [List.get_eq_getElem, List.getElem_map] at h1 h2 ⊢
  have h3 : w₀[i]'hi0 - T ≤ (runFrom A B w₀ N)[i]'hi₂ :=
    (le_max_right 0 (w₀[i]'hi0 - T)).trans h1
  have h4 : v - T ≤ (runFrom A B w₀ N)[i]'hi₂ := by
    have : v - T = (runFrom A B w₀ N).headD 0 := by simp [v]
    rwa [this]
  by_cases hcmp : w₀[i]'hi0 ≤ v
  · rw [max_eq_right hcmp]; exact h4
  · rw [max_eq_left (le_of_not_ge hcmp)]; exact h3

/-- Upper half of the coordinate sandwich (by direct induction on `n ≤ N`):
    every coordinate at epoch `n` is at most `max u (v_n + M) - T n` where
    `v_n = headD_n + T n` and `M = maxService B N`. -/
theorem runFrom_le_avail_level (A B : ℕ → ℝ) (w₀ : List ℝ)
    (hw_sorted : w₀.Pairwise (· ≤ ·)) (hw_ne : w₀ ≠ []) (hw_nn : ∀ u ∈ w₀, 0 ≤ u)
    (hB : ∀ i, 0 ≤ B i) (N : ℕ) :
    ∀ n ≤ N,
      let T := ∑ i ∈ Finset.range n, A i
      let v := (runFrom A B w₀ n).headD 0 + T
      List.Forall₂ (· ≤ ·) (runFrom A B w₀ n)
        (w₀.map (fun u => max u (v + maxService B N) - T)) := by
  let Tfun : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, A i
  have hT : ∀ i, Tfun (i + 1) = Tfun i + A i := fun i => Finset.sum_range_succ A i
  have hmono_v := min_abs_avail_mono A B Tfun w₀ hw_sorted hw_ne hB hT
  have hM_nn : 0 ≤ maxService B N := maxService_nonneg B N
  intro n hn
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, sub_zero, runFrom]
    rw [List.forall₂_iff_get]
    refine ⟨by simp, fun i hi₁ hi₂ => ?_⟩
    simp only [List.get_eq_getElem, List.getElem_map]
    exact le_max_left _ _
  | succ k ih =>
    have hk_le : k ≤ N := Nat.le_of_succ_le hn
    have hprev := ih hk_le
    set Tk := Tfun k
    set Tk1 := Tfun (k + 1)
    set vk := (runFrom A B w₀ k).headD 0 + Tk
    set vk1 := (runFrom A B w₀ (k + 1)).headD 0 + Tk1
    set M := maxService B N
    have hBk_le_M : B k ≤ M := le_maxService B hn
    have hvk_le_vk1 : vk ≤ vk1 := hmono_v (Nat.le_succ k)
    have hhead1_nn : 0 ≤ (runFrom A B w₀ (k + 1)).headD 0 := headD_nonneg_of_runFrom hw_nn (k + 1)
    have hTk1_le : Tk1 ≤ vk1 + M := by simp only [vk1]; linarith
    have hlen_k : (runFrom A B w₀ k).length = w₀.length := runFrom_length A B w₀ k
    cases hwk : runFrom A B w₀ k with
    | nil =>
      rw [hwk] at hlen_k
      exact absurd (List.length_eq_zero_iff.mp hlen_k.symm) hw_ne
    | cons hd tl =>
      cases hw0 : w₀ with
      | nil => exact absurd hw0 hw_ne
      | cons u₀ u_tl =>
        have hprev' : List.Forall₂ (· ≤ ·) (hd :: tl)
            ((u₀ :: u_tl).map (fun u => max u (vk + M) - Tk)) := by
          have hprev0 : List.Forall₂ (· ≤ ·) (runFrom A B w₀ k)
              (w₀.map (fun u => max u (vk + M) - Tk)) := hprev
          rwa [hwk, hw0] at hprev0
        cases hprev' with
        | cons hhd htl =>
          have hhd_add : hd + B k ≤ max u₀ (vk + M) - Tk := by
            have hvk_eq : vk = hd + Tk := by simp [vk, hwk]
            linarith [hBk_le_M, le_max_right u₀ (vk + M)]
          have hraw : List.Forall₂ (· ≤ ·) ((hd + B k) :: tl)
              ((u₀ :: u_tl).map (fun u => max u (vk + M) - Tk)) :=
            .cons hhd_add htl
          have hR_sorted : ((u₀ :: u_tl).map (fun u => max u (vk + M) - Tk)).Pairwise (· ≤ ·) :=
            (hw0 ▸ hw_sorted).map _ (fun _ _ h => sub_le_sub_right (max_le_max h le_rfl) Tk)
          have hsort : List.Forall₂ (· ≤ ·)
              (((hd + B k) :: tl).insertionSort (· ≤ ·))
              ((u₀ :: u_tl).map (fun u => max u (vk + M) - Tk)) := by
            rw [← insertionSort_eq_self_of_sorted hR_sorted]
            exact insertionSort_mono hraw
          have hmap_mono := forall₂_map_mono' (f := fun x : ℝ => max 0 (x - A k))
            (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h (A k))) hsort
          have hstep_eq : runFrom A B (u₀ :: u_tl) (k + 1) =
              (((hd + B k) :: tl).insertionSort (· ≤ ·)).map (fun x => max 0 (x - A k)) := by
            have hwk' : runFrom A B (u₀ :: u_tl) k = hd :: tl := by rwa [hw0] at hwk
            simp only [runFrom, hwk']
            exact queueStep_eq_map_insertionSort (B k) (A k) hd tl
          rw [← hstep_eq] at hmap_mono
          have hbound : List.Forall₂ (· ≤ ·)
              (((u₀ :: u_tl).map (fun u => max u (vk + M) - Tk)).map (fun x => max 0 (x - A k)))
              ((u₀ :: u_tl).map (fun u => max u (vk1 + M) - Tk1)) := by
            rw [List.map_map, List.forall₂_iff_get]
            refine ⟨by simp, fun i hi₁ hi₂ => ?_⟩
            have hi' : i < (u₀ :: u_tl).length := by simpa using hi₂
            simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply]
            have hTk1_eq : Tk1 = Tk + A k := hT k
            rw [sub_sub, ← hTk1_eq]
            apply max_le
            · linarith [le_max_right ((u₀ :: u_tl)[i]'hi') (vk1 + M)]
            · exact sub_le_sub_right (max_le_max le_rfl (by linarith)) Tk1
          simpa only [hw0, Tk1, vk1, M, Tfun] using forall₂_trans' hmap_mono hbound

end ScalingAndOrder

section FillWorkProperties

private lemma fillWork_add_le (w : List ℝ) (z : ℝ) {m : ℝ} (hm : 0 ≤ m) :
    fillWork w (z + m) ≤ fillWork w z + (w.length : ℝ) * m := by
  induction w with
  | nil => simp [fillWork]
  | cons u us ih =>
    simp only [fillWork, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : max 0 (z + m - u) ≤ max 0 (z - u) + m := by
      apply max_le
      · linarith [le_max_left 0 (z - u)]
      · linarith [le_max_right 0 (z - u)]
    have h2 : fillWork us (z + m) ≤ fillWork us z + (us.length : ℝ) * m := ih
    simp only [fillWork] at h2
    linarith

private lemma fillWork_sum_max (w : List ℝ) (z : ℝ) :
    (w.map (fun u => max u z)).sum = w.sum + fillWork w z := by
  induction w with
  | nil => simp [fillWork]
  | cons u us ih =>
    simp only [fillWork, List.map_cons, List.sum_cons] at ih ⊢
    have h1 : max u z = u + max 0 (z - u) := by
      by_cases h : u ≤ z
      · rw [max_eq_right h, max_eq_right (by linarith)]; ring
      · rw [max_eq_left (le_of_not_ge h), max_eq_left (by linarith)]; ring
    linarith

private lemma fillWork_sub_sum (w : List ℝ) (z t : ℝ) :
    (w.map (fun u => max u z - t)).sum = w.sum + fillWork w z - (w.length : ℝ) * t := by
  have hsub : ∀ l : List ℝ, (l.map (fun x => x - t)).sum = l.sum - (l.length : ℝ) * t := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih, Nat.cast_add]; ring
  have hcomp : w.map (fun u => max u z - t) = (w.map (fun u => max u z)).map (fun x => x - t) := by
    rw [List.map_map]; rfl
  rw [hcomp, hsub, List.length_map, fillWork_sum_max]

private lemma fillWork_abs_diff {w₁ w₂ : List ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : List.Forall₂ (fun a b => |a - b| ≤ δ) w₁ w₂) (z : ℝ) :
    |fillWork w₁ z - fillWork w₂ z| ≤ (w₁.length : ℝ) * δ := by
  induction h with
  | nil => simp [fillWork]
  | @cons a b l₁ l₂ hab _ ih =>
    simp only [fillWork, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have h1 : |max 0 (z - a) - max 0 (z - b)| ≤ δ := by
      rw [abs_le] at hab ⊢
      constructor
      · have hL : max 0 (z - b) ≤ max 0 (z - a) + δ :=
          max_le (by linarith [le_max_left 0 (z - a)]) (by linarith [le_max_right 0 (z - a)])
        linarith
      · have hR : max 0 (z - a) ≤ max 0 (z - b) + δ :=
          max_le (by linarith [le_max_left 0 (z - b)]) (by linarith [le_max_right 0 (z - b)])
        linarith
    have htri : |(max 0 (z - a) + (l₁.map (fun u => max 0 (z - u))).sum) -
        (max 0 (z - b) + (l₂.map (fun u => max 0 (z - u))).sum)| ≤
        |max 0 (z - a) - max 0 (z - b)| +
        |(l₁.map (fun u => max 0 (z - u))).sum - (l₂.map (fun u => max 0 (z - u))).sum| := by
      have : (max 0 (z - a) + (l₁.map (fun u => max 0 (z - u))).sum) -
          (max 0 (z - b) + (l₂.map (fun u => max 0 (z - u))).sum) =
          (max 0 (z - a) - max 0 (z - b)) +
          ((l₁.map (fun u => max 0 (z - u))).sum - (l₂.map (fun u => max 0 (z - u))).sum) := by ring
      rw [this]
      exact abs_add_le _ _
    simp only [fillWork] at ih
    linarith

private lemma fillWork_slope_ge_one (w : List ℝ) {z₁ z₂ : ℝ} (hle : z₁ ≤ z₂)
    (hpos : 0 < fillWork w z₁) : z₂ - z₁ ≤ fillWork w z₂ - fillWork w z₁ := by
  induction w with
  | nil => simp [fillWork] at hpos
  | cons u us ih =>
    simp only [fillWork, List.map_cons, List.sum_cons] at hpos ⊢
    have hterm_mono : max 0 (z₁ - u) ≤ max 0 (z₂ - u) := max_le_max le_rfl (by linarith)
    have hrest_mono : fillWork us z₁ ≤ fillWork us z₂ := by
      clear ih hpos
      induction us with
      | nil => exact le_rfl
      | cons v vs ih2 =>
        simp only [fillWork, List.map_cons, List.sum_cons]
        exact add_le_add (max_le_max le_rfl (by linarith)) ih2
    by_cases hu : 0 < z₁ - u
    · have h1 : max 0 (z₁ - u) = z₁ - u := max_eq_right hu.le
      have h2 : max 0 (z₂ - u) = z₂ - u := max_eq_right (by linarith)
      simp only [fillWork] at hrest_mono
      linarith
    · have h1 : max 0 (z₁ - u) = 0 := max_eq_left (le_of_not_gt hu)
      rw [h1, zero_add] at hpos
      have hsub := ih hpos
      simp only [fillWork] at hsub
      linarith

private lemma fillWork_le_length_mul {w : List ℝ} (hnn : ∀ u ∈ w, 0 ≤ u) {z : ℝ} (hz : 0 ≤ z) :
    fillWork w z ≤ (w.length : ℝ) * z := by
  induction w with
  | nil => simp [fillWork]
  | cons u us ih =>
    simp only [fillWork, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hu : 0 ≤ u := hnn u (by simp)
    have h1 : max 0 (z - u) ≤ z := max_le hz (by linarith)
    have h2 := ih (fun v hv => hnn v (List.mem_cons_of_mem u hv))
    simp only [fillWork] at h2
    linarith

private lemma fillWork_ge_sub_head {w : List ℝ} (hne : w ≠ []) (z : ℝ) :
    z - w.headD 0 ≤ fillWork w z := by
  cases w with
  | nil => exact absurd rfl hne
  | cons u us =>
    simp only [fillWork, List.map_cons, List.sum_cons, List.headD_cons]
    have h1 : z - u ≤ max 0 (z - u) := le_max_right 0 (z - u)
    have h2 : 0 ≤ fillWork us z := fillWork_nonnegative us z
    simp only [fillWork] at h2
    linarith

/-- Convexity of `fillWork w` with `fillWork w 0 = 0` for nonnegative `w`:
    `u * fillWork w v ≥ v * fillWork w u` for `0 ≤ u ≤ v`. -/
private lemma fillWork_convex_mul {w : List ℝ} (hnn : ∀ u ∈ w, 0 ≤ u)
    {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    v * fillWork w u ≤ u * fillWork w v := by
  induction w with
  | nil => simp [fillWork]
  | cons a as ih =>
    simp only [fillWork, List.map_cons, List.sum_cons]
    have ha : 0 ≤ a := hnn a (by simp)
    have h1 : v * max 0 (u - a) ≤ u * max 0 (v - a) := by
      by_cases hua : u ≤ a
      · rw [max_eq_left (by linarith), mul_zero]
        exact mul_nonneg hu (le_max_left 0 (v - a))
      · have huv_a : a ≤ v := le_trans (le_of_not_ge hua) huv
        rw [max_eq_right (by linarith : 0 ≤ u - a), max_eq_right (by linarith : 0 ≤ v - a)]
        nlinarith
    have h2 := ih (fun x hx => hnn x (List.mem_cons_of_mem a hx))
    simp only [fillWork] at h2
    linarith

private lemma sum_le_of_forall₂ {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w) : v.sum ≤ w.sum := by
  induction h with
  | nil => exact le_rfl
  | cons hxy _ ih => simp only [List.sum_cons]; linarith

private lemma runFrom_sum_ge (A B : ℕ → ℝ) (w₀ : List ℝ) (hne : w₀ ≠ []) (N : ℕ) :
    w₀.sum + (∑ i ∈ Finset.range N, B i) - (w₀.length : ℝ) * (∑ i ∈ Finset.range N, A i) ≤
      (runFrom A B w₀ N).sum := by
  induction N with
  | zero => simp [runFrom]
  | succ k ih =>
    have hlen : (runFrom A B w₀ k).length = w₀.length := runFrom_length A B w₀ k
    have hne_k : runFrom A B w₀ k ≠ [] := by
      intro hnil; rw [hnil] at hlen; exact hne (List.length_eq_zero_iff.mp hlen.symm)
    have hstep := queueStep_sum_ge (B k) (A k) (runFrom A B w₀ k) hne_k
    rw [hlen] at hstep
    simp only [runFrom, Finset.sum_range_succ]
    linarith

/-- Last-zero work conservation: at every horizon `N`, there is `j ≤ N` that is either
    `0` or has zero minimum workload, with exact work conservation from `j` to `N`. -/
theorem exists_last_zero_conservation (A B : ℕ → ℝ) (w₀ : List ℝ)
    (hw_nn : ∀ u ∈ w₀, 0 ≤ u) (N : ℕ) :
    ∃ j ≤ N, (j = 0 ∨ (runFrom A B w₀ j).headD 0 = 0) ∧
      (runFrom A B w₀ N).sum =
        (runFrom A B w₀ j).sum + (∑ i ∈ Finset.range N, B i - ∑ i ∈ Finset.range j, B i) -
          (w₀.length : ℝ) * (∑ i ∈ Finset.range N, A i - ∑ i ∈ Finset.range j, A i) := by
  induction N with
  | zero => exact ⟨0, le_rfl, Or.inl rfl, by simp⟩
  | succ k ih =>
    have hhead_nn : 0 ≤ (runFrom A B w₀ (k + 1)).headD 0 := headD_nonneg_of_runFrom hw_nn (k + 1)
    rcases lt_or_eq_of_le hhead_nn with hpos | hzero
    · rcases ih with ⟨j, hj, hcond, hsum⟩
      refine ⟨j, Nat.le_succ_of_le hj, hcond, ?_⟩
      have hstep := queueStep_sum_of_head_pos (A k) (B k) (runFrom A B w₀ k) hpos
      rw [runFrom_length A B w₀ k] at hstep
      change (queueStep (B k) (A k) (runFrom A B w₀ k)).sum = _
      rw [hstep, hsum, Finset.sum_range_succ, Finset.sum_range_succ]
      ring
    · exact ⟨k + 1, le_rfl, Or.inr hzero.symm, by ring⟩

end FillWorkProperties

section QuantitativeFluidLimit

/-- Quantitative deterministic fluid interval bound (Lemma `lem:fluid` of `foundations.tex`):
    in already-scaled units, if initial workloads, elapsed time, prefix service sums,
    and max service are within `(δ, Δ, M)` of the fluid parameters `(w, t, ρ)`, then
    every terminal coordinate is within an explicit error of `fluidAdvance ρ t w`.
    Does not require stability (`ρ < s`). -/
theorem runFrom_fluid_quantitative
    {w w₀ : List ℝ} (_hw_sorted : w.Pairwise (· ≤ ·)) (hw_ne : w ≠ [])
    (_hw_nn : ∀ u ∈ w, 0 ≤ u)
    (hw0_sorted : w₀.Pairwise (· ≤ ·)) (hw0_nn : ∀ u ∈ w₀, 0 ≤ u)
    {ρ t δ Δ η : ℝ} (hρ : 0 < ρ) (ht : 0 < t) (hδ : 0 ≤ δ) (hΔ : 0 ≤ Δ) (hη : 0 < η)
    (A B : ℕ → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (N : ℕ)
    (hw_close : List.Forall₂ (fun a b => |a - b| ≤ δ) w₀ w)
    (hTN : |∑ i ∈ Finset.range N, A i - t| ≤ δ)
    (hprefix : ∀ k ≤ N, |∑ i ∈ Finset.range k, B i - ρ * ∑ i ∈ Finset.range k, A i| ≤ Δ)
    (hsmall : ρ * δ + Δ + (w.length : ℝ) * maxService B N + (w.length : ℝ) * δ < ρ * t) :
    let s : ℝ := w.length
    let M : ℝ := maxService B N
    let E₁ : ℝ := ρ * δ + Δ + s * M + s * δ
    let Vmax : ℝ := w₀.headD 0 + (s + ρ) * (t + δ) + 2 * Δ + s * M
    let E₂ : ℝ := max (s * η + ρ * δ + Δ + s * M + s * δ)
      (δ + 3 * Vmax * (2 * Δ + s * M) / (ρ * η))
    List.Forall₂ (fun a b => |a - b| ≤ max (E₁ + δ) E₂ + M + 2 * δ)
      (runFrom A B w₀ N) (fluidAdvance ρ t w) := by
  intro s M E₁ Vmax E₂
  have hlen : w₀.length = w.length := hw_close.length_eq
  have hw0_ne : w₀ ≠ [] := by
    intro hnil; rw [hnil] at hlen; exact hw_ne (List.length_eq_zero_iff.mp hlen.symm)
  set TN := ∑ i ∈ Finset.range N, A i
  set SN := ∑ i ∈ Finset.range N, B i
  set v := (runFrom A B w₀ N).headD 0 + TN
  set y := waterLevel ρ t w
  set vStar := max t y
  have hy_fill : fillWork w y = ρ * t := fillWork_waterLevel ρ t w hw_ne (mul_pos hρ ht)
  have hM_nn : 0 ≤ M := maxService_nonneg B N
  have hs_nn : 0 ≤ s := Nat.cast_nonneg _
  have hTN_nn : 0 ≤ TN := Finset.sum_nonneg (fun i _ => hA i)
  have hSN_nn : 0 ≤ SN := Finset.sum_nonneg (fun i _ => hB i)
  have hTN_bounds : -δ ≤ TN - t ∧ TN - t ≤ δ := abs_le.mp hTN
  have hSN_bounds : -Δ ≤ SN - ρ * TN ∧ SN - ρ * TN ≤ Δ := abs_le.mp (hprefix N le_rfl)
  have hs_eq : (w.length : ℝ) = s := rfl
  have hM_eq : maxService B N = M := rfl
  have hE₁_eq : E₁ = ρ * δ + Δ + s * M + s * δ := rfl
  -- Two-sided coordinate sandwich at N
  have hsand_lo := runFrom_ge_avail_level A B w₀ hw0_sorted hw0_nn hA hB N
  have hsand_hi := runFrom_le_avail_level A B w₀ hw0_sorted hw0_ne hw0_nn hB N N le_rfl
  -- Sum inequalities at N
  have hsum_lo : w₀.sum + fillWork w₀ v - s * TN ≤ (runFrom A B w₀ N).sum := by
    have := sum_le_of_forall₂ hsand_lo
    rwa [fillWork_sub_sum, hlen, hs_eq] at this
  have hsum_hi : (runFrom A B w₀ N).sum ≤ w₀.sum + fillWork w₀ v + s * M - s * TN := by
    have h1 := sum_le_of_forall₂ hsand_hi
    rw [fillWork_sub_sum, hlen, hs_eq, hM_eq] at h1
    have h2 := fillWork_add_le w₀ v hM_nn
    rw [hlen, hs_eq] at h2
    linarith only [h1, h2]
  -- Step 1: lower bound on v
  have hv_lower : vStar - (E₁ + δ) ≤ v := by
    have hsum_ge := runFrom_sum_ge A B w₀ hw0_ne N
    rw [hlen, hs_eq] at hsum_ge
    have hGv_ge : SN - s * M ≤ fillWork w₀ v := by linarith only [hsum_hi, hsum_ge]
    have hdiff := (abs_le.mp (fillWork_abs_diff hδ hw_close v)).2
    rw [hlen, hs_eq] at hdiff
    have hGw_ge : ρ * t - E₁ ≤ fillWork w v := by
      have hρt : ρ * (t - δ) ≤ ρ * TN := mul_le_mul_of_nonneg_left (by linarith only [hTN_bounds.1]) hρ.le
      linarith only [hGv_ge, hdiff, hSN_bounds.1, hρt, hE₁_eq]
    have hGw_pos : 0 < fillWork w v := by
      have hE₁_lt : E₁ < ρ * t := by simpa [hE₁_eq, hs_eq, hM_eq] using hsmall
      linarith only [hGw_ge, hE₁_lt]
    have hy_le : y - E₁ ≤ v := by
      by_cases hvy : v ≤ y
      · have hslope := fillWork_slope_ge_one w hvy hGw_pos
        linarith only [hslope, hy_fill, hGw_ge]
      · have hE₁_nn : 0 ≤ E₁ := by rw [hE₁_eq]; positivity
        linarith only [hvy, hE₁_nn]
    have ht_le : t - δ ≤ v := by
      have hhead_nn : 0 ≤ (runFrom A B w₀ N).headD 0 := headD_nonneg_of_runFrom hw0_nn N
      have hv_def : v = (runFrom A B w₀ N).headD 0 + TN := rfl
      linarith only [hhead_nn, hv_def, hTN_bounds.1]
    have hE₁_nn : 0 ≤ E₁ := by rw [hE₁_eq]; positivity
    have hmax_le : vStar ≤ v + (E₁ + δ) :=
      max_le (by linarith only [ht_le, hE₁_nn]) (by linarith only [hy_le, hδ])
    linarith only [hmax_le]
  -- Step 2: upper bound on v
  have hv_upper : v ≤ vStar + E₂ := by
    rcases exists_last_zero_conservation A B w₀ hw0_nn N with ⟨j, hjN, hcond, hcons⟩
    rw [hlen, hs_eq] at hcons
    rcases hcond with rfl | hj_zero
    · -- Case j = 0: exact work conservation from start
      simp only [runFrom, Finset.range_zero, Finset.sum_empty, sub_zero] at hcons
      have hGv_le : fillWork w₀ v ≤ SN := by linarith only [hsum_lo, hcons]
      have hdiff := (abs_le.mp (fillWork_abs_diff hδ hw_close v)).1
      rw [hlen, hs_eq] at hdiff
      have hGw_le : fillWork w v ≤ ρ * t + ρ * δ + Δ + s * δ := by
        have hρt : ρ * TN ≤ ρ * (t + δ) := mul_le_mul_of_nonneg_left (by linarith only [hTN_bounds.2]) hρ.le
        linarith only [hGv_le, hdiff, hSN_bounds.2, hρt]
      have hv_le_y : v ≤ y + (ρ * δ + Δ + s * δ) := by
        by_cases hyv : y ≤ v
        · have hslope := fillWork_slope_ge_one w hyv (by rw [hy_fill]; positivity)
          linarith only [hslope, hy_fill, hGw_le]
        · have hnn : 0 ≤ ρ * δ + Δ + s * δ := by positivity
          linarith only [hyv, hnn]
      have h1 : ρ * δ + Δ + s * δ ≤ E₂ := by
        have h1a : ρ * δ + Δ + s * δ ≤ s * η + ρ * δ + Δ + s * M + s * δ := by
          have ha : 0 ≤ s * η := by positivity
          have hb : 0 ≤ s * M := by positivity
          linarith only [ha, hb]
        exact h1a.trans (le_max_left _ _)
      linarith only [hv_le_y, h1, le_max_right t y]
    · -- Case (runFrom ... j).headD 0 = 0
      set u := ∑ i ∈ Finset.range j, A i
      set Sj := ∑ i ∈ Finset.range j, B i
      have hu_nn : 0 ≤ u := Finset.sum_nonneg (fun i _ => hA i)
      have hSj_nn : 0 ≤ Sj := Finset.sum_nonneg (fun i _ => hB i)
      have hu_le_TN : u ≤ TN := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono hjN) (fun i _ _ => hA i)
      have hheadN_nn : 0 ≤ (runFrom A B w₀ N).headD 0 := headD_nonneg_of_runFrom hw0_nn N
      have hv_def : v = (runFrom A B w₀ N).headD 0 + TN := rfl
      have hu_le_v : u ≤ v := by linarith only [hu_le_TN, hheadN_nn, hv_def]
      have hSj_bounds : -Δ ≤ Sj - ρ * u ∧ Sj - ρ * u ≤ Δ := abs_le.mp (hprefix j hjN)
      -- Sandwich at epoch j (where v_j = 0 + u = u)
      have hsand_j := runFrom_le_avail_level A B w₀ hw0_sorted hw0_ne hw0_nn hB N j hjN
      have hsum_j_hi : (runFrom A B w₀ j).sum ≤ w₀.sum + fillWork w₀ u + s * M - s * u := by
        have h1 := sum_le_of_forall₂ hsand_j
        rw [hj_zero, zero_add, fillWork_sub_sum, hlen, hs_eq, hM_eq] at h1
        have h2 := fillWork_add_le w₀ u hM_nn
        rw [hlen, hs_eq] at h2
        linarith only [h1, h2]
      have hsum_j_lo := runFrom_sum_ge A B w₀ hw0_ne j
      rw [hlen, hs_eq] at hsum_j_lo
      have hGu_ge : Sj - s * M ≤ fillWork w₀ u := by linarith only [hsum_j_hi, hsum_j_lo]
      have hGdiff_le : fillWork w₀ v - fillWork w₀ u ≤ (SN - Sj) + s * M := by
        linarith only [hsum_lo, hcons, hsum_j_hi]
      have hGu_le_su : fillWork w₀ u ≤ s * u := by
        simpa [hlen, hs_eq] using fillWork_le_length_mul hw0_nn hu_nn
      by_cases hu_small : u ≤ η
      · have hGv_le : fillWork w₀ v ≤ s * η + ρ * TN + Δ + s * M := by
          have hsu : s * u ≤ s * η := mul_le_mul_of_nonneg_left hu_small hs_nn
          linarith only [hGdiff_le, hGu_le_su, hsu, hSN_bounds.2, hSj_nn]
        have hdiff := (abs_le.mp (fillWork_abs_diff hδ hw_close v)).1
        rw [hlen, hs_eq] at hdiff
        have hGw_le : fillWork w v ≤ ρ * t + (s * η + ρ * δ + Δ + s * M + s * δ) := by
          have hρt : ρ * TN ≤ ρ * (t + δ) := mul_le_mul_of_nonneg_left (by linarith only [hTN_bounds.2]) hρ.le
          linarith only [hGv_le, hdiff, hρt]
        have hv_le_y : v ≤ y + (s * η + ρ * δ + Δ + s * M + s * δ) := by
          by_cases hyv : y ≤ v
          · have hslope := fillWork_slope_ge_one w hyv (by rw [hy_fill]; positivity)
            linarith only [hslope, hy_fill, hGw_le]
          · have hnn : 0 ≤ s * η + ρ * δ + Δ + s * M + s * δ := by positivity
            linarith only [hyv, hnn]
        have hleE2 : s * η + ρ * δ + Δ + s * M + s * δ ≤ E₂ := le_max_left _ _
        linarith only [hv_le_y, hleE2, le_max_right t y]
      · push Not at hu_small
        have hv_le_Vmax : v ≤ Vmax := by
          have h1 := fillWork_ge_sub_head hw0_ne v
          have h2 : SN - Sj ≤ ρ * (TN - u) + 2 * Δ := by
            linarith only [hSN_bounds.2, hSj_bounds.1]
          have h3 : s * u ≤ s * (t + δ) :=
            mul_le_mul_of_nonneg_left (by linarith only [hu_le_TN, hTN_bounds.2]) hs_nn
          have h4 : ρ * (TN - u) ≤ ρ * (t + δ) :=
            mul_le_mul_of_nonneg_left (by linarith only [hu_nn, hTN_bounds.2]) hρ.le
          have hVmax_eq : Vmax = w₀.headD 0 + (s + ρ) * (t + δ) + 2 * Δ + s * M := rfl
          linarith only [h1, hGdiff_le, hGu_le_su, h2, h3, h4, hVmax_eq]
        have hVmax_nn : 0 ≤ Vmax := by linarith only [hu_nn, hu_le_v, hv_le_Vmax]
        have hconv : (v - u) * fillWork w₀ u ≤ u * (fillWork w₀ v - fillWork w₀ u) := by
          have := fillWork_convex_mul hw0_nn hu_nn hu_le_v
          linarith only [this]
        have hLHS_ge : (v - u) * (ρ * u - Δ - s * M) ≤ (v - u) * fillWork w₀ u :=
          mul_le_mul_of_nonneg_left (by linarith only [hGu_ge, hSj_bounds.1]) (by linarith only [hu_le_v])
        have hRHS_le : u * (fillWork w₀ v - fillWork w₀ u) ≤ u * (ρ * (TN - u) + 2 * Δ + s * M) :=
          mul_le_mul_of_nonneg_left (by linarith only [hGdiff_le, hSN_bounds.2, hSj_bounds.1]) hu_nn
        have hkey : ρ * u * (v - TN) ≤ u * (2 * Δ + s * M) + (v - u) * (Δ + s * M) := by
          nlinarith only [hconv, hLHS_ge, hRHS_le]
        have hkey2 : ρ * u * (v - TN) ≤ 3 * Vmax * (2 * Δ + s * M) := by
          have hE_nn : 0 ≤ 2 * Δ + s * M := by positivity
          have hu_le_Vmax : u ≤ Vmax := hu_le_v.trans hv_le_Vmax
          have hvu_le_Vmax : v - u ≤ Vmax := by linarith only [hu_nn, hv_le_Vmax]
          have h1 : u * (2 * Δ + s * M) ≤ Vmax * (2 * Δ + s * M) :=
            mul_le_mul_of_nonneg_right hu_le_Vmax hE_nn
          have h2 : (v - u) * (Δ + s * M) ≤ Vmax * (2 * Δ + s * M) := by
            have hle1 : Δ + s * M ≤ 2 * Δ + s * M := by linarith only [hΔ]
            have hle2 : 0 ≤ Δ + s * M := by positivity
            exact (mul_le_mul_of_nonneg_left hle1 (by linarith only [hu_le_v])).trans
              (mul_le_mul_of_nonneg_right hvu_le_Vmax hE_nn)
          linarith only [hkey, h1, h2, mul_nonneg hVmax_nn hE_nn]
        have hρu_pos : 0 < ρ * u := mul_pos hρ (lt_trans hη hu_small)
        have hρη_pos : 0 < ρ * η := mul_pos hρ hη
        have hv_sub_TN : v - TN ≤ 3 * Vmax * (2 * Δ + s * M) / (ρ * η) := by
          have hdiv1 : v - TN ≤ 3 * Vmax * (2 * Δ + s * M) / (ρ * u) :=
            (le_div_iff₀ hρu_pos).mpr (by linarith only [hkey2])
          have hnum_nn : 0 ≤ 3 * Vmax * (2 * Δ + s * M) := by positivity
          have hdiv2 : 3 * Vmax * (2 * Δ + s * M) / (ρ * u) ≤
              3 * Vmax * (2 * Δ + s * M) / (ρ * η) :=
            div_le_div_of_nonneg_left hnum_nn hρη_pos (mul_le_mul_of_nonneg_left hu_small.le hρ.le)
          exact hdiv1.trans hdiv2
        have hleE2 : δ + 3 * Vmax * (2 * Δ + s * M) / (ρ * η) ≤ E₂ := le_max_right _ _
        linarith only [hv_sub_TN, hTN_bounds.2, hleE2, le_max_left t y]
  -- Step 3: combine |v - vStar| ≤ max (E₁ + δ) E₂ with the coordinate sandwich
  set E := max (E₁ + δ) E₂
  have hv_err : |v - vStar| ≤ E := by
    rw [abs_le]
    exact ⟨by linarith only [hv_lower, le_max_left (E₁ + δ) E₂],
      by linarith only [hv_upper, le_max_right (E₁ + δ) E₂]⟩
  have hE_nn : 0 ≤ E := le_trans (abs_nonneg _) hv_err
  -- fluidAdvance ρ t w = w.map (fun u => max u vStar - t)
  have hfluid_eq : fluidAdvance ρ t w = w.map (fun u => max u vStar - t) := by
    unfold fluidAdvance
    apply List.map_congr_left
    intro u _
    simp only [y, vStar, max_assoc]
    rw [max_comm y t]
  rw [hfluid_eq, List.forall₂_iff_get]
  have hlen_run : (runFrom A B w₀ N).length = w.length :=
    (runFrom_length A B w₀ N).trans hlen
  refine ⟨by simp [hlen_run], fun i hi₁ hi₂ => ?_⟩
  have hi0 : i < w₀.length := by rwa [hlen, ← List.length_map (f := fun u => max u vStar - t)]
  have hi_w : i < w.length := by simpa using hi₂
  have hlo_i := (List.forall₂_iff_get.mp hsand_lo).2 i (by simpa using hi0) hi₁
  have hhi_i := (List.forall₂_iff_get.mp hsand_hi).2 i hi₁ (by simpa using hi0)
  have hw_i := (List.forall₂_iff_get.mp hw_close).2 i hi0 hi_w
  simp only [List.get_eq_getElem, List.getElem_map] at hlo_i hhi_i hw_i ⊢
  have hw_ib := abs_le.mp hw_i
  have hv_ib := abs_le.mp hv_err
  rw [abs_le]
  constructor
  · have hmax_lo : max (w[i]'hi_w) vStar - max δ E ≤ max (w₀[i]'hi0) v := by
      rw [sub_le_iff_le_add]
      apply max_le
      · linarith only [hw_ib.1, le_max_left (w₀[i]'hi0) v, le_max_left δ E]
      · linarith only [hv_ib.1, le_max_right (w₀[i]'hi0) v, le_max_right δ E]
    have hmax_le_sum : max δ E ≤ E + δ := max_le (by linarith only [hE_nn]) (by linarith only [hδ])
    linarith only [hlo_i, hmax_lo, hmax_le_sum, hTN_bounds.2, hM_nn]
  · have hmax_hi : max (w₀[i]'hi0) (v + M) ≤ max (w[i]'hi_w) vStar + (E + M + δ) := by
      apply max_le
      · linarith only [hw_ib.2, le_max_left (w[i]'hi_w) vStar, hE_nn, hM_nn]
      · linarith only [hv_ib.2, le_max_right (w[i]'hi_w) vStar, hδ]
    linarith only [hhi_i, hmax_hi, hTN_bounds.1, hM_eq]

/-- Sequential deterministic fluid interval limit (Lemma `lem:fluid` of `foundations.tex`):
    along any sequence with scaling `x k → ∞`, scaled initial vector `→ w`, scaled elapsed
    time `→ t`, uniform prefix service error `→ 0`, and scaled max service `→ 0`,
    the scaled terminal workload vector converges coordinatewise to `fluidAdvance ρ t w`. -/
theorem runFrom_fluid_tendsto
    {w : List ℝ} (hw_sorted : w.Pairwise (· ≤ ·)) (hw_ne : w ≠ []) (hw_nn : ∀ u ∈ w, 0 ≤ u)
    {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 < t)
    (x : ℕ → ℝ) (hx : ∀ᶠ k in atTop, 0 < x k)
    (N : ℕ → ℕ) (wInit : ℕ → List ℝ) (A B : ℕ → ℕ → ℝ)
    (hwInit_sorted : ∀ k, (wInit k).Pairwise (· ≤ ·))
    (hwInit_nn : ∀ k, ∀ u ∈ wInit k, 0 ≤ u)
    (hA : ∀ k i, 0 ≤ A k i) (hB : ∀ k i, 0 ≤ B k i)
    (hinit : ListLimit (fun k => (wInit k).map (· / x k)) w)
    (htime : Tendsto (fun k => (∑ i ∈ Finset.range (N k), A k i) / x k) atTop (𝓝 t))
    (hpref : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ m ≤ N k,
      |(∑ i ∈ Finset.range m, B k i) / x k - ρ * ((∑ i ∈ Finset.range m, A k i) / x k)| ≤ ε)
    (hmax : Tendsto (fun k => maxService (B k) (N k) / x k) atTop (𝓝 0)) :
    ListLimit (fun k => (runFrom (A k) (B k) (wInit k) (N k)).map (· / x k))
      (fluidAdvance ρ t w) := by
  intro ε hε
  set s : ℝ := (w.length : ℝ)
  have hs_pos : (0 : ℝ) < s := by
    simp only [s]
    exact Nat.cast_pos.mpr (List.length_pos_iff.mpr hw_ne)
  set η : ℝ := ε / (4 * s)
  have hη : 0 < η := by positivity
  set Vcap : ℝ := (w.headD 0 + 1) + (s + ρ) * (t + 1) + 2 + s
  have hVcap_pos : 0 < Vcap := by
    have hwh : 0 ≤ w.headD 0 := by
      cases w with
      | nil => exact absurd rfl hw_ne
      | cons hd _ => exact hw_nn hd (by simp)
    positivity
  -- Choose small positive δ₀ so all error terms are ≤ ε
  let c₁ : ℝ := ρ + 1 + 2 * s + 4
  have hc₁_pos : 0 < c₁ := by positivity
  let c₂ : ℝ := 3 * Vcap * (2 + s) / (ρ * η)
  have hc₂_nn : 0 ≤ c₂ := by positivity
  let δ₀ : ℝ := min (min 1 (ρ * t / (2 * c₁)))
    (min (ε / (4 * c₁)) (ε / (4 * (c₂ + 4))))
  have hδ₀_pos : 0 < δ₀ := by
    have h1 : 0 < ρ * t / (2 * c₁) := by positivity
    have h2 : 0 < ε / (4 * c₁) := by positivity
    have h3 : 0 < ε / (4 * (c₂ + 4)) := by positivity
    exact lt_min (lt_min zero_lt_one h1) (lt_min h2 h3)
  have hδ₀_le1 : δ₀ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀_small : c₁ * δ₀ ≤ ρ * t / 2 := by
    have h : δ₀ ≤ ρ * t / (2 * c₁) := (min_le_left _ _).trans (min_le_right _ _)
    have h2 : 2 * c₁ * δ₀ ≤ ρ * t := (le_div_iff₀' (by positivity : 0 < 2 * c₁)).mp h
    linarith
  have hδ₀_eps1 : c₁ * δ₀ ≤ ε / 4 := by
    have h : δ₀ ≤ ε / (4 * c₁) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : 4 * c₁ * δ₀ ≤ ε := (le_div_iff₀' (by positivity : 0 < 4 * c₁)).mp h
    linarith
  have hδ₀_eps2 : (c₂ + 4) * δ₀ ≤ ε / 4 := by
    have h : δ₀ ≤ ε / (4 * (c₂ + 4)) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : 4 * (c₂ + 4) * δ₀ ≤ ε := (le_div_iff₀' (by positivity : 0 < 4 * (c₂ + 4))).mp h
    linarith
  have h_ev_time : ∀ᶠ k in atTop, |(∑ i ∈ Finset.range (N k), A k i) / x k - t| ≤ δ₀ := by
    filter_upwards [Metric.tendsto_nhds.mp htime δ₀ hδ₀_pos] with k hk
    exact le_of_lt (by simpa [Real.dist_eq] using hk)
  have h_ev_max : ∀ᶠ k in atTop, maxService (B k) (N k) / x k ≤ δ₀ := by
    filter_upwards [Metric.tendsto_nhds.mp hmax δ₀ hδ₀_pos] with k hk
    rw [Real.dist_eq, sub_zero] at hk
    exact (le_abs_self _).trans hk.le
  filter_upwards [hx, hinit δ₀ hδ₀_pos, h_ev_time, hpref δ₀ hδ₀_pos, h_ev_max] with
      k hxk hinit_k htime_k hpref_k hmax_k
  have hscale_run : (runFrom (A k) (B k) (wInit k) (N k)).map (· / x k) =
      runFrom (fun i => A k i / x k) (fun i => B k i / x k) ((wInit k).map (· / x k)) (N k) :=
    (runFrom_scale hxk (A k) (B k) (wInit k) (N k)).symm
  rw [hscale_run]
  have hA' : ∀ i, 0 ≤ A k i / x k := fun i => div_nonneg (hA k i) hxk.le
  have hB' : ∀ i, 0 ≤ B k i / x k := fun i => div_nonneg (hB k i) hxk.le
  have hw0_sorted : ((wInit k).map (· / x k)).Pairwise (· ≤ ·) :=
    (hwInit_sorted k).map _ (fun _ _ h => div_le_div_of_nonneg_right h hxk.le)
  have hw0_nn : ∀ u ∈ (wInit k).map (· / x k), 0 ≤ u := by
    intro u hu
    rcases List.mem_map.mp hu with ⟨z, hz, rfl⟩
    exact div_nonneg (hwInit_nn k z hz) hxk.le
  have hmax_scaled : maxService (fun i => B k i / x k) (N k) = maxService (B k) (N k) / x k := by
    clear hinit_k htime_k hpref_k hmax_k hscale_run
    induction (N k) with
    | zero => simp [maxService]
    | succ m ih => simp only [maxService, ih, max_div_div_right hxk.le]
  set M := maxService (fun i => B k i / x k) (N k)
  have hM_le : M ≤ δ₀ := by rw [← hmax_scaled] at hmax_k; exact hmax_k
  have hM_nn : 0 ≤ M := maxService_nonneg _ _
  have hTN_k : |∑ i ∈ Finset.range (N k), (A k i / x k) - t| ≤ δ₀ := by
    rw [← Finset.sum_div]; exact htime_k
  have hpref_k' : ∀ m ≤ N k,
      |∑ i ∈ Finset.range m, (B k i / x k) - ρ * ∑ i ∈ Finset.range m, (A k i / x k)| ≤ δ₀ := by
    intro m hm
    rw [← Finset.sum_div, ← Finset.sum_div]
    exact hpref_k m hm
  have hsmall_k : ρ * δ₀ + δ₀ + s * M + s * δ₀ < ρ * t := by
    have h1 : s * M ≤ s * δ₀ := mul_le_mul_of_nonneg_left hM_le hs_pos.le
    have : ρ * δ₀ + δ₀ + s * δ₀ + s * δ₀ ≤ c₁ * δ₀ := by
      simp only [c₁]; nlinarith
    linarith [mul_pos hρ ht]
  have hq := runFrom_fluid_quantitative hw_sorted hw_ne hw_nn hw0_sorted hw0_nn
    hρ ht hδ₀_pos.le hδ₀_pos.le hη (fun i => A k i / x k) (fun i => B k i / x k) hA' hB' (N k)
    hinit_k hTN_k hpref_k' hsmall_k
  have hhead_aux : ∀ {a b : List ℝ}, b ≠ [] →
      List.Forall₂ (fun u v => |u - v| ≤ δ₀) a b → a.headD 0 ≤ b.headD 0 + 1 := by
    intro a b hb h
    cases h with
    | nil => exact absurd rfl hb
    | cons hhd _ =>
      have := (abs_le.mp hhd).2
      simp only [List.headD_cons]
      linarith
  have hhead0_le : ((wInit k).map (· / x k)).headD 0 ≤ w.headD 0 + 1 :=
    hhead_aux hw_ne hinit_k
  have hVmax_le : ((wInit k).map (· / x k)).headD 0 + (s + ρ) * (t + δ₀) + 2 * δ₀ + s * M ≤ Vcap := by
    have h1 : (s + ρ) * (t + δ₀) ≤ (s + ρ) * (t + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : s * M ≤ s * 1 := mul_le_mul_of_nonneg_left (hM_le.trans hδ₀_le1) hs_pos.le
    simp only [Vcap]
    linarith
  have hVmax_nn : 0 ≤ ((wInit k).map (· / x k)).headD 0 + (s + ρ) * (t + δ₀) + 2 * δ₀ + s * M := by
    have hhd0_nn : 0 ≤ ((wInit k).map (· / x k)).headD 0 := by
      cases h : ((wInit k).map (· / x k)) with
      | nil => exact le_rfl
      | cons a _ => exact hw0_nn a (by rw [h]; simp)
    positivity
  have hE1_bound : (ρ * δ₀ + δ₀ + s * M + s * δ₀) + δ₀ + M + 2 * δ₀ ≤ ε := by
    have h1 : s * M ≤ s * δ₀ := mul_le_mul_of_nonneg_left hM_le hs_pos.le
    have h2 : (ρ * δ₀ + δ₀ + s * δ₀ + s * δ₀) + δ₀ + δ₀ + 2 * δ₀ ≤ c₁ * δ₀ := by
      simp only [c₁]; nlinarith
    linarith
  have hE2a_bound : (s * η + ρ * δ₀ + δ₀ + s * M + s * δ₀) + M + 2 * δ₀ ≤ ε := by
    have hsη : s * η = ε / 4 := by
      simp only [η]; field_simp [hs_pos.ne']
    have h1 : s * M ≤ s * δ₀ := mul_le_mul_of_nonneg_left hM_le hs_pos.le
    have h2 : ρ * δ₀ + δ₀ + s * δ₀ + s * δ₀ + δ₀ + 2 * δ₀ ≤ c₁ * δ₀ := by
      simp only [c₁]; nlinarith
    linarith
  have hE2b_bound :
      (δ₀ + 3 * (((wInit k).map (· / x k)).headD 0 + (s + ρ) * (t + δ₀) + 2 * δ₀ + s * M) *
        (2 * δ₀ + s * M) / (ρ * η)) + M + 2 * δ₀ ≤ ε := by
    have h1 : 2 * δ₀ + s * M ≤ (2 + s) * δ₀ := by
      have := mul_le_mul_of_nonneg_left hM_le hs_pos.le
      linarith
    have h2 : 3 * (((wInit k).map (· / x k)).headD 0 + (s + ρ) * (t + δ₀) + 2 * δ₀ + s * M) *
        (2 * δ₀ + s * M) ≤ 3 * Vcap * ((2 + s) * δ₀) := by
      have ha : 0 ≤ 2 * δ₀ + s * M := by positivity
      have hb : 0 ≤ 3 * (((wInit k).map (· / x k)).headD 0 + (s + ρ) * (t + δ₀) + 2 * δ₀ + s * M) := by
        linarith
      nlinarith
    have h3 : 3 * (((wInit k).map (· / x k)).headD 0 + (s + ρ) * (t + δ₀) + 2 * δ₀ + s * M) *
        (2 * δ₀ + s * M) / (ρ * η) ≤ c₂ * δ₀ := by
      have hdiv := div_le_div_of_nonneg_right h2 (mul_pos hρ hη).le
      have hc2_eq : 3 * Vcap * ((2 + s) * δ₀) / (ρ * η) = c₂ * δ₀ := by
        simp only [c₂]; ring
      rwa [hc2_eq] at hdiv
    linarith
  refine hq.imp (fun a b hab => hab.trans ?_)
  have hmax_le : max ((ρ * δ₀ + δ₀ + s * M + s * δ₀) + δ₀)
      (max (s * η + ρ * δ₀ + δ₀ + s * M + s * δ₀)
        (δ₀ + 3 * (((wInit k).map (· / x k)).headD 0 + (s + ρ) * (t + δ₀) + 2 * δ₀ + s * M) *
          (2 * δ₀ + s * M) / (ρ * η))) + M + 2 * δ₀ ≤ ε := by
    have hA1 : (ρ * δ₀ + δ₀ + s * M + s * δ₀) + δ₀ ≤ ε - M - 2 * δ₀ := by linarith
    have hA2 : s * η + ρ * δ₀ + δ₀ + s * M + s * δ₀ ≤ ε - M - 2 * δ₀ := by linarith
    have hA3 : δ₀ + 3 * (((wInit k).map (· / x k)).headD 0 + (s + ρ) * (t + δ₀) + 2 * δ₀ + s * M) *
        (2 * δ₀ + s * M) / (ρ * η) ≤ ε - M - 2 * δ₀ := by linarith
    have hM := max_le hA1 (max_le hA2 hA3)
    linarith
  exact hmax_le

end QuantitativeFluidLimit

section Controls

/-- Positive control matching `fluid_control_affine`: with `s = 3`, `ρ = 5/2`, `t = 2`,
    `w = [0, 0, 4]`, deterministic inputs `A ≡ 1, B ≡ 5/2` over `N k = 2 * k` steps
    converge after scaling by `k` to `fluidAdvance (5/2) 2 [0, 0, 4] = [1/2, 1/2, 2]`. -/
theorem fluid_path_positive_control :
    ListLimit
      (fun k : ℕ =>
        (runFrom (fun _ => (1 : ℝ)) (fun _ => (5 / 2 : ℝ))
          ([0, 0, 4 * (k : ℝ)]) (2 * k)).map (· / (k : ℝ)))
      [1 / 2, 1 / 2, 2] := by
  rw [← fluid_control_affine]
  have hw_sorted : ([0, 0, (4 : ℝ)] : List ℝ).Pairwise (· ≤ ·) := by
    simp [List.pairwise_cons]
  have hw_ne : ([0, 0, (4 : ℝ)] : List ℝ) ≠ [] := by simp
  have hw_nn : ∀ u ∈ ([0, 0, (4 : ℝ)] : List ℝ), 0 ≤ u := by
    intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> norm_num
  refine runFrom_fluid_tendsto hw_sorted hw_ne hw_nn (by norm_num) (by norm_num)
    (fun k => (k : ℝ)) ?_ (fun k => 2 * k) (fun k => [0, 0, 4 * (k : ℝ)])
    (fun _ _ => 1) (fun _ _ => 5 / 2) ?_ ?_ (fun _ _ => by norm_num) (fun _ _ => by norm_num)
    ?_ ?_ ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    exact_mod_cast (Nat.succ_le_iff.mp hk)
  · intro k
    simp [List.pairwise_cons, Nat.cast_nonneg]
  · intro k u hu
    simp at hu
    rcases hu with rfl | rfl | rfl <;> positivity
  · intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    simp only [List.map_cons, List.map_nil, zero_div, mul_div_cancel_right₀ _ hk0]
    exact List.Forall₂.cons (by simpa using hε.le)
      (List.Forall₂.cons (by simpa using hε.le)
        (List.Forall₂.cons (by simpa using hε.le) List.Forall₂.nil))
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    simp [Finset.sum_const, nsmul_eq_mul, hk0]
  · intro ε hε
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
    intro m _
    simp [Finset.sum_const, nsmul_eq_mul]
    have h0 : (m : ℝ) * (5 / 2 : ℝ) / (k : ℝ) - (5 / 2 : ℝ) * ((m : ℝ) / (k : ℝ)) = 0 := by ring
    rw [h0, abs_zero]
    exact hε.le
  · have hmax_le : ∀ k : ℕ, maxService (fun _ => (5 / 2 : ℝ)) (2 * k) ≤ 5 / 2 := by
      intro k
      induction (2 * k) with
      | zero => norm_num [maxService]
      | succ m ih => exact max_le ih le_rfl
    have h0 : Tendsto (fun k : ℕ => (5 / 2 : ℝ) / (k : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun k =>
      div_nonneg (maxService_nonneg _ _) (Nat.cast_nonneg k))
      (Eventually.of_forall fun k =>
        div_le_div_of_nonneg_right (hmax_le k) (Nat.cast_nonneg k)) h0

end Controls

#print axioms runFrom_scale
#print axioms runFrom_ge_avail_level
#print axioms runFrom_le_avail_level
#print axioms exists_last_zero_conservation
#print axioms runFrom_fluid_quantitative
#print axioms runFrom_fluid_tendsto
#print axioms fluid_path_positive_control

end FossHalfLoad
