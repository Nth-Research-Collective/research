import EnvelopePath
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace FossHalfLoad

open scoped BigOperators

section ListSortingHelpers

private noncomputable def countLE (t : ℝ) (w : List ℝ) : ℕ :=
  (w.filter (fun u => decide (u ≤ t))).length

private lemma countLE_cons (t u : ℝ) (w : List ℝ) :
    countLE t (u :: w) = countLE t w + (if u ≤ t then 1 else 0) := by
  by_cases h : u ≤ t <;> simp [countLE, h]

private lemma countLE_append (t : ℝ) (v w : List ℝ) :
    countLE t (v ++ w) = countLE t v + countLE t w := by
  simp [countLE, List.filter_append]

private lemma countLE_perm {v w : List ℝ} (h : v.Perm w) (t : ℝ) :
    countLE t v = countLE t w :=
  (h.filter (fun u => decide (u ≤ t))).length_eq

private lemma countLE_sublist {v w : List ℝ} (h : v.Sublist w) (t : ℝ) :
    countLE t v ≤ countLE t w :=
  (h.filter (fun u => decide (u ≤ t))).length_le

private lemma countLE_eq_zero {t : ℝ} {w : List ℝ} (h : ∀ u ∈ w, t < u) :
    countLE t w = 0 := by
  have hf : w.filter (fun u => decide (u ≤ t)) = [] :=
    List.filter_eq_nil_iff.mpr (fun u hu => by simpa using not_le_of_gt (h u hu))
  simp [countLE, hf]

private lemma countLE_eq_length {t : ℝ} {w : List ℝ} (h : ∀ u ∈ w, u ≤ t) :
    countLE t w = w.length := by
  have hf : w.filter (fun u => decide (u ≤ t)) = w :=
    List.filter_eq_self.mpr (fun u hu => by simpa using h u hu)
  simp [countLE, hf]

private lemma countLE_le_length (t : ℝ) (w : List ℝ) : countLE t w ≤ w.length :=
  List.length_filter_le _ _

private lemma countLE_antitone {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w) (t : ℝ) :
    countLE t w ≤ countLE t v := by
  induction h with
  | nil => exact le_rfl
  | @cons u x v w hux _ ih =>
    simp only [countLE_cons]
    by_cases hxt : x ≤ t
    · simp [hxt, hux.trans hxt, ih]
    · simp only [hxt, if_false]
      split <;> omega

private lemma forall₂_of_countLE {v w : List ℝ}
    (hv : v.Pairwise (· ≤ ·)) (hw : w.Pairwise (· ≤ ·))
    (hlen : v.length = w.length) (hc : ∀ t, countLE t w ≤ countLE t v) :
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
        have hz := countLE_eq_zero (fun a ha => hxu.trans_le (hu a ha))
        have h := hc x
        simp [countLE_cons, hxu.not_ge, hz] at h
      refine .cons hux (ih hv hw (by simpa using hlen) ?_)
      intro t
      by_cases hxt : x ≤ t
      · have h := hc t
        simp only [countLE_cons, hxt, hux.trans hxt, if_true] at h
        omega
      · rw [countLE_eq_zero (fun a ha => (lt_of_not_ge hxt).trans_le (hx a ha))]
        exact Nat.zero_le _

private lemma eq_of_perm_of_sorted {v w : List ℝ}
    (hp : v.Perm w) (hv : v.Pairwise (· ≤ ·)) (hw : w.Pairwise (· ≤ ·)) : v = w := by
  have h1 : List.Forall₂ (· ≤ ·) v w :=
    forall₂_of_countLE hv hw hp.length_eq (fun t => (countLE_perm hp t).ge)
  have h2 : List.Forall₂ (· ≤ ·) w v :=
    forall₂_of_countLE hw hv hp.length_eq.symm (fun t => (countLE_perm hp t).le)
  have haux : ∀ {a b : List ℝ}, List.Forall₂ (· ≤ ·) a b → List.Forall₂ (· ≤ ·) b a → a = b := by
    intro a b hab hba
    induction hab with
    | nil => cases hba; rfl
    | cons hxy _ ih =>
      cases hba with
      | cons hyx htail => exact congrArg₂ List.cons (le_antisymm hxy hyx) (ih htail)
  exact haux h1 h2

theorem insertionSort_eq_self_of_sorted {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) :
    w.insertionSort (· ≤ ·) = w :=
  eq_of_perm_of_sorted (List.perm_insertionSort (· ≤ ·) w)
    (List.pairwise_insertionSort (· ≤ ·) w) hw

theorem insertionSort_map_of_monotone {f : ℝ → ℝ} (hf : Monotone f) (w : List ℝ) :
    (w.map f).insertionSort (· ≤ ·) = (w.insertionSort (· ≤ ·)).map f := by
  apply eq_of_perm_of_sorted
  · exact (List.perm_insertionSort (· ≤ ·) (w.map f)).trans
      ((List.perm_insertionSort (· ≤ ·) w).symm.map f)
  · exact List.pairwise_insertionSort (· ≤ ·) _
  · exact (List.pairwise_insertionSort (· ≤ ·) w).map f (fun _ _ h => hf h)

private lemma countLE_take_of_sorted {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) (v : ℕ) (t : ℝ) :
    countLE t (w.take v) = min v (countLE t w) := by
  induction w generalizing v with
  | nil => simp [countLE]
  | cons x xs ih =>
    cases v with
    | zero => simp [countLE]
    | succ v =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hw
      simp only [List.take_succ_cons, countLE_cons]
      by_cases hxt : x ≤ t
      · rw [if_pos hxt, ih hxs v]
        omega
      · rw [if_neg hxt]
        have hz1 : countLE t (xs.take v) = 0 :=
          countLE_eq_zero (fun u hu => (lt_of_not_ge hxt).trans_le (hx u (List.mem_of_mem_take hu)))
        have hz2 : countLE t xs = 0 :=
          countLE_eq_zero (fun u hu => (lt_of_not_ge hxt).trans_le (hx u hu))
        simp [hz1, hz2]

private lemma countLE_drop_of_sorted {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) (j : ℕ) (t : ℝ) :
    countLE t (w.drop j) = countLE t w - j := by
  induction w generalizing j with
  | nil => simp [countLE]
  | cons x xs ih =>
    cases j with
    | zero => simp
    | succ j =>
      obtain ⟨hx, hxs⟩ := List.pairwise_cons.mp hw
      simp only [List.drop_succ_cons, countLE_cons]
      by_cases hxt : x ≤ t
      · rw [if_pos hxt, ih hxs j]
        omega
      · rw [if_neg hxt]
        have hz1 : countLE t (xs.drop j) = 0 :=
          countLE_eq_zero (fun u hu => (lt_of_not_ge hxt).trans_le (hx u (List.mem_of_mem_drop hu)))
        have hz2 : countLE t xs = 0 :=
          countLE_eq_zero (fun u hu => (lt_of_not_ge hxt).trans_le (hx u hu))
        simp [hz1, hz2]

private lemma pairwise_take {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) (n : ℕ) :
    (w.take n).Pairwise (· ≤ ·) :=
  hw.sublist (List.take_sublist n w)

private lemma pairwise_drop {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) (n : ℕ) :
    (w.drop n).Pairwise (· ≤ ·) :=
  hw.sublist (List.drop_sublist n w)

private lemma forall₂_drop {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w) (n : ℕ) :
    List.Forall₂ (· ≤ ·) (v.drop n) (w.drop n) := by
  induction h generalizing n with
  | nil => simp
  | cons hxy _ ih =>
    cases n with
    | zero => exact .cons hxy (by simpa using ih 0)
    | succ n => exact ih n

private lemma forall₂_map_mono {f : ℝ → ℝ} (hf : Monotone f) {v w : List ℝ}
    (h : List.Forall₂ (· ≤ ·) v w) : List.Forall₂ (· ≤ ·) (v.map f) (w.map f) := by
  induction h with
  | nil => exact .nil
  | cons hxy _ ih => exact .cons (hf hxy) ih

private lemma forall₂_trans {u v w : List ℝ}
    (h1 : List.Forall₂ (· ≤ ·) u v) (h2 : List.Forall₂ (· ≤ ·) v w) :
    List.Forall₂ (· ≤ ·) u w := by
  induction h1 generalizing w with
  | nil => cases h2; exact .nil
  | cons hxy _ ih =>
    cases h2 with
    | cons hyz htail => exact .cons (hxy.trans hyz) (ih htail)

/-- The lowest `v` entries of a sorted list are coordinatewise bounded above by the
    sorted order of any `v`-element sublist. -/
theorem take_insertionSort_le_sublist {sub full : List ℝ} (hsub : sub.Sublist full) :
    List.Forall₂ (· ≤ ·) ((full.insertionSort (· ≤ ·)).take sub.length)
      (sub.insertionSort (· ≤ ·)) := by
  have hlen : ((full.insertionSort (· ≤ ·)).take sub.length).length =
      (sub.insertionSort (· ≤ ·)).length := by
    rw [List.length_take, (List.perm_insertionSort (· ≤ ·) full).length_eq,
      (List.perm_insertionSort (· ≤ ·) sub).length_eq, min_eq_left hsub.length_le]
  apply forall₂_of_countLE
    (pairwise_take (List.pairwise_insertionSort (· ≤ ·) full) sub.length)
    (List.pairwise_insertionSort (· ≤ ·) sub) hlen
  intro t
  rw [countLE_take_of_sorted (List.pairwise_insertionSort (· ≤ ·) full),
    countLE_perm (List.perm_insertionSort (· ≤ ·) full),
    countLE_perm (List.perm_insertionSort (· ≤ ·) sub)]
  exact le_min (countLE_le_length t sub) (countLE_sublist hsub t)

end ListSortingHelpers

section RankDeletion

/-- The largest `r` of the lowest `v` coordinates of a sorted workload vector `w`. -/
def tracked (r v : ℕ) (w : List ℝ) : List ℝ :=
  (w.take v).drop (v - r)

lemma tracked_length {r v : ℕ} {w : List ℝ} (hrv : r ≤ v) (hvs : v ≤ w.length) :
    (tracked r v w).length = r := by
  simp only [tracked, List.length_drop, List.length_take, min_eq_left hvs]
  omega

lemma tracked_pairwise {r v : ℕ} {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) :
    (tracked r v w).Pairwise (· ≤ ·) :=
  pairwise_drop (pairwise_take hw v) (v - r)

lemma tracked_map (f : ℝ → ℝ) (r v : ℕ) (w : List ℝ) :
    tracked r v (w.map f) = (tracked r v w).map f := by
  simp [tracked, List.map_take, List.map_drop]

lemma queueStep_eq_map_insertionSort (b a : ℝ) (x : ℝ) (xs : List ℝ) :
    queueStep b a (x :: xs) =
      (((x + b) :: xs).insertionSort (· ≤ ·)).map (fun u => max 0 (u - a)) := by
  change ((((x + b) :: xs).map (fun u => max 0 (u - a))).insertionSort (· ≤ ·)) = _
  exact insertionSort_map_of_monotone
    (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h a)) ((x + b) :: xs)

lemma queueStep_zero_eq_map_of_sorted {u : List ℝ} (hu : u.Pairwise (· ≤ ·)) (a : ℝ) :
    queueStep 0 a u = u.map (fun x => max 0 (x - a)) := by
  cases u with
  | nil => rfl
  | cons x xs =>
    rw [queueStep_eq_map_insertionSort, add_zero, insertionSort_eq_self_of_sorted hu]

/-- Core pre-gap comparison for an ordinary arrival with `b ≥ 0`:
    adding `b` to the smallest entry of a sorted `v`-element list and keeping its
    top `r` entries is bounded above by adding `b` to the smallest of those top `r`
    entries and re-sorting. -/
private theorem drop_insertionSort_add_le {x : ℝ} {xs : List ℝ}
    (hw : (x :: xs).Pairwise (· ≤ ·))
    {r : ℕ} (hrw : r ≤ (x :: xs).length) {b : ℝ} (hb : 0 ≤ b)
    {t : ℝ} {ts : List ℝ} (hdrop : (x :: xs).drop ((x :: xs).length - r) = t :: ts) :
    List.Forall₂ (· ≤ ·)
      ((((x + b) :: xs).insertionSort (· ≤ ·)).drop ((x :: xs).length - r))
      (((t + b) :: ts).insertionSort (· ≤ ·)) := by
  set v := (x :: xs).length with hv_def
  set j := v - r with hj_def
  have hdrop_len : (t :: ts).length = r := by
    rw [← hdrop, List.length_drop]
    omega
  have hlen_lhs : ((((x + b) :: xs).insertionSort (· ≤ ·)).drop j).length = r := by
    rw [List.length_drop, (List.perm_insertionSort (· ≤ ·) _).length_eq]
    change v - j = r
    omega
  have hlen_rhs : (((t + b) :: ts).insertionSort (· ≤ ·)).length = r := by
    rw [(List.perm_insertionSort (· ≤ ·) _).length_eq]
    exact hdrop_len
  apply forall₂_of_countLE
    (pairwise_drop (List.pairwise_insertionSort (· ≤ ·) _) j)
    (List.pairwise_insertionSort (· ≤ ·) _) (hlen_lhs.trans hlen_rhs.symm)
  intro z
  rw [countLE_drop_of_sorted (List.pairwise_insertionSort (· ≤ ·) _),
    countLE_perm (List.perm_insertionSort (· ≤ ·) _),
    countLE_perm (List.perm_insertionSort (· ≤ ·) _)]
  have hsplit : (x :: xs).take j ++ (t :: ts) = x :: xs := by
    rw [← hdrop]
    exact List.take_append_drop j (x :: xs)
  have hts_sorted : (t :: ts).Pairwise (· ≤ ·) := by
    rw [← hdrop]
    exact pairwise_drop hw j
  obtain ⟨ht_le_ts, _⟩ := List.pairwise_cons.mp hts_sorted
  have hx_le_t : x ≤ t := by
    have ht_mem : t ∈ x :: xs := by
      rw [← hsplit]; simp
    rcases List.mem_cons.mp ht_mem with rfl | ht_xs
    · exact le_rfl
    · exact (List.pairwise_cons.mp hw).1 t ht_xs
  by_cases hzt : z < t
  · have hztb : ¬ (t + b ≤ z) := by linarith
    have hts0 : countLE z ts = 0 :=
      countLE_eq_zero (fun u hu => lt_of_lt_of_le hzt (ht_le_ts u hu))
    simp [countLE_cons, hztb, hts0]
  · push Not at hzt
    have htake_le_t : ∀ u ∈ (x :: xs).take j, u ≤ t := by
      intro u hu
      have hpw : ((x :: xs).take j ++ (t :: ts)).Pairwise (· ≤ ·) := by
        rwa [hsplit]
      exact (List.pairwise_append.mp hpw).2.2 u hu t (by simp)
    have hcount_orig : countLE z (x :: xs) = j + 1 + countLE z ts := by
      rw [← hsplit, countLE_append, countLE_cons, if_pos hzt]
      have htake_all : countLE z ((x :: xs).take j) = ((x :: xs).take j).length :=
        countLE_eq_length (fun u hu => (htake_le_t u hu).trans hzt)
      rw [htake_all, List.length_take, min_eq_left (by omega : j ≤ v)]
      omega
    have hxz : x ≤ z := hx_le_t.trans hzt
    have hcount_xs : countLE z xs = j + countLE z ts := by
      rw [countLE_cons, if_pos hxz] at hcount_orig
      omega
    rw [countLE_cons, countLE_cons, hcount_xs]
    have hcmp : (if t + b ≤ z then 1 else 0) ≤ (if x + b ≤ z then 1 else 0) := by
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; exact h2 (by linarith)
      · exact Nat.zero_le 1
      · exact le_rfl
    omega

/-- Ordinary-arrival rank comparison (Section 1.1 of `foundations.tex`):
    if `tracked r v w ≤ u`, then after an ordinary arrival `(b, a)` with `b ≥ 0`,
    `tracked r v (queueStep b a w) ≤ queueStep b a u`. -/
theorem tracked_queueStep_ordinary {r v : ℕ} {w u : List ℝ}
    (hw : w.Pairwise (· ≤ ·))
    (hr : 0 < r) (hrv : r ≤ v) (hvs : v ≤ w.length) (hulen : u.length = r)
    {b : ℝ} (hb : 0 ≤ b) (a : ℝ)
    (hle : List.Forall₂ (· ≤ ·) (tracked r v w) u) :
    List.Forall₂ (· ≤ ·) (tracked r v (queueStep b a w)) (queueStep b a u) := by
  cases w with
  | nil => simp at hvs; omega
  | cons x xs =>
    cases u with
    | nil => simp at hulen; omega
    | cons y ys =>
      rw [queueStep_eq_map_insertionSort, queueStep_eq_map_insertionSort, tracked_map]
      apply forall₂_map_mono (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h a))
      let sub := (x + b) :: xs.take (v - 1)
      have hsub_sublist : sub.Sublist ((x + b) :: xs) :=
        List.Sublist.cons_cons (x + b) (List.take_sublist (v - 1) xs)
      have hsub_len : sub.length = v := by
        simp only [sub, List.length_cons, List.length_take]
        have hxs_len : v - 1 ≤ xs.length := by simp at hvs; omega
        rw [min_eq_left hxs_len]
        omega
      have hstep1 : List.Forall₂ (· ≤ ·)
          ((((x + b) :: xs).insertionSort (· ≤ ·)).take v)
          (sub.insertionSort (· ≤ ·)) := by
        simpa [hsub_len] using take_insertionSort_le_sublist hsub_sublist
      have hstep1' : List.Forall₂ (· ≤ ·)
          (tracked r v (((x + b) :: xs).insertionSort (· ≤ ·)))
          ((sub.insertionSort (· ≤ ·)).drop (v - r)) :=
        forall₂_drop hstep1 (v - r)
      have htake_eq : (x :: xs).take v = x :: xs.take (v - 1) := by
        cases v with
        | zero => omega
        | succ k => simp
      have htake_len : (x :: xs.take (v - 1)).length = v := by
        rw [← htake_eq, List.length_take, min_eq_left hvs]
      have htake_sorted : (x :: xs.take (v - 1)).Pairwise (· ≤ ·) := by
        rw [← htake_eq]; exact pairwise_take hw v
      cases htr : tracked r v (x :: xs) with
      | nil =>
        have hlen := tracked_length hrv hvs
        rw [htr] at hlen; simp at hlen; omega
      | cons t ts =>
        have hdrop : (x :: xs.take (v - 1)).drop ((x :: xs.take (v - 1)).length - r) = t :: ts := by
          rw [htake_len, ← htake_eq]; exact htr
        have hstep2 : List.Forall₂ (· ≤ ·)
            ((sub.insertionSort (· ≤ ·)).drop (v - r))
            (((t + b) :: ts).insertionSort (· ≤ ·)) := by
          simpa [sub, htake_len] using drop_insertionSort_add_le htake_sorted (by omega) hb hdrop
        rw [htr] at hle
        cases hle with
        | cons hty hts_ys =>
          have hstep3 : List.Forall₂ (· ≤ ·)
              (((t + b) :: ts).insertionSort (· ≤ ·))
              (((y + b) :: ys).insertionSort (· ≤ ·)) :=
            insertionSort_mono (.cons (by linarith) hts_ys)
          exact forall₂_trans hstep1' (forall₂_trans hstep2 hstep3)

/-- Designated-deletion rank comparison (Section 1.1 of `foundations.tex`):
    at a designated arrival with `r < v`, decreasing `v` by one allows the comparison
    queue `u` to skip the service `b` completely (for ANY `b : ℝ`). -/
theorem tracked_queueStep_delete {r v : ℕ} {w u : List ℝ}
    (hw : w.Pairwise (· ≤ ·)) (hrv : r < v) (hvs : v ≤ w.length)
    (b a : ℝ) (hle : List.Forall₂ (· ≤ ·) (tracked r v w) u) :
    List.Forall₂ (· ≤ ·) (tracked r (v - 1) (queueStep b a w))
      (u.map (fun x => max 0 (x - a))) := by
  cases w with
  | nil => simp at hvs; omega
  | cons x xs =>
    rw [queueStep_eq_map_insertionSort, tracked_map]
    apply forall₂_map_mono (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h a))
    let sub := xs.take (v - 1)
    have hsub_sublist : sub.Sublist ((x + b) :: xs) :=
      List.Sublist.cons (x + b) (List.take_sublist (v - 1) xs)
    have hxs_len : v - 1 ≤ xs.length := by simp at hvs; omega
    have hsub_len : sub.length = v - 1 := by
      simp [sub, List.length_take, min_eq_left hxs_len]
    have hsub_sorted : sub.Pairwise (· ≤ ·) :=
      pairwise_take (List.pairwise_cons.mp hw).2 (v - 1)
    have hstep1 : List.Forall₂ (· ≤ ·)
        ((((x + b) :: xs).insertionSort (· ≤ ·)).take (v - 1)) sub := by
      have h := take_insertionSort_le_sublist hsub_sublist
      rwa [hsub_len, insertionSort_eq_self_of_sorted hsub_sorted] at h
    have hstep1' : List.Forall₂ (· ≤ ·)
        (tracked r (v - 1) (((x + b) :: xs).insertionSort (· ≤ ·)))
        (sub.drop (v - 1 - r)) :=
      forall₂_drop hstep1 (v - 1 - r)
    have hsub_drop : sub.drop (v - 1 - r) = tracked r v (x :: xs) := by
      unfold tracked sub
      cases v with
      | zero => omega
      | succ k =>
        have hkr : r ≤ k := by omega
        have hsub_eq : k + 1 - r = (k - r) + 1 := by omega
        simp [hsub_eq, List.drop_succ_cons]
    rw [hsub_drop] at hstep1'
    exact forall₂_trans hstep1' hle

/-- Corollary: when `u` is sorted, skipping service `b` at a designated deletion is
    literally `queueStep 0 a u`. -/
theorem tracked_queueStep_delete_zero {r v : ℕ} {w u : List ℝ}
    (hw : w.Pairwise (· ≤ ·)) (hu : u.Pairwise (· ≤ ·))
    (hrv : r < v) (hvs : v ≤ w.length) (b a : ℝ)
    (hle : List.Forall₂ (· ≤ ·) (tracked r v w) u) :
    List.Forall₂ (· ≤ ·) (tracked r (v - 1) (queueStep b a w)) (queueStep 0 a u) := by
  rw [queueStep_zero_eq_map_of_sorted hu a]
  exact tracked_queueStep_delete hw hrv hvs b a hle

/-- Coordinate-dropping deletion variant (Section 1.1 of `foundations.tex`):
    dropping the smallest coordinate of the comparison vector `u` at a designated
    arrival bounds the lowest `v - 1` coordinates of the full queue. -/
theorem take_queueStep_delete_drop {v : ℕ} {w u : List ℝ}
    (hw : w.Pairwise (· ≤ ·)) (hv : 1 ≤ v) (hvs : v ≤ w.length)
    (b a : ℝ) (hle : List.Forall₂ (· ≤ ·) (w.take v) u) :
    List.Forall₂ (· ≤ ·) ((queueStep b a w).take (v - 1))
      (u.tail.map (fun x => max 0 (x - a))) := by
  cases w with
  | nil => simp at hvs; omega
  | cons x xs =>
    rw [queueStep_eq_map_insertionSort, ← List.map_take]
    apply forall₂_map_mono (fun _ _ h => max_le_max le_rfl (sub_le_sub_right h a))
    let sub := xs.take (v - 1)
    have hsub_sublist : sub.Sublist ((x + b) :: xs) :=
      List.Sublist.cons (x + b) (List.take_sublist (v - 1) xs)
    have hxs_len : v - 1 ≤ xs.length := by simp at hvs; omega
    have hsub_len : sub.length = v - 1 := by
      simp [sub, List.length_take, min_eq_left hxs_len]
    have hsub_sorted : sub.Pairwise (· ≤ ·) :=
      pairwise_take (List.pairwise_cons.mp hw).2 (v - 1)
    have hstep1 : List.Forall₂ (· ≤ ·)
        ((((x + b) :: xs).insertionSort (· ≤ ·)).take (v - 1)) sub := by
      have h := take_insertionSort_le_sublist hsub_sublist
      rwa [hsub_len, insertionSort_eq_self_of_sorted hsub_sorted] at h
    have htake_eq : (x :: xs).take v = x :: sub := by
      cases v with
      | zero => omega
      | succ k => simp [sub]
    rw [htake_eq] at hle
    cases hle with
    | cons _ htail => exact forall₂_trans hstep1 htail

/-- Count of designated deletions among steps `0, ..., n - 1`. -/
def delCount (isDel : ℕ → Bool) (n : ℕ) : ℕ :=
  ((List.range n).filter isDel).length

lemma delCount_zero (isDel : ℕ → Bool) : delCount isDel 0 = 0 := rfl

lemma delCount_succ (isDel : ℕ → Bool) (n : ℕ) :
    delCount isDel (n + 1) = delCount isDel n + (if isDel n then 1 else 0) := by
  simp only [delCount, List.range_succ, List.filter_append, List.length_append]
  cases h : isDel n <;> simp [h]

/-- Multi-step rank-deletion comparison: an `r`-server queue that skips designated
    services bounds the largest `r` of the lowest `s - delCount isDel n` coordinates
    of an `s`-server queue at every step `n`. -/
theorem tracked_runFrom_le (A B : ℕ → ℝ) (isDel : ℕ → Bool) (w u : List ℝ)
    (hw : w.Pairwise (· ≤ ·)) (hu : u.Pairwise (· ≤ ·))
    (hr : 0 < u.length)
    (hB : ∀ i, isDel i = false → 0 ≤ B i)
    (h0 : List.Forall₂ (· ≤ ·) (tracked u.length w.length w) u)
    (n : ℕ) (hcap : u.length + delCount isDel n ≤ w.length) :
    List.Forall₂ (· ≤ ·)
      (tracked u.length (w.length - delCount isDel n) (runFrom A B w n))
      (runFrom A (fun i => if isDel i then 0 else B i) u n) := by
  induction n with
  | zero =>
    simpa [runFrom, delCount_zero] using h0
  | succ k ih =>
    have hdel_succ := delCount_succ isDel k
    have hcap_k : u.length + delCount isDel k ≤ w.length := by omega
    have hprev := ih hcap_k
    have hwk_sorted : (runFrom A B w k).Pairwise (· ≤ ·) := runFrom_sorted A B w hw k
    have huk_sorted : (runFrom A (fun i => if isDel i then 0 else B i) u k).Pairwise (· ≤ ·) :=
      runFrom_sorted A _ u hu k
    have hwk_len : (runFrom A B w k).length = w.length := runFrom_length A B w k
    have huk_len : (runFrom A (fun i => if isDel i then 0 else B i) u k).length = u.length :=
      runFrom_length A _ u k
    simp only [runFrom]
    cases hdk : isDel k with
    | false =>
      have hdel_eq : delCount isDel (k + 1) = delCount isDel k := by
        rw [hdel_succ, hdk]; simp
      rw [hdel_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact tracked_queueStep_ordinary hwk_sorted hr (by omega)
        (by rw [hwk_len]; exact Nat.sub_le _ _) huk_len (hB k hdk) (A k) hprev
    | true =>
      have hdel_eq : w.length - delCount isDel (k + 1) = (w.length - delCount isDel k) - 1 := by
        rw [hdel_succ, hdk]; simp; omega
      rw [hdel_eq]
      simp only [↓reduceIte]
      exact tracked_queueStep_delete_zero hwk_sorted huk_sorted
        (by rw [hdel_succ, hdk] at hcap; simp at hcap; omega)
        (by rw [hwk_len]; exact Nat.sub_le _ _) (B k) (A k) hprev

/-- Because `w` is sorted, the smallest coordinate of `w` is at most the smallest
    coordinate of any nonempty `tracked r v w` slice. -/
theorem headD_le_tracked_headD {r v : ℕ} {w : List ℝ} (hw : w.Pairwise (· ≤ ·))
    (hr : 0 < r) (hrv : r ≤ v) (hvs : v ≤ w.length) :
    w.headD 0 ≤ (tracked r v w).headD 0 := by
  have htr_len : (tracked r v w).length = r := tracked_length hrv hvs
  cases hw_eq : w with
  | nil => rw [hw_eq] at hvs; simp at hvs; omega
  | cons x xs =>
    cases htr : tracked r v (x :: xs) with
    | nil => rw [hw_eq, htr] at htr_len; simp at htr_len; omega
    | cons t ts =>
      have ht_mem : t ∈ x :: xs := by
        have ht_drop : t ∈ ((x :: xs).take v).drop (v - r) := by
          change t ∈ tracked r v (x :: xs)
          rw [htr]; simp
        exact List.mem_of_mem_take (List.mem_of_mem_drop ht_drop)
      rcases List.mem_cons.mp ht_mem with rfl | ht_xs
      · exact le_rfl
      · exact (List.pairwise_cons.mp (hw_eq ▸ hw)).1 t ht_xs

private lemma headD_le_of_forall₂ {a b : List ℝ} (h : List.Forall₂ (· ≤ ·) a b) :
    a.headD 0 ≤ b.headD 0 := by
  cases h with
  | nil => exact le_rfl
  | cons hle _ => exact hle

/-- Direct delay bound from multi-step rank deletion: the full `s`-server queue's
    minimum workload is at most the `r`-server comparison queue's minimum workload. -/
theorem headD_runFrom_le_of_delCount (A B : ℕ → ℝ) (isDel : ℕ → Bool) (w u : List ℝ)
    (hw : w.Pairwise (· ≤ ·)) (hu : u.Pairwise (· ≤ ·))
    (hr : 0 < u.length)
    (hB : ∀ i, isDel i = false → 0 ≤ B i)
    (h0 : List.Forall₂ (· ≤ ·) (tracked u.length w.length w) u)
    (n : ℕ) (hcap : u.length + delCount isDel n ≤ w.length) :
    (runFrom A B w n).headD 0 ≤
      (runFrom A (fun i => if isDel i then 0 else B i) u n).headD 0 := by
  have htr := tracked_runFrom_le A B isDel w u hw hu hr hB h0 n hcap
  have hhead_tr : (runFrom A B w n).headD 0 ≤
      (tracked u.length (w.length - delCount isDel n) (runFrom A B w n)).headD 0 :=
    headD_le_tracked_headD (runFrom_sorted A B w hw n) hr (by omega)
      (by rw [runFrom_length]; exact Nat.sub_le _ _)
  exact hhead_tr.trans (headD_le_of_forall₂ htr)

end RankDeletion

section SpreadAndSuffixWork

/-- Largest service among steps `0, ..., n - 1` (zero at `n = 0`). -/
def maxService (B : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => max (maxService B n) (B n)

lemma maxService_nonneg (B : ℕ → ℝ) (n : ℕ) : 0 ≤ maxService B n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact le_trans ih (le_max_left _ _)

lemma maxService_mono (B : ℕ → ℝ) : Monotone (maxService B) :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

lemma le_maxService (B : ℕ → ℝ) {i n : ℕ} (hi : i < n) : B i ≤ maxService B n := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact (ih hlt).trans (le_max_left _ _)
    · exact le_max_right _ _

private lemma headD_queueStep_ge {w : List ℝ} (hw : w.Pairwise (· ≤ ·))
    (hne : w ≠ []) {b : ℝ} (hb : 0 ≤ b) (a : ℝ) :
    w.headD 0 - a ≤ (queueStep b a w).headD 0 := by
  cases w with
  | nil => exact absurd rfl hne
  | cons x xs =>
    rw [queueStep_eq_map_insertionSort]
    have hperm : (((x + b) :: xs).insertionSort (· ≤ ·)).Perm ((x + b) :: xs) :=
      List.perm_insertionSort (· ≤ ·) _
    have hne' : (((x + b) :: xs).insertionSort (· ≤ ·)) ≠ [] := by
      intro hnil
      have := hperm.length_eq
      rw [hnil] at this
      simp at this
    cases hsort : (((x + b) :: xs).insertionSort (· ≤ ·)) with
    | nil => exact absurd hsort hne'
    | cons m ms =>
      have hm_mem : m ∈ (x + b) :: xs := hperm.mem_iff.mp (by rw [hsort]; simp)
      have hx_le_m : x ≤ m := by
        rcases List.mem_cons.mp hm_mem with rfl | hm_xs
        · linarith
        · exact (List.pairwise_cons.mp hw).1 m hm_xs
      simp only [List.map_cons, List.headD_cons]
      exact (sub_le_sub_right hx_le_m a).trans (le_max_right 0 (m - a))

/-- The least absolute availability `(runFrom ... n).headD 0 + T n` is nondecreasing
    in `n` whenever all services are nonnegative and `T` tracks elapsed time. -/
theorem min_abs_avail_mono (A B T : ℕ → ℝ) (w : List ℝ)
    (hw : w.Pairwise (· ≤ ·)) (hne : w ≠ [])
    (hB : ∀ i, 0 ≤ B i) (hT : ∀ i, T (i + 1) = T i + A i) :
    Monotone (fun n => (runFrom A B w n).headD 0 + T n) := by
  apply monotone_nat_of_le_succ
  intro n
  have hsorted : (runFrom A B w n).Pairwise (· ≤ ·) := runFrom_sorted A B w hw n
  have hne_n : runFrom A B w n ≠ [] := by
    intro hnil
    have hlen := runFrom_length A B w n
    rw [hnil] at hlen
    exact hne (List.length_eq_zero_iff.mp hlen.symm)
  have hstep := headD_queueStep_ge hsorted hne_n (hB n) (A n)
  change (runFrom A B w n).headD 0 + T n ≤ (queueStep (B n) (A n) (runFrom A B w n)).headD 0 + T (n + 1)
  linarith [hT n]

private lemma runFrom_empty_nonneg (A B : ℕ → ℝ) (r n : ℕ) {x : ℝ}
    (hx : x ∈ runFrom A B (List.replicate r 0) n) : 0 ≤ x := by
  cases n with
  | zero =>
    simp only [runFrom, List.mem_replicate] at hx
    exact hx.2.ge
  | succ k =>
    exact queueStep_nonnegative (B k) (A k) (runFrom A B (List.replicate r 0) k) hx

private lemma headD_nonneg_of_mem_nonneg {w : List ℝ} (h : ∀ x ∈ w, 0 ≤ x) :
    0 ≤ w.headD 0 := by
  cases w with
  | nil => exact le_rfl
  | cons x xs => exact h x (by simp)

/-- Spread bound (Section 1.1 of `foundations.tex`):
    from an empty start, every coordinate exceeds the minimum by at most the largest
    service so far. -/
theorem runFrom_empty_spread_le (A B : ℕ → ℝ) (r : ℕ) (hr : 0 < r)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (n : ℕ)
    {x : ℝ} (hx : x ∈ runFrom A B (List.replicate r 0) n) :
    x - (runFrom A B (List.replicate r 0) n).headD 0 ≤ maxService B n := by
  let T : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, A i
  have hT : ∀ i, T (i + 1) = T i + A i := fun i => Finset.sum_range_succ A i
  have hw_sorted : (List.replicate r (0 : ℝ)).Pairwise (· ≤ ·) :=
    List.pairwise_replicate.mpr (Or.inr le_rfl)
  have hw_ne : List.replicate r (0 : ℝ) ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp at this
    omega
  have hw_nn : ∀ y ∈ List.replicate r (0 : ℝ), 0 ≤ y := by
    intro y hy; exact (List.mem_replicate.mp hy).2.ge
  have hmono := min_abs_avail_mono A B T (List.replicate r 0) hw_sorted hw_ne hB hT
  have hhead_nn : 0 ≤ (runFrom A B (List.replicate r 0) n).headD 0 :=
    headD_nonneg_of_mem_nonneg (fun y hy => runFrom_empty_nonneg A B r n hy)
  rcases runFrom_origin A B T (List.replicate r 0) hA hT hw_nn n hx with
      ⟨y, hy, rfl⟩ | ⟨i, hi, rfl⟩
  · have hy0 : y = 0 := (List.mem_replicate.mp hy).2
    have hTn : 0 ≤ T n := Finset.sum_nonneg (fun k _ => hA k)
    have hT0 : T 0 = 0 := by simp [T]
    have hmax0 : max 0 (y - (T n - T 0)) = 0 := by
      rw [hy0, hT0]; exact max_eq_left (by linarith)
    rw [hmax0]
    linarith [maxService_nonneg B n]
  · by_cases hpos : (runFrom A B (List.replicate r 0) i).headD 0 + B i - (T n - T i) ≤ 0
    · rw [max_eq_left hpos]
      linarith [maxService_nonneg B n]
    · push Not at hpos
      rw [max_eq_right (le_of_lt hpos)]
      have hmin := hmono (le_of_lt hi)
      have hBi : B i ≤ maxService B n := le_maxService B hi
      linarith

/-- Pooled suffix sum `∑_{i=j}^{N-1} (B_i - r A_i)`. -/
def suffixSum (r : ℕ) (A B : ℕ → ℝ) (j N : ℕ) : ℝ :=
  ∑ i ∈ Finset.Ico j N, (B i - (r : ℝ) * A i)

/-- Maximum suffix sum `R_N = max_{0 ≤ j ≤ N} ∑_{i=j}^{N-1} (B_i - r A_i)` including
    the empty suffix `j = N`. -/
def maxSuffix (r : ℕ) (A B : ℕ → ℝ) (N : ℕ) : ℝ :=
  Finset.sup' (Finset.range (N + 1)) (by simp) (fun j => suffixSum r A B j N)

lemma suffixSum_self (r : ℕ) (A B : ℕ → ℝ) (N : ℕ) : suffixSum r A B N N = 0 := by
  simp [suffixSum]

lemma suffixSum_succ (r : ℕ) (A B : ℕ → ℝ) {j N : ℕ} (hj : j ≤ N) :
    suffixSum r A B j (N + 1) = suffixSum r A B j N + (B N - (r : ℝ) * A N) := by
  unfold suffixSum
  rw [Finset.sum_Ico_succ_top hj]

lemma zero_le_maxSuffix (r : ℕ) (A B : ℕ → ℝ) (N : ℕ) : 0 ≤ maxSuffix r A B N := by
  have hmem : N ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.lt_succ_self N)
  have hle := Finset.le_sup' (fun j => suffixSum r A B j N) hmem
  rwa [suffixSum_self] at hle

lemma maxSuffix_add_step_le (r : ℕ) (A B : ℕ → ℝ) (N : ℕ) :
    maxSuffix r A B N + (B N - (r : ℝ) * A N) ≤ maxSuffix r A B (N + 1) := by
  have hle : ∀ j ∈ Finset.range (N + 1),
      suffixSum r A B j N + (B N - (r : ℝ) * A N) ≤ maxSuffix r A B (N + 1) := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← suffixSum_succ r A B hjN]
    exact Finset.le_sup' (fun k => suffixSum r A B k (N + 1))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_succ_of_le hjN)))
  have hsup : maxSuffix r A B N ≤ maxSuffix r A B (N + 1) - (B N - (r : ℝ) * A N) := by
    apply Finset.sup'_le
    intro j hj
    linarith [hle j hj]
  linarith

private lemma sum_sub_le_sum_max_sub (a : ℝ) (w : List ℝ) :
    w.sum - (w.length : ℝ) * a ≤ (w.map (fun y => max 0 (y - a))).sum := by
  induction w with
  | nil => simp
  | cons y ws ih =>
    simp only [List.sum_cons, List.length_cons, List.map_cons, Nat.cast_add, Nat.cast_one]
    have h1 : y - a ≤ max 0 (y - a) := le_max_right 0 (y - a)
    linarith

lemma queueStep_sum_ge (b a : ℝ) (w : List ℝ) (hne : w ≠ []) :
    w.sum + b - (w.length : ℝ) * a ≤ (queueStep b a w).sum := by
  cases w with
  | nil => exact absurd rfl hne
  | cons u ws =>
    change (u :: ws).sum + b - ((u :: ws).length : ℝ) * a ≤
      ((((u + b) :: ws).map (fun y => max 0 (y - a))).insertionSort (· ≤ ·)).sum
    rw [(List.perm_insertionSort (· ≤ ·) _).sum_eq]
    have h := sum_sub_le_sum_max_sub a ((u + b) :: ws)
    simp only [List.sum_cons, List.length_cons] at h ⊢
    linarith

/-- Lower half of \eqref{eq:suffix}: total work after `N` steps from empty is at least
    the maximum suffix sum `R_N`. -/
theorem runFrom_empty_sum_ge_maxSuffix (A B : ℕ → ℝ) (r : ℕ) (hr : 0 < r) (N : ℕ) :
    maxSuffix r A B N ≤ (runFrom A B (List.replicate r 0) N).sum := by
  apply Finset.sup'_le
  intro j hj
  have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  induction N with
  | zero =>
    have hj0 : j = 0 := Nat.le_zero.mp hjN
    subst hj0
    simp [suffixSum, runFrom]
  | succ k ih =>
    rcases Nat.le_succ_iff.mp hjN with hjk | rfl
    · rw [suffixSum_succ r A B hjk]
      have hprev := ih (Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)) hjk
      have hlen : (runFrom A B (List.replicate r 0) k).length = r := by
        rw [runFrom_length, List.length_replicate]
      have hne : runFrom A B (List.replicate r 0) k ≠ [] := by
        intro hnil; rw [hnil] at hlen; simp at hlen; omega
      have hstep := queueStep_sum_ge (B k) (A k) (runFrom A B (List.replicate r 0) k) hne
      rw [hlen] at hstep
      change _ ≤ (queueStep (B k) (A k) (runFrom A B (List.replicate r 0) k)).sum
      linarith
    · rw [suffixSum_self]
      exact List.sum_nonneg (fun x hx => runFrom_empty_nonneg A B r (k + 1) hx)

private lemma list_sum_le_length_mul_of_mem_le {w : List ℝ} {M : ℝ} (h : ∀ x ∈ w, x ≤ M) :
    w.sum ≤ (w.length : ℝ) * M := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have hx := h x (by simp)
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    linarith

/-- Upper half of \eqref{eq:suffix}: total work after `N` steps from empty is at most
    `R_N + (r - 1) * B_N^*`. -/
theorem runFrom_empty_sum_le_maxSuffix_add (A B : ℕ → ℝ) (r : ℕ) (hr : 0 < r)
    (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i) (N : ℕ) :
    (runFrom A B (List.replicate r 0) N).sum ≤
      maxSuffix r A B N + ((r - 1 : ℕ) : ℝ) * maxService B N := by
  induction N with
  | zero =>
    simp [runFrom, maxService, maxSuffix, suffixSum]
  | succ k ih =>
    let wNext := runFrom A B (List.replicate r 0) (k + 1)
    have hhead_nn : 0 ≤ wNext.headD 0 :=
      headD_nonneg_of_mem_nonneg (fun y hy => runFrom_empty_nonneg A B r (k + 1) hy)
    rcases lt_or_eq_of_le hhead_nn with hpos | hzero
    · have hsum_eq := queueStep_sum_of_head_pos (A k) (B k)
        (runFrom A B (List.replicate r 0) k) hpos
      have hlen : (runFrom A B (List.replicate r 0) k).length = r := by
        rw [runFrom_length, List.length_replicate]
      rw [hlen] at hsum_eq
      change (queueStep (B k) (A k) (runFrom A B (List.replicate r 0) k)).sum ≤ _
      rw [hsum_eq]
      have hstep := maxSuffix_add_step_le r A B k
      have hB_mono : maxService B k ≤ maxService B (k + 1) := le_max_left _ _
      have hr1_nn : (0 : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      nlinarith
    · have hlen : wNext.length = r := by
        rw [runFrom_length, List.length_replicate]
      cases hwNext : wNext with
      | nil =>
        rw [hwNext] at hlen; simp at hlen; omega
      | cons hd tl =>
        have hhd0 : hd = 0 := by
          have := hzero.symm
          rw [hwNext] at this
          simpa using this
        have htl_len : tl.length = r - 1 := by
          rw [hwNext] at hlen; simp at hlen; omega
        have htl_le : ∀ x ∈ tl, x ≤ maxService B (k + 1) := by
          intro x hx
          have hx_mem : x ∈ wNext := by rw [hwNext]; exact List.mem_cons_of_mem hd hx
          have hsp := runFrom_empty_spread_le A B r hr hA hB (k + 1) hx_mem
          rw [← hzero] at hsp
          linarith
        have htl_sum : tl.sum ≤ ((r - 1 : ℕ) : ℝ) * maxService B (k + 1) := by
          simpa [htl_len] using list_sum_le_length_mul_of_mem_le htl_le
        change wNext.sum ≤ _
        rw [hwNext, List.sum_cons, hhd0, zero_add]
        linarith [zero_le_maxSuffix r A B (k + 1)]

end SpreadAndSuffixWork

section Controls

/-- Negative control for ordinary-arrival rank deletion: without `0 ≤ b`, the tracked
    comparison fails (`w = [5, 10], v = 2, r = 1, b = -10, a = 0`). -/
theorem tracked_ordinary_negative_control :
    ¬ List.Forall₂ (· ≤ ·)
      (tracked 1 2 (queueStep (-10 : ℝ) 0 [5, 10]))
      (queueStep (-10 : ℝ) 0 [10]) := by
  intro h
  have h1 : tracked 1 2 (queueStep (-10 : ℝ) 0 [5, 10]) = [10] := by
    norm_num [tracked, queueStep, List.insertionSort, List.orderedInsert]
  have h2 : queueStep (-10 : ℝ) 0 [10] = [0] := by
    norm_num [queueStep, List.insertionSort, List.orderedInsert]
  rw [h1, h2] at h
  cases h with
  | cons hle _ => norm_num at hle

/-- Positive control for \eqref{eq:suffix}: tight upper bound on `r = 2` servers with
    one large job `B 0 = 10, A 0 = 1` followed by zero arrivals (`U_1 = 9, R_1 = 8, B_1^* = 10`). -/
theorem suffix_work_positive_control :
    let A : ℕ → ℝ := fun _ => 1
    let B : ℕ → ℝ := fun i => if i = 0 then 10 else 0
    maxSuffix 2 A B 1 = 8 ∧
    (runFrom A B (List.replicate 2 0) 1).sum = 9 ∧
    maxService B 1 = 10 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold maxSuffix suffixSum
    have hr2 : Finset.range 2 = {0, 1} := by decide
    simp [hr2]
    norm_num
  · have hrep : List.replicate 2 (0 : ℝ) = [0, 0] := rfl
    rw [hrep]
    norm_num [runFrom, queueStep, List.insertionSort, List.orderedInsert]
  · norm_num [maxService]

end Controls

#print axioms tracked_queueStep_ordinary
#print axioms tracked_queueStep_delete
#print axioms take_queueStep_delete_drop
#print axioms tracked_runFrom_le
#print axioms headD_runFrom_le_of_delCount
#print axioms runFrom_empty_spread_le
#print axioms runFrom_empty_sum_ge_maxSuffix
#print axioms runFrom_empty_sum_le_maxSuffix_add
#print axioms tracked_ordinary_negative_control
#print axioms suffix_work_positive_control

end FossHalfLoad
