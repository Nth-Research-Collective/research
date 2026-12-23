import CriticalQueue
import StationaryLimit

/-!
# The Critical Queue on the Intermediate Band (`paper/critical.tex`, Subsection 2.2)

Proves:
1. Deterministic single-large-service replacement test (`det_replacement_test`) via
   `FluidPath.runFrom_fluid_quantitative`, spread monotonicity (`runFrom_spread_le`),
   and positive-minimum work conservation.
2. Public Kolmogorov maximal inequality (`kolmogorov_maximal_ineq`), service excess tail mean
   (`service_excess_mean_le`), and two-sided truncated net-increment mean bound
   (`truncated_net_abs_mean_le`).
3. Uniform intermediate-band estimate (`critical_band_uniform`, `\eqref{eq:single}`
   and uniform band claim in Lemma 2.1 of `paper/critical.tex`), with power constant
   `C` independent of the squeeze `γ`, tolerance `η`, and band endpoints `L₀, r₀`.
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section DeterministicHelpers

/-- `queueStep` is monotone in both the service size `b` and the state vector `w`. -/
lemma queueStep_mono_B {b₁ b₂ : ℝ} (hb : b₁ ≤ b₂) (a : ℝ) {v w : List ℝ}
    (hvw : List.Forall₂ (· ≤ ·) v w) :
    List.Forall₂ (· ≤ ·) (queueStep b₁ a v) (queueStep b₂ a w) := by
  have h1 : List.Forall₂ (· ≤ ·) (queueStep b₁ a v) (queueStep b₂ a v) := by
    cases v with
    | nil => simp [queueStep]
    | cons x xs =>
      rw [queueStep_eq_map_insertionSort, queueStep_eq_map_insertionSort]
      have hhead : List.Forall₂ (· ≤ ·) ((x + b₁) :: xs) ((x + b₂) :: xs) :=
        List.Forall₂.cons (by linarith) (List.forall₂_same.mpr fun _ _ => le_rfl)
      have hsort := insertionSort_mono hhead
      exact List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (hsort.imp fun u₁ u₂ hu => max_le_max (le_refl (0 : ℝ)) (sub_le_sub_right hu a)))
  have htrans : ∀ {l₁ l₂ l₃ : List ℝ}, List.Forall₂ (· ≤ ·) l₁ l₂ →
      List.Forall₂ (· ≤ ·) l₂ l₃ → List.Forall₂ (· ≤ ·) l₁ l₃ := by
    intro l₁ l₂ l₃ h12 h23
    induction h12 generalizing l₃ with
    | nil => cases h23; exact .nil
    | cons hxy _ ih =>
      cases h23 with
      | cons hyz htl => exact .cons (le_trans hxy hyz) (ih htl)
  exact htrans h1 (queueStep_mono b₂ a hvw)

/-- `runFrom` is monotone in the service sequence `B` and the initial vector `w₀`. -/
lemma runFrom_mono_B (A B₁ B₂ : ℕ → ℝ) {v w : List ℝ} (hvw : List.Forall₂ (· ≤ ·) v w)
    (N : ℕ) (hB : ∀ j < N, B₁ j ≤ B₂ j) :
    List.Forall₂ (· ≤ ·) (runFrom A B₁ v N) (runFrom A B₂ w N) := by
  induction N with
  | zero => exact hvw
  | succ m ih =>
    simp only [runFrom]
    exact queueStep_mono_B (hB m (Nat.lt_succ_self m)) (A m)
      (ih fun j hj => hB j (Nat.lt_succ_of_lt hj))

lemma headD_le_of_forall₂ {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w) :
    v.headD 0 ≤ w.headD 0 := by
  cases h with
  | nil => exact le_rfl
  | cons hab _ => exact hab

/-- Splitting `runFrom` at an intermediate step `m + n`. -/
lemma runFrom_add (A B : ℕ → ℝ) (w₀ : List ℝ) (m n : ℕ) :
    runFrom A B w₀ (m + n) =
      runFrom (fun j => A (m + j)) (fun j => B (m + j)) (runFrom A B w₀ m) n := by
  induction n with
  | zero => simp [runFrom]
  | succ r ih =>
    rw [← Nat.add_assoc]
    simp only [runFrom, ih]

lemma runFrom_congr_B (A B₁ B₂ : ℕ → ℝ) (w₀ : List ℝ) (N : ℕ)
    (hB : ∀ j < N, B₁ j = B₂ j) :
    runFrom A B₁ w₀ N = runFrom A B₂ w₀ N := by
  induction N with
  | zero => rfl
  | succ m ih =>
    simp only [runFrom, hB m (Nat.lt_succ_self m), ih (fun j hj => hB j (Nat.lt_succ_of_lt hj))]

lemma headD_le_of_mem_sorted {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) {u : ℝ} (hu : u ∈ w) :
    w.headD 0 ≤ u := by
  cases w with
  | nil => simp at hu
  | cons a tl =>
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hu with rfl | htl
    · exact le_rfl
    · exact (List.pairwise_cons.mp hw).1 u htl

lemma mem_le_getLastD_of_sorted {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) {u : ℝ} (hu : u ∈ w) :
    u ≤ w.getLastD 0 := by
  induction w generalizing u with
  | nil => simp at hu
  | cons a tl ih =>
    cases tl with
    | nil =>
      simp only [List.mem_singleton] at hu
      subst hu; simp
    | cons b bs =>
      have hcons : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
      rw [hcons]
      have hpw := List.pairwise_cons.mp hw
      rcases List.mem_cons.mp hu with rfl | htl
      · exact (hpw.1 b List.mem_cons_self).trans (ih hpw.2 List.mem_cons_self)
      · exact ih hpw.2 htl

lemma headD_mem_of_ne_nil {w : List ℝ} (hne : w ≠ []) : w.headD 0 ∈ w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons a tl => simp

lemma getLastD_mem_of_ne_nil {w : List ℝ} (hne : w ≠ []) : w.getLastD 0 ∈ w := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b bs =>
      have hcons : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
      rw [hcons]
      exact List.mem_cons_of_mem a (ih (List.cons_ne_nil b bs))

/-- In one `queueStep`, the spread `max - min` increases at most to `max (old spread) b`. -/
lemma queueStep_spread_le {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) (hne : w ≠ [])
    {b a : ℝ} (hb : 0 ≤ b) :
    (queueStep b a w).getLastD 0 - (queueStep b a w).headD 0 ≤
      max (w.getLastD 0 - w.headD 0) b := by
  cases w with
  | nil => exact absurd rfl hne
  | cons x xs =>
    set v := ((x + b) :: xs).insertionSort (· ≤ ·)
    have hq_eq : queueStep b a (x :: xs) = v.map (fun y => max 0 (y - a)) :=
      queueStep_eq_map_insertionSort b a x xs
    have hq_ne : queueStep b a (x :: xs) ≠ [] := by
      intro hnil
      have hlen := queueStep_length b a (x :: xs)
      rw [hnil] at hlen; simp at hlen
    have hmem_last : (queueStep b a (x :: xs)).getLastD 0 ∈ v.map (fun y => max 0 (y - a)) := by
      rw [← hq_eq]; exact getLastD_mem_of_ne_nil hq_ne
    have hmem_head : (queueStep b a (x :: xs)).headD 0 ∈ v.map (fun y => max 0 (y - a)) := by
      rw [← hq_eq]; exact headD_mem_of_ne_nil hq_ne
    rcases List.mem_map.mp hmem_last with ⟨y₂, hy₂, heq₂⟩
    rcases List.mem_map.mp hmem_head with ⟨y₁, hy₁, heq₁⟩
    have hv_perm : v.Perm ((x + b) :: xs) := List.perm_insertionSort _ _
    have hy₂_mem : y₂ ∈ (x + b) :: xs := hv_perm.subset hy₂
    have hy₁_mem : y₁ ∈ (x + b) :: xs := hv_perm.subset hy₁
    have hpw := List.pairwise_cons.mp hw
    have hy₁_ge : x ≤ y₁ := by
      rcases List.mem_cons.mp hy₁_mem with rfl | hxs
      · linarith
      · exact hpw.1 y₁ hxs
    have hy₂_le : y₂ ≤ max ((x :: xs).getLastD 0) (x + b) := by
      rcases List.mem_cons.mp hy₂_mem with rfl | hxs
      · exact le_max_right _ _
      · exact (mem_le_getLastD_of_sorted hw (List.mem_cons_of_mem x hxs)).trans (le_max_left _ _)
    have hdiff : max 0 (y₂ - a) - max 0 (y₁ - a) ≤ max 0 (y₂ - y₁) := by
      by_cases h2 : y₂ ≤ a
      · rw [max_eq_left (by linarith)]
        linarith [le_max_left (0 : ℝ) (y₁ - a), le_max_left (0 : ℝ) (y₂ - y₁)]
      · rw [max_eq_right (by linarith)]
        have h1 : y₁ - a ≤ max 0 (y₁ - a) := le_max_right _ _
        linarith [le_max_right (0 : ℝ) (y₂ - y₁)]
    have hmax_ge : 0 ≤ max ((x :: xs).getLastD 0 - (x :: xs).headD 0) b :=
      le_trans hb (le_max_right _ _)
    rw [← heq₂, ← heq₁]
    refine hdiff.trans (max_le hmax_ge ?_)
    have hhd : (x :: xs).headD 0 = x := rfl
    rw [hhd]
    rcases le_total ((x :: xs).getLastD 0) (x + b) with hle | hle
    · rw [max_eq_right hle] at hy₂_le
      exact le_trans (by linarith) (le_max_right _ _)
    · rw [max_eq_left hle] at hy₂_le
      exact le_trans (by linarith) (le_max_left _ _)

lemma queueStep_pairwise (b a : ℝ) (w : List ℝ) : (queueStep b a w).Pairwise (· ≤ ·) := by
  cases w with
  | nil => simp [queueStep]
  | cons x xs =>
    rw [queueStep_eq_map_insertionSort]
    exact (List.pairwise_insertionSort (· ≤ ·) ((x + b) :: xs)).map (fun u : ℝ => max 0 (u - a))
      (fun u v huv => max_le_max (le_refl (0 : ℝ)) (sub_le_sub_right huv a))

lemma runFrom_nonneg_of_nonneg (A B : ℕ → ℝ) (w₀ : List ℝ) (hw₀ : ∀ u ∈ w₀, 0 ≤ u) (N : ℕ) :
    ∀ u ∈ runFrom A B w₀ N, 0 ≤ u := by
  induction N with
  | zero => exact hw₀
  | succ m _ => intro u hu; exact queueStep_nonnegative _ _ _ hu

/-- Over `N` steps, the spread stays at most `max (initial spread) (maxService B N)`. -/
lemma runFrom_spread_le (A B : ℕ → ℝ) (w₀ : List ℝ)
    (hw₀ : w₀.Pairwise (· ≤ ·)) (hne : w₀ ≠ []) (hB : ∀ i, 0 ≤ B i) (N : ℕ) :
    (runFrom A B w₀ N).getLastD 0 - (runFrom A B w₀ N).headD 0 ≤
      max (w₀.getLastD 0 - w₀.headD 0) (maxService B N) := by
  induction N with
  | zero =>
    simp [runFrom, maxService]
  | succ m ih =>
    have hne_m : runFrom A B w₀ m ≠ [] := by
      intro hnil
      have hlen := runFrom_length A B w₀ m
      rw [hnil] at hlen; exact hne (List.length_eq_zero_iff.mp hlen.symm)
    have hpw_m : (runFrom A B w₀ m).Pairwise (· ≤ ·) := by
      cases m with
      | zero => exact hw₀
      | succ r => exact queueStep_pairwise _ _ _
    have hstep := queueStep_spread_le hpw_m hne_m (hB m) (a := A m)
    change (runFrom A B w₀ (m + 1)).getLastD 0 - (runFrom A B w₀ (m + 1)).headD 0 ≤ _ at hstep
    refine hstep.trans (max_le ?_ ?_)
    · exact ih.trans (max_le_max le_rfl (maxService_mono B (Nat.le_succ m)))
    · exact (le_maxService B (Nat.lt_succ_self m)).trans (le_max_right _ _)

lemma sum_le_length_mul_getLastD {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) :
    w.sum ≤ (w.length : ℝ) * w.getLastD 0 := by
  have h1 : ∀ u ∈ w, u ≤ w.getLastD 0 := fun u hu => mem_le_getLastD_of_sorted hw hu
  clear hw
  induction w with
  | nil => simp
  | cons a tl ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    have ha : a ≤ (a :: tl).getLastD 0 := h1 a List.mem_cons_self
    cases tl with
    | nil => simp
    | cons b bs =>
      have hgl : (a :: b :: bs).getLastD 0 = (b :: bs).getLastD 0 := rfl
      have htl := ih (fun u hu => by rw [← hgl]; exact h1 u (List.mem_cons_of_mem a hu))
      rw [hgl] at ha ⊢
      linarith

lemma length_mul_headD_le_sum_sorted {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) :
    (w.length : ℝ) * w.headD 0 ≤ w.sum := by
  have h1 : ∀ u ∈ w, w.headD 0 ≤ u := fun u hu => headD_le_of_mem_sorted hw hu
  cases w with
  | nil => simp
  | cons a tl =>
    simp only [List.length_cons, List.headD_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
    have htl : (tl.length : ℝ) * a ≤ tl.sum := by
      have hge : ∀ u ∈ tl, a ≤ u := fun u hu => h1 u (List.mem_cons_of_mem a hu)
      clear h1 hw
      induction tl with
      | nil => simp
      | cons b bs ih =>
        simp only [List.length_cons, List.sum_cons, Nat.cast_add, Nat.cast_one]
        linarith [hge b List.mem_cons_self, ih (fun u hu => hge u (List.mem_cons_of_mem b hu))]
    linarith

lemma runFrom_sum_ge_nonempty (A B : ℕ → ℝ) (w₀ : List ℝ) (hne : w₀ ≠ []) (N : ℕ) :
    w₀.sum + (∑ i ∈ Finset.range N, (B i - (w₀.length : ℝ) * A i)) ≤
      (runFrom A B w₀ N).sum := by
  induction N with
  | zero => simp [runFrom]
  | succ m ih =>
    have hlen : (runFrom A B w₀ m).length = w₀.length := runFrom_length A B w₀ m
    have hne_m : runFrom A B w₀ m ≠ [] := by
      intro hnil; rw [hnil] at hlen; exact hne (List.length_eq_zero_iff.mp hlen.symm)
    have hstep := queueStep_sum_ge (B m) (A m) (runFrom A B w₀ m) hne_m
    rw [hlen] at hstep
    simp only [runFrom, Finset.sum_range_succ]
    linarith

lemma runFrom_sum_eq_of_all_head_pos (A B : ℕ → ℝ) (w₀ : List ℝ) (N : ℕ)
    (hpos : ∀ j, 1 ≤ j → j ≤ N → 0 < (runFrom A B w₀ j).headD 0) :
    (runFrom A B w₀ N).sum =
      w₀.sum + ∑ i ∈ Finset.range N, (B i - (w₀.length : ℝ) * A i) := by
  induction N with
  | zero => simp [runFrom]
  | succ m ih =>
    have hstep := queueStep_sum_of_head_pos (A m) (B m) (runFrom A B w₀ m)
      (hpos (m + 1) (Nat.succ_pos m) le_rfl)
    rw [runFrom_length A B w₀ m] at hstep
    have ihm := ih (fun j hj1 hjm => hpos j hj1 (Nat.le_succ_of_le hjm))
    simp only [runFrom, Finset.sum_range_succ]
    linarith

/-- Fluid evaluation on a single spike `(0, ..., 0, z)` with `k` servers and interval `C > z > 0`:
    `waterLevel k C [0,...,0,z] = C + z / k`, so `fluidAdvance k C [0,...,0,z] = [z/k, ..., z/k]`. -/
lemma fluidAdvance_single_spike {k : ℕ} (hk : 0 < k) {z C : ℝ} (hz : 0 < z) (hC : z < C) :
    fluidAdvance (k : ℝ) C (List.replicate (k - 1) 0 ++ [z]) = List.replicate k (z / (k : ℝ)) := by
  set w : List ℝ := List.replicate (k - 1) 0 ++ [z]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hC_pos : 0 < C := hz.trans hC
  have hw_len : w.length = k := by simp [w]; omega
  set y₀ : ℝ := C + z / (k : ℝ)
  have hy₀_gt_z : z < y₀ := by dsimp only [y₀]; linarith [div_pos hz hk_pos]
  have hy₀_gt_C : C < y₀ := by dsimp only [y₀]; linarith [div_pos hz hk_pos]
  have hfill_y₀ : fillWork w y₀ = (k : ℝ) * C := by
    unfold fillWork
    simp only [w, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
      List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, add_zero, nsmul_eq_mul,
      sub_zero]
    rw [max_eq_right (by linarith : 0 ≤ y₀), max_eq_right (by linarith : 0 ≤ y₀ - z)]
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel hk
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
      linarith
    rw [hk1]
    dsimp only [y₀]
    field_simp
    ring
  have hwl : waterLevel (k : ℝ) C w = y₀ := by
    unfold waterLevel
    refine le_antisymm ?_ ?_
    · refine csInf_le ?_ (by simp [hfill_y₀])
      refine ⟨0, fun y hy => ?_⟩
      by_contra hneg
      push Not at hneg
      have h0 : fillWork w y = 0 := by
        unfold fillWork
        simp only [w, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
          List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, add_zero, nsmul_eq_mul,
          sub_zero]
        rw [max_eq_left (by linarith), max_eq_left (by linarith)]
        ring
      have hpos : 0 < (k : ℝ) * C := mul_pos hk_pos hC_pos
      have hy' : (k : ℝ) * C ≤ fillWork w y := hy
      linarith
    · refine le_csInf ⟨y₀, by simp [hfill_y₀]⟩ fun y hy => ?_
      by_contra hlt
      push Not at hlt
      have hstrict : fillWork w y < fillWork w y₀ := by
        unfold fillWork
        simp only [w, List.map_append, List.map_replicate, List.map_cons, List.map_nil,
          List.sum_append, List.sum_replicate, List.sum_cons, List.sum_nil, add_zero, nsmul_eq_mul,
          sub_zero]
        have hterm1 : ((k - 1 : ℕ) : ℝ) * max 0 y ≤ ((k - 1 : ℕ) : ℝ) * max 0 y₀ :=
          mul_le_mul_of_nonneg_left (max_le_max le_rfl hlt.le) (Nat.cast_nonneg _)
        have hterm2 : max 0 (y - z) < max 0 (y₀ - z) := by
          rw [max_eq_right (by linarith : 0 ≤ y₀ - z)]
          exact max_lt (by linarith) (by linarith)
        linarith
      have hy' : (k : ℝ) * C ≤ fillWork w y := hy
      linarith
  unfold fluidAdvance
  change w.map (fun u => max (max u (waterLevel (k : ℝ) C w)) C - C) = List.replicate k (z / (k : ℝ))
  rw [hwl]
  have hmap : w.map (fun u => max (max u y₀) C - C) = w.map (fun _ => z / (k : ℝ)) := by
    refine List.map_congr_left fun u hu => ?_
    have hu_le : u ≤ y₀ := by
      simp only [w, List.mem_append, List.mem_replicate, List.mem_singleton] at hu
      rcases hu with ⟨_, rfl⟩ | rfl <;> linarith
    rw [max_eq_right hu_le, max_eq_left hy₀_gt_C.le]
    dsimp only [y₀]; ring
  rw [hmap, List.map_const', hw_len]

/-- Exact formula for `queueStep b a (List.replicate k 0)` when `k ≥ 1`, `b ≥ 0`, `a ≥ 0`. -/
lemma queueStep_replicate_zero {k : ℕ} (hk : 0 < k) {b a : ℝ} (hb : 0 ≤ b) (ha : 0 ≤ a) :
    queueStep b a (List.replicate k 0) = List.replicate (k - 1) 0 ++ [max 0 (b - a)] := by
  have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  conv_lhs => rw [hk_eq, List.replicate_succ]
  rw [queueStep_eq_map_insertionSort, zero_add]
  have hord : ∀ m : ℕ, List.orderedInsert (· ≤ ·) b (List.replicate m 0) =
      List.replicate m 0 ++ [b] := fun m => by
    induction m with
    | zero => rfl
    | succ t iht =>
      simp only [List.replicate_succ, List.orderedInsert, List.cons_append]
      by_cases h0b : b ≤ 0
      · have hb0 : b = 0 := le_antisymm h0b hb
        subst hb0
        simp only [le_refl, ↓reduceIte]
        rw [← List.replicate_succ, List.replicate_succ']
      · simp only [h0b, ↓reduceIte, iht]
  have hsort : (b :: List.replicate (k - 1) 0).insertionSort (· ≤ ·) =
      List.replicate (k - 1) 0 ++ [b] := by
    have hpw : (List.replicate (k - 1) (0 : ℝ)).Pairwise (· ≤ ·) :=
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    have h0 : (List.replicate (k - 1) (0 : ℝ)).insertionSort (· ≤ ·) = List.replicate (k - 1) 0 :=
      insertionSort_eq_self_of_sorted hpw
    change List.orderedInsert (· ≤ ·) b ((List.replicate (k - 1) (0 : ℝ)).insertionSort (· ≤ ·)) = _
    rw [h0]
    exact hord (k - 1)
  rw [hsort, List.map_append, List.map_replicate, List.map_cons, List.map_nil]
  have h0a : max (0 : ℝ) (0 - a) = 0 := max_eq_left (by linarith)
  rw [h0a]

lemma forall₂_abs_of_le_const {w : List ℝ} {c : ℝ} (hnn : ∀ u ∈ w, 0 ≤ u) (hle : ∀ u ∈ w, u ≤ c) :
    List.Forall₂ (fun u v => |u - v| ≤ c) w (List.replicate w.length 0) := by
  induction w with
  | nil => exact .nil
  | cons a tl ih =>
    simp only [List.length_cons, List.replicate_succ]
    refine List.Forall₂.cons ?_ (ih (fun u hu => hnn u (List.mem_cons_of_mem a hu))
      (fun u hu => hle u (List.mem_cons_of_mem a hu)))
    rw [sub_zero, abs_of_nonneg (hnn a List.mem_cons_self)]
    exact hle a List.mem_cons_self

lemma forall₂_abs_trans {u v w : List ℝ} {e₁ e₂ : ℝ}
    (h1 : List.Forall₂ (fun a b => |a - b| ≤ e₁) u v)
    (h2 : List.Forall₂ (fun a b => |a - b| ≤ e₂) v w) :
    List.Forall₂ (fun a b => |a - b| ≤ e₁ + e₂) u w := by
  induction h1 generalizing w with
  | nil => cases h2; exact .nil
  | @cons a b l₁ l₂ hab _ ih =>
    cases h2 with
    | @cons _ c _ l₃ hbc h2' =>
      refine List.Forall₂.cons ?_ (ih h2')
      calc |a - c| = |(a - b) + (b - c)| := by ring_nf
        _ ≤ |a - b| + |b - c| := abs_add_le _ _
        _ ≤ e₁ + e₂ := add_le_add hab hbc

lemma forall₂_abs_sum_le {v w : List ℝ} {e : ℝ}
    (h : List.Forall₂ (fun a b => |a - b| ≤ e) v w) :
    |v.sum - w.sum| ≤ (v.length : ℝ) * e := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    simp only [List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    calc |(a + l₁.sum) - (b + l₂.sum)| = |(a - b) + (l₁.sum - l₂.sum)| := by ring_nf
      _ ≤ |a - b| + |l₁.sum - l₂.sum| := abs_add_le _ _
      _ ≤ e + (l₁.length : ℝ) * e := add_le_add hab ih
      _ = ((l₁.length : ℝ) + 1) * e := by ring

lemma forall₂_append_of {R : ℝ → ℝ → Prop} {u₁ u₂ v₁ v₂ : List ℝ}
    (h1 : List.Forall₂ R u₁ v₁) (h2 : List.Forall₂ R u₂ v₂) :
    List.Forall₂ R (u₁ ++ u₂) (v₁ ++ v₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

lemma forall₂_abs_mem_const {v w : List ℝ} {c e : ℝ}
    (h : List.Forall₂ (fun a b => |a - b| ≤ e) v w) (hw : ∀ b ∈ w, b = c) :
    ∀ u ∈ v, |u - c| ≤ e := by
  induction h with
  | nil => intro u hu; simp at hu
  | @cons a b l₁ l₂ hab _ ih =>
    intro u hu
    rcases List.mem_cons.mp hu with rfl | htl
    · rw [← hw b List.mem_cons_self]; exact hab
    · exact ih (fun y hy => hw y (List.mem_cons_of_mem b hy)) u htl

set_option maxHeartbeats 600000 in
/-- Deterministic single-large-service replacement test (`paper/critical.tex`, Subsection 2.2):
    if ordinary services, the replaced job's gap, all ordinary prefix net sums, and the
    post-replacement fluid interval gap sum are within `δ * x` of nominal, then replacing
    `B p` by `z * x` yields terminal delay within `ε * x` of `(z / k) * x`. -/
theorem det_replacement_test {k : ℕ} (hk : 0 < k) {z C ε : ℝ}
    (hz : 0 < z) (hC : z < C) (hε : 0 < ε) :
    ∃ δ > 0, ∀ {x : ℝ} (_hx : 0 < x) {N p m : ℕ}
      (_hm_le : p + 1 + m ≤ N) (A B : ℕ → ℝ),
      (∀ j, 0 ≤ A j) → (∀ j, 0 ≤ B j) →
      (∀ j < N, j ≠ p → B j ≤ δ * x) →
      A p ≤ δ * x →
      (∀ r ≤ N, |∑ j ∈ Finset.range r, (if j = p then (0 : ℝ) else B j - (k : ℝ) * A j)| ≤ (δ / 2) * x) →
      |∑ j ∈ Finset.Ico (p + 1) (p + 1 + m), A j - C * x| ≤ δ * x →
      |(runFrom A (Function.update B p (z * x)) (List.replicate k 0) N).headD 0 - (z / (k : ℝ)) * x| ≤ ε * x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hC_pos : 0 < C := hz.trans hC
  set ε' : ℝ := min ε (z / (2 * (k : ℝ)))
  have hε'_pos : 0 < ε' := lt_min hε (by positivity)
  have hε'_le_ε : ε' ≤ ε := min_le_left _ _
  have hkε'_le : (k : ℝ) * ε' ≤ z / 2 := by
    have h1 : ε' ≤ z / (2 * (k : ℝ)) := min_le_right _ _
    have h2 := mul_le_mul_of_nonneg_left h1 hk_pos.le
    have h3 : (k : ℝ) * (z / (2 * (k : ℝ))) = z / 2 := by field_simp
    linarith
  set η_fl : ℝ := ε' / (8 * (k : ℝ))
  have hη_fl_pos : 0 < η_fl := by positivity
  set V₀ : ℝ := (z + 1) + 2 * (k : ℝ) * (C + 1) + 2 + (k : ℝ)
  have hV₀_pos : 0 < V₀ := by positivity
  set K_lin : ℝ := (2 * (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) + 1) + 3 * ((k : ℝ) + 1) + 1
  have hK_lin_pos : 0 < K_lin := by positivity
  set K_e2 : ℝ := ((k : ℝ) + 1) + 3 * V₀ * (2 + (k : ℝ)) / ((k : ℝ) * η_fl) + 3 * ((k : ℝ) + 1) + 1
  have hK_e2_pos : 0 < K_e2 := by positivity
  set δ : ℝ := min (min (1 / ((k : ℝ) + 1)) (z / 8))
    (min (min (ε' / 4) ((k : ℝ) * C / (2 * K_lin)))
      (min (ε' / (8 * K_lin)) (ε' / (8 * K_e2))))
  have hδ_pos : 0 < δ := by
    refine lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity)))
  refine ⟨δ, hδ_pos, ?_⟩
  intro x hx N p m hm_le A B hA hB hB_small hAp hpref hgap_fl
  have hp_lt_N : p < N := by omega
  set B_rep : ℕ → ℝ := Function.update B p (z * x)
  have hB_rep_nn : ∀ j, 0 ≤ B_rep j := fun j => by
    dsimp only [B_rep]; by_cases hj : j = p
    · subst hj; simp; positivity
    · simp [hj, hB j]
  have hnet_Ico : ∀ a b : ℕ, a ≤ b → b ≤ N → (∀ j, a ≤ j → j < b → j ≠ p) →
      |∑ j ∈ Finset.Ico a b, (B j - (k : ℝ) * A j)| ≤ δ * x := fun a b hab hbN hno => by
    have hsplit : ∑ j ∈ Finset.Ico a b, (B j - (k : ℝ) * A j) =
        (∑ j ∈ Finset.range b, (if j = p then (0 : ℝ) else B j - (k : ℝ) * A j)) -
        (∑ j ∈ Finset.range a, (if j = p then (0 : ℝ) else B j - (k : ℝ) * A j)) := by
      rw [← Finset.sum_Ico_eq_sub _ hab]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjp : j ≠ p := hno j (Finset.mem_Ico.mp hj).1 (Finset.mem_Ico.mp hj).2
      simp [hjp]
    rw [hsplit]
    calc |(∑ j ∈ Finset.range b, if j = p then (0 : ℝ) else B j - (k : ℝ) * A j) -
          (∑ j ∈ Finset.range a, if j = p then (0 : ℝ) else B j - (k : ℝ) * A j)|
        ≤ |∑ j ∈ Finset.range b, if j = p then (0 : ℝ) else B j - (k : ℝ) * A j| +
          |∑ j ∈ Finset.range a, if j = p then (0 : ℝ) else B j - (k : ℝ) * A j| := abs_sub _ _
      _ ≤ (δ / 2) * x + (δ / 2) * x := add_le_add (hpref b hbN) (hpref a (hab.trans hbN))
      _ = δ * x := by ring
  -- Step 1: at epoch p, all coordinates of w_p are in [0, k * δ * x]
  set w_p : List ℝ := runFrom A B_rep (List.replicate k 0) p
  have hw_p_eq : w_p = runFrom A B (List.replicate k 0) p :=
    runFrom_congr_B A B_rep B (List.replicate k 0) p fun j hj => by
      dsimp only [B_rep]; exact Function.update_of_ne (by omega) _ _
  have hw_p_len : w_p.length = k := by
    dsimp only [w_p]; rw [runFrom_length, List.length_replicate]
  have hw_p_nn : ∀ u ∈ w_p, 0 ≤ u := fun u hu => by
    dsimp only [w_p] at hu
    exact runFrom_nonneg_of_nonneg A B_rep (List.replicate k 0)
      (fun v hv => by rw [List.mem_replicate] at hv; linarith [hv.2]) p u hu
  have hmaxB_p : maxService B p ≤ δ * x := by
    have haux : ∀ r ≤ p, maxService B r ≤ δ * x := fun r hr => by
      induction r with
      | zero => simp [maxService]; positivity
      | succ t iht =>
        simp only [maxService]
        exact max_le (iht (by omega)) (hB_small t (by omega) (by omega))
    exact haux p le_rfl
  have hmaxSuf_p : maxSuffix k A B p ≤ δ * x := by
    unfold maxSuffix
    refine Finset.sup'_le _ _ fun j hj => ?_
    have hj_le : j ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hsuf : suffixSum k A B j p = ∑ i ∈ Finset.Ico j p, (B i - (k : ℝ) * A i) := rfl
    rw [hsuf]
    exact (le_abs_self _).trans (hnet_Ico j p hj_le hp_lt_N.le fun i _ hip => by omega)
  have hw_p_sum : w_p.sum ≤ (k : ℝ) * δ * x := by
    rw [hw_p_eq]
    have h1 := runFrom_empty_sum_le_maxSuffix_add A B k hk hA hB p
    have h2 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : (k - 1 : ℕ) + 1 = k := Nat.sub_add_cancel hk
      have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast this
      linarith
    have h3 : ((k - 1 : ℕ) : ℝ) * maxService B p ≤ ((k : ℝ) - 1) * (δ * x) := by
      rw [h2]
      have hk1_nn : 0 ≤ (k : ℝ) - 1 := by
        have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
        linarith
      exact mul_le_mul_of_nonneg_left hmaxB_p hk1_nn
    linarith
  have hw_p_mem_le : ∀ u ∈ w_p, u ≤ (k : ℝ) * δ * x := fun u hu =>
    (List.single_le_sum hw_p_nn u hu).trans hw_p_sum
  -- Step 2: w_{p+1} is within (k + 1) * δ * x of List.replicate (k - 1) 0 ++ [z * x]
  set w_p1 : List ℝ := runFrom A B_rep (List.replicate k 0) (p + 1)
  have hw_p1_eq : w_p1 = queueStep (z * x) (A p) w_p := by
    dsimp only [w_p1, w_p, runFrom, B_rep]; simp
  have hw_p_close : List.Forall₂ (fun u v => |u - v| ≤ (k : ℝ) * δ * x) w_p (List.replicate k 0) := by
    simpa [hw_p_len] using forall₂_abs_of_le_const hw_p_nn hw_p_mem_le
  have hstep_close : List.Forall₂ (fun u v => |u - v| ≤ (k : ℝ) * δ * x)
      w_p1 (queueStep (z * x) (A p) (List.replicate k 0)) := by
    rw [hw_p1_eq]
    exact queueStep_abs_bound (z * x) (A p) ((k : ℝ) * δ * x) (by positivity) hw_p_close
  have hrep_step : queueStep (z * x) (A p) (List.replicate k 0) =
      List.replicate (k - 1) 0 ++ [max 0 (z * x - A p)] :=
    queueStep_replicate_zero hk (by positivity) (hA p)
  have hspike_close : List.Forall₂ (fun u v => |u - v| ≤ δ * x)
      (List.replicate (k - 1) 0 ++ [max 0 (z * x - A p)])
      (List.replicate (k - 1) 0 ++ [z * x]) := by
    refine forall₂_append_of (List.forall₂_same.mpr fun _ _ => by simp; positivity)
      (List.Forall₂.cons ?_ .nil)
    have hzx_nn : 0 ≤ z * x := by positivity
    by_cases hza : A p ≤ z * x
    · rw [max_eq_right (by linarith)]
      have : z * x - A p - z * x = -(A p) := by ring
      rw [this, abs_neg, abs_of_nonneg (hA p)]; exact hAp
    · rw [max_eq_left (by linarith)]
      rw [zero_sub, abs_neg, abs_of_nonneg hzx_nn]
      linarith
  have hw_p1_close : List.Forall₂ (fun u v => |u - v| ≤ ((k : ℝ) + 1) * δ * x)
      w_p1 (List.replicate (k - 1) 0 ++ [z * x]) := by
    rw [hrep_step] at hstep_close
    exact (forall₂_abs_trans hstep_close hspike_close).imp fun u v huv => by linarith
  -- Step 3: apply runFrom_fluid_quantitative on [p + 1, p + 1 + m) scaled by 1 / x
  set w_fl : List ℝ := runFrom A B_rep (List.replicate k 0) (p + 1 + m)
  set A_s : ℕ → ℝ := fun j => A (p + 1 + j) / x
  set B_s : ℕ → ℝ := fun j => B (p + 1 + j) / x
  set w_ref : List ℝ := List.replicate (k - 1) 0 ++ [z]
  set w0_s : List ℝ := w_p1.map (· / x)
  have hw_fl_scale : w_fl.map (· / x) = runFrom A_s B_s w0_s m := by
    have hadd := runFrom_add A B_rep (List.replicate k 0) (p + 1) m
    have hcongr : runFrom (fun j => A (p + 1 + j)) (fun j => B_rep (p + 1 + j)) w_p1 m =
        runFrom (fun j => A (p + 1 + j)) (fun j => B (p + 1 + j)) w_p1 m :=
      runFrom_congr_B _ _ _ w_p1 m fun j _ => by
        dsimp only [B_rep]; exact Function.update_of_ne (by omega) _ _
    have hsc := runFrom_scale hx (fun j => A (p + 1 + j)) (fun j => B (p + 1 + j)) w_p1 m
    have hw_fl_def : w_fl = runFrom (fun j => A (p + 1 + j)) (fun j => B (p + 1 + j)) w_p1 m := by
      dsimp only [w_fl]
      rw [hadd]
      exact hcongr
    rw [hw_fl_def]
    exact hsc.symm
  have hw_ref_sorted : w_ref.Pairwise (· ≤ ·) := by
    dsimp only [w_ref]; rw [List.pairwise_append]
    refine ⟨List.pairwise_replicate.mpr (Or.inr (le_refl (0 : ℝ))), List.pairwise_singleton _ _, ?_⟩
    intro u hu v hv; rw [List.mem_replicate] at hu; rw [List.mem_singleton] at hv; linarith [hu.2, hv]
  have hw_ref_ne : w_ref ≠ [] := by dsimp only [w_ref]; simp
  have hw_ref_nn : ∀ u ∈ w_ref, 0 ≤ u := fun u hu => by
    dsimp only [w_ref] at hu
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hu
    rcases hu with ⟨_, rfl⟩ | rfl <;> linarith
  have hw_ref_len : w_ref.length = k := by dsimp only [w_ref]; simp; omega
  have hw0_s_sorted : w0_s.Pairwise (· ≤ ·) := by
    dsimp only [w0_s]
    have hpw1 : w_p1.Pairwise (· ≤ ·) := by rw [hw_p1_eq]; exact queueStep_pairwise _ _ _
    exact hpw1.map _ fun a b hab => div_le_div_of_nonneg_right hab hx.le
  have hw0_s_nn : ∀ u ∈ w0_s, 0 ≤ u := fun u hu => by
    dsimp only [w0_s] at hu
    rcases List.mem_map.mp hu with ⟨v, hv, rfl⟩
    have hv_nn : 0 ≤ v := by rw [hw_p1_eq] at hv; exact queueStep_nonnegative _ _ _ hv
    exact div_nonneg hv_nn hx.le
  have hw0_close_s : List.Forall₂ (fun a b => |a - b| ≤ ((k : ℝ) + 1) * δ) w0_s w_ref := by
    have hmap_ref : (List.replicate (k - 1) 0 ++ [z * x]).map (· / x) = w_ref := by
      dsimp only [w_ref]; simp [mul_div_cancel_right₀ z hx.ne']
    rw [← hmap_ref]
    dsimp only [w0_s]
    refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
      (hw_p1_close.imp fun a b hab => ?_))
    have hdiv : a / x - b / x = (a - b) / x := (sub_div a b x).symm
    rw [hdiv, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    linarith
  have hTN_s : |∑ j ∈ Finset.range m, A_s j - C| ≤ δ := by
    have hsum_eq : ∑ j ∈ Finset.range m, A_s j = (∑ j ∈ Finset.Ico (p + 1) (p + 1 + m), A j) / x := by
      dsimp only [A_s]; rw [← Finset.sum_div]; congr 1
      refine Finset.sum_nbij' (fun j => p + 1 + j) (fun j => j - (p + 1)) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · intro j _; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro _ _; rfl
    rw [hsum_eq, show (∑ j ∈ Finset.Ico (p + 1) (p + 1 + m), A j) / x - C =
        (∑ j ∈ Finset.Ico (p + 1) (p + 1 + m), A j - C * x) / x by field_simp,
      abs_div, abs_of_pos hx, div_le_iff₀ hx]
    exact hgap_fl
  have hpref_s : ∀ r ≤ m, |∑ j ∈ Finset.range r, B_s j - (k : ℝ) * ∑ j ∈ Finset.range r, A_s j| ≤ δ := by
    intro r hr
    have hsum_eq : ∑ j ∈ Finset.range r, B_s j - (k : ℝ) * ∑ j ∈ Finset.range r, A_s j =
        (∑ j ∈ Finset.Ico (p + 1) (p + 1 + r), (B j - (k : ℝ) * A j)) / x := by
      dsimp only [A_s, B_s]
      rw [← Finset.sum_div, ← Finset.sum_div, mul_div_assoc', ← sub_div, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_nbij' (fun j => p + 1 + j) (fun j => j - (p + 1)) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · intro j _; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro _ _; rfl
    rw [hsum_eq, abs_div, abs_of_pos hx, div_le_iff₀ hx]
    exact hnet_Ico (p + 1) (p + 1 + r) (by omega) (by omega) fun j hj _ => by omega
  have hM_s : maxService B_s m ≤ δ := by
    have haux : ∀ r ≤ m, maxService B_s r ≤ δ := fun r hr => by
      induction r with
      | zero => simp [maxService]; exact hδ_pos.le
      | succ t iht =>
        simp only [maxService]
        refine max_le (iht (by omega)) ?_
        dsimp only [B_s]
        exact (div_le_iff₀ hx).mpr (hB_small (p + 1 + t) (by omega) (by omega))
    exact haux m le_rfl
  have hδ_le_inv : ((k : ℝ) + 1) * δ ≤ 1 := by
    have h1 : δ ≤ 1 / ((k : ℝ) + 1) := (min_le_left _ _).trans (min_le_left _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    have h3 : ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 1 := by field_simp
    linarith
  have hδ_le_1 : δ ≤ 1 := by nlinarith
  have hδ_le_z8 : δ ≤ z / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hδ_le_eps4 : δ ≤ ε' / 4 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hKlin_δ : K_lin * δ ≤ ε' / 8 := by
    have h1 : δ ≤ ε' / (8 * K_lin) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hK_lin_pos.le
    have h3 : K_lin * (ε' / (8 * K_lin)) = ε' / 8 := by field_simp
    linarith
  have hKe2_δ : K_e2 * δ ≤ ε' / 8 := by
    have h1 : δ ≤ ε' / (8 * K_e2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h2 := mul_le_mul_of_nonneg_left h1 hK_e2_pos.le
    have h3 : K_e2 * (ε' / (8 * K_e2)) = ε' / 8 := by field_simp
    linarith
  have hE1_le : (k : ℝ) * (((k : ℝ) + 1) * δ) + δ + (w_ref.length : ℝ) * maxService B_s m +
      (w_ref.length : ℝ) * (((k : ℝ) + 1) * δ) ≤ (2 * (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) + 1) * δ := by
    rw [hw_ref_len]
    nlinarith [mul_le_mul_of_nonneg_left hM_s hk_pos.le]
  have hsmall_s : (k : ℝ) * (((k : ℝ) + 1) * δ) + δ + (w_ref.length : ℝ) * maxService B_s m +
      (w_ref.length : ℝ) * (((k : ℝ) + 1) * δ) < (k : ℝ) * C := by
    have h1 : δ ≤ (k : ℝ) * C / (2 * K_lin) :=
      (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    have h2 : K_lin * δ ≤ (k : ℝ) * C / 2 := by
      have := mul_le_mul_of_nonneg_left h1 hK_lin_pos.le
      have h3 : K_lin * ((k : ℝ) * C / (2 * K_lin)) = (k : ℝ) * C / 2 := by field_simp
      linarith
    have h3 : 2 * (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) + 1 ≤ K_lin := by dsimp only [K_lin]; linarith
    have h4 : (k : ℝ) * C > 0 := mul_pos hk_pos hC_pos
    nlinarith
  have hTN_s_fl : |∑ j ∈ Finset.range m, A_s j - C| ≤ ((k : ℝ) + 1) * δ :=
    hTN_s.trans (by nlinarith)
  have hfl := runFrom_fluid_quantitative hw_ref_sorted hw_ref_ne hw_ref_nn hw0_s_sorted hw0_s_nn
    hk_pos hC_pos (by positivity : 0 ≤ ((k : ℝ) + 1) * δ) hδ_pos.le hη_fl_pos
    A_s B_s (fun j => div_nonneg (hA _) hx.le) (fun j => div_nonneg (hB _) hx.le) m
    hw0_close_s hTN_s_fl hpref_s hsmall_s
  rw [← hw_fl_scale, fluidAdvance_single_spike hk hz hC] at hfl
  -- Bound the fluid error term by ε' / 4 cleanly using named subexpressions
  have hw0_head_le : w0_s.headD 0 ≤ z + 1 := by
    have h1 : |w0_s.headD 0 - w_ref.headD 0| ≤ ((k : ℝ) + 1) * δ := by
      have haux : ∀ {l₁ l₂ : List ℝ} {e : ℝ}, l₂ ≠ [] →
          List.Forall₂ (fun a b => |a - b| ≤ e) l₁ l₂ → |l₁.headD 0 - l₂.headD 0| ≤ e := by
        intro l₁ l₂ e hl₂ h
        cases h with
        | nil => exact absurd rfl hl₂
        | cons hab _ => simpa using hab
      exact haux hw_ref_ne hw0_close_s
    have href_hd : w_ref.headD 0 ≤ z := by
      have hmem := headD_mem_of_ne_nil hw_ref_ne
      dsimp only [w_ref] at hmem
      simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hmem
      rcases hmem with ⟨_, h0⟩ | h0 <;> linarith
    linarith [(abs_le.mp h1).2]
  set M_s : ℝ := maxService B_s m
  set δ_fl : ℝ := ((k : ℝ) + 1) * δ
  set E1 : ℝ := (k : ℝ) * δ_fl + δ + (w_ref.length : ℝ) * M_s + (w_ref.length : ℝ) * δ_fl
  set Vm : ℝ := w0_s.headD 0 + ((w_ref.length : ℝ) + (k : ℝ)) * (C + δ_fl) + 2 * δ + (w_ref.length : ℝ) * M_s
  set E2 : ℝ := max ((w_ref.length : ℝ) * η_fl + E1) (δ_fl + 3 * Vm * (2 * δ + (w_ref.length : ℝ) * M_s) / ((k : ℝ) * η_fl))
  have hM_s_nn : 0 ≤ M_s := maxService_nonneg B_s m
  have hVmax_le : Vm ≤ V₀ := by
    dsimp only [Vm, δ_fl, V₀]; rw [hw_ref_len]
    have h1 : ((k : ℝ) + (k : ℝ)) * (C + ((k : ℝ) + 1) * δ) ≤ 2 * (k : ℝ) * (C + 1) := by nlinarith
    have h2 : (k : ℝ) * M_s ≤ (k : ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hM_s hk_pos.le]
    linarith
  have hVm_nn : 0 ≤ Vm := by
    have hw0_ne : w0_s ≠ [] := by
      intro hnil
      have hlen := hw0_close_s.length_eq
      rw [hnil] at hlen; exact hw_ref_ne (List.length_eq_zero_iff.mp hlen.symm)
    have hhd_nn : 0 ≤ w0_s.headD 0 := hw0_s_nn (w0_s.headD 0) (headD_mem_of_ne_nil hw0_ne)
    dsimp only [Vm, δ_fl]; positivity
  have hfl_err_le : max (E1 + δ_fl) E2 + M_s + 2 * δ_fl ≤ ε' / 4 := by
    have hk_eta : (w_ref.length : ℝ) * η_fl = ε' / 8 := by
      rw [hw_ref_len]; dsimp only [η_fl]; field_simp
    have hE1_bd : E1 ≤ (2 * (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) + 1) * δ := hE1_le
    have hpart1 : E1 + δ_fl + M_s + 2 * δ_fl ≤ ε' / 8 := by
      have : (2 * (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) + 1) * δ + δ_fl + δ + 2 * δ_fl = K_lin * δ := by
        dsimp only [K_lin, δ_fl]; ring
      linarith
    have hpart2 : (w_ref.length : ℝ) * η_fl + E1 + M_s + 2 * δ_fl ≤ ε' / 4 := by
      rw [hk_eta]
      have : (2 * (k : ℝ) * ((k : ℝ) + 1) + (k : ℝ) + 1) * δ + δ + 2 * δ_fl ≤ K_lin * δ := by
        dsimp only [K_lin, δ_fl]; nlinarith
      linarith
    have hpart3 : δ_fl + 3 * Vm * (2 * δ + (w_ref.length : ℝ) * M_s) / ((k : ℝ) * η_fl) + M_s + 2 * δ_fl ≤ ε' / 8 := by
      have hfac1 : 0 ≤ 2 * δ + (w_ref.length : ℝ) * M_s := by positivity
      have hfac2 : 2 * δ + (w_ref.length : ℝ) * M_s ≤ (2 + (k : ℝ)) * δ := by
        rw [hw_ref_len]
        have := mul_le_mul_of_nonneg_left hM_s hk_pos.le
        linarith
      have hnum_le : 3 * Vm * (2 * δ + (w_ref.length : ℝ) * M_s) ≤ 3 * V₀ * ((2 + (k : ℝ)) * δ) := by
        calc 3 * Vm * (2 * δ + (w_ref.length : ℝ) * M_s)
            ≤ 3 * V₀ * (2 * δ + (w_ref.length : ℝ) * M_s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hVmax_le (by norm_num)) hfac1
          _ ≤ 3 * V₀ * ((2 + (k : ℝ)) * δ) :=
              mul_le_mul_of_nonneg_left hfac2 (by positivity)
      have hdiv_le : 3 * Vm * (2 * δ + (w_ref.length : ℝ) * M_s) / ((k : ℝ) * η_fl) ≤
          (3 * V₀ * (2 + (k : ℝ)) / ((k : ℝ) * η_fl)) * δ := by
        have hden : 0 < (k : ℝ) * η_fl := mul_pos hk_pos hη_fl_pos
        calc _ ≤ (3 * V₀ * ((2 + (k : ℝ)) * δ)) / ((k : ℝ) * η_fl) :=
              div_le_div_of_nonneg_right hnum_le hden.le
          _ = (3 * V₀ * (2 + (k : ℝ)) / ((k : ℝ) * η_fl)) * δ := by ring
      have hcomb : δ_fl + (3 * V₀ * (2 + (k : ℝ)) / ((k : ℝ) * η_fl)) * δ + δ + 2 * δ_fl ≤ K_e2 * δ := by
        have hdiff : K_e2 * δ - (δ_fl + (3 * V₀ * (2 + (k : ℝ)) / ((k : ℝ) * η_fl)) * δ + δ + 2 * δ_fl) =
            ((k : ℝ) + 1) * δ := by dsimp only [K_e2, δ_fl]; ring
        have hnn : 0 ≤ ((k : ℝ) + 1) * δ := by positivity
        linarith
      linarith
    have hE2_le : E2 ≤ ε' / 4 - (M_s + 2 * δ_fl) := by
      dsimp only [E2]; exact max_le (by linarith) (by linarith)
    have hmax_le : max (E1 + δ_fl) E2 ≤ ε' / 4 - (M_s + 2 * δ_fl) :=
      max_le (by linarith) hE2_le
    linarith
  have hfl_err_le' :
      max ((k : ℝ) * (((k : ℝ) + 1) * δ) + δ + (w_ref.length : ℝ) * maxService B_s m +
          (w_ref.length : ℝ) * (((k : ℝ) + 1) * δ) + ((k : ℝ) + 1) * δ)
        (max ((w_ref.length : ℝ) * η_fl + (k : ℝ) * (((k : ℝ) + 1) * δ) + δ +
            (w_ref.length : ℝ) * maxService B_s m + (w_ref.length : ℝ) * (((k : ℝ) + 1) * δ))
          (((k : ℝ) + 1) * δ +
            3 * (w0_s.headD 0 + ((w_ref.length : ℝ) + (k : ℝ)) * (C + ((k : ℝ) + 1) * δ) +
              2 * δ + (w_ref.length : ℝ) * maxService B_s m) *
            (2 * δ + (w_ref.length : ℝ) * maxService B_s m) / ((k : ℝ) * η_fl))) +
      maxService B_s m + 2 * (((k : ℝ) + 1) * δ) ≤ ε' / 4 := by
    have heq :
        max ((k : ℝ) * (((k : ℝ) + 1) * δ) + δ + (w_ref.length : ℝ) * maxService B_s m +
            (w_ref.length : ℝ) * (((k : ℝ) + 1) * δ) + ((k : ℝ) + 1) * δ)
          (max ((w_ref.length : ℝ) * η_fl + (k : ℝ) * (((k : ℝ) + 1) * δ) + δ +
              (w_ref.length : ℝ) * maxService B_s m + (w_ref.length : ℝ) * (((k : ℝ) + 1) * δ))
            (((k : ℝ) + 1) * δ +
              3 * (w0_s.headD 0 + ((w_ref.length : ℝ) + (k : ℝ)) * (C + ((k : ℝ) + 1) * δ) +
                2 * δ + (w_ref.length : ℝ) * maxService B_s m) *
              (2 * δ + (w_ref.length : ℝ) * maxService B_s m) / ((k : ℝ) * η_fl))) +
        maxService B_s m + 2 * (((k : ℝ) + 1) * δ) = max (E1 + δ_fl) E2 + M_s + 2 * δ_fl := by
      dsimp only [E1, E2, M_s, δ_fl, Vm]
      congr 2; congr 1; congr 1; ring
    rw [heq]; exact hfl_err_le
  have hw_fl_close_s : List.Forall₂ (fun a b => |a - b| ≤ ε' / 4)
      (w_fl.map (· / x)) (List.replicate k (z / (k : ℝ))) :=
    hfl.imp fun a b hab => hab.trans hfl_err_le'
  have hw_fl_mem_close : ∀ u ∈ w_fl, |u - (z / (k : ℝ)) * x| ≤ (ε' / 4) * x := fun u hu => by
    have hmem : u / x ∈ w_fl.map (· / x) := List.mem_map_of_mem hu
    have h1 := forall₂_abs_mem_const hw_fl_close_s (fun b hb => (List.mem_replicate.mp hb).2) (u / x) hmem
    have hdiv : u / x - z / (k : ℝ) = (u - (z / (k : ℝ)) * x) / x := by field_simp
    rw [hdiv, abs_div, abs_of_pos hx, div_le_iff₀ hx] at h1
    exact h1
  have hw_fl_len : w_fl.length = k := by
    dsimp only [w_fl]; rw [runFrom_length, List.length_replicate]
  have hw_fl_ne : w_fl ≠ [] := by
    intro hnil; rw [hnil] at hw_fl_len; simp at hw_fl_len; omega
  have hw_fl_sorted : w_fl.Pairwise (· ≤ ·) := by
    dsimp only [w_fl]
    have hpos_idx : 0 < p + 1 + m := by omega
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos_idx)
    rw [ht]; exact queueStep_pairwise _ _ _
  have hw_fl_spread : w_fl.getLastD 0 - w_fl.headD 0 ≤ (ε' / 2) * x := by
    have h1 := hw_fl_mem_close (w_fl.getLastD 0) (getLastD_mem_of_ne_nil hw_fl_ne)
    have h2 := hw_fl_mem_close (w_fl.headD 0) (headD_mem_of_ne_nil hw_fl_ne)
    linarith [(abs_le.mp h1).2, (abs_le.mp h2).1]
  have hw_fl_sum : |w_fl.sum - z * x| ≤ (k : ℝ) * (ε' / 4) * x := by
    have hclose_unscaled : List.Forall₂ (fun a b => |a - b| ≤ (ε' / 4) * x)
        w_fl (List.replicate k ((z / (k : ℝ)) * x)) := by
      have hmap_back : (List.replicate k (z / (k : ℝ))).map (· * x) =
          List.replicate k ((z / (k : ℝ)) * x) := by simp
      have hw_back : (w_fl.map (· / x)).map (· * x) = w_fl := by
        rw [List.map_map]
        have hcomp : ((· * x) ∘ (· / x)) = id := by ext u; simp [div_mul_cancel₀ u hx.ne']
        rw [hcomp, List.map_id]
      rw [← hw_back, ← hmap_back]
      refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr
        (hw_fl_close_s.imp fun a b hab => ?_))
      have hmul : a * x - b * x = (a - b) * x := by ring
      rw [hmul, abs_mul, abs_of_pos hx]
      exact mul_le_mul_of_nonneg_right hab hx.le
    have hsum_bd := forall₂_abs_sum_le hclose_unscaled
    rw [hw_fl_len, List.sum_replicate, nsmul_eq_mul] at hsum_bd
    have hrep_val : (k : ℝ) * ((z / (k : ℝ)) * x) = z * x := by field_simp
    rw [hrep_val] at hsum_bd
    linarith
  -- Step 4: from p + 1 + m to N, spread stays ≤ (ε' / 2) * x and all minima stay > 0!
  set R : ℕ := N - (p + 1 + m)
  set A_tail : ℕ → ℝ := fun j => A (p + 1 + m + j)
  set B_tail : ℕ → ℝ := fun j => B (p + 1 + m + j)
  have hB_tail_small : maxService B_tail R ≤ δ * x := by
    have haux : ∀ r ≤ R, maxService B_tail r ≤ δ * x := fun r hr => by
      induction r with
      | zero => simp [maxService]; positivity
      | succ t iht =>
        simp only [maxService]
        exact max_le (iht (by omega)) (hB_small (p + 1 + m + t) (by omega) (by omega))
    exact haux R le_rfl
  have htail_spread : ∀ r ≤ R,
      (runFrom A_tail B_tail w_fl r).getLastD 0 - (runFrom A_tail B_tail w_fl r).headD 0 ≤ (ε' / 2) * x := by
    intro r hr
    have h1 := runFrom_spread_le A_tail B_tail w_fl hw_fl_sorted hw_fl_ne (fun j => hB _) r
    have h2 : maxService B_tail r ≤ δ * x := (maxService_mono B_tail hr).trans hB_tail_small
    refine h1.trans (max_le hw_fl_spread ?_)
    exact h2.trans (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have htail_net : ∀ r ≤ R, |∑ j ∈ Finset.range r, (B_tail j - (k : ℝ) * A_tail j)| ≤ δ * x := by
    intro r hr
    have hsum_eq : ∑ j ∈ Finset.range r, (B_tail j - (k : ℝ) * A_tail j) =
        ∑ j ∈ Finset.Ico (p + 1 + m) (p + 1 + m + r), (B j - (k : ℝ) * A j) := by
      refine Finset.sum_nbij' (fun j => p + 1 + m + j) (fun j => j - (p + 1 + m)) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_range] at hj; simp only [Finset.mem_Ico]; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · intro j _; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro _ _; rfl
    rw [hsum_eq]
    exact hnet_Ico (p + 1 + m) (p + 1 + m + r) (by omega) (by omega) fun j hj _ => by omega
  have htail_head_pos : ∀ r, 1 ≤ r → r ≤ R → 0 < (runFrom A_tail B_tail w_fl r).headD 0 := by
    intro r hr1 hrR
    set wr := runFrom A_tail B_tail w_fl r
    have hwr_len : wr.length = k := by dsimp only [wr]; rw [runFrom_length, hw_fl_len]
    have hwr_sorted : wr.Pairwise (· ≤ ·) := by
      dsimp only [wr]
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
      exact queueStep_pairwise _ _ _
    have hsum_ge := runFrom_sum_ge_nonempty A_tail B_tail w_fl hw_fl_ne r
    rw [hw_fl_len] at hsum_ge
    have hsum_le := sum_le_length_mul_getLastD hwr_sorted
    rw [hwr_len] at hsum_le
    have hsp := htail_spread r hrR
    have hnet := (abs_le.mp (htail_net r hrR)).1
    have hfl_s := (abs_le.mp hw_fl_sum).1
    have hsp_mul : (k : ℝ) * (wr.getLastD 0 - wr.headD 0) ≤ (k : ℝ) * ((ε' / 2) * x) :=
      mul_le_mul_of_nonneg_left hsp hk_pos.le
    have hkhd : (z - 3 * (k : ℝ) * ε' / 4 - δ) * x ≤ (k : ℝ) * wr.headD 0 := by linarith
    have hpos_rhs : 0 < (z - 3 * (k : ℝ) * ε' / 4 - δ) * x :=
      mul_pos (by linarith) hx
    exact (mul_pos_iff_of_pos_left hk_pos).mp (hpos_rhs.trans_le hkhd)
  have htail_sum_eq := runFrom_sum_eq_of_all_head_pos A_tail B_tail w_fl R htail_head_pos
  rw [hw_fl_len] at htail_sum_eq
  -- Identify runFrom A B_rep (replicate k 0) N = runFrom A_tail B_tail w_fl R
  have hN_eq : runFrom A B_rep (List.replicate k 0) N = runFrom A_tail B_tail w_fl R := by
    have hsplit : N = (p + 1 + m) + R := by omega
    conv_lhs => rw [hsplit]
    rw [runFrom_add]
    exact runFrom_congr_B A_tail (fun j => B_rep (p + 1 + m + j)) B_tail w_fl R fun j _ => by
      dsimp only [B_rep, B_tail]; exact Function.update_of_ne (by omega) _ _
  rw [hN_eq]
  set wN := runFrom A_tail B_tail w_fl R
  have hwN_len : wN.length = k := by dsimp only [wN]; rw [runFrom_length, hw_fl_len]
  have hwN_sorted : wN.Pairwise (· ≤ ·) := by
    dsimp only [wN]
    cases R with
    | zero => exact hw_fl_sorted
    | succ t => exact queueStep_pairwise _ _ _
  have hwN_sum_lo : (k : ℝ) * wN.headD 0 ≤ wN.sum := by
    have := length_mul_headD_le_sum_sorted hwN_sorted; rwa [hwN_len] at this
  have hwN_sum_hi : wN.sum ≤ (k : ℝ) * wN.getLastD 0 := by
    have := sum_le_length_mul_getLastD hwN_sorted; rwa [hwN_len] at this
  have hwN_sp := htail_spread R le_rfl
  have hnet_R := abs_le.mp (htail_net R le_rfl)
  have hfl_s := abs_le.mp hw_fl_sum
  have hsum_lo : z * x - (k : ℝ) * (ε' / 4) * x - δ * x ≤ wN.sum := by linarith
  have hsum_hi : wN.sum ≤ z * x + (k : ℝ) * (ε' / 4) * x + δ * x := by linarith
  have hk_ge_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  have hδ_le_keps4 : δ ≤ (k : ℝ) * (ε' / 4) :=
    hδ_le_eps4.trans (le_mul_of_one_le_left (by positivity) hk_ge_one)
  have hδx_le : δ * x ≤ (k : ℝ) * (ε' / 4) * x := mul_le_mul_of_nonneg_right hδ_le_keps4 hx.le
  have hε'x_le : ε' * x ≤ ε * x := mul_le_mul_of_nonneg_right hε'_le_ε hx.le
  have hsp_mul : (k : ℝ) * (wN.getLastD 0 - wN.headD 0) ≤ (k : ℝ) * ((ε' / 2) * x) :=
    mul_le_mul_of_nonneg_left hwN_sp hk_pos.le
  have hhd_hi : wN.headD 0 - (z / (k : ℝ)) * x ≤ ε * x := by
    have h1 : (k : ℝ) * (wN.headD 0 - (z / (k : ℝ)) * x) ≤ (k : ℝ) * (ε' * x) := by
      have hkz : (k : ℝ) * ((z / (k : ℝ)) * x) = z * x := by rw [← mul_assoc, mul_div_cancel₀ _ hk_pos.ne']
      linarith
    have h2 : wN.headD 0 - (z / (k : ℝ)) * x ≤ ε' * x := le_of_mul_le_mul_left h1 hk_pos
    linarith
  have hhd_lo : -(ε * x) ≤ wN.headD 0 - (z / (k : ℝ)) * x := by
    have h1 : (k : ℝ) * (-(ε' * x)) ≤ (k : ℝ) * (wN.headD 0 - (z / (k : ℝ)) * x) := by
      have hkz : (k : ℝ) * ((z / (k : ℝ)) * x) = z * x := by rw [← mul_assoc, mul_div_cancel₀ _ hk_pos.ne']
      linarith
    have h2 : -(ε' * x) ≤ wN.headD 0 - (z / (k : ℝ)) * x := le_of_mul_le_mul_left h1 hk_pos
    linarith
  exact abs_le.mpr ⟨hhd_lo, hhd_hi⟩

end DeterministicHelpers

section KolmogorovAndTailMean

/-- Discrete Kolmogorov maximal inequality for independent mean-zero `L²` random variables. -/
theorem kolmogorov_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin N, Measurable (X i))
    (hint : ∀ i : Fin N, Integrable (X i) P)
    (hint2 : ∀ i : Fin N, Integrable (fun ω => (X i ω) ^ (2 : ℕ)) P)
    (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂P = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let S : ℕ → Ω → ℝ := fun k ω => ∑ i : Fin N, if i.1 < k then X i ω else 0
    P {ω | ∃ k ≤ N, δ < |S k ω|} ≤ ENNReal.ofReal ((∫ ω, (S N ω) ^ (2 : ℕ) ∂P) / δ ^ (2 : ℕ)) := by
  intro S
  let A : Fin (N + 1) → Set Ω := fun k =>
    {ω | δ < |S k.1 ω| ∧ ∀ j : ℕ, j < k.1 → |S j ω| ≤ δ}
  have hS_meas : ∀ k : ℕ, Measurable (S k) := fun k =>
    Finset.measurable_sum Finset.univ fun i _ => by
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte]; exact hmeas i
      · simp only [hi, ↓reduceIte]; exact measurable_const
  have hA_meas : ∀ k : Fin (N + 1), MeasurableSet (A k) := fun k => by
    refine (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS_meas k.1))).inter ?_
    have heq : {ω : Ω | ∀ j : ℕ, j < k.1 → |S j ω| ≤ δ} =
        ⋂ j : ℕ, ⋂ (_ : j < k.1), {ω : Ω | |S j ω| ≤ δ} := by ext ω; simp
    change MeasurableSet {ω : Ω | ∀ j : ℕ, j < k.1 → |S j ω| ≤ δ}
    rw [heq]
    exact MeasurableSet.iInter fun j : ℕ => MeasurableSet.iInter fun (_ : j < k.1) =>
      measurableSet_le (continuous_abs.measurable.comp (hS_meas j)) measurable_const
  have hA_disj : Pairwise (fun k₁ k₂ : Fin (N + 1) => Disjoint (A k₁) (A k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact not_lt_of_ge (h2.2 k₁.1 hlt) h1.1
    · exact not_lt_of_ge (h1.2 k₂.1 hgt) h2.1
  have hunion : {ω | ∃ k ≤ N, δ < |S k ω|} = ⋃ k : Fin (N + 1), A k := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_iUnion, A]
    constructor
    · intro hex
      classical
      have hex' : ∃ k : ℕ, δ < |S k ω| := let ⟨k, _, hk⟩ := hex; ⟨k, hk⟩
      set k₀ := Nat.find hex'
      have hk₀ : δ < |S k₀ ω| := Nat.find_spec hex'
      have hk₀_le : k₀ ≤ N := let ⟨k, hkN, hk⟩ := hex; (Nat.find_min' hex' hk).trans hkN
      exact ⟨⟨k₀, Nat.lt_succ_of_le hk₀_le⟩, hk₀, fun j hj => not_lt.mp (Nat.find_min hex' hj)⟩
    · rintro ⟨k, hk, _⟩; exact ⟨k.1, Nat.le_of_lt_succ k.2, hk⟩
  have hint_prod_X : ∀ i j : Fin N, Integrable (fun ω => X i ω * X j ω) P := fun i j => by
    refine ((hint2 i).add (hint2 j)).mono' ((hmeas i).mul (hmeas j)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    change ‖X i ω * X j ω‖ ≤ X i ω ^ (2 : ℕ) + X j ω ^ (2 : ℕ)
    rw [Real.norm_eq_abs, abs_mul]
    have hsq := sq_nonneg (|X i ω| - |X j ω|)
    rw [sub_sq, sq_abs, sq_abs] at hsq
    nlinarith [abs_nonneg (X i ω), abs_nonneg (X j ω)]
  have hint_S2 : ∀ k : ℕ, Integrable (fun ω => (S k ω) ^ (2 : ℕ)) P := fun k => by
    have hexp : ∀ ω, (S k ω) ^ (2 : ℕ) =
        ∑ i : Fin N, ∑ j : Fin N, (if i.1 < k then X i ω else 0) * (if j.1 < k then X j ω else 0) := by
      intro ω; dsimp only [S]; rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [hi, hj, ↓reduceIte]; exact hint_prod_X i j
    · simp only [hi, hj, ↓reduceIte, mul_zero]; exact integrable_const 0
    · simp only [hi, hj, ↓reduceIte, zero_mul]; exact integrable_const 0
    · simp only [hi, hj, ↓reduceIte, zero_mul]; exact integrable_const 0
  have hper_k : ∀ k : Fin (N + 1),
      δ ^ (2 : ℕ) * P.real (A k) ≤ ∫ ω in A k, (S N ω) ^ (2 : ℕ) ∂P := by
    intro k
    let T : Ω → ℝ := fun ω => ∑ i : Fin N, if k.1 ≤ i.1 then X i ω else 0
    have hT_meas : Measurable T := Finset.measurable_sum Finset.univ fun i _ => by
      by_cases hi : k.1 ≤ i.1
      · simp only [hi, ↓reduceIte]; exact hmeas i
      · simp only [hi, ↓reduceIte]; exact measurable_const
    have hT_mean : ∫ ω, T ω ∂P = 0 := by
      dsimp only [T]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : k.1 ≤ i.1
        · simp only [hi, ↓reduceIte]; exact hmean i
        · simp only [hi, ↓reduceIte, integral_zero]
      · intro i _
        by_cases hi : k.1 ≤ i.1
        · simp only [hi, ↓reduceIte]; exact hint i
        · simp only [hi, ↓reduceIte]; exact integrable_const 0
    have hSN_split : ∀ ω, S N ω = S k.1 ω + T ω := fun ω => by
      dsimp only [S, T]; rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiN : i.1 < N := i.2
      simp only [hiN, ↓reduceIte]
      by_cases hik : i.1 < k.1
      · simp [hik, not_le.mpr hik]
      · simp [hik, not_lt.mp hik]
    let F_lt : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < k.1)
    let F_ge : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => k.1 ≤ i.1)
    have hdisjF : Disjoint F_lt F_ge := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hind_pair := hind.indepFun_finset F_lt F_ge hdisjF hmeas
    let g_lt : (F_lt → ℝ) → ℝ := fun y =>
      let sAt : ℕ → ℝ := fun m => ∑ i : F_lt, if i.1.1 < m then y i else 0
      if δ < |sAt k.1| ∧ ∀ j ∈ Finset.range k.1, |sAt j| ≤ δ then sAt k.1 else 0
    have hg_lt_meas : Measurable g_lt := by
      have hsAt_meas : ∀ m : ℕ, Measurable (fun y : F_lt → ℝ => ∑ i : F_lt, if i.1.1 < m then y i else 0) :=
        fun m => Finset.measurable_sum Finset.univ fun i _ => by
          by_cases hi : i.1.1 < m
          · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
          · simp only [hi, ↓reduceIte]; exact measurable_const
      have hset : MeasurableSet {y : F_lt → ℝ |
          δ < |∑ i : F_lt, if i.1.1 < k.1 then y i else 0| ∧
          ∀ j ∈ Finset.range k.1, |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ δ} := by
        refine (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hsAt_meas k.1))).inter ?_
        have heq : {y : F_lt → ℝ | ∀ j ∈ Finset.range k.1,
            |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ δ} =
            ⋂ j ∈ (Finset.range k.1 : Set ℕ), {y : F_lt → ℝ | |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ δ} := by
          ext y; simp
        change MeasurableSet {y : F_lt → ℝ | ∀ j ∈ Finset.range k.1,
            |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ δ}
        rw [heq]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
          measurableSet_le (continuous_abs.measurable.comp (hsAt_meas j)) measurable_const
      exact Measurable.ite hset (hsAt_meas k.1) measurable_const
    let g_ge : (F_ge → ℝ) → ℝ := fun y => ∑ i : F_ge, y i
    have hg_ge_meas : Measurable g_ge := Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
    have hcomp_lt : (A k).indicator (S k.1) = g_lt ∘ (fun ω (i : F_lt) => X i.1 ω) := by
      ext ω
      have hsAt_eq : ∀ m ≤ k.1, (∑ i : F_lt, if i.1.1 < m then X i.1 ω else 0) = S m ω := fun m hm => by
        dsimp only [S]
        rw [Finset.sum_coe_sort F_lt (fun i => if i.1 < m then X i ω else 0), Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases him : i.1 < m
        · have hik : i.1 < k.1 := him.trans_le hm; simp [him, hik]
        · simp [him]
      have hiff : ω ∈ A k ↔
          (δ < |∑ i : F_lt, if i.1.1 < k.1 then X i.1 ω else 0| ∧
           ∀ j ∈ Finset.range k.1, |∑ i : F_lt, if i.1.1 < j then X i.1 ω else 0| ≤ δ) := by
        simp only [A, Set.mem_setOf_eq, Finset.mem_range]
        rw [hsAt_eq k.1 le_rfl]
        refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
        rw [hsAt_eq j hj.le]
      dsimp only [Function.comp_def, g_lt, Set.indicator]
      by_cases hω : ω ∈ A k
      · rw [if_pos hω, if_pos (hiff.mp hω), hsAt_eq k.1 le_rfl]
      · rw [if_neg hω, if_neg (mt hiff.mpr hω)]
    have hcomp_ge : T = g_ge ∘ (fun ω (i : F_ge) => X i.1 ω) := by
      ext ω; dsimp only [Function.comp_def, g_ge, T]
      rw [Finset.sum_coe_sort F_ge (fun i => X i ω), Finset.sum_filter]
    have hind_cross : IndepFun ((A k).indicator (S k.1)) T P := by
      rw [hcomp_lt, hcomp_ge]; exact hind_pair.comp hg_lt_meas hg_ge_meas
    have hcross_zero : ∫ ω in A k, S k.1 ω * T ω ∂P = 0 := by
      rw [← integral_indicator (hA_meas k)]
      have hrew : ∀ ω, (A k).indicator (fun ω => S k.1 ω * T ω) ω =
          ((A k).indicator (S k.1) ω) * T ω := fun ω => by by_cases hω : ω ∈ A k <;> simp [hω]
      simp_rw [hrew]
      have hmul := hind_cross.integral_mul_eq_mul_integral
        ((hS_meas k.1).indicator (hA_meas k)).aestronglyMeasurable hT_meas.aestronglyMeasurable
      change ∫ ω, ((A k).indicator (S k.1) * T) ω ∂P = 0
      rw [hmul, hT_mean, mul_zero]
    have hint_T2_full : Integrable (fun ω => (T ω) ^ (2 : ℕ)) P := by
      have hexp : ∀ ω, (T ω) ^ (2 : ℕ) = (S N ω - S k.1 ω) ^ (2 : ℕ) := fun ω => by rw [hSN_split ω]; ring
      simp_rw [hexp]
      refine (((hint_S2 N).const_mul 2).add ((hint_S2 k.1).const_mul 2)).mono'
        (((hS_meas N).sub (hS_meas k.1)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
      change ‖(S N ω - S k.1 ω) ^ (2 : ℕ)‖ ≤ 2 * S N ω ^ (2 : ℕ) + 2 * S k.1 ω ^ (2 : ℕ)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (S N ω + S k.1 ω)]
    have hint_SkT : IntegrableOn (fun ω => 2 * (S k.1 ω * T ω)) (A k) P := by
      have hprod : Integrable (fun ω => S k.1 ω * T ω) P := by
        refine ((hint_S2 k.1).add hint_T2_full).mono'
          ((hS_meas k.1).mul hT_meas).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        change ‖S k.1 ω * T ω‖ ≤ S k.1 ω ^ (2 : ℕ) + T ω ^ (2 : ℕ)
        rw [Real.norm_eq_abs, abs_mul]
        have hsq := sq_nonneg (|S k.1 ω| - |T ω|)
        rw [sub_sq, sq_abs, sq_abs] at hsq
        nlinarith [abs_nonneg (S k.1 ω), abs_nonneg (T ω)]
      exact (hprod.const_mul 2).integrableOn
    have hexpand : ∫ ω in A k, (S N ω) ^ (2 : ℕ) ∂P =
        (∫ ω in A k, (S k.1 ω) ^ (2 : ℕ) ∂P) +
        (∫ ω in A k, 2 * (S k.1 ω * T ω) ∂P) +
        (∫ ω in A k, (T ω) ^ (2 : ℕ) ∂P) := by
      have hpt : ∀ ω, (S N ω) ^ (2 : ℕ) =
          (S k.1 ω) ^ (2 : ℕ) + 2 * (S k.1 ω * T ω) + (T ω) ^ (2 : ℕ) := fun ω => by
        rw [hSN_split ω]; ring
      simp_rw [hpt]
      have hint_12 : IntegrableOn (fun ω => (S k.1 ω) ^ (2 : ℕ) + 2 * (S k.1 ω * T ω)) (A k) P :=
        (hint_S2 k.1).integrableOn.add hint_SkT
      rw [integral_add hint_12 hint_T2_full.integrableOn,
        integral_add (hint_S2 k.1).integrableOn hint_SkT]
    have hcross2 : ∫ ω in A k, 2 * (S k.1 ω * T ω) ∂P = 0 := by
      rw [integral_const_mul, hcross_zero, mul_zero]
    have hT2_nn : 0 ≤ ∫ ω in A k, (T ω) ^ (2 : ℕ) ∂P :=
      setIntegral_nonneg (hA_meas k) fun ω _ => sq_nonneg _
    have hSk_lb : δ ^ (2 : ℕ) * P.real (A k) ≤ ∫ ω in A k, (S k.1 ω) ^ (2 : ℕ) ∂P := by
      have h1 : ∫ _ in A k, (δ ^ (2 : ℕ)) ∂P ≤ ∫ ω in A k, (S k.1 ω) ^ (2 : ℕ) ∂P := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_S2 k.1).integrableOn
          (hA_meas k) fun ω hω => ?_
        rw [← sq_abs (S k.1 ω)]
        exact pow_le_pow_left₀ hδ.le hω.1.le 2
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
    linarith
  have hsum_A : δ ^ (2 : ℕ) * P.real (⋃ k : Fin (N + 1), A k) ≤ ∫ ω, (S N ω) ^ (2 : ℕ) ∂P := by
    have hmeas_union : P.real (⋃ k : Fin (N + 1), A k) = ∑ k : Fin (N + 1), P.real (A k) := by
      rw [measureReal_def, measure_iUnion hA_disj hA_meas, tsum_fintype,
        ENNReal.toReal_sum (fun k _ => measure_ne_top P _)]
      rfl
    have hint_union : ∫ ω in ⋃ k : Fin (N + 1), A k, (S N ω) ^ (2 : ℕ) ∂P =
        ∑ k : Fin (N + 1), ∫ ω in A k, (S N ω) ^ (2 : ℕ) ∂P := by
      rw [integral_iUnion_fintype hA_meas hA_disj (fun k => (hint_S2 N).integrableOn)]
    have hle_total : ∫ ω in ⋃ k : Fin (N + 1), A k, (S N ω) ^ (2 : ℕ) ∂P ≤
        ∫ ω, (S N ω) ^ (2 : ℕ) ∂P :=
      setIntegral_le_integral (hint_S2 N) (ae_of_all _ fun ω => sq_nonneg _)
    calc δ ^ (2 : ℕ) * P.real (⋃ k : Fin (N + 1), A k)
        = ∑ k : Fin (N + 1), δ ^ (2 : ℕ) * P.real (A k) := by rw [hmeas_union, Finset.mul_sum]
      _ ≤ ∑ k : Fin (N + 1), ∫ ω in A k, (S N ω) ^ (2 : ℕ) ∂P := Finset.sum_le_sum fun k _ => hper_k k
      _ = ∫ ω in ⋃ k : Fin (N + 1), A k, (S N ω) ^ (2 : ℕ) ∂P := hint_union.symm
      _ ≤ ∫ ω, (S N ω) ^ (2 : ℕ) ∂P := hle_total
  rw [hunion, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_div_iff₀ (pow_pos hδ 2)]
  simpa [measureReal_def, mul_comm] using hsum_A

/-- Variance additivity for independent mean-zero `L²` random variables. -/
lemma integral_sq_sum_indep_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin N, Measurable (X i))
    (hint2 : ∀ i : Fin N, Integrable (fun ω => (X i ω) ^ (2 : ℕ)) P)
    (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂P = 0) :
    ∫ ω, (∑ i : Fin N, X i ω) ^ (2 : ℕ) ∂P = ∑ i : Fin N, ∫ ω, (X i ω) ^ (2 : ℕ) ∂P := by
  have hint_prod : ∀ i j : Fin N, Integrable (fun ω => X i ω * X j ω) P := fun i j => by
    refine ((hint2 i).add (hint2 j)).mono' ((hmeas i).mul (hmeas j)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    change ‖X i ω * X j ω‖ ≤ X i ω ^ (2 : ℕ) + X j ω ^ (2 : ℕ)
    rw [Real.norm_eq_abs, abs_mul]
    have hsq := sq_nonneg (|X i ω| - |X j ω|)
    rw [sub_sq, sq_abs, sq_abs] at hsq
    nlinarith [abs_nonneg (X i ω), abs_nonneg (X j ω)]
  have hexp : ∀ ω, (∑ i : Fin N, X i ω) ^ (2 : ℕ) =
      ∑ i : Fin N, ∑ j : Fin N, X i ω * X j ω := fun ω => by rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_prod i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hint_prod i j]
  rw [Finset.sum_eq_single i]
  · simp [sq]
  · intro j _ hji
    have hmul := (hind.indepFun hji.symm).integral_mul_eq_mul_integral
      (hmeas i).aestronglyMeasurable (hmeas j).aestronglyMeasurable
    change ∫ ω, (X i * X j) ω ∂P = 0
    rw [hmul, hmean i, zero_mul]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Tail-excess mean bound: for a regularly varying service tail of index `α > 1`,
    `E[(B - x)_+] ≤ C * x * F(x)` for all large `x`. -/
theorem service_excess_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {B : Ω → ℝ} {α : ℝ} (hα : 1 < α)
    (hB_meas : Measurable B) (hB_int : Integrable B μ)
    (hF : RegularServiceTail α (tail μ B)) :
    ∃ C > 0, ∀ᶠ x in atTop, ∫ ω, max 0 (B ω - x) ∂μ ≤ C * x * tail μ B x := by
  have hα0 : 0 < α := by linarith
  set ζ : ℝ := (α - 1) / 2
  have hζ : 0 < ζ := by dsimp only [ζ]; linarith
  have hαζ : 1 < α - ζ := by dsimp only [ζ]; linarith
  obtain ⟨x₀, hx₀, _, _, C₂, hC₂, hpot⟩ :=
    regularServiceTail_potter_ge_one hα0 (tail_antitone μ B) hF hζ
  set C : ℝ := C₂ / (α - ζ - 1)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 x₀), regularServiceTail_pos hF] with x hx hFx
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos ((le_max_left 1 x₀).trans hx)
  have hx_x₀ : x₀ ≤ x := (le_max_right 1 x₀).trans hx
  let Z : Ω → ℝ := fun ω => max 0 (B ω - x)
  have hZ_meas : Measurable Z := measurable_const.max (hB_meas.sub measurable_const)
  have hZ_nn : ∀ ω, 0 ≤ Z ω := fun ω => le_max_left 0 _
  have hZ_int : Integrable Z μ := by
    refine hB_int.norm.mono' hZ_meas.aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (hZ_nn ω), Real.norm_eq_abs]
    exact max_le (abs_nonneg _) (by linarith [le_abs_self (B ω)])
  have hlc := lintegral_eq_lintegral_meas_lt μ (ae_of_all _ hZ_nn) hZ_meas.aemeasurable
  have hshift : (∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < Z ω}) =
      ∫⁻ u in Set.Ioi x, μ {ω | u < B ω} := by
    have hset : ∀ t > (0 : ℝ), {ω | t < Z ω} = {ω | x + t < B ω} := fun t ht => by
      ext ω; simp only [Set.mem_setOf_eq, Z, lt_max_iff]
      exact ⟨fun h => h.elim (fun h0 => by linarith) (fun hB => by linarith), fun hB => Or.inr (by linarith)⟩
    have h1 : (∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | t < Z ω}) =
        ∫⁻ t in Set.Ioi (0 : ℝ), μ {ω | x + t < B ω} :=
      setLIntegral_congr_fun measurableSet_Ioi (fun t ht => congrArg μ (hset t ht))
    rw [h1]
    have hmp := measurePreserving_add_left (volume : Measure ℝ) x
    have hpre : (fun t : ℝ => x + t) ⁻¹' Set.Ioi x = Set.Ioi (0 : ℝ) := by
      ext t; simp [Set.mem_Ioi]
    rw [← hpre]
    exact hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft x)
      (fun u => μ {ω | u < B ω}) (Set.Ioi x)
  have hbd_lint : ∫⁻ u in Set.Ioi x, μ {ω | u < B ω} ≤ ENNReal.ofReal (C * x * tail μ B x) := by
    have hmono : ∫⁻ u in Set.Ioi x, μ {ω | u < B ω} ≤
        ∫⁻ u in Set.Ioi x, ENNReal.ofReal (C₂ * tail μ B x * x ^ (α - ζ) * u ^ (-(α - ζ))) := by
      refine setLIntegral_mono' measurableSet_Ioi fun u hu => ?_
      have hu_ge : x ≤ u := le_of_lt hu
      have hu_pos : 0 < u := lt_trans hx_pos hu
      have hdiv_ge : 1 ≤ u / x := (one_le_div hx_pos).mpr hu_ge
      have hp := hpot x hx_x₀ (u / x) hdiv_ge
      have hmul_eq : (u / x) * x = u := div_mul_cancel₀ u hx_pos.ne'
      rw [hmul_eq] at hp
      have hFu_le : tail μ B u ≤ C₂ * tail μ B x * x ^ (α - ζ) * u ^ (-(α - ζ)) := by
        have h2 : tail μ B u ≤ C₂ * (u / x) ^ (-α + ζ) * tail μ B x := by
          have := mul_le_mul_of_nonneg_right hp.2 hFx.le
          rwa [div_mul_cancel₀ _ hFx.ne'] at this
        have hdiv_pow : (u / x) ^ (-α + ζ) = x ^ (α - ζ) * u ^ (-(α - ζ)) := by
          rw [show (-α + ζ : ℝ) = -(α - ζ) by ring, Real.div_rpow hu_pos.le hx_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg hx_pos.le, neg_neg, mul_comm]
        rw [hdiv_pow] at h2
        calc tail μ B u ≤ C₂ * (x ^ (α - ζ) * u ^ (-(α - ζ))) * tail μ B x := h2
          _ = C₂ * tail μ B x * x ^ (α - ζ) * u ^ (-(α - ζ)) := by ring
      have hmeas_eq : μ {ω | u < B ω} = ENNReal.ofReal (tail μ B u) := by
        unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rw [hmeas_eq]
      exact ENNReal.ofReal_le_ofReal hFu_le
    refine hmono.trans ?_
    have hint_r : IntegrableOn (fun u : ℝ => C₂ * tail μ B x * x ^ (α - ζ) * u ^ (-(α - ζ)))
        (Set.Ioi x) volume :=
      (integrableOn_Ioi_rpow_of_lt (show -(α - ζ) < -1 by linarith) hx_pos).const_mul _
    rw [← ofReal_integral_eq_lintegral_ofReal hint_r
        ((ae_restrict_mem measurableSet_Ioi).mono fun u hu => by
          have hu_pos : 0 < u := lt_trans hx_pos hu
          positivity),
      integral_const_mul, integral_Ioi_rpow_of_lt (show -(α - ζ) < -1 by linarith) hx_pos]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    have hexp_eq : -(α - ζ) + 1 = -(α - ζ - 1) := by ring
    rw [hexp_eq]
    have hpow_comb : x ^ (α - ζ) * x ^ (-(α - ζ - 1)) = x := by
      rw [← Real.rpow_add hx_pos, show (α - ζ) + -(α - ζ - 1) = (1 : ℝ) by ring, Real.rpow_one]
    dsimp only [C]
    have hden : α - ζ - 1 ≠ 0 := by linarith
    calc C₂ * tail μ B x * x ^ (α - ζ) * (-x ^ (-(α - ζ - 1)) / -(α - ζ - 1))
        = (C₂ / (α - ζ - 1)) * (x ^ (α - ζ) * x ^ (-(α - ζ - 1))) * tail μ B x := by
          field_simp
      _ = C₂ / (α - ζ - 1) * x * tail μ B x := by rw [hpow_comb]
  have heq_int := ofReal_integral_eq_lintegral_ofReal hZ_int (ae_of_all _ hZ_nn)
  have hle_ofReal : ENNReal.ofReal (∫ ω, Z ω ∂μ) ≤ ENNReal.ofReal (C * x * tail μ B x) := by
    rw [heq_int, hlc, hshift]; exact hbd_lint
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_ofReal

/-- Two-sided mean bound for `truncNetInc k A B (1 / 2) x 0`:
    `|E[Y_0]| ≤ C * x * F(x)` for all large `x`. -/
theorem truncated_net_abs_mean_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ x in atTop,
      |∫ ω, truncNetInc k A B (1 / 2) x 0 ω ∂μ| ≤ C * x * tail μ (B 0) x := by
  obtain ⟨C₁, hC₁, hev₁⟩ := truncated_net_mean_le hk hα hQ hF hlight
  obtain ⟨C₂, hC₂, hev₂⟩ := service_excess_mean_le hα (hQ.measurableB 0) hQ.integrableB hF
  have hev₂_half : ∀ᶠ x in atTop,
      ∫ ω, max 0 (B 0 ω - x / 2) ∂μ ≤ C₂ * (x / 2) * tail μ (B 0) (x / 2) :=
    (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually hev₂
  have hrat_half : ∀ᶠ x in atTop, tail μ (B 0) (x / 2) ≤ ((1 / 2 : ℝ) ^ (-α) + 1) * tail μ (B 0) x := by
    have h1 := (regularServiceTail_ratio hF (by norm_num : (0 : ℝ) < 1 / 2)).eventually
      (gt_mem_nhds (lt_add_one ((1 / 2 : ℝ) ^ (-α))))
    filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
    have h2 : (1 / 2 : ℝ) * x = x / 2 := by ring
    rw [h2] at hx
    exact ((div_lt_iff₀ hFx).mp hx).le
  set C : ℝ := max C₁ (C₂ / 2 * ((1 / 2 : ℝ) ^ (-α) + 1))
  have hC : 0 < C := lt_of_lt_of_le hC₁ (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  filter_upwards [hev₁, hev₂_half, hrat_half, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
    with x hup hlo hFhalf hx_pos hFx
  have hup_x : ∫ ω, truncNetInc k A B (1 / 2) x 0 ω ∂μ ≤ C * x * tail μ (B 0) x :=
    (hup (1 / 2) (by norm_num)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hx_pos.le) hFx.le)
  have hX_int : Integrable (netInc k A B 0) μ := hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))
  have hX_mean : ∫ ω, netInc k A B 0 ω ∂μ = 0 := by
    unfold netInc
    rw [integral_sub hQ.integrableB (hQ.integrableA.const_mul (k : ℝ)),
      integral_const_mul, hQ.meanB, hQ.meanA, mul_one, sub_self]
  have hY_int : Integrable (truncNetInc k A B (1 / 2) x 0) μ := by
    refine Integrable.mono' (integrable_const x)
      (measurable_truncNetInc hQ.measurableA hQ.measurableB (1 / 2) x 0).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩
  have hZ_int : Integrable (fun ω => max 0 (B 0 ω - x / 2)) μ := by
    refine hQ.integrableB.norm.mono'
      (measurable_const.max ((hQ.measurableB 0).sub measurable_const)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    rw [Real.norm_of_nonneg (le_max_left 0 _), Real.norm_eq_abs]
    exact max_le (abs_nonneg _) (by linarith [le_abs_self (B 0 ω)])
  have hneg_le : -(∫ ω, truncNetInc k A B (1 / 2) x 0 ω ∂μ) ≤ ∫ ω, max 0 (B 0 ω - x / 2) ∂μ := by
    have hdiff_eq : -(∫ ω, truncNetInc k A B (1 / 2) x 0 ω ∂μ) =
        ∫ ω, (netInc k A B 0 ω - truncNetInc k A B (1 / 2) x 0 ω) ∂μ := by
      rw [integral_sub hX_int hY_int, hX_mean, zero_sub]
    rw [hdiff_eq]
    refine integral_mono_ae (hX_int.sub hY_int) hZ_int ?_
    filter_upwards [hQ.nonnegativeA 0] with ω hA0
    have hX_le_B : netInc k A B 0 ω ≤ B 0 ω := by
      unfold netInc; linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hA0]
    unfold truncNetInc
    by_cases hle : netInc k A B 0 ω ≤ 1 / 2 * x
    · rw [min_eq_left hle]
      have h1 : netInc k A B 0 ω ≤ max (-x) (netInc k A B 0 ω) := le_max_right _ _
      linarith [le_max_left (0 : ℝ) (B 0 ω - x / 2)]
    · rw [min_eq_right (le_of_not_ge hle), max_eq_right (by linarith : -x ≤ 1 / 2 * x)]
      have h1 : netInc k A B 0 ω - 1 / 2 * x ≤ B 0 ω - x / 2 := by linarith
      exact h1.trans (le_max_right _ _)
  have hlo_x : -(∫ ω, truncNetInc k A B (1 / 2) x 0 ω ∂μ) ≤ C * x * tail μ (B 0) x := by
    have h1 : C₂ * (x / 2) * tail μ (B 0) (x / 2) ≤
        (C₂ / 2 * ((1 / 2 : ℝ) ^ (-α) + 1)) * x * tail μ (B 0) x := by
      have := mul_le_mul_of_nonneg_left hFhalf (by positivity : 0 ≤ C₂ * (x / 2))
      linarith
    have h2 : C₂ / 2 * ((1 / 2 : ℝ) ^ (-α) + 1) ≤ C := le_max_right _ _
    have h3 : (C₂ / 2 * ((1 / 2 : ℝ) ^ (-α) + 1)) * x * tail μ (B 0) x ≤ C * x * tail μ (B 0) x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 hx_pos.le) hFx.le
    linarith
  exact abs_le.mpr ⟨by linarith, hup_x⟩

end KolmogorovAndTailMean

section ReplacementGoodEvent

/-- Index finset of all inputs in `[0, N)` except `B p`. -/
def otherIdx (N p : ℕ) : Finset (ℤ ⊕ ℤ) :=
  (Finset.range N).image (fun j : ℕ => (Sum.inl (j : ℤ) : ℤ ⊕ ℤ)) ∪
  ((Finset.range N).erase p).image (fun j : ℕ => (Sum.inr (j : ℤ) : ℤ ⊕ ℤ))

/-- Good event for the single-large-service replacement test at position `p`
    (independent of `B p`). -/
def repGoodSet (k N p m_fl : ℕ) (C_fl δ x : ℝ) {Ω : Type*} (A B : ℤ → Ω → ℝ) : Set Ω :=
  {ω | (∀ j < N, j ≠ p → B (j : ℤ) ω ≤ δ * x) ∧
       A (p : ℤ) ω ≤ δ * x ∧
       (∀ r ≤ N, |∑ j ∈ Finset.range r, (if j = p then (0 : ℝ) else netInc k A B (j : ℤ) ω)| ≤ (δ / 2) * x) ∧
       |∑ j ∈ Finset.Ico (p + 1) (p + 1 + m_fl), A (j : ℤ) ω - C_fl * x| ≤ δ * x}

lemma repGoodSet_measurable_and_indep {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k N p m_fl : ℕ} {C_fl δ x : ℝ}
    (hp : p + 1 + m_fl ≤ N) (hQ : QueueInput μ A B (k : ℝ)) :
    MeasurableSet (repGoodSet k N p m_fl C_fl δ x A B) ∧
    ∀ t : ℝ,
      μ ({ω | t < B (p : ℤ) ω} ∩ repGoodSet k N p m_fl C_fl δ x A B) =
        μ {ω | t < B (p : ℤ) ω} * μ (repGoodSet k N p m_fl C_fl δ x A B) ∧
      μ ({ω | t < B (p : ℤ) ω} ∩ (repGoodSet k N p m_fl C_fl δ x A B)ᶜ) =
        μ {ω | t < B (p : ℤ) ω} * μ (repGoodSet k N p m_fl C_fl δ x A B)ᶜ := by
  let S₁ : Finset (ℤ ⊕ ℤ) := {Sum.inr (p : ℤ)}
  let S₂ : Finset (ℤ ⊕ ℤ) := otherIdx N p
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_singleton_left]
    simp only [S₂, otherIdx, Finset.mem_union, Finset.mem_image, Finset.mem_range, Finset.mem_erase,
      not_or]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, _, h⟩; cases h
    · rintro ⟨j, ⟨hne, _⟩, h⟩; exact hne (by exact_mod_cast Sum.inr.inj h)
  have hmeas_all : ∀ i : ℤ ⊕ ℤ, Measurable (Sum.elim A B i) := fun i => by
    cases i with
    | inl z => exact hQ.measurableA z
    | inr z => exact hQ.measurableB z
  have hind_fin := hQ.independent.indepFun_finset S₁ S₂ hdisj hmeas_all
  let X₂ : Ω → (S₂ → ℝ) := fun ω i => Sum.elim A B i.1 ω
  have hX₂_meas : Measurable X₂ := measurable_pi_lambda _ fun i => hmeas_all i.1
  have hind_Bp : IndepFun (B (p : ℤ)) X₂ μ := by
    have hcomp := hind_fin.comp (measurable_pi_apply ⟨Sum.inr (p : ℤ), Finset.mem_singleton_self _⟩)
      measurable_id
    simpa [Function.comp_def, X₂] using hcomp
  -- Express repGoodSet as X₂ ⁻¹' U for an explicit measurable set U : Set (S₂ → ℝ)
  have hmemA : ∀ j < N, Sum.inl (j : ℤ) ∈ S₂ := fun j hj =>
    Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩)
  have hmemB : ∀ j < N, j ≠ p → Sum.inr (j : ℤ) ∈ S₂ := fun j hj hne =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hne, Finset.mem_range.mpr hj⟩, rfl⟩)
  let getA : (j : ℕ) → j < N → (S₂ → ℝ) → ℝ := fun j hj v => v ⟨Sum.inl (j : ℤ), hmemA j hj⟩
  let getB : (j : ℕ) → j < N → j ≠ p → (S₂ → ℝ) → ℝ := fun j hj hne v =>
    v ⟨Sum.inr (j : ℤ), hmemB j hj hne⟩
  let termNet : (j : ℕ) → (S₂ → ℝ) → ℝ := fun j v =>
    if hj : j < N then
      if hne : j ≠ p then getB j hj hne v - (k : ℝ) * getA j hj v else 0
    else 0
  have hterm_meas : ∀ j : ℕ, Measurable (termNet j) := fun j => by
    dsimp only [termNet]
    split_ifs
    · exact (measurable_pi_apply _).sub (measurable_const.mul (measurable_pi_apply _))
    · exact measurable_const
    · exact measurable_const
  let U₁ : Set (S₂ → ℝ) := ⋂ j : Fin N, ⋂ (_ : j.1 ≠ p), {v | getB j.1 j.2 ‹_› v ≤ δ * x}
  let U₂ : Set (S₂ → ℝ) := {v | getA p (by omega) v ≤ δ * x}
  let U₃ : Set (S₂ → ℝ) := ⋂ r : Fin (N + 1), {v | |∑ j ∈ Finset.range r.1, termNet j v| ≤ (δ / 2) * x}
  let U₄ : Set (S₂ → ℝ) :=
    {v | |∑ j ∈ (Finset.Ico (p + 1) (p + 1 + m_fl)).attach,
        getA j.1 (by have := (Finset.mem_Ico.mp j.2).2; omega) v - C_fl * x| ≤ δ * x}
  let U : Set (S₂ → ℝ) := U₁ ∩ (U₂ ∩ (U₃ ∩ U₄))
  have hU₁_m : MeasurableSet U₁ :=
    MeasurableSet.iInter fun j => MeasurableSet.iInter fun hne =>
      measurableSet_le (measurable_pi_apply _) measurable_const
  have hU₂_m : MeasurableSet U₂ := measurableSet_le (measurable_pi_apply _) measurable_const
  have hU₃_m : MeasurableSet U₃ :=
    MeasurableSet.iInter fun r =>
      measurableSet_le (continuous_abs.measurable.comp
        (Finset.measurable_sum _ fun j _ => hterm_meas j)) measurable_const
  have hU₄_m : MeasurableSet U₄ := by
    have hsum_m : Measurable (fun v : S₂ → ℝ =>
        ∑ j ∈ (Finset.Ico (p + 1) (p + 1 + m_fl)).attach,
          getA j.1 (by have := (Finset.mem_Ico.mp j.2).2; omega) v) :=
      Finset.measurable_sum _ fun j _ => measurable_pi_apply _
    exact measurableSet_le (continuous_abs.measurable.comp (hsum_m.sub measurable_const)) measurable_const
  have hU_m : MeasurableSet U := hU₁_m.inter (hU₂_m.inter (hU₃_m.inter hU₄_m))
  have hpre : X₂ ⁻¹' U = repGoodSet k N p m_fl C_fl δ x A B := by
    ext ω
    simp only [Set.mem_preimage, U, U₁, U₂, U₃, U₄, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_setOf_eq, repGoodSet, getA, getB, X₂, Sum.elim_inl, Sum.elim_inr]
    refine and_congr ?_ (and_congr Iff.rfl (and_congr ?_ ?_))
    · exact ⟨fun h j hj hne => h ⟨j, hj⟩ hne, fun h j hne => h j.1 j.2 hne⟩
    · constructor
      · intro h r hr
        have h1 := h ⟨r, Nat.lt_succ_of_le hr⟩
        refine (le_of_eq ?_).trans h1
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) hr
        dsimp only [termNet, netInc]
        by_cases hjp : j = p
        · simp [hjp]
        · simp [hjN, hjp, getA, getB]
      · intro h r
        have h1 := h r.1 (Nat.le_of_lt_succ r.2)
        refine (le_of_eq ?_).trans h1
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have hjN : j < N := lt_of_lt_of_le (Finset.mem_range.mp hj) (Nat.le_of_lt_succ r.2)
        dsimp only [termNet, netInc]
        by_cases hjp : j = p
        · simp [hjp]
        · simp [hjN, hjp, getA, getB]
    · have hsum_att : (∑ j ∈ (Finset.Ico (p + 1) (p + 1 + m_fl)).attach, A (j.1 : ℤ) ω) =
          ∑ j ∈ Finset.Ico (p + 1) (p + 1 + m_fl), A (j : ℤ) ω :=
        Finset.sum_attach (Finset.Ico (p + 1) (p + 1 + m_fl)) (fun j => A (j : ℤ) ω)
      rw [hsum_att]
  refine ⟨hpre ▸ hU_m.preimage hX₂_meas, fun t => ?_⟩
  have hBt : {ω | t < B (p : ℤ) ω} = B (p : ℤ) ⁻¹' Set.Ioi t := rfl
  refine ⟨?_, ?_⟩
  · rw [hBt, ← hpre]
    exact hind_Bp.measure_inter_preimage_eq_mul (Set.Ioi t) U measurableSet_Ioi hU_m
  · rw [hBt, ← hpre, ← Set.preimage_compl]
    exact hind_Bp.measure_inter_preimage_eq_mul (Set.Ioi t) Uᶜ measurableSet_Ioi hU_m.compl

/-- Strong-law convergence in probability for the gap sum over `⌊C_fl * x⌋₊` steps. -/
lemma gap_sum_prob_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ C_fl δ : ℝ}
    (hC_fl : 0 < C_fl) (hδ : 0 < δ) (hQ : QueueInput μ A B ρ) :
    Tendsto (fun x : ℝ =>
        μ.real {ω | δ * x < |∑ j ∈ Finset.range ⌊C_fl * x⌋₊, A (j : ℤ) ω - C_fl * x|})
      atTop (𝓝 0) := by
  let X : ℕ → Ω → ℝ := fun j ω => A (j : ℤ) ω
  have hident0 : ∀ j, IdentDistrib (X j) (A 0) μ μ := fun j => hQ.identDistribA (j : ℤ)
  have hident : ∀ j, IdentDistrib (X j) (X 0) μ μ := fun j => (hident0 j).trans (hident0 0).symm
  have hint : Integrable (X 0) μ := (hident0 0).integrable_iff.mpr hQ.integrableA
  have hindep : Pairwise (fun i j : ℕ => X i ⟂ᵢ[μ] X j) := by
    intro i j hij
    have hne : (Sum.inl (i : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inl (j : ℤ) := fun h =>
      hij (by exact_mod_cast Sum.inl.inj h)
    simpa [X] using hQ.independent.indepFun hne
  have hmean : ∫ ω, X 0 ω ∂μ = 1 := (hident0 0).integral_eq.trans hQ.meanA
  have hSLLN : ∀ᵐ ω ∂μ, Tendsto (fun m : ℕ => (∑ j ∈ Finset.range m, X j ω) / (m : ℝ)) atTop (𝓝 1) := by
    have hlaw := ProbabilityTheory.strong_law_ae_real X hint hindep hident
    rwa [hmean] at hlaw
  set η : ℝ := δ / (2 * C_fl)
  have hη : 0 < η := by positivity
  let E : ℕ → Set Ω := fun M => {ω | ∃ m ≥ M, η < |(∑ j ∈ Finset.range m, X j ω) / (m : ℝ) - 1|}
  have hE_meas : ∀ M : ℕ, MeasurableSet (E M) := fun M => by
    have heq : E M = ⋃ m : ℕ, ⋃ (_ : M ≤ m), {ω | η < |(∑ j ∈ Finset.range m, X j ω) / (m : ℝ) - 1|} := by
      ext ω; simp [E]
    rw [heq]
    exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ => by
      have hm : Measurable (fun ω => (∑ j ∈ Finset.range m, X j ω) / (m : ℝ) - 1) :=
        ((Finset.measurable_sum (Finset.range m) fun j _ => hQ.measurableA (j : ℤ)).div_const (m : ℝ)).sub
          measurable_const
      exact measurableSet_lt measurable_const (continuous_abs.measurable.comp hm)
  have hE_anti : Antitone E := fun M₁ M₂ hM ω ⟨m, hm, hgt⟩ => ⟨m, hM.trans hm, hgt⟩
  have hInter_null : μ (⋂ M : ℕ, E M) = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp hSLLN)
    intro ω hω hlim
    have hev := (Metric.tendsto_atTop.mp hlim) η hη
    rcases hev with ⟨M, hM⟩
    rcases Set.mem_iInter.mp hω M with ⟨m, hmM, hgt⟩
    have hlt := hM m hmM
    rw [Real.dist_eq] at hlt
    linarith
  have hE_tendsto : Tendsto (fun M : ℕ => μ (E M)) atTop (𝓝 0) := by
    rw [← hInter_null]
    exact tendsto_measure_iInter_atTop (fun M => (hE_meas M).nullMeasurableSet) hE_anti
      ⟨0, measure_ne_top μ _⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hE_ev : ∀ᶠ M : ℕ in atTop, μ (E M) < ENNReal.ofReal ε :=
    hE_tendsto.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))
  rcases eventually_atTop.mp hE_ev with ⟨M₀, hM₀⟩
  refine ⟨max (((M₀ : ℝ) + 2) / C_fl) (max (4 / C_fl) (4 / δ)), fun x hx => ?_⟩
  have hx1 : ((M₀ : ℝ) + 2) / C_fl ≤ x := (le_max_left _ _).trans hx
  have hx2 : 4 / C_fl ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have hx3 : 4 / δ ≤ x := ((le_max_right _ _).trans (le_max_right _ _)).trans hx
  have hCx_ge : (M₀ : ℝ) + 2 ≤ C_fl * x := by
    have := mul_le_mul_of_nonneg_left hx1 hC_fl.le
    rwa [mul_div_cancel₀ _ hC_fl.ne'] at this
  have hCx_ge4 : 4 ≤ C_fl * x := by
    have := mul_le_mul_of_nonneg_left hx2 hC_fl.le
    rwa [mul_div_cancel₀ _ hC_fl.ne'] at this
  have hδx_ge4 : 4 ≤ δ * x := by
    have := mul_le_mul_of_nonneg_left hx3 hδ.le
    rwa [mul_div_cancel₀ _ hδ.ne'] at this
  set m : ℕ := ⌊C_fl * x⌋₊
  have hm_le : (m : ℝ) ≤ C_fl * x := Nat.floor_le (by linarith)
  have hm_gt : C_fl * x - 1 < (m : ℝ) := by linarith [Nat.lt_floor_add_one (C_fl * x)]
  have hm_ge_M₀ : M₀ ≤ m := by
    have : (M₀ : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hsub : {ω | δ * x < |∑ j ∈ Finset.range m, A (j : ℤ) ω - C_fl * x|} ⊆ E M₀ := by
    intro ω hω
    refine ⟨m, hm_ge_M₀, ?_⟩
    by_contra hle
    push Not at hle
    have h1 : |∑ j ∈ Finset.range m, A (j : ℤ) ω - (m : ℝ)| ≤ η * (m : ℝ) := by
      have hdiv : (∑ j ∈ Finset.range m, X j ω) / (m : ℝ) - 1 =
          (∑ j ∈ Finset.range m, A (j : ℤ) ω - (m : ℝ)) / (m : ℝ) := by
        dsimp only [X]; field_simp
      rw [hdiv, abs_div, abs_of_pos hm_pos, div_le_iff₀ hm_pos] at hle
      exact hle
    have h2 : η * (m : ℝ) ≤ (δ / 2) * x := by
      calc η * (m : ℝ) ≤ η * (C_fl * x) := mul_le_mul_of_nonneg_left hm_le hη.le
        _ = (δ / 2) * x := by dsimp only [η]; field_simp
    have h3 : |(m : ℝ) - C_fl * x| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have h4 : |∑ j ∈ Finset.range m, A (j : ℤ) ω - C_fl * x| ≤
        |∑ j ∈ Finset.range m, A (j : ℤ) ω - (m : ℝ)| + |(m : ℝ) - C_fl * x| := by
      calc |∑ j ∈ Finset.range m, A (j : ℤ) ω - C_fl * x|
          = |(∑ j ∈ Finset.range m, A (j : ℤ) ω - (m : ℝ)) + ((m : ℝ) - C_fl * x)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hω' : δ * x < |∑ j ∈ Finset.range m, A (j : ℤ) ω - C_fl * x| := hω
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  have hlt_enn : μ {ω | δ * x < |∑ j ∈ Finset.range m, A (j : ℤ) ω - C_fl * x|} < ENNReal.ofReal ε :=
    lt_of_le_of_lt (measure_mono hsub) (hM₀ M₀ le_rfl)
  rw [measureReal_def]
  exact ENNReal.toReal_lt_of_lt_ofReal hlt_enn

/-- By i.i.d. stationarity of `A`, the shifted gap sum over `Ico (p + 1) (p + 1 + m)` has the
    exact same law as the unshifted gap sum over `range m`. -/
lemma shifted_gap_sum_measure_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ}
    (hQ : QueueInput μ A B ρ) (p m : ℕ) (C_fl δ x : ℝ) :
    μ {ω | δ * x < |∑ j ∈ Finset.Ico (p + 1) (p + 1 + m), A (j : ℤ) ω - C_fl * x|} =
      μ {ω | δ * x < |∑ j ∈ Finset.range m, A (j : ℤ) ω - C_fl * x|} := by
  let f₁ : Ω → (Fin m → ℝ) := fun ω j => A (((p + 1 + j.1 : ℕ) : ℤ)) ω
  let f₂ : Ω → (Fin m → ℝ) := fun ω j => A ((j.1 : ℤ)) ω
  have hmeas_all : ∀ i : ℤ ⊕ ℤ, Measurable (Sum.elim A B i) := fun i => by
    cases i with
    | inl z => exact hQ.measurableA z
    | inr z => exact hQ.measurableB z
  have hind₁ : iIndepFun (fun j : Fin m => fun ω => A (((p + 1 + j.1 : ℕ) : ℤ)) ω) μ := by
    have hinj : Function.Injective (fun j : Fin m => (Sum.inl ((p + 1 + j.1 : ℕ) : ℤ) : ℤ ⊕ ℤ)) := by
      intro a b h; exact Fin.ext (by have := Sum.inl.inj h; omega)
    simpa [Function.comp_def] using hQ.independent.precomp hinj
  have hind₂ : iIndepFun (fun j : Fin m => fun ω => A ((j.1 : ℤ)) ω) μ := by
    have hinj : Function.Injective (fun j : Fin m => (Sum.inl ((j.1 : ℤ)) : ℤ ⊕ ℤ)) := by
      intro a b h; exact Fin.ext (by have := Sum.inl.inj h; omega)
    simpa [Function.comp_def] using hQ.independent.precomp hinj
  have hmap₁ := (iIndepFun_iff_map_fun_eq_pi_map (fun j : Fin m => (hQ.measurableA _).aemeasurable)).mp hind₁
  have hmap₂ := (iIndepFun_iff_map_fun_eq_pi_map (fun j : Fin m => (hQ.measurableA _).aemeasurable)).mp hind₂
  have hpi_eq : Measure.pi (fun j : Fin m => μ.map (fun ω => A (((p + 1 + j.1 : ℕ) : ℤ)) ω)) =
      Measure.pi (fun j : Fin m => μ.map (fun ω => A ((j.1 : ℤ)) ω)) := by
    congr 1; funext j
    exact (hQ.identDistribA _).map_eq.trans (hQ.identDistribA _).map_eq.symm
  have hid_vec : IdentDistrib f₁ f₂ μ μ :=
    ⟨(measurable_pi_lambda _ fun j => hQ.measurableA _).aemeasurable,
     (measurable_pi_lambda _ fun j => hQ.measurableA _).aemeasurable,
     by dsimp only [f₁, f₂]; rw [hmap₁, hmap₂, hpi_eq]⟩
  let g : (Fin m → ℝ) → ℝ := fun v => |∑ j : Fin m, v j - C_fl * x|
  have hg_meas : Measurable g :=
    continuous_abs.measurable.comp ((Finset.measurable_sum _ fun j _ => measurable_pi_apply j).sub measurable_const)
  have hid_g := hid_vec.comp hg_meas
  have hmem := hid_g.measure_mem_eq (s := Set.Ioi (δ * x)) measurableSet_Ioi
  have heq₁ : {ω | δ * x < |∑ j ∈ Finset.Ico (p + 1) (p + 1 + m), A (j : ℤ) ω - C_fl * x|} =
      (g ∘ f₁) ⁻¹' Set.Ioi (δ * x) := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, Function.comp_def, g, f₁]
    have hsum : ∑ j ∈ Finset.Ico (p + 1) (p + 1 + m), A (j : ℤ) ω =
        ∑ j : Fin m, A (((p + 1 + j.1 : ℕ) : ℤ)) ω := by
      rw [Fin.sum_univ_eq_sum_range (fun t => A (((p + 1 + t : ℕ) : ℤ)) ω) m]
      refine Finset.sum_nbij' (fun j => j - (p + 1)) (fun t => p + 1 + t) ?_ ?_ ?_ ?_ ?_
      · intro j hj; simp only [Finset.mem_Ico] at hj; simp only [Finset.mem_range]; omega
      · intro t ht; simp only [Finset.mem_range] at ht; simp only [Finset.mem_Ico]; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; omega
      · intro t _; omega
      · intro j hj; simp only [Finset.mem_Ico] at hj; congr 1; omega
    rw [hsum]
  have heq₂ : {ω | δ * x < |∑ j ∈ Finset.range m, A (j : ℤ) ω - C_fl * x|} =
      (g ∘ f₂) ⁻¹' Set.Ioi (δ * x) := by
    ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi, Function.comp_def, g, f₂]
    rw [Fin.sum_univ_eq_sum_range (fun t => A ((t : ℤ)) ω) m]
  rw [heq₁, heq₂]
  exact hmem

set_option maxHeartbeats 400000 in
/-- Uniform smallness of the failure probability of `repGoodSet` on `1 ≤ n ≤ r₁ * T(x)`. -/
theorem repGoodSet_compl_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α C_fl δ ε_prob : ℝ}
    (hk : 0 < k) (hα : 1 < α) (hC_fl : 0 < C_fl) (hδ : 0 < δ) (hε_prob : 0 < ε_prob)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ r₁ > 0, r₁ < 1 ∧ ∀ᶠ x in atTop,
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ r₁ * critTime μ A B α k x →
        ∀ p : ℕ, p + 1 + ⌊C_fl * x⌋₊ ≤ n - 1 →
          μ.real (repGoodSet k (n - 1) p ⌊C_fl * x⌋₊ C_fl δ x A B)ᶜ ≤ ε_prob := by
  obtain ⟨C_m, hC_m, hev_m⟩ := truncated_net_abs_mean_le hk hα hQ hF hlight
  obtain ⟨C_V, hC_V, hev_V⟩ := truncated_net_sq_le hk hα hQ hF hlight
  -- Tail ratios for F(δ x) and P(|X_0| > x / 2)
  have hrat_δ : ∀ᶠ x in atTop, tail μ (B 0) (δ * x) ≤ (δ ^ (-α) + 1) * tail μ (B 0) x := by
    have h1 := (regularServiceTail_ratio hF hδ).eventually (gt_mem_nhds (lt_add_one (δ ^ (-α))))
    filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
    exact ((div_lt_iff₀ hFx).mp hx).le
  have hrat_half : ∀ᶠ x in atTop,
      μ.real {ω | x / 2 < |netInc k A B 0 ω|} ≤ 2 * ((1 / 2 : ℝ) ^ (-α) + 1) * tail μ (B 0) x := by
    have h1 := (net_abs_tail_equiv hk hα hQ hF hlight).2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have h1_half : ∀ᶠ x in atTop, μ.real {ω | x / 2 < |netInc k A B 0 ω|} / tail μ (B 0) (x / 2) < 2 :=
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually h1
    have hF_half : ∀ᶠ x in atTop, tail μ (B 0) (x / 2) ≤ ((1 / 2 : ℝ) ^ (-α) + 1) * tail μ (B 0) x := by
      have h2 := (regularServiceTail_ratio hF (by norm_num : (0 : ℝ) < 1 / 2)).eventually
        (gt_mem_nhds (lt_add_one ((1 / 2 : ℝ) ^ (-α))))
      filter_upwards [h2, regularServiceTail_pos hF] with x hx hFx
      have hmul : (1 / 2 : ℝ) * x = x / 2 := by ring
      rw [hmul] at hx
      exact ((div_lt_iff₀ hFx).mp hx).le
    have hF_half_pos : ∀ᶠ x in atTop, 0 < tail μ (B 0) (x / 2) :=
      (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually (regularServiceTail_pos hF)
    filter_upwards [h1_half, hF_half, hF_half_pos] with x h1x h2x h3x
    have hle := ((div_lt_iff₀ h3x).mp h1x).le
    linarith [mul_le_mul_of_nonneg_left h2x (by norm_num : (0 : ℝ) ≤ 2)]
  -- A_0 tail → 0 (since tail A_0 / tail B_0 → 0 and tail B_0 → 0)
  have hA_ev : ∀ᶠ x in atTop, tail μ (A 0) (δ * x) ≤ ε_prob / 6 := by
    have hA0 : Tendsto (fun x => tail μ (A 0) x) atTop (𝓝 0) := by
      have hmul := hlight.mul (regularServiceTail_tendsto_zero (by linarith) (tail_antitone μ (B 0)) hF)
      rw [mul_zero] at hmul
      refine hmul.congr' ?_
      filter_upwards [regularServiceTail_pos hF] with x hFx
      exact div_mul_cancel₀ _ hFx.ne'
    have hA_δ : Tendsto (fun x => tail μ (A 0) (δ * x)) atTop (𝓝 0) :=
      hA0.comp (tendsto_id.const_mul_atTop hδ)
    filter_upwards [hA_δ.eventually (gt_mem_nhds (by positivity : 0 < ε_prob / 6))] with x hx using hx.le
  -- Gap sum probability → 0
  have hgap_ev : ∀ᶠ x in atTop,
      μ.real {ω | δ * x < |∑ j ∈ Finset.range ⌊C_fl * x⌋₊, A (j : ℤ) ω - C_fl * x|} ≤ ε_prob / 6 := by
    have hlim := gap_sum_prob_tendsto_zero hC_fl hδ hQ
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < ε_prob / 6))] with x hx using hx.le
  -- Choose r₁ > 0 small enough for all r₁-scaled errors
  set C₁ : ℝ := 2 * (δ ^ (-α) + 1)
  set C₂ : ℝ := 4 * ((1 / 2 : ℝ) ^ (-α) + 1)
  set C₃ : ℝ := 16 * C_V / δ ^ 2
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  have hC₃_pos : 0 < C₃ := by positivity
  set r₁ : ℝ := min (1 / 2) (min (min (ε_prob / (6 * C₁)) (ε_prob / (6 * C₂)))
    (min (ε_prob / (6 * C₃)) (δ / (8 * C_m))))
  have hr₁_pos : 0 < r₁ := lt_min (by norm_num) (lt_min (lt_min (by positivity) (by positivity))
    (lt_min (by positivity) (by positivity)))
  have hr₁_lt1 : r₁ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  refine ⟨r₁, hr₁_pos, hr₁_lt1, ?_⟩
  filter_upwards [hev_m, hev_V, hrat_δ, hrat_half, hA_ev, hgap_ev,
    eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
    with x hmean ⟨hT_pos, hTF, hsq⟩ hFδ hXhalf hAδ hgap hx_pos hFx n hn1 hnT p hp_le
  set N : ℕ := n - 1
  set m_fl : ℕ := ⌊C_fl * x⌋₊
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  set T_x : ℝ := critTime μ A B α k x
  have hnF_le : (n : ℝ) * tail μ (B 0) x ≤ 2 * r₁ := by
    calc (n : ℝ) * tail μ (B 0) x ≤ (r₁ * T_x) * tail μ (B 0) x :=
          mul_le_mul_of_nonneg_right hnT hFx.le
      _ = r₁ * (T_x * tail μ (B 0) x) := by ring
      _ ≤ r₁ * 2 := mul_le_mul_of_nonneg_left hTF hr₁_pos.le
      _ = 2 * r₁ := by ring
  -- Split (repGoodSet)ᶜ into 4 bad events
  let E₁ : Set Ω := ⋃ j : Fin N, {ω | δ * x < B (j.1 : ℤ) ω}
  let E₂ : Set Ω := {ω | δ * x < A (p : ℤ) ω}
  let E₃ : Set Ω := {ω | ∃ r ≤ N, (δ / 2) * x <
      |∑ j ∈ Finset.range r, (if j = p then (0 : ℝ) else netInc k A B (j : ℤ) ω)|}
  let E₄ : Set Ω := {ω | δ * x < |∑ j ∈ Finset.Ico (p + 1) (p + 1 + m_fl), A (j : ℤ) ω - C_fl * x|}
  have hsub : (repGoodSet k N p m_fl C_fl δ x A B)ᶜ ⊆ E₁ ∪ (E₂ ∪ (E₃ ∪ E₄)) := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    refine hω ⟨?_, ?_, ?_, ?_⟩
    · intro j hjN _
      by_contra hgt; push Not at hgt
      exact hnot.1 (Set.mem_iUnion.mpr ⟨⟨j, hjN⟩, hgt⟩)
    · exact not_lt.mp hnot.2.1
    · intro r hr
      by_contra hgt; push Not at hgt
      exact hnot.2.2.1 ⟨r, hr, hgt⟩
    · exact not_lt.mp hnot.2.2.2
  -- Bound μ.real E₁ ≤ ε_prob / 6
  have hE₁_bd : μ.real E₁ ≤ ε_prob / 6 := by
    have h1 : μ E₁ ≤ ∑ j : Fin N, μ {ω | δ * x < B (j.1 : ℤ) ω} := measure_iUnion_fintype_le _ _
    have h2 : ∀ j : Fin N, μ {ω | δ * x < B (j.1 : ℤ) ω} = ENNReal.ofReal (tail μ (B 0) (δ * x)) := fun j => by
      have hsame := (hQ.identDistribB (j.1 : ℤ)).measure_mem_eq (s := Set.Ioi (δ * x)) measurableSet_Ioi
      change μ (B (j.1 : ℤ) ⁻¹' Set.Ioi (δ * x)) = _
      rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tail_nonneg _ _ _)] at hto
    have hr1_bd : C₁ * r₁ ≤ ε_prob / 6 := by
      have hle : r₁ ≤ ε_prob / (6 * C₁) :=
        (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
      have := mul_le_mul_of_nonneg_left hle hC₁_pos.le
      have heq : C₁ * (ε_prob / (6 * C₁)) = ε_prob / 6 := by field_simp
      linarith
    calc μ.real E₁ ≤ (N : ℝ) * tail μ (B 0) (δ * x) := hto
      _ ≤ (n : ℝ) * tail μ (B 0) (δ * x) := mul_le_mul_of_nonneg_right hNn (tail_nonneg _ _ _)
      _ ≤ (n : ℝ) * ((δ ^ (-α) + 1) * tail μ (B 0) x) := mul_le_mul_of_nonneg_left hFδ (Nat.cast_nonneg n)
      _ = (δ ^ (-α) + 1) * ((n : ℝ) * tail μ (B 0) x) := by ring
      _ ≤ (δ ^ (-α) + 1) * (2 * r₁) := mul_le_mul_of_nonneg_left hnF_le (by positivity)
      _ = C₁ * r₁ := by dsimp only [C₁]; ring
      _ ≤ ε_prob / 6 := hr1_bd
  -- Bound μ.real E₂ ≤ ε_prob / 6
  have hE₂_bd : μ.real E₂ ≤ ε_prob / 6 := by
    have hsame := (hQ.identDistribA (p : ℤ)).measure_mem_eq (s := Set.Ioi (δ * x)) measurableSet_Ioi
    have hEq : μ.real E₂ = tail μ (A 0) (δ * x) := by
      unfold tail; rw [measureReal_def]; exact congrArg ENNReal.toReal hsame
    rw [hEq]; exact hAδ
  -- Bound μ.real E₄ ≤ ε_prob / 6
  have hE₄_bd : μ.real E₄ ≤ ε_prob / 6 := by
    rw [measureReal_def, shifted_gap_sum_measure_eq hQ p m_fl C_fl δ x]
    exact hgap
  -- Bound μ.real E₃ ≤ ε_prob / 2 (truncation + Kolmogorov)
  have hE₃_bd : μ.real E₃ ≤ ε_prob / 2 := by
    let Y : ℤ → Ω → ℝ := truncNetInc k A B (1 / 2) x
    set mY : ℝ := ∫ ω, Y 0 ω ∂μ
    have hmY_abs : |mY| ≤ C_m * x * tail μ (B 0) x := hmean
    let W : Fin N → Ω → ℝ := fun j ω => if j.1 = p then 0 else Y (j.1 : ℤ) ω - mY
    let E₃a : Set Ω := ⋃ j : Fin N, {ω | x / 2 < |netInc k A B (j.1 : ℤ) ω|}
    let E₃b : Set Ω := {ω | ∃ r ≤ N, (δ / 4) * x < |∑ j : Fin N, if j.1 < r then W j ω else 0|}
    have hE₃_sub : E₃ ⊆ E₃a ∪ E₃b := by
      intro ω ⟨r, hrN, hgt⟩
      by_cases hbig : ω ∈ E₃a
      · exact Or.inl hbig
      · right
        refine ⟨r, hrN, ?_⟩
        -- On E₃aᶜ, every netInc has |X_j| ≤ x / 2 so Y j ω = netInc j ω!
        have hY_eq : ∀ j : Fin N, j.1 < r → j.1 ≠ p → Y (j.1 : ℤ) ω = netInc k A B (j.1 : ℤ) ω := fun j _ _ => by
          have habs : |netInc k A B (j.1 : ℤ) ω| ≤ x / 2 := by
            by_contra hlt; push Not at hlt
            exact hbig (Set.mem_iUnion.mpr ⟨j, hlt⟩)
          have hbd := abs_le.mp habs
          dsimp only [Y, truncNetInc]
          rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        have hsum_diff : (∑ j ∈ Finset.range r, (if j = p then (0 : ℝ) else netInc k A B (j : ℤ) ω)) =
            (∑ j : Fin N, if j.1 < r then W j ω else 0) +
            (∑ j : Fin N, if j.1 < r then (if j.1 = p then (0 : ℝ) else mY) else 0) := by
          rw [← Finset.sum_add_distrib]
          have hrhs : (∑ j : Fin N, ((if j.1 < r then W j ω else 0) +
              (if j.1 < r then (if j.1 = p then (0 : ℝ) else mY) else 0))) =
              ∑ j ∈ Finset.range N, (if j < r then (if j = p then (0 : ℝ) else netInc k A B (j : ℤ) ω) else 0) := by
            have hpt : ∀ j : Fin N, ((if j.1 < r then W j ω else 0) +
                (if j.1 < r then (if j.1 = p then (0 : ℝ) else mY) else 0)) =
                (if j.1 < r then (if j.1 = p then (0 : ℝ) else netInc k A B (j.1 : ℤ) ω) else 0) := fun j => by
              by_cases hjr : j.1 < r
              · simp only [hjr, ↓reduceIte, W]
                by_cases hjp : j.1 = p
                · simp [hjp]
                · simp only [hjp, ↓reduceIte, sub_add_cancel, hY_eq j hjr hjp]
              · simp [hjr]
            simp_rw [hpt]
            exact Fin.sum_univ_eq_sum_range (fun j => if j < r then
              (if j = p then (0 : ℝ) else netInc k A B (j : ℤ) ω) else 0) N
          rw [hrhs, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext j; simp only [Finset.mem_range, Finset.mem_filter]; omega
        have hdrift_le : |∑ j : Fin N, if j.1 < r then (if j.1 = p then (0 : ℝ) else mY) else 0| ≤ (δ / 4) * x := by
          have h1 : |∑ j : Fin N, if j.1 < r then (if j.1 = p then (0 : ℝ) else mY) else 0| ≤
              ∑ j : Fin N, |if j.1 < r then (if j.1 = p then (0 : ℝ) else mY) else 0| :=
            Finset.abs_sum_le_sum_abs _ _
          have h2 : ∑ j : Fin N, |if j.1 < r then (if j.1 = p then (0 : ℝ) else mY) else 0| ≤ (N : ℝ) * |mY| := by
            calc _ ≤ ∑ _j : Fin N, |mY| := Finset.sum_le_sum fun j _ => by
                    split_ifs <;> simp [abs_nonneg]
              _ = (N : ℝ) * |mY| := by simp
          have h3 : (N : ℝ) * |mY| ≤ (2 * C_m * r₁) * x := by
            calc (N : ℝ) * |mY| ≤ (n : ℝ) * (C_m * x * tail μ (B 0) x) :=
                  mul_le_mul hNn hmY_abs (abs_nonneg _) (Nat.cast_nonneg n)
              _ = C_m * ((n : ℝ) * tail μ (B 0) x) * x := by ring
              _ ≤ C_m * (2 * r₁) * x :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnF_le hC_m.le) hx_pos.le
              _ = (2 * C_m * r₁) * x := by ring
          have h4 : 2 * C_m * r₁ ≤ δ / 4 := by
            have hle : r₁ ≤ δ / (8 * C_m) :=
              (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
            have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * C_m)
            have heq : 2 * C_m * (δ / (8 * C_m)) = δ / 4 := by field_simp; ring
            linarith
          have h5 : (2 * C_m * r₁) * x ≤ (δ / 4) * x := mul_le_mul_of_nonneg_right h4 hx_pos.le
          linarith
        rw [hsum_diff] at hgt
        have htri := abs_add_le (∑ j : Fin N, if j.1 < r then W j ω else 0)
          (∑ j : Fin N, if j.1 < r then (if j.1 = p then (0 : ℝ) else mY) else 0)
        linarith
    -- Bound μ.real E₃a ≤ ε_prob / 6
    have hE₃a_bd : μ.real E₃a ≤ ε_prob / 6 := by
      have h1 : μ E₃a ≤ ∑ j : Fin N, μ {ω | x / 2 < |netInc k A B (j.1 : ℤ) ω|} :=
        measure_iUnion_fintype_le _ _
      have h2 : ∀ j : Fin N, μ {ω | x / 2 < |netInc k A B (j.1 : ℤ) ω|} =
          ENNReal.ofReal (μ.real {ω | x / 2 < |netInc k A B 0 ω|}) := fun j => by
        have hpair : IdentDistrib (fun ω => (A (j.1 : ℤ) ω, B (j.1 : ℤ) ω))
            (fun ω => (A 0 ω, B 0 ω)) μ μ := by
          have hindj := hQ.independent.indepFun (show (Sum.inl (j.1 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (j.1 : ℤ) by simp)
          have hind0 := hQ.independent.indepFun (show (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (0 : ℤ) by simp)
          have hm1 := (indepFun_iff_map_prod_eq_prod_map_map
            (hQ.measurableA (j.1 : ℤ)).aemeasurable (hQ.measurableB (j.1 : ℤ)).aemeasurable).mp hindj
          have hm0 := (indepFun_iff_map_prod_eq_prod_map_map
            (hQ.measurableA 0).aemeasurable (hQ.measurableB 0).aemeasurable).mp hind0
          exact ⟨((hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable,
            ((hQ.measurableA 0).prodMk (hQ.measurableB 0)).aemeasurable,
            by rw [hm1, hm0, hQ.sameA _, hQ.sameB _]⟩
        have hnet_id : IdentDistrib (fun ω => |netInc k A B (j.1 : ℤ) ω|)
            (fun ω => |netInc k A B 0 ω|) μ μ :=
          hpair.comp (continuous_abs.measurable.comp (measurable_snd.sub (measurable_const.mul measurable_fst)))
        have hsame := hnet_id.measure_mem_eq (s := Set.Ioi (x / 2)) measurableSet_Ioi
        change μ ((fun ω => |netInc k A B (j.1 : ℤ) ω|) ⁻¹' Set.Ioi (x / 2)) = _
        rw [hsame, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal measureReal_nonneg] at hto
      have hr1_bd : C₂ * r₁ ≤ ε_prob / 6 := by
        have hle : r₁ ≤ ε_prob / (6 * C₂) :=
          (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
        have := mul_le_mul_of_nonneg_left hle hC₂_pos.le
        have heq : C₂ * (ε_prob / (6 * C₂)) = ε_prob / 6 := by field_simp
        linarith
      calc μ.real E₃a ≤ (N : ℝ) * μ.real {ω | x / 2 < |netInc k A B 0 ω|} := hto
        _ ≤ (n : ℝ) * (2 * ((1 / 2 : ℝ) ^ (-α) + 1) * tail μ (B 0) x) :=
            mul_le_mul hNn hXhalf measureReal_nonneg (Nat.cast_nonneg n)
        _ = 2 * ((1 / 2 : ℝ) ^ (-α) + 1) * ((n : ℝ) * tail μ (B 0) x) := by ring
        _ ≤ 2 * ((1 / 2 : ℝ) ^ (-α) + 1) * (2 * r₁) :=
            mul_le_mul_of_nonneg_left hnF_le (by positivity)
        _ = C₂ * r₁ := by dsimp only [C₂]; ring
        _ ≤ ε_prob / 6 := hr1_bd
    -- Bound μ.real E₃b ≤ ε_prob / 6 via Kolmogorov maximal inequality!
    have hE₃b_bd : μ.real E₃b ≤ ε_prob / 6 := by
      have hY_meas : ∀ j : ℤ, Measurable (Y j) := fun j =>
        measurable_truncNetInc hQ.measurableA hQ.measurableB (1 / 2) x j
      have hY_bd : ∀ j : ℤ, ∀ ω, |Y j ω| ≤ x := fun j ω => by
        rw [abs_le]
        exact ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩
      have hW_meas : ∀ j : Fin N, Measurable (W j) := fun j => by
        dsimp only [W]; split_ifs
        · exact measurable_const
        · exact (hY_meas _).sub measurable_const
      have hW_int : ∀ j : Fin N, Integrable (W j) μ := fun j => by
        refine Integrable.mono' (integrable_const (x + |mY|)) (hW_meas j).aestronglyMeasurable
          (ae_of_all _ fun ω => ?_)
        dsimp only [W]; split_ifs
        · rw [Real.norm_eq_abs, abs_zero]; positivity
        · rw [Real.norm_eq_abs]
          calc |Y (j.1 : ℤ) ω - mY| ≤ |Y (j.1 : ℤ) ω| + |mY| := abs_sub _ _
            _ ≤ x + |mY| := add_le_add (hY_bd _ ω) le_rfl
      have hW_int2 : ∀ j : Fin N, Integrable (fun ω => (W j ω) ^ (2 : ℕ)) μ := fun j => by
        refine Integrable.mono' (integrable_const ((x + |mY|) ^ 2))
          ((hW_meas j).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        dsimp only [W]; split_ifs
        · rw [abs_zero]; positivity
        · exact (abs_sub _ _).trans (add_le_add (hY_bd _ ω) le_rfl)
      have hY_id : ∀ j : Fin N, IdentDistrib (Y (j.1 : ℤ)) (Y 0) μ μ := fun j => by
        have hindj := hQ.independent.indepFun (show (Sum.inl (j.1 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (j.1 : ℤ) by simp)
        have hind0 := hQ.independent.indepFun (show (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (0 : ℤ) by simp)
        have hm1 := (indepFun_iff_map_prod_eq_prod_map_map
          (hQ.measurableA (j.1 : ℤ)).aemeasurable (hQ.measurableB (j.1 : ℤ)).aemeasurable).mp hindj
        have hm0 := (indepFun_iff_map_prod_eq_prod_map_map
          (hQ.measurableA 0).aemeasurable (hQ.measurableB 0).aemeasurable).mp hind0
        have hpair : IdentDistrib (fun ω => (A (j.1 : ℤ) ω, B (j.1 : ℤ) ω))
            (fun ω => (A 0 ω, B 0 ω)) μ μ :=
          ⟨((hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable,
           ((hQ.measurableA 0).prodMk (hQ.measurableB 0)).aemeasurable,
           by rw [hm1, hm0, hQ.sameA _, hQ.sameB _]⟩
        exact hpair.comp (measurable_const.max
          ((measurable_snd.sub (measurable_const.mul measurable_fst)).min measurable_const))
      have hW_mean : ∀ j : Fin N, ∫ ω, W j ω ∂μ = 0 := fun j => by
        dsimp only [W]; split_ifs
        · exact integral_zero _ _
        · have hYj_int : Integrable (Y (j.1 : ℤ)) μ := by
            refine Integrable.mono' (integrable_const x) (hY_meas _).aestronglyMeasurable
              (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
          rw [integral_sub hYj_int (integrable_const mY), integral_const, probReal_univ, one_smul,
            (hY_id j).integral_eq, sub_self]
      have hW_ind : iIndepFun W μ := by
        have hpairs := queueInput_iIndepFun_pairs hQ (idx := fun j : Fin N => (j.1 : ℤ))
          (fun a b h => Fin.ext (by dsimp only at h; exact_mod_cast h))
        let gW : Fin N → ℝ × ℝ → ℝ := fun j ab =>
          if j.1 = p then 0 else max (-x) (min (ab.2 - (k : ℝ) * ab.1) (1 / 2 * x)) - mY
        have hgW_meas : ∀ j : Fin N, Measurable (gW j) := fun j => by
          dsimp only [gW]; split_ifs
          · exact measurable_const
          · exact (measurable_const.max
              ((measurable_snd.sub (measurable_const.mul measurable_fst)).min measurable_const)).sub
              measurable_const
        simpa [Function.comp_def, gW, W, Y, truncNetInc, netInc] using hpairs.comp gW hgW_meas
      have hkolm := kolmogorov_maximal_ineq hW_ind hW_meas hW_int hW_int2 hW_mean
        (by positivity : 0 < (δ / 4) * x)
      dsimp only at hkolm
      have hSN_eq : (fun ω => ∑ j : Fin N, if j.1 < N then W j ω else 0) = fun ω => ∑ j : Fin N, W j ω := by
        ext ω; refine Finset.sum_congr rfl fun j _ => ?_; simp [j.2]
      have hSN_int_eq : (∫ ω, (∑ j : Fin N, if j.1 < N then W j ω else 0) ^ (2 : ℕ) ∂μ) =
          ∑ j : Fin N, ∫ ω, (W j ω) ^ (2 : ℕ) ∂μ := by
        have hpt : (fun ω => (∑ j : Fin N, if j.1 < N then W j ω else 0) ^ (2 : ℕ)) =
            fun ω => (∑ j : Fin N, W j ω) ^ (2 : ℕ) := by
          ext ω; exact congrArg (· ^ 2) (congrFun hSN_eq ω)
        rw [hpt, integral_sq_sum_indep_mean_zero hW_ind hW_meas hW_int2 hW_mean]
      rw [hSN_int_eq] at hkolm
      have hW_sq_le : ∀ j : Fin N, ∫ ω, (W j ω) ^ (2 : ℕ) ∂μ ≤ C_V * x ^ 2 / T_x := fun j => by
        dsimp only [W]; split_ifs
        · simp; positivity
        · have hYj_int : Integrable (Y (j.1 : ℤ)) μ := by
            refine Integrable.mono' (integrable_const x) (hY_meas _).aestronglyMeasurable
              (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
          have hYj2_int : Integrable (fun ω => (Y (j.1 : ℤ) ω) ^ (2 : ℕ)) μ := by
            refine Integrable.mono' (integrable_const (x ^ 2)) ((hY_meas _).pow_const 2).aestronglyMeasurable
              (ae_of_all _ fun ω => by
                rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd _ ω) 2)
          have hexp : ∫ ω, (Y (j.1 : ℤ) ω - mY) ^ (2 : ℕ) ∂μ =
              (∫ ω, (Y (j.1 : ℤ) ω) ^ (2 : ℕ) ∂μ) - mY ^ 2 := by
            have hpt : (fun ω => (Y (j.1 : ℤ) ω - mY) ^ (2 : ℕ)) =
                fun ω => ((Y (j.1 : ℤ) ω) ^ (2 : ℕ) - 2 * mY * Y (j.1 : ℤ) ω) + mY ^ 2 := by
              ext ω; ring
            have h1 := integral_add (hYj2_int.sub (hYj_int.const_mul (2 * mY))) (integrable_const (mY ^ 2))
            have h2 := integral_sub hYj2_int (hYj_int.const_mul (2 * mY))
            dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
            rw [hpt, h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul,
              (hY_id j).integral_eq]
            ring
          rw [hexp]
          have hsq_id : ∫ ω, (Y (j.1 : ℤ) ω) ^ (2 : ℕ) ∂μ = ∫ ω, (Y 0 ω) ^ (2 : ℕ) ∂μ :=
            ((hY_id j).comp (measurable_id.pow_const 2)).integral_eq
          rw [hsq_id]
          have hsq0 := hsq (1 / 2) (by norm_num) (by norm_num)
          nlinarith [sq_nonneg mY]
      have hsum_sq : ∑ j : Fin N, ∫ ω, (W j ω) ^ (2 : ℕ) ∂μ ≤ (n : ℝ) * (C_V * x ^ 2 / T_x) := by
        calc ∑ j : Fin N, ∫ ω, (W j ω) ^ (2 : ℕ) ∂μ
            ≤ ∑ _j : Fin N, (C_V * x ^ 2 / T_x) := Finset.sum_le_sum fun j _ => hW_sq_le j
          _ = (N : ℝ) * (C_V * x ^ 2 / T_x) := by simp
          _ ≤ (n : ℝ) * (C_V * x ^ 2 / T_x) := mul_le_mul_of_nonneg_right hNn (by positivity)
      have hdiv_bd : (∑ j : Fin N, ∫ ω, (W j ω) ^ (2 : ℕ) ∂μ) / ((δ / 4) * x) ^ (2 : ℕ) ≤ ε_prob / 6 := by
        have hden_pos : 0 < ((δ / 4) * x) ^ (2 : ℕ) := by positivity
        have h1 : (∑ j : Fin N, ∫ ω, (W j ω) ^ (2 : ℕ) ∂μ) / ((δ / 4) * x) ^ (2 : ℕ) ≤
            ((n : ℝ) * (C_V * x ^ 2 / T_x)) / ((δ / 4) * x) ^ (2 : ℕ) :=
          div_le_div_of_nonneg_right hsum_sq hden_pos.le
        have h2 : ((n : ℝ) * (C_V * x ^ 2 / T_x)) / ((δ / 4) * x) ^ (2 : ℕ) =
            C₃ * ((n : ℝ) / T_x) := by
          dsimp only [C₃]; field_simp; ring
        have h3 : (n : ℝ) / T_x ≤ r₁ := (div_le_iff₀ hT_pos).mpr hnT
        have h4 : C₃ * r₁ ≤ ε_prob / 6 := by
          have hle : r₁ ≤ ε_prob / (6 * C₃) :=
            (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
          have := mul_le_mul_of_nonneg_left hle hC₃_pos.le
          have heq : C₃ * (ε_prob / (6 * C₃)) = ε_prob / 6 := by field_simp
          linarith
        linarith [mul_le_mul_of_nonneg_left h3 hC₃_pos.le]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkolm
      rw [ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun j _ => integral_nonneg fun ω => sq_nonneg _) (sq_nonneg _))] at hto
      exact hto.trans hdiv_bd
    -- Combine E₃ ⊆ E₃a ∪ E₃b
    have hE₃_tot : μ.real E₃ ≤ μ.real E₃a + μ.real E₃b := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        ((measure_mono hE₃_sub).trans (measure_union_le _ _))
    linarith
  -- Combine E₁ ∪ E₂ ∪ E₃ ∪ E₄
  have htot : μ.real (repGoodSet k N p m_fl C_fl δ x A B)ᶜ ≤
      μ.real E₁ + μ.real E₂ + μ.real E₃ + μ.real E₄ := by
    have h1 : μ (repGoodSet k N p m_fl C_fl δ x A B)ᶜ ≤ μ E₁ + μ E₂ + μ E₃ + μ E₄ := by
      calc μ (repGoodSet k N p m_fl C_fl δ x A B)ᶜ
          ≤ μ (E₁ ∪ (E₂ ∪ (E₃ ∪ E₄))) := measure_mono hsub
        _ ≤ μ E₁ + μ (E₂ ∪ (E₃ ∪ E₄)) := measure_union_le _ _
        _ ≤ μ E₁ + (μ E₂ + μ (E₃ ∪ E₄)) := add_le_add le_rfl (measure_union_le _ _)
        _ ≤ μ E₁ + (μ E₂ + (μ E₃ + μ E₄)) := add_le_add le_rfl (add_le_add le_rfl (measure_union_le _ _))
        _ = μ E₁ + μ E₂ + μ E₃ + μ E₄ := by ac_rfl
    have hne : μ E₁ + μ E₂ + μ E₃ + μ E₄ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
        ⟨measure_ne_top μ _, measure_ne_top μ _⟩, measure_ne_top μ _⟩, measure_ne_top μ _⟩
    have hto := ENNReal.toReal_mono hne h1
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨measure_ne_top μ _, measure_ne_top μ _⟩, measure_ne_top μ _⟩) (measure_ne_top μ _),
        ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) (measure_ne_top μ _),
        ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto
    exact hto
  linarith

end ReplacementGoodEvent

section BonferroniSecondOrder

/-- Second-order Bonferroni lower bound for a finite family of measurable sets. -/
lemma measureReal_iUnion_ge_bonferroni {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {N : ℕ} (E : Fin N → Set Ω) (hE : ∀ i, MeasurableSet (E i)) :
    (∑ i : Fin N, μ.real (E i)) -
      (∑ i : Fin N, ∑ j : Fin N, if i.1 < j.1 then μ.real (E i ∩ E j) else 0) ≤
      μ.real (⋃ i : Fin N, E i) := by
  induction N with
  | zero => simp
  | succ m ih =>
    let E' : Fin m → Set Ω := fun i => E i.castSucc
    have hE' : ∀ i, MeasurableSet (E' i) := fun i => hE i.castSucc
    have him := ih E' hE'
    set U : Set Ω := ⋃ i : Fin m, E' i
    set Em : Set Ω := E (Fin.last m)
    have hU_m : MeasurableSet U := MeasurableSet.iUnion hE'
    have hEm_m : MeasurableSet Em := hE (Fin.last m)
    have hunion : (⋃ i : Fin (m + 1), E i) = U ∪ Em := by
      ext ω; simp only [Set.mem_iUnion, Set.mem_union, U, E', Em]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (fun hm => Or.inr hm) (fun j hj => Or.inl ⟨j, hj⟩) i hi
      · rintro (⟨j, hj⟩ | hm)
        · exact ⟨j.castSucc, hj⟩
        · exact ⟨Fin.last m, hm⟩
    have hadd : μ.real (U ∪ Em) = μ.real U + μ.real Em - μ.real (U ∩ Em) := by
      have h1 := measure_union_add_inter U hEm_m (μ := μ)
      have hto := congrArg ENNReal.toReal h1
      rw [ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _),
          ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto
      change μ.real (U ∪ Em) + μ.real (U ∩ Em) = μ.real U + μ.real Em at hto
      linarith
    have hinter_le : μ.real (U ∩ Em) ≤ ∑ i : Fin m, μ.real (E' i ∩ Em) := by
      have heq : U ∩ Em = ⋃ i : Fin m, (E' i ∩ Em) := by
        dsimp only [U]; rw [Set.iUnion_inter]
      rw [heq]
      have h1 : μ (⋃ i : Fin m, (E' i ∩ Em)) ≤ ∑ i : Fin m, μ (E' i ∩ Em) :=
        measure_iUnion_fintype_le _ _
      have hne : ∑ i : Fin m, μ (E' i ∩ Em) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun i _ => measure_ne_top μ _
      have hto := ENNReal.toReal_mono hne h1
      rw [ENNReal.toReal_sum (fun i _ => measure_ne_top μ _)] at hto
      exact hto
    have hsum_single : (∑ i : Fin (m + 1), μ.real (E i)) = (∑ i : Fin m, μ.real (E' i)) + μ.real Em :=
      Fin.sum_univ_castSucc (fun i => μ.real (E i))
    have hsum_pairs : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), if i.1 < j.1 then μ.real (E i ∩ E j) else 0) =
        (∑ i : Fin m, ∑ j : Fin m, if i.1 < j.1 then μ.real (E' i ∩ E' j) else 0) +
        ∑ i : Fin m, μ.real (E' i ∩ Em) := by
      rw [Fin.sum_univ_castSucc]
      have hlast_zero : (∑ j : Fin (m + 1), if (Fin.last m).1 < j.1 then μ.real (E (Fin.last m) ∩ E j) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        have hj : ¬ m < j.1 := by have := j.2; omega
        simp [hj]
      rw [hlast_zero, add_zero]
      have hsplit : ∀ i : Fin m,
          (∑ j : Fin (m + 1), if i.castSucc.1 < j.1 then μ.real (E i.castSucc ∩ E j) else 0) =
          (∑ j : Fin m, if i.1 < j.1 then μ.real (E' i ∩ E' j) else 0) + μ.real (E' i ∩ Em) := fun i => by
        rw [Fin.sum_univ_castSucc]
        have him_lt : i.castSucc.1 < (Fin.last m).1 := i.2
        simp [E', Em]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
    rw [hunion, hadd, hsum_single, hsum_pairs]
    linarith

end BonferroniSecondOrder

section CriticalBandUniform

set_option maxHeartbeats 800000 in
/-- Uniform intermediate-band estimate (`paper/critical.tex`, Lemma 2.1, `\eqref{eq:single}`
    and uniform band claim):
    for fixed `h > 0` and `q > 0`, there is `C > 0` independent of `γ, η, L₀, r₀` such that
    for every `0 < γ < h` and `η > 0`, there exist `L₀ > 0` and `r₀ ∈ (0, 1)` so that
    for all sufficiently large `x` and all `n` with `L₀ * x ≤ n ≤ r₀ * T(x)`,
      `(1 - η) * n * F(k * (h + γ) * x) ≤ P_n(h)`
    and
      `P_n(h) ≤ n * F(k * (h - γ) * x) + η * n * F(x) + C * (n / T(x)) ^ q`. -/
theorem critical_band_uniform {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α h q : ℝ}
    (hk : 0 < k) (hα : 1 < α) (hh : 0 < h) (hq : 0 < q)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ γ, 0 < γ → γ < h → ∀ η > 0,
      ∃ L₀ > 0, ∃ r₀ > 0, r₀ < 1 ∧ ∀ᶠ x in atTop,
        ∀ n : ℕ, L₀ * x ≤ (n : ℝ) → (n : ℝ) ≤ r₀ * critTime μ A B α k x →
          (1 - η) * (n : ℝ) * tail μ (B 0) ((k : ℝ) * (h + γ) * x) ≤ critProb μ k n A B h x ∧
          critProb μ k n A B h x ≤
            (n : ℝ) * tail μ (B 0) ((k : ℝ) * (h - γ) * x) +
            η * (n : ℝ) * tail μ (B 0) x +
            C * ((n : ℝ) / critTime μ A B α k x) ^ q := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  obtain ⟨ξ₀, hξ₀_pos, hξ₀_lt1, C, hC, hev_sm⟩ := small_service_power_bound hk hα hh hq hQ hF hlight
  obtain ⟨_, _, hev_V⟩ := truncated_net_sq_le hk hα hQ hF hlight
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 := ae_iff.mp hAB_nn
  refine ⟨C, hC, ?_⟩
  intro γ hγ hγh η hη
  set z_hi : ℝ := (k : ℝ) * (h - γ)
  set z_lo : ℝ := (k : ℝ) * (h + γ)
  have hz_hi : 0 < z_hi := mul_pos hk_pos (by linarith)
  have hz_lo : 0 < z_lo := mul_pos hk_pos (by linarith)
  set ξ : ℝ := min ξ₀ (z_hi / 2)
  have hξ_pos : 0 < ξ := lt_min hξ₀_pos (by positivity)
  have hξ_le_ξ₀ : ξ ≤ ξ₀ := min_le_left _ _
  set C_hi : ℝ := z_hi + 1
  set C_lo : ℝ := z_lo + 1
  obtain ⟨δ_hi, hδ_hi, hdet_hi⟩ := det_replacement_test hk hz_hi (show z_hi < C_hi by linarith) (show 0 < γ / 2 by positivity)
  obtain ⟨δ_lo, hδ_lo, hdet_lo⟩ := det_replacement_test hk hz_lo (show z_lo < C_lo by linarith) (show 0 < γ / 2 by positivity)
  set M_ξ : ℝ := ξ ^ (-α) + 1
  set M_lo : ℝ := z_lo ^ (-α) + 1
  have hM_ξ_pos : 0 < M_ξ := by positivity
  have hM_lo_pos : 0 < M_lo := by positivity
  set ε_hi : ℝ := η / (2 * M_ξ)
  set ε_lo : ℝ := η / 4
  have hε_hi_pos : 0 < ε_hi := by positivity
  have hε_lo_pos : 0 < ε_lo := by positivity
  obtain ⟨r_hi, hr_hi_pos, hr_hi_lt1, hev_good_hi⟩ :=
    repGoodSet_compl_small hk hα (show 0 < C_hi by positivity) hδ_hi hε_hi_pos hQ hF hlight
  obtain ⟨r_lo, hr_lo_pos, hr_lo_lt1, hev_good_lo⟩ :=
    repGoodSet_compl_small hk hα (show 0 < C_lo by positivity) hδ_lo hε_lo_pos hQ hF hlight
  -- Choose L₀ large enough and r₀ small enough
  set L₀ : ℝ := max (max 4 (4 * (C_hi + 2) * M_ξ / η)) (4 * (C_lo + 3) / η)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 4) ((le_max_left _ _).trans (le_max_left _ _))
  set r₀ : ℝ := min (min r_hi r_lo) (η / (8 * M_lo))
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr_hi_pos hr_lo_pos) (by positivity)
  have hr₀_lt1 : r₀ < 1 := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) hr_hi_lt1
  have hrat_ξ : ∀ᶠ x in atTop, tail μ (B 0) (ξ * x) ≤ M_ξ * tail μ (B 0) x := by
    have h1 := (regularServiceTail_ratio hF hξ_pos).eventually (gt_mem_nhds (lt_add_one (ξ ^ (-α))))
    filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
    exact ((div_lt_iff₀ hFx).mp hx).le
  have hrat_lo : ∀ᶠ x in atTop, tail μ (B 0) (z_lo * x) ≤ M_lo * tail μ (B 0) x := by
    have h1 := (regularServiceTail_ratio hF hz_lo).eventually (gt_mem_nhds (lt_add_one (z_lo ^ (-α))))
    filter_upwards [h1, regularServiceTail_pos hF] with x hx hFx
    exact ((div_lt_iff₀ hFx).mp hx).le
  refine ⟨L₀, hL₀_pos, r₀, hr₀_pos, hr₀_lt1, ?_⟩
  filter_upwards [hev_sm, hev_V, hev_good_hi, hev_good_lo, hrat_ξ, hrat_lo,
    eventually_ge_atTop (1 : ℝ), regularServiceTail_pos hF]
    with x hsm ⟨hT_pos, hTF, _⟩ hgood_hi hgood_lo hFξ hFlo hx1 hFx n hn_lo hn_hi
  have hx_pos : 0 < x := lt_of_lt_of_le one_pos hx1
  have hL₀_ge4 : 4 ≤ L₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hn_ge4 : (4 : ℝ) ≤ (n : ℝ) := by nlinarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith
    exact_mod_cast this
  set T_x : ℝ := critTime μ A B α k x
  have hnT_le : (n : ℝ) ≤ T_x := hn_hi.trans (by nlinarith [hr₀_lt1])
  have hn_r_hi : (n : ℝ) ≤ r_hi * T_x :=
    hn_hi.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hT_pos.le)
  have hn_r_lo : (n : ℝ) ≤ r_lo * T_x :=
    hn_hi.trans (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hT_pos.le)
  set N : ℕ := n - 1
  have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hN_eq : (N : ℝ) = (n : ℝ) - 1 := by
    have : N + 1 = n := Nat.sub_add_cancel hn1
    have hcast : (N : ℝ) + 1 = (n : ℝ) := by exact_mod_cast this
    linarith
  set m_hi : ℕ := ⌊C_hi * x⌋₊
  set m_lo : ℕ := ⌊C_lo * x⌋₊
  constructor
  · -- LOWER BOUND: (1 - η) * n * F(z_lo * x) ≤ critProb μ k n A B h x
    by_cases hη1 : 1 ≤ η
    · have hnonpos : (1 - η) * (n : ℝ) * tail μ (B 0) (z_lo * x) ≤ 0 := by
        have h1 : 1 - η ≤ 0 := by linarith
        have h2 : 0 ≤ (n : ℝ) * tail μ (B 0) (z_lo * x) :=
          mul_nonneg (Nat.cast_nonneg n) (tail_nonneg _ _ _)
        nlinarith
      exact hnonpos.trans measureReal_nonneg
    · push Not at hη1
      set N_el : ℕ := N - (m_lo + 1)
      have hm_lo_le : (m_lo : ℝ) ≤ C_lo * x := Nat.floor_le (by positivity)
      have hN_el_ge : (1 - η / 4) * (n : ℝ) ≤ (N_el : ℝ) := by
        have hL_bd : 4 * (C_lo + 3) / η ≤ L₀ := le_max_right _ _
        have h1 : (C_lo + 3) * x ≤ (η / 4) * (n : ℝ) := by
          have h2 : (4 * (C_lo + 3) / η) * x ≤ L₀ * x := mul_le_mul_of_nonneg_right hL_bd hx_pos.le
          have h3 : (4 * (C_lo + 3) / η) * x ≤ (n : ℝ) := h2.trans hn_lo
          have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ η / 4)
          have h5 : (η / 4) * ((4 * (C_lo + 3) / η) * x) = (C_lo + 3) * x := by field_simp
          linarith
        have hsub_le : (m_lo + 1 : ℕ) ≤ N := by
          have : (m_lo : ℝ) + 2 ≤ (n : ℝ) := by nlinarith
          have : (m_lo + 1 : ℝ) ≤ (N : ℝ) := by linarith
          exact_mod_cast this
        have hcast : (N_el : ℝ) = (N : ℝ) - ((m_lo : ℝ) + 1) := by
          have hadd : N_el + (m_lo + 1) = N := Nat.sub_add_cancel hsub_le
          have h1 : (N_el : ℝ) + ((m_lo : ℝ) + 1) = (N : ℝ) := by exact_mod_cast hadd
          linarith
        linarith
      -- Define E_p = {B p > z_lo * x} ∩ repGoodSet ... for p : Fin N_el
      let E : Fin N_el → Set Ω := fun p =>
        {ω | z_lo * x < B (p.1 : ℤ) ω} ∩ repGoodSet k N p.1 m_lo C_lo δ_lo x A B
      have hp_el : ∀ p : Fin N_el, p.1 + 1 + m_lo ≤ N := fun p => by
        have hp := p.2; dsimp only [N_el] at hp; omega
      have hE_meas : ∀ p : Fin N_el, MeasurableSet (E p) := fun p =>
        (measurableSet_lt measurable_const (hQ.measurableB (p.1 : ℤ))).inter
          (repGoodSet_measurable_and_indep (hp_el p) hQ).1
      -- On E p (and a.e. nonnegative inputs), critWait > h * x!
      have hunion_sub : (⋃ p : Fin N_el, E p) ⊆
          {ω | h * x < critWait k N A B ω} ∪ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} := by
        intro ω hω
        by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
        · left
          rcases Set.mem_iUnion.mp hω with ⟨p, hBp_gt, hgood⟩
          have hdet := hdet_lo hx_pos (hp_el p) (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω)
            (fun j => hnn.1 (j : ℤ)) (fun j => hnn.2 (j : ℤ)) hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2
          have hlo_rep : (z_lo / (k : ℝ)) * x - (γ / 2) * x ≤
              (runFrom (fun j => A (j : ℤ) ω)
                (Function.update (fun j => B (j : ℤ) ω) p.1 (z_lo * x))
                (List.replicate k 0) N).headD 0 := by
            linarith [(abs_le.mp hdet).1]
          have hmono : (runFrom (fun j => A (j : ℤ) ω)
                (Function.update (fun j => B (j : ℤ) ω) p.1 (z_lo * x))
                (List.replicate k 0) N).headD 0 ≤ critWait k N A B ω := by
            unfold critWait critVec
            refine headD_le_of_forall₂ (runFrom_mono_B _ _ _ (List.forall₂_same.mpr fun _ _ => le_rfl) N fun j _ => ?_)
            by_cases hjp : j = p.1
            · rw [hjp, Function.update_self]
              have hBp_lt : z_lo * x < B (p.1 : ℤ) ω := hBp_gt
              exact hBp_lt.le
            · simp [hjp]
          have hzk : (z_lo / (k : ℝ)) * x = (h + γ) * x := by dsimp only [z_lo]; field_simp
          show h * x < critWait k N A B ω
          linarith [mul_pos hγ hx_pos]
        · exact Or.inr hnn
      have hprob_ge : μ.real (⋃ p : Fin N_el, E p) ≤ critProb μ k n A B h x := by
        unfold critProb
        have h1 : μ (⋃ p : Fin N_el, E p) ≤ μ {ω | h * x < critWait k N A B ω} := by
          calc μ (⋃ p : Fin N_el, E p)
              ≤ μ ({ω | h * x < critWait k N A B ω} ∪
                  {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}) := measure_mono hunion_sub
            _ ≤ μ {ω | h * x < critWait k N A B ω} +
                μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} := measure_union_le _ _
            _ = μ {ω | h * x < critWait k N A B ω} := by rw [hnull, add_zero]
        exact ENNReal.toReal_mono (measure_ne_top μ _) h1
      have hbonf := measureReal_iUnion_ge_bonferroni (μ := μ) E hE_meas
      -- Lower bound each μ.real (E p) ≥ (1 - ε_lo) * F(z_lo * x)
      have hEp_ge : ∀ p : Fin N_el, (1 - ε_lo) * tail μ (B 0) (z_lo * x) ≤ μ.real (E p) := fun p => by
        have hind := (repGoodSet_measurable_and_indep (C_fl := C_lo) (δ := δ_lo) (x := x) (hp_el p) hQ).2 (z_lo * x)
        have hgood_m := (repGoodSet_measurable_and_indep (C_fl := C_lo) (δ := δ_lo) (x := x) (hp_el p) hQ).1
        have hBp_eq : μ.real {ω | z_lo * x < B (p.1 : ℤ) ω} = tail μ (B 0) (z_lo * x) := by
          unfold tail; rw [measureReal_def]; congr 1
          exact (hQ.identDistribB (p.1 : ℤ)).measure_mem_eq (s := Set.Ioi (z_lo * x)) measurableSet_Ioi
        have hmul : μ.real (E p) = tail μ (B 0) (z_lo * x) * μ.real (repGoodSet k N p.1 m_lo C_lo δ_lo x A B) := by
          dsimp only [E]
          rw [measureReal_def, hind.1, ENNReal.toReal_mul]
          exact congrArg (· * _) hBp_eq
        have hcompl_eq : μ.real (repGoodSet k N p.1 m_lo C_lo δ_lo x A B) =
            1 - μ.real (repGoodSet k N p.1 m_lo C_lo δ_lo x A B)ᶜ := by
          rw [measureReal_compl (μ := μ) hgood_m, probReal_univ]; ring
        have hcompl_le := hgood_lo n hn1 hn_r_lo p.1 (hp_el p)
        rw [hmul, hcompl_eq]
        have h1 : 1 - ε_lo ≤ 1 - μ.real (repGoodSet k N p.1 m_lo C_lo δ_lo x A B)ᶜ := by linarith
        nlinarith [tail_nonneg μ (B 0) (z_lo * x)]
      -- Upper bound each pair μ.real (E p ∩ E q) ≤ F(z_lo * x)^2 for p < q
      have hpair_le : ∀ i j : Fin N_el, i.1 < j.1 →
          μ.real (E i ∩ E j) ≤ (tail μ (B 0) (z_lo * x)) ^ 2 := fun i j hij => by
        have hsub_ij : E i ∩ E j ⊆ {ω | z_lo * x < B (i.1 : ℤ) ω} ∩ {ω | z_lo * x < B (j.1 : ℤ) ω} :=
          fun ω hω => ⟨hω.1.1, hω.2.1⟩
        have hind_ij : IndepFun (B (i.1 : ℤ)) (B (j.1 : ℤ)) μ := by
          have hne : (Sum.inr (i.1 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (j.1 : ℤ) := fun h => by
            have := Sum.inr.inj h; omega
          exact hQ.independent.indepFun hne
        have hprod := hind_ij.measure_inter_preimage_eq_mul (Set.Ioi (z_lo * x))
          (Set.Ioi (z_lo * x)) measurableSet_Ioi measurableSet_Ioi
        have hBi : μ.real {ω | z_lo * x < B (i.1 : ℤ) ω} = tail μ (B 0) (z_lo * x) := by
          unfold tail; rw [measureReal_def]; congr 1
          exact (hQ.identDistribB (i.1 : ℤ)).measure_mem_eq (s := Set.Ioi (z_lo * x)) measurableSet_Ioi
        have hBj : μ.real {ω | z_lo * x < B (j.1 : ℤ) ω} = tail μ (B 0) (z_lo * x) := by
          unfold tail; rw [measureReal_def]; congr 1
          exact (hQ.identDistribB (j.1 : ℤ)).measure_mem_eq (s := Set.Ioi (z_lo * x)) measurableSet_Ioi
        have h1 : μ.real (E i ∩ E j) ≤
            μ.real ({ω | z_lo * x < B (i.1 : ℤ) ω} ∩ {ω | z_lo * x < B (j.1 : ℤ) ω}) :=
          ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_ij)
        have hprod_real : μ.real ({ω | z_lo * x < B (i.1 : ℤ) ω} ∩ {ω | z_lo * x < B (j.1 : ℤ) ω}) =
            μ.real {ω | z_lo * x < B (i.1 : ℤ) ω} * μ.real {ω | z_lo * x < B (j.1 : ℤ) ω} := by
          have hset : ({ω | z_lo * x < B (i.1 : ℤ) ω} ∩ {ω | z_lo * x < B (j.1 : ℤ) ω}) =
              (B (i.1 : ℤ) ⁻¹' Set.Ioi (z_lo * x) ∩ B (j.1 : ℤ) ⁻¹' Set.Ioi (z_lo * x)) := rfl
          rw [measureReal_def, hset, hprod, ENNReal.toReal_mul]; rfl
        calc μ.real (E i ∩ E j)
            ≤ μ.real ({ω | z_lo * x < B (i.1 : ℤ) ω} ∩ {ω | z_lo * x < B (j.1 : ℤ) ω}) := h1
          _ = μ.real {ω | z_lo * x < B (i.1 : ℤ) ω} * μ.real {ω | z_lo * x < B (j.1 : ℤ) ω} := hprod_real
          _ = (tail μ (B 0) (z_lo * x)) ^ 2 := by rw [hBi, hBj, sq]
      have hsum1 : (N_el : ℝ) * ((1 - ε_lo) * tail μ (B 0) (z_lo * x)) ≤ ∑ i : Fin N_el, μ.real (E i) := by
        calc (N_el : ℝ) * ((1 - ε_lo) * tail μ (B 0) (z_lo * x))
            = ∑ _i : Fin N_el, ((1 - ε_lo) * tail μ (B 0) (z_lo * x)) := by simp
          _ ≤ ∑ i : Fin N_el, μ.real (E i) := Finset.sum_le_sum fun i _ => hEp_ge i
      have hsum2 : (∑ i : Fin N_el, ∑ j : Fin N_el, if i.1 < j.1 then μ.real (E i ∩ E j) else 0) ≤
          (N_el : ℝ) * ((n : ℝ) * (tail μ (B 0) (z_lo * x)) ^ 2) := by
        have hNel_le_n : (N_el : ℝ) ≤ (n : ℝ) := by
          have : N_el ≤ n := by dsimp only [N_el, N]; omega
          exact_mod_cast this
        calc (∑ i : Fin N_el, ∑ j : Fin N_el, if i.1 < j.1 then μ.real (E i ∩ E j) else 0)
            ≤ ∑ _i : Fin N_el, ∑ _j : Fin N_el, (tail μ (B 0) (z_lo * x)) ^ 2 := by
              refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
              split_ifs with hlt
              · exact hpair_le i j hlt
              · exact sq_nonneg _
          _ = (N_el : ℝ) * ((N_el : ℝ) * (tail μ (B 0) (z_lo * x)) ^ 2) := by simp
          _ ≤ (N_el : ℝ) * ((n : ℝ) * (tail μ (B 0) (z_lo * x)) ^ 2) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNel_le_n (sq_nonneg _)) (Nat.cast_nonneg _)
      have hnFlo_le : (n : ℝ) * tail μ (B 0) (z_lo * x) ≤ η / 4 := by
        have hr_bd : r₀ ≤ η / (8 * M_lo) := min_le_right _ _
        have h1 : (n : ℝ) * tail μ (B 0) x ≤ 2 * r₀ := by
          calc (n : ℝ) * tail μ (B 0) x ≤ (r₀ * T_x) * tail μ (B 0) x :=
                mul_le_mul_of_nonneg_right hn_hi hFx.le
            _ = r₀ * (T_x * tail μ (B 0) x) := by ring
            _ ≤ r₀ * 2 := mul_le_mul_of_nonneg_left hTF hr₀_pos.le
            _ = 2 * r₀ := by ring
        calc (n : ℝ) * tail μ (B 0) (z_lo * x)
            ≤ (n : ℝ) * (M_lo * tail μ (B 0) x) := mul_le_mul_of_nonneg_left hFlo (Nat.cast_nonneg n)
          _ = M_lo * ((n : ℝ) * tail μ (B 0) x) := by ring
          _ ≤ M_lo * (2 * r₀) := mul_le_mul_of_nonneg_left h1 hM_lo_pos.le
          _ ≤ M_lo * (2 * (η / (8 * M_lo))) := mul_le_mul_of_nonneg_left (by linarith) hM_lo_pos.le
          _ = η / 4 := by field_simp; ring
      have hcomb : (1 - η) * (n : ℝ) * tail μ (B 0) (z_lo * x) ≤
          (N_el : ℝ) * ((1 - ε_lo) * tail μ (B 0) (z_lo * x)) -
          (N_el : ℝ) * ((n : ℝ) * (tail μ (B 0) (z_lo * x)) ^ 2) := by
        have hF_nn : 0 ≤ tail μ (B 0) (z_lo * x) := tail_nonneg _ _ _
        have h1 : (N_el : ℝ) * ((1 - ε_lo) * tail μ (B 0) (z_lo * x)) -
            (N_el : ℝ) * ((n : ℝ) * (tail μ (B 0) (z_lo * x)) ^ 2) =
            (N_el : ℝ) * tail μ (B 0) (z_lo * x) * (1 - ε_lo - (n : ℝ) * tail μ (B 0) (z_lo * x)) := by ring
        rw [h1]
        have hfac : 1 - η / 2 ≤ 1 - ε_lo - (n : ℝ) * tail μ (B 0) (z_lo * x) := by
          dsimp only [ε_lo]; linarith
        have h2 : 1 - η ≤ (1 - η / 4) * (1 - η / 2) := by
          have hdiff : (1 - η / 4) * (1 - η / 2) - (1 - η) = η / 4 + η ^ 2 / 8 := by ring
          have hsq : 0 ≤ η ^ 2 := sq_nonneg η
          linarith
        have h3 : (1 - η / 4) * (n : ℝ) * tail μ (B 0) (z_lo * x) ≤ (N_el : ℝ) * tail μ (B 0) (z_lo * x) :=
          mul_le_mul_of_nonneg_right hN_el_ge hF_nn
        have h4 : 0 ≤ (1 - η / 2) := by linarith
        calc (1 - η) * (n : ℝ) * tail μ (B 0) (z_lo * x)
            ≤ ((1 - η / 4) * (1 - η / 2)) * (n : ℝ) * tail μ (B 0) (z_lo * x) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg n)) hF_nn
          _ = ((1 - η / 4) * (n : ℝ) * tail μ (B 0) (z_lo * x)) * (1 - η / 2) := by ring
          _ ≤ ((N_el : ℝ) * tail μ (B 0) (z_lo * x)) * (1 - η / 2) := mul_le_mul_of_nonneg_right h3 h4
          _ ≤ ((N_el : ℝ) * tail μ (B 0) (z_lo * x)) * (1 - ε_lo - (n : ℝ) * tail μ (B 0) (z_lo * x)) :=
              mul_le_mul_of_nonneg_left hfac (mul_nonneg (Nat.cast_nonneg _) hF_nn)
      linarith
  · -- UPPER BOUND: critProb ≤ n * F(z_hi * x) + η * n * F(x) + C * (n / T(x)) ^ q
    unfold critProb
    let E_sm : Set Ω := {ω | h * x < critWait k N A B ω} ∩ {ω | ∀ j < N, B (j : ℤ) ω ≤ ξ * x}
    let E_big : Set Ω := ⋃ j : Fin N, {ω | z_hi * x < B (j.1 : ℤ) ω}
    let E_late : Set Ω := ⋃ j ∈ Finset.Ico (N - (m_hi + 1)) N, {ω | ξ * x < B (j : ℤ) ω}
    let E_rep : Set Ω := ⋃ p : Fin (N - (m_hi + 1)),
      ({ω | ξ * x < B (p.1 : ℤ) ω} ∩ (repGoodSet k N p.1 m_hi C_hi δ_hi x A B)ᶜ)
    have hcov : {ω | h * x < critWait k N A B ω} ⊆
        E_sm ∪ (E_big ∪ (E_late ∪ (E_rep ∪ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}))) := by
      intro ω hω
      by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
      · by_cases hall : ∀ j < N, B (j : ℤ) ω ≤ ξ * x
        · exact Or.inl ⟨hω, hall⟩
        · push Not at hall
          rcases hall with ⟨p, hpN, hBp_gt⟩
          by_cases hbig : z_hi * x < B (p : ℤ) ω
          · exact Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨p, hpN⟩, hbig⟩))
          · push Not at hbig
            by_cases helig : p < N - (m_hi + 1)
            · right; right; right; left
              refine Set.mem_iUnion.mpr ⟨⟨p, helig⟩, hBp_gt, ?_⟩
              intro hgood
              have hp_le : p + 1 + m_hi ≤ N := by omega
              have hdet := hdet_hi hx_pos hp_le (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω)
                (fun j => hnn.1 (j : ℤ)) (fun j => hnn.2 (j : ℤ)) hgood.1 hgood.2.1 hgood.2.2.1 hgood.2.2.2
              have hhi_rep : (runFrom (fun j => A (j : ℤ) ω)
                    (Function.update (fun j => B (j : ℤ) ω) p (z_hi * x))
                    (List.replicate k 0) N).headD 0 ≤ (z_hi / (k : ℝ)) * x + (γ / 2) * x := by
                linarith [(abs_le.mp hdet).2]
              have hmono : critWait k N A B ω ≤
                  (runFrom (fun j => A (j : ℤ) ω)
                    (Function.update (fun j => B (j : ℤ) ω) p (z_hi * x))
                    (List.replicate k 0) N).headD 0 := by
                unfold critWait critVec
                refine headD_le_of_forall₂ (runFrom_mono_B _ _ _ (List.forall₂_same.mpr fun _ _ => le_rfl) N fun j _ => ?_)
                by_cases hjp : j = p
                · rw [hjp, Function.update_self]; exact hbig
                · simp [hjp]
              have hzk : (z_hi / (k : ℝ)) * x = (h - γ) * x := by dsimp only [z_hi]; field_simp
              have hω' : h * x < critWait k N A B ω := hω
              linarith [mul_pos hγ hx_pos]
            · right; right; left
              exact Set.mem_biUnion (Finset.mem_Ico.mpr ⟨by omega, hpN⟩) hBp_gt
      · exact Or.inr (Or.inr (Or.inr (Or.inr hnn)))
    -- Bound each of the 4 pieces
    have hsm_bd : μ.real E_sm ≤ C * ((n : ℝ) / T_x) ^ q :=
      hsm ξ hξ_pos hξ_le_ξ₀ n hn1 hnT_le
    have hbig_bd : μ.real E_big ≤ (n : ℝ) * tail μ (B 0) (z_hi * x) := by
      have h1 : μ E_big ≤ ∑ j : Fin N, μ {ω | z_hi * x < B (j.1 : ℤ) ω} := measure_iUnion_fintype_le _ _
      have h2 : ∀ j : Fin N, μ {ω | z_hi * x < B (j.1 : ℤ) ω} = ENNReal.ofReal (tail μ (B 0) (z_hi * x)) := fun j => by
        have hsame := (hQ.identDistribB (j.1 : ℤ)).measure_mem_eq (s := Set.Ioi (z_hi * x)) measurableSet_Ioi
        change μ (B (j.1 : ℤ) ⁻¹' Set.Ioi (z_hi * x)) = _
        rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) ENNReal.ofReal_ne_top) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tail_nonneg _ _ _)] at hto
      exact hto.trans (mul_le_mul_of_nonneg_right hNn (tail_nonneg _ _ _))
    have hlate_bd : μ.real E_late ≤ (η / 2) * (n : ℝ) * tail μ (B 0) x := by
      have h1 : μ E_late ≤ ∑ j ∈ Finset.Ico (N - (m_hi + 1)) N, μ {ω | ξ * x < B (j : ℤ) ω} :=
        measure_biUnion_finset_le _ _
      have h2 : ∀ j ∈ Finset.Ico (N - (m_hi + 1)) N,
          μ {ω | ξ * x < B (j : ℤ) ω} = ENNReal.ofReal (tail μ (B 0) (ξ * x)) := fun j _ => by
        have hsame := (hQ.identDistribB (j : ℤ)).measure_mem_eq (s := Set.Ioi (ξ * x)) measurableSet_Ioi
        change μ (B (j : ℤ) ⁻¹' Set.Ioi (ξ * x)) = _
        rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h1
      have hcard : (Finset.Ico (N - (m_hi + 1)) N).card ≤ m_hi + 1 := by
        rw [Nat.card_Ico]; omega
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tail_nonneg _ _ _)] at hto
      have hm_hi_le : (m_hi : ℝ) ≤ C_hi * x := Nat.floor_le (by positivity)
      have hcard_le : ((Finset.Ico (N - (m_hi + 1)) N).card : ℝ) ≤ (C_hi + 2) * x := by
        have h1' : ((Finset.Ico (N - (m_hi + 1)) N).card : ℝ) ≤ (m_hi : ℝ) + 1 := by exact_mod_cast hcard
        linarith
      have hL_bd : 4 * (C_hi + 2) * M_ξ / η ≤ L₀ := (le_max_right _ _).trans (le_max_left _ _)
      have h4 : (C_hi + 2) * x * M_ξ ≤ (η / 2) * (n : ℝ) := by
        have h5 : (4 * (C_hi + 2) * M_ξ / η) * x ≤ (n : ℝ) :=
          (mul_le_mul_of_nonneg_right hL_bd hx_pos.le).trans hn_lo
        have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ η / 4)
        have h7 : (η / 4) * ((4 * (C_hi + 2) * M_ξ / η) * x) = (C_hi + 2) * x * M_ξ := by field_simp
        have h8 : 0 ≤ (η / 4) * (n : ℝ) := by positivity
        linarith
      calc μ.real E_late
          ≤ ((Finset.Ico (N - (m_hi + 1)) N).card : ℝ) * tail μ (B 0) (ξ * x) := hto
        _ ≤ ((C_hi + 2) * x) * (M_ξ * tail μ (B 0) x) :=
            mul_le_mul hcard_le hFξ (tail_nonneg _ _ _) (by positivity)
        _ = ((C_hi + 2) * x * M_ξ) * tail μ (B 0) x := by ring
        _ ≤ ((η / 2) * (n : ℝ)) * tail μ (B 0) x := mul_le_mul_of_nonneg_right h4 hFx.le
        _ = (η / 2) * (n : ℝ) * tail μ (B 0) x := by ring
    have hrep_bd : μ.real E_rep ≤ (η / 2) * (n : ℝ) * tail μ (B 0) x := by
      have h1 : μ E_rep ≤ ∑ p : Fin (N - (m_hi + 1)),
          μ ({ω | ξ * x < B (p.1 : ℤ) ω} ∩ (repGoodSet k N p.1 m_hi C_hi δ_hi x A B)ᶜ) :=
        measure_iUnion_fintype_le _ _
      have h2 : ∀ p : Fin (N - (m_hi + 1)),
          μ ({ω | ξ * x < B (p.1 : ℤ) ω} ∩ (repGoodSet k N p.1 m_hi C_hi δ_hi x A B)ᶜ) ≤
            ENNReal.ofReal (tail μ (B 0) (ξ * x) * ε_hi) := by
        intro p
        have hp_le : p.1 + 1 + m_hi ≤ N := by have := p.2; omega
        have hind := (repGoodSet_measurable_and_indep (C_fl := C_hi) (δ := δ_hi) (x := x) hp_le hQ).2 (ξ * x)
        rw [hind.2]
        have hBp : μ {ω | ξ * x < B (p.1 : ℤ) ω} = ENNReal.ofReal (tail μ (B 0) (ξ * x)) := by
          have hsame := (hQ.identDistribB (p.1 : ℤ)).measure_mem_eq (s := Set.Ioi (ξ * x)) measurableSet_Ioi
          change μ (B (p.1 : ℤ) ⁻¹' Set.Ioi (ξ * x)) = _
          rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
        have hcompl : μ (repGoodSet k N p.1 m_hi C_hi δ_hi x A B)ᶜ ≤ ENNReal.ofReal ε_hi := by
          rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact ENNReal.ofReal_le_ofReal (hgood_hi n hn1 hn_r_hi p.1 hp_le)
        rw [hBp, ENNReal.ofReal_mul (tail_nonneg _ _ _)]
        exact mul_le_mul_of_nonneg_left hcompl bot_le
      have h3 : μ E_rep ≤ ((N - (m_hi + 1) : ℕ) : ℝ≥0∞) * ENNReal.ofReal (tail μ (B 0) (ξ * x) * ε_hi) :=
        h1.trans (by
          calc ∑ p : Fin (N - (m_hi + 1)), _ ≤ ∑ _p : Fin (N - (m_hi + 1)), ENNReal.ofReal (tail μ (B 0) (ξ * x) * ε_hi) :=
                Finset.sum_le_sum fun p _ => h2 p
            _ = _ := by simp)
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h3
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (mul_nonneg (tail_nonneg _ _ _) hε_hi_pos.le)] at hto
      have hsub_le_n : ((N - (m_hi + 1) : ℕ) : ℝ) ≤ (n : ℝ) := by
        have : N - (m_hi + 1) ≤ n := by dsimp only [N]; omega
        exact_mod_cast this
      calc μ.real E_rep
          ≤ ((N - (m_hi + 1) : ℕ) : ℝ) * (tail μ (B 0) (ξ * x) * ε_hi) := hto
        _ ≤ (n : ℝ) * (M_ξ * tail μ (B 0) x * ε_hi) :=
            mul_le_mul hsub_le_n (mul_le_mul_of_nonneg_right hFξ hε_hi_pos.le)
              (mul_nonneg (tail_nonneg _ _ _) hε_hi_pos.le) (Nat.cast_nonneg n)
        _ = (M_ξ * ε_hi) * (n : ℝ) * tail μ (B 0) x := by ring
        _ = (η / 2) * (n : ℝ) * tail μ (B 0) x := by dsimp only [ε_hi]; field_simp
    -- Combine the 4 upper bounds
    have htot : μ.real {ω | h * x < critWait k N A B ω} ≤
        μ.real E_sm + μ.real E_big + μ.real E_late + μ.real E_rep := by
      have h1 : μ {ω | h * x < critWait k N A B ω} ≤ μ E_sm + μ E_big + μ E_late + μ E_rep := by
        calc μ {ω | h * x < critWait k N A B ω}
            ≤ μ (E_sm ∪ (E_big ∪ (E_late ∪ (E_rep ∪
                {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))})))) := measure_mono hcov
          _ ≤ μ E_sm + μ (E_big ∪ (E_late ∪ (E_rep ∪ _))) := measure_union_le _ _
          _ ≤ μ E_sm + (μ E_big + μ (E_late ∪ (E_rep ∪ _))) := add_le_add le_rfl (measure_union_le _ _)
          _ ≤ μ E_sm + (μ E_big + (μ E_late + μ (E_rep ∪ _))) :=
              add_le_add le_rfl (add_le_add le_rfl (measure_union_le _ _))
          _ ≤ μ E_sm + (μ E_big + (μ E_late + (μ E_rep + μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}))) :=
              add_le_add le_rfl (add_le_add le_rfl (add_le_add le_rfl (measure_union_le _ _)))
          _ = μ E_sm + μ E_big + μ E_late + μ E_rep := by rw [hnull, add_zero]; ac_rfl
      have hne : μ E_sm + μ E_big + μ E_late + μ E_rep ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
          ⟨measure_ne_top μ _, measure_ne_top μ _⟩, measure_ne_top μ _⟩, measure_ne_top μ _⟩
      have hto := ENNReal.toReal_mono hne h1
      rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
            ⟨measure_ne_top μ _, measure_ne_top μ _⟩, measure_ne_top μ _⟩) (measure_ne_top μ _),
          ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) (measure_ne_top μ _),
          ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto
      exact hto
    linarith

end CriticalBandUniform

#print axioms det_replacement_test
#print axioms kolmogorov_maximal_ineq
#print axioms service_excess_mean_le
#print axioms truncated_net_abs_mean_le
#print axioms repGoodSet_compl_small
#print axioms critical_band_uniform

end

end FossHalfLoad

