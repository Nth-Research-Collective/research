import LongAgesLower

/-!
# Long Blockages: Upper Bound and Undersized Service (`paper/long-ages.tex`, Subsection 3.3)

Proves:
1. Deterministic rank-deletion + nonexpansion upper bound (`det_upper_case1`) for the
   `i_1 > K n` and all-sized `B(-i_j) > (1 - ε) i_j` cases.
2. Deterministic server-tracking (`vecStep`/`vecRun`) and stable-envelope upper bound
   (`det_upper_case2`) for the undersized-pin case `i_1 ≤ K n` with some `B(-i_{j₀}) ≤ (1 - ε) i_{j₀}`.
3. Conditional probability bounds (`prob_upper_case1`, `prob_upper_case2`) via finite-horizon
   monotone convergence and disjoint-coordinate `iIndepFun`.
4. Unified band upper bound (`long_ages_upper_band`) for any age predicate `P` with
   `∀ n, P n → L * x < n`, plus `\eqref{eq:long-upper}` (`long_ages_upper`).
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section DeterministicUpperCase1

private lemma headD_le_of_forall₂_le {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w) :
    v.headD 0 ≤ w.headD 0 := by
  cases h with
  | nil => exact le_rfl
  | cons hle _ => exact hle

private lemma headD_sub_le_of_forall₂_abs {v w : List ℝ} {e : ℝ} (he : 0 ≤ e)
    (h : List.Forall₂ (fun x y => |x - y| ≤ e) v w) :
    v.headD 0 ≤ w.headD 0 + e := by
  cases h with
  | nil => linarith
  | cons habs _ =>
    simp only [List.headD_cons]
    linarith [(abs_le.mp habs).2]

private lemma forall₂_le_trans {a b c : List ℝ}
    (h1 : List.Forall₂ (· ≤ ·) a b) (h2 : List.Forall₂ (· ≤ ·) b c) :
    List.Forall₂ (· ≤ ·) a c := by
  induction h1 generalizing c with
  | nil => cases h2; exact .nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc htail => exact .cons (hab.trans hbc) (ih htail)

private lemma sum_le_sum_of_forall₂ {v w : List ℝ} (h : List.Forall₂ (· ≤ ·) v w) :
    v.sum ≤ w.sum := by
  induction h with
  | nil => exact le_rfl
  | cons h1 _ ih => simp only [List.sum_cons]; linarith

private lemma forall₂_abs_replicate_zero (r : ℕ) {e : ℝ} (he : 0 ≤ e) :
    List.Forall₂ (fun x y => |x - y| ≤ e) (List.replicate r e) (List.replicate r 0) := by
  induction r with
  | zero => exact .nil
  | succ n ih => exact .cons (by simp [abs_of_nonneg he]) ih

/-- Nonexpansion of `runFrom` with respect to uniform coordinate error `e ≥ 0`. -/
lemma runFrom_abs_bound (A B : ℕ → ℝ) (e : ℝ) (he : 0 ≤ e) {v w : List ℝ}
    (h : List.Forall₂ (fun x y => |x - y| ≤ e) v w) (n : ℕ) :
    List.Forall₂ (fun x y => |x - y| ≤ e) (runFrom A B v n) (runFrom A B w n) := by
  induction n with
  | zero => exact h
  | succ k ih => exact queueStep_abs_bound (B k) (A k) e he ih

/-- Ordinary-step comparison for the smallest `r` coordinates: if `w.take r ≤ u`, then
    `(runFrom A B w n).take r ≤ runFrom A B u n` at every step `n`. -/
lemma take_runFrom_le_ordinary (A B : ℕ → ℝ) {r : ℕ} {w u : List ℝ}
    (hw : w.Pairwise (· ≤ ·)) (hr : 0 < r) (hrw : r ≤ w.length) (hu_len : u.length = r)
    (hB : ∀ i, 0 ≤ B i) (h0 : List.Forall₂ (· ≤ ·) (w.take r) u) (n : ℕ) :
    List.Forall₂ (· ≤ ·) ((runFrom A B w n).take r) (runFrom A B u n) := by
  induction n with
  | zero => exact h0
  | succ k ih =>
    have hwk_s : (runFrom A B w k).Pairwise (· ≤ ·) := runFrom_sorted A B w hw k
    have hwk_l : (runFrom A B w k).length = w.length := runFrom_length A B w k
    have huk_l : (runFrom A B u k).length = r := (runFrom_length A B u k).trans hu_len
    have htr := tracked_queueStep_ordinary (r := r) (v := r) hwk_s hr le_rfl (by omega) huk_l (hB k) (A k)
      (by simpa only [tracked, Nat.sub_self, List.drop_zero] using ih)
    change List.Forall₂ (· ≤ ·) ((queueStep (B k) (A k) (runFrom A B w k)).take r)
      (queueStep (B k) (A k) (runFrom A B u k))
    simpa only [tracked, Nat.sub_self, List.drop_zero] using htr

/-- Splitting `runFrom` at an intermediate time `t₁`. -/
lemma runFrom_add (A B : ℕ → ℝ) (w : List ℝ) (t₁ t₂ : ℕ) :
    runFrom A B w (t₁ + t₂) =
      runFrom (fun j => A (t₁ + j)) (fun j => B (t₁ + j)) (runFrom A B w t₁) t₂ := by
  induction t₂ with
  | zero => rfl
  | succ r ihr =>
    change queueStep (B (t₁ + r)) (A (t₁ + r)) (runFrom A B w (t₁ + r)) =
      queueStep (B (t₁ + r)) (A (t₁ + r))
        (runFrom (fun j => A (t₁ + j)) (fun j => B (t₁ + j)) (runFrom A B w t₁) r)
    rw [ihr]

/-- Every element of a nonnegative list is at most its sum. -/
lemma mem_le_sum_of_nonneg {l : List ℝ} (hnn : ∀ y ∈ l, 0 ≤ y) {y : ℝ} (hy : y ∈ l) :
    y ≤ l.sum := by
  induction l with
  | nil => simp at hy
  | cons a t ih =>
    simp only [List.sum_cons]
    have ht_nn : 0 ≤ t.sum := List.sum_nonneg (fun z hz => hnn z (by simp [hz]))
    rcases List.mem_cons.mp hy with rfl | ht
    · linarith
    · have ha_nn : 0 ≤ a := hnn a (by simp)
      linarith [ih (fun z hz => hnn z (by simp [hz])) ht]

/-- If every element of `l` is `≤ c` and `l.length = r`, then `List.Forall₂ (· ≤ ·) l (replicate r c)`. -/
lemma forall₂_le_replicate {l : List ℝ} {r : ℕ} {c : ℝ}
    (hlen : l.length = r) (hle : ∀ y ∈ l, y ≤ c) :
    List.Forall₂ (· ≤ ·) l (List.replicate r c) := by
  induction l generalizing r with
  | nil => subst hlen; exact .nil
  | cons a t ih =>
    cases r with
    | zero => simp at hlen
    | succ r' =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      exact .cons (hle a (by simp)) (ih hlen (fun y hy => hle y (by simp [hy])))

/-- `delCount isDel n` equals the cardinality of `{t < n | isDel t = true}`. -/
lemma delCount_eq_card_filter (isDel : ℕ → Bool) (n : ℕ) :
    delCount isDel n = ((Finset.range n).filter (fun t => isDel t = true)).card := by
  induction n with
  | zero => simp [delCount]
  | succ r ihr =>
    rw [delCount_succ, ihr, Finset.range_add_one, Finset.filter_insert]
    cases h : isDel r <;> simp [h]

/-- Deterministic rank-deletion + nonexpansion upper bound (`paper/long-ages.tex`, Subsection 3.3, Case 1):
    For any `N ≥ i₀` (oldest prescribed age), if the `(k + 1)`-server queue before `-n` with the
    `m - 1` older prescribed services zeroed has total work `≤ ε x`, and the `k`-server critical
    queue over `[-n + 1, 0)` has wait `≤ (1 - ε) x`, then `(fromEmpty s N A B).headD 0 ≤ x`. -/
theorem det_upper_case1 {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {x ε : ℝ} (_hε : 0 < ε)
    {n : ℕ} (hn : 1 ≤ n) (v : OrderedAbove (m - 1) n)
    {N : ℕ} (hN : fullAge hm n v ⟨0, hm⟩ ≤ N)
    (A B : ℤ → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hinit : (fromEmpty (k + 1) (N - n) (fun i => A (i - (n : ℤ)))
      (fun i => if (i - (n : ℤ)) ∈ (Finset.univ.image fun j : Fin (m - 1) => -(v.1 j : ℤ))
        then 0 else B (i - (n : ℤ)))).sum ≤ ε * x)
    (hcrit : (fromEmpty k (n - 1) A B).headD 0 ≤ (1 - ε) * x) :
    (fromEmpty (k + m) N A B).headD 0 ≤ x := by
  set s : ℕ := k + m
  have hn_le_N : n ≤ N := (fullAge_ge_n hm n v ⟨0, hm⟩).trans hN
  let S_old : Finset ℤ := Finset.univ.image (fun j : Fin (m - 1) => -(v.1 j : ℤ))
  let Af : ℕ → ℝ := fun t => A ((t : ℤ) - (N : ℤ))
  let Bf : ℕ → ℝ := fun t => B ((t : ℤ) - (N : ℤ))
  let isDel : ℕ → Bool := fun t => decide (((t : ℤ) - (N : ℤ)) ∈ S_old)
  -- Step 1: Run s-server queue from 0 to N - n (time -N to -n), deleting S_old (m - 1 deletions)
  have hdel_card : delCount isDel (N - n) = m - 1 := by
    rw [delCount_eq_card_filter]
    have hflt : (Finset.range (N - n)).filter (fun t => isDel t = true) =
        Finset.univ.image (fun j : Fin (m - 1) => N - v.1 j) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_range, isDel, decide_eq_true_eq,
        Finset.mem_image, Finset.mem_univ, true_and, S_old]
      constructor
      · rintro ⟨ht, j, hj⟩
        have hlt : n < v.1 j := v.2.2 j
        have hle : v.1 j ≤ N := by
          have h1 : fullAge hm n v ⟨j.1, by omega⟩ ≤ fullAge hm n v ⟨0, hm⟩ := by
            by_cases hj0 : j.1 = 0
            · have : (⟨j.1, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hj0; rw [this]
            · exact (fullAge_strictAnti hm n v (show (⟨0, hm⟩ : Fin m) < ⟨j.1, by omega⟩ by
                change 0 < j.1; omega)).le
          have h2 : fullAge hm n v ⟨j.1, by omega⟩ = v.1 j := by simp [fullAge, j.2]
          omega
        exact ⟨j, by omega⟩
      · rintro ⟨j, rfl⟩
        have hlt : n < v.1 j := v.2.2 j
        have hle : v.1 j ≤ N := by
          have h1 : fullAge hm n v ⟨j.1, by omega⟩ ≤ fullAge hm n v ⟨0, hm⟩ := by
            by_cases hj0 : j.1 = 0
            · have : (⟨j.1, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hj0; rw [this]
            · exact (fullAge_strictAnti hm n v (show (⟨0, hm⟩ : Fin m) < ⟨j.1, by omega⟩ by
                change 0 < j.1; omega)).le
          have h2 : fullAge hm n v ⟨j.1, by omega⟩ = v.1 j := by simp [fullAge, j.2]
          omega
        refine ⟨by omega, j, by omega⟩
    rw [hflt, Finset.card_image_of_injective]
    · simp
    · intro j₁ j₂ heq
      dsimp only at heq
      have h1 : v.1 j₁ ≤ N := by
        have ha : fullAge hm n v ⟨j₁.1, by omega⟩ ≤ fullAge hm n v ⟨0, hm⟩ := by
          by_cases hj0 : j₁.1 = 0
          · have : (⟨j₁.1, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hj0; rw [this]
          · exact (fullAge_strictAnti hm n v (show (⟨0, hm⟩ : Fin m) < ⟨j₁.1, by omega⟩ by
              change 0 < j₁.1; omega)).le
        have hb : fullAge hm n v ⟨j₁.1, by omega⟩ = v.1 j₁ := by simp [fullAge, j₁.2]
        omega
      have h2 : v.1 j₂ ≤ N := by
        have ha : fullAge hm n v ⟨j₂.1, by omega⟩ ≤ fullAge hm n v ⟨0, hm⟩ := by
          by_cases hj0 : j₂.1 = 0
          · have : (⟨j₂.1, by omega⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hj0; rw [this]
          · exact (fullAge_strictAnti hm n v (show (⟨0, hm⟩ : Fin m) < ⟨j₂.1, by omega⟩ by
              change 0 < j₂.1; omega)).le
        have hb : fullAge hm n v ⟨j₂.1, by omega⟩ = v.1 j₂ := by simp [fullAge, j₂.2]
        omega
      exact v.2.1.injective (by omega)
  set w_n := runFrom Af Bf (List.replicate s 0) (N - n)
  set u_n := runFrom Af (fun t => if isDel t then 0 else Bf t) (List.replicate (k + 1) 0) (N - n)
  have htr_n : List.Forall₂ (· ≤ ·) (w_n.take (k + 1)) u_n := by
    have h0 : List.Forall₂ (· ≤ ·)
        (tracked (List.replicate (k + 1) (0 : ℝ)).length (List.replicate s (0 : ℝ)).length (List.replicate s 0))
        (List.replicate (k + 1) 0) := by
      simp only [List.length_replicate, tracked]
      have hsub : (List.replicate s (0 : ℝ)).take s = List.replicate s 0 := List.take_of_length_le (by simp)
      rw [hsub, List.drop_replicate, show s - (s - (k + 1)) = k + 1 by dsimp only [s]; omega]
      exact List.forall₂_same.mpr fun _ _ => le_rfl
    have h1 := tracked_runFrom_le Af Bf isDel (List.replicate s 0) (List.replicate (k + 1) 0)
      (List.pairwise_replicate.mpr (Or.inr le_rfl)) (List.pairwise_replicate.mpr (Or.inr le_rfl))
      (by simp) (fun i _ => hB _) h0 (N - n) (by simp [s, hdel_card]; omega)
    simp only [List.length_replicate, hdel_card, show s - (m - 1) = k + 1 by dsimp only [s]; omega,
      tracked, Nat.sub_self, List.drop_zero] at h1
    exact h1
  -- Identify u_n with the fromEmpty expression in hinit
  have hu_n_eq : u_n = fromEmpty (k + 1) (N - n) (fun i => A (i - (n : ℤ)))
      (fun i => if (i - (n : ℤ)) ∈ S_old then 0 else B (i - (n : ℤ))) := by
    rw [fromEmpty_eq_runFrom]
    dsimp only [u_n]
    congr 1
    · funext t; dsimp only [Af]; congr 1; omega
    · funext t; dsimp only [isDel, Bf]
      have hidx : (t : ℤ) - ((N - n : ℕ) : ℤ) - (n : ℤ) = (t : ℤ) - (N : ℤ) := by omega
      rw [hidx]
      by_cases hmem : ((t : ℤ) - (N : ℤ)) ∈ S_old <;> simp [hmem]
  have hu_n_sum : u_n.sum ≤ ε * x := by rw [hu_n_eq]; exact hinit
  have hu_n_nn : ∀ y ∈ u_n, 0 ≤ y := by
    dsimp only [u_n]
    cases N - n with
    | zero => intro y hy; simp [runFrom] at hy; linarith
    | succ r => exact fun y hy => queueStep_nonnegative _ _ _ hy
  -- Step 2: At step N - n (time -n), apply take_queueStep_delete_drop!
  set w_next := queueStep (Bf (N - n)) (Af (N - n)) w_n
  have hw_n_s : w_n.Pairwise (· ≤ ·) :=
    runFrom_sorted Af Bf _ (List.pairwise_replicate.mpr (Or.inr le_rfl)) (N - n)
  have hw_n_len : w_n.length = s := (runFrom_length Af Bf _ _).trans (List.length_replicate)
  have hdrop := take_queueStep_delete_drop hw_n_s (v := k + 1) (by omega) (by rw [hw_n_len]; omega)
    (Bf (N - n)) (Af (N - n)) htr_n
  simp only [Nat.add_sub_cancel] at hdrop
  have htail_le : List.Forall₂ (· ≤ ·) (u_n.tail.map fun y => max 0 (y - Af (N - n)))
      (List.replicate k (ε * x)) := by
    have hulen : u_n.length = k + 1 := (runFrom_length _ _ _ _).trans List.length_replicate
    refine forall₂_le_replicate (by simp [hulen]) fun y hy => ?_
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hz_in : z ∈ u_n := List.mem_of_mem_tail hz
    have hz_le : z ≤ ε * x := (mem_le_sum_of_nonneg hu_n_nn hz_in).trans hu_n_sum
    have hεx_nn : 0 ≤ ε * x := (hu_n_nn z hz_in).trans hz_le
    exact max_le hεx_nn (by linarith [hA ((N - n : ℕ) - (N : ℤ))])
  have hw_next_le : List.Forall₂ (· ≤ ·) (w_next.take k) (List.replicate k (ε * x)) :=
    forall₂_le_trans hdrop htail_le
  -- Step 3: Run remaining n - 1 steps (from N - n + 1 to N) comparing to k servers starting at replicate k (ε x)
  set t₁ : ℕ := N - n + 1
  have ht₁_add : t₁ + (n - 1) = N := by omega
  have hw_next_eq : w_next = runFrom Af Bf (List.replicate s 0) t₁ := rfl
  let Af_suf : ℕ → ℝ := fun j => Af (t₁ + j)
  let Bf_suf : ℕ → ℝ := fun j => Bf (t₁ + j)
  have hstep3 := take_runFrom_le_ordinary Af_suf Bf_suf (r := k)
    (hw := runFrom_sorted Af Bf _ (List.pairwise_replicate.mpr (Or.inr le_rfl)) t₁)
    hk (by rw [runFrom_length, List.length_replicate]; omega) List.length_replicate
    (fun _ => hB _) hw_next_le (n - 1)
  -- Step 4: Nonexpansion from replicate k (ε x) to replicate k 0
  have hεx_nn : 0 ≤ ε * x := by
    have h0 : (0 : ℝ) ≤ u_n.sum := List.sum_nonneg hu_n_nn
    linarith
  have hnonexp := runFrom_abs_bound Af_suf Bf_suf (ε * x) hεx_nn
    (forall₂_abs_replicate_zero k hεx_nn) (n - 1)
  have hhead_1 : (runFrom Af Bf (List.replicate s 0) N).headD 0 ≤
      (runFrom Af_suf Bf_suf (List.replicate k (ε * x)) (n - 1)).headD 0 := by
    rw [← ht₁_add, runFrom_add]
    change (runFrom Af_suf Bf_suf w_next (n - 1)).headD 0 ≤ _
    have htake_head : ((runFrom Af_suf Bf_suf w_next (n - 1)).take k).headD 0 =
        (runFrom Af_suf Bf_suf w_next (n - 1)).headD 0 := by
      cases h : runFrom Af_suf Bf_suf w_next (n - 1) with
      | nil => simp
      | cons a l => cases k with | zero => omega | succ r => simp
    rw [← htake_head]
    exact headD_le_of_forall₂_le hstep3
  have hhead_2 : (runFrom Af_suf Bf_suf (List.replicate k (ε * x)) (n - 1)).headD 0 ≤
      (runFrom Af_suf Bf_suf (List.replicate k 0) (n - 1)).headD 0 + ε * x :=
    headD_sub_le_of_forall₂_abs hεx_nn hnonexp
  have hcrit_eq : runFrom Af_suf Bf_suf (List.replicate k 0) (n - 1) = fromEmpty k (n - 1) A B := by
    rw [fromEmpty_eq_runFrom]
    congr 1
    · funext j; dsimp only [Af_suf, Af]; congr 1; omega
    · funext j; dsimp only [Bf_suf, Bf]; congr 1; omega
  rw [fromEmpty_eq_runFrom]
  rw [hcrit_eq] at hhead_2
  linarith

end DeterministicUpperCase1

section DeterministicUpperCase2

/-- Bounded-horizon version of `EnvelopeGoodEvent` restricted to `a < i ≤ h₀` (depends ONLY on `[-h₀, 0)`). -/
def EnvelopeGoodEventBounded {Ω : Type*} (A B : ℤ → Ω → ℝ) (ρ δ e x : ℝ) (h₀ : ℕ) : Set Ω :=
  {ω |
    (∀ i a : ℕ, a < i → i ≤ h₀ →
      ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)),
        Set.indicator {ω' | B z ω' ≤ δ * (x + ((-z : ℤ) : ℝ))} (B z) ω ≤
          ρ * ((i : ℝ) - a) + e * (x + i)) ∧
    (∀ i a : ℕ, a < i → i ≤ h₀ →
      ((i : ℝ) - a) - e * (x + i) ≤
        ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A z ω)}

lemma envelopeGoodEvent_subset_bounded {Ω : Type*} (A B : ℤ → Ω → ℝ) (ρ δ e x : ℝ) (h₀ : ℕ) :
    EnvelopeGoodEvent A B ρ δ e x ⊆ EnvelopeGoodEventBounded A B ρ δ e x h₀ :=
  fun _ h => ⟨fun i a hai _ => h.1 i a hai, fun i a hai _ => h.2 i a hai⟩

/-- Minimizing server index for a vector `W : Fin s → ℝ` when `0 < s`. -/
def minIdx {s : ℕ} (hs : 0 < s) (W : Fin s → ℝ) : Fin s :=
  Classical.choose (Finset.exists_min_image Finset.univ W ⟨⟨0, hs⟩, Finset.mem_univ _⟩)

lemma minIdx_le {s : ℕ} (hs : 0 < s) (W : Fin s → ℝ) (q : Fin s) :
    W (minIdx hs W) ≤ W q :=
  (Classical.choose_spec (Finset.exists_min_image Finset.univ W ⟨⟨0, hs⟩, Finset.mem_univ _⟩)).2 q
    (Finset.mem_univ q)

/-- Unsorted server-indexed FCFS update step. -/
def vecStep {s : ℕ} (hs : 0 < s) (b a : ℝ) (W : Fin s → ℝ) : Fin s → ℝ :=
  fun q => max 0 ((if q = minIdx hs W then W q + b else W q) - a)

/-- Unsorted server-indexed evolution from initial vector `W₀`. -/
def vecRun {s : ℕ} (hs : 0 < s) (A B : ℕ → ℝ) (W₀ : Fin s → ℝ) : ℕ → (Fin s → ℝ)
  | 0 => W₀
  | n + 1 => vecStep hs (B n) (A n) (vecRun hs A B W₀ n)

private lemma ofFn_update_perm {s : ℕ} (W : Fin s → ℝ) (p : Fin s) (y : ℝ) {ws : List ℝ}
    (h : (List.ofFn W).Perm (W p :: ws)) :
    (List.ofFn (Function.update W p y)).Perm (y :: ws) := by
  rw [← Multiset.coe_eq_coe] at h ⊢
  have hsplit : ∀ (f : Fin s → ℝ),
      (List.ofFn f : Multiset ℝ) = f p ::ₘ ((Finset.univ.erase p).val.map f) := fun f => by
    have h1 : (List.ofFn f : Multiset ℝ) = Finset.univ.val.map f := by
      have : List.ofFn f = (List.finRange s).map f := List.ofFn_eq_map
      rw [this]; rfl
    rw [h1]
    have h2 : (Finset.univ : Finset (Fin s)).val = p ::ₘ (Finset.univ.erase p).val :=
      (Multiset.cons_erase (Finset.mem_univ p)).symm
    rw [h2, Multiset.map_cons]
  rw [hsplit W] at h
  have htail : ((Finset.univ.erase p).val.map W) = (ws : Multiset ℝ) :=
    (Multiset.cons_inj_right (W p)).mp h
  rw [hsplit (Function.update W p y), Function.update_self]
  have hmap_eq : (Finset.univ.erase p).val.map (Function.update W p y) =
      (Finset.univ.erase p).val.map W := by
    refine Multiset.map_congr rfl fun q hq => ?_
    exact Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_def.mpr hq)).1 y W
  rw [hmap_eq, htail]; rfl

lemma vecStep_perm_queueStep {s : ℕ} (hs : 0 < s) (b a : ℝ) (W : Fin s → ℝ) {w : List ℝ}
    (hw : w.Pairwise (· ≤ ·)) (hperm : (List.ofFn W).Perm w) :
    W (minIdx hs W) = w.headD 0 ∧ (List.ofFn (vecStep hs b a W)).Perm (queueStep b a w) := by
  cases w with
  | nil =>
    have := hperm.length_eq; simp at this; omega
  | cons w₀ ws =>
    simp only [List.headD_cons]
    have hwp_mem : W (minIdx hs W) ∈ w₀ :: ws := hperm.mem_iff.mp (List.mem_ofFn.mpr ⟨_, rfl⟩)
    have hw0_mem : w₀ ∈ List.ofFn W := hperm.mem_iff.mpr (by simp)
    obtain ⟨q₀, hq₀⟩ := List.mem_ofFn.mp hw0_mem
    have hle1 : W (minIdx hs W) ≤ w₀ := hq₀ ▸ minIdx_le hs W q₀
    have hle2 : w₀ ≤ W (minIdx hs W) := by
      rcases List.mem_cons.mp hwp_mem with heq | hmem
      · exact heq.ge
      · exact (List.pairwise_cons.mp hw).1 _ hmem
    have heq : W (minIdx hs W) = w₀ := le_antisymm hle1 hle2
    refine ⟨heq, ?_⟩
    rw [← heq] at hperm
    have hupd := ofFn_update_perm W (minIdx hs W) (W (minIdx hs W) + b) hperm
    have hvec_eq : List.ofFn (vecStep hs b a W) =
        (List.ofFn (Function.update W (minIdx hs W) (W (minIdx hs W) + b))).map
          (fun u => max 0 (u - a)) := by
      rw [List.map_ofFn]
      congr 1; funext q
      dsimp only [vecStep, Function.comp_def]
      by_cases hq : q = minIdx hs W
      · subst hq; simp
      · simp [hq]
    rw [hvec_eq, ← heq]
    exact (hupd.map _).trans (List.perm_insertionSort (· ≤ ·) _).symm

lemma vecRun_perm_runFrom {s : ℕ} (hs : 0 < s) (A B : ℕ → ℝ) (W₀ : Fin s → ℝ) {w₀ : List ℝ}
    (hw₀ : w₀.Pairwise (· ≤ ·)) (hperm : (List.ofFn W₀).Perm w₀) (t : ℕ) :
    (List.ofFn (vecRun hs A B W₀ t)).Perm (runFrom A B w₀ t) := by
  induction t with
  | zero => exact hperm
  | succ r ihr =>
    exact (vecStep_perm_queueStep hs (B r) (A r) _ (runFrom_sorted A B w₀ hw₀ r) ihr).2

lemma vecRun_min_eq_headD {s : ℕ} (hs : 0 < s) (A B : ℕ → ℝ) (W₀ : Fin s → ℝ) {w₀ : List ℝ}
    (hw₀ : w₀.Pairwise (· ≤ ·)) (hperm : (List.ofFn W₀).Perm w₀) (t : ℕ) :
    vecRun hs A B W₀ t (minIdx hs (vecRun hs A B W₀ t)) = (runFrom A B w₀ t).headD 0 :=
  (vecStep_perm_queueStep hs (B t) (A t) _ (runFrom_sorted A B w₀ hw₀ t)
    (vecRun_perm_runFrom hs A B W₀ hw₀ hperm t)).1

private lemma vecRun_decay_no_assign {s : ℕ} (hs : 0 < s) (A B : ℕ → ℝ) (W₀ : Fin s → ℝ)
    (hA : ∀ u, 0 ≤ A u) (q : Fin s) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂)
    (hno : ∀ t, t₁ ≤ t → t < t₂ → minIdx hs (vecRun hs A B W₀ t) ≠ q) :
    vecRun hs A B W₀ t₂ q ≤ max 0 (vecRun hs A B W₀ t₁ q - ∑ u ∈ Finset.Ico t₁ t₂, A u) := by
  induction t₂ with
  | zero =>
    have : t₁ = 0 := by omega
    subst this; simp
  | succ r ihr =>
    by_cases he : t₁ = r + 1
    · subst he; simp
    · have hle' : t₁ ≤ r := by omega
      have hprev := ihr hle' (fun t ht1 ht2 => hno t ht1 (by omega))
      have hne_r : q ≠ minIdx hs (vecRun hs A B W₀ r) := (hno r hle' (by omega)).symm
      change max 0 ((if q = minIdx hs (vecRun hs A B W₀ r) then _ else vecRun hs A B W₀ r q) - A r) ≤ _
      rw [if_neg hne_r]
      have hsum_split : ∑ u ∈ Finset.Ico t₁ (r + 1), A u =
          (∑ u ∈ Finset.Ico t₁ r, A u) + A r := by
        rw [Finset.sum_Ico_succ_top hle']
      rw [hsum_split]
      have h1 : vecRun hs A B W₀ r q - A r ≤
          max 0 (vecRun hs A B W₀ t₁ q - ∑ u ∈ Finset.Ico t₁ r, A u) - A r :=
        sub_le_sub_right hprev _
      have h2 : max 0 (max 0 (vecRun hs A B W₀ t₁ q - ∑ u ∈ Finset.Ico t₁ r, A u) - A r) =
          max 0 (vecRun hs A B W₀ t₁ q - ((∑ u ∈ Finset.Ico t₁ r, A u) + A r)) := by
        by_cases hpos : 0 ≤ vecRun hs A B W₀ t₁ q - ∑ u ∈ Finset.Ico t₁ r, A u
        · rw [max_eq_right hpos]; congr 1; ring
        · push Not at hpos
          rw [max_eq_left hpos.le, zero_sub, max_eq_left (neg_nonpos.mpr (hA r)),
            max_eq_left (by linarith [hA r])]
      exact (max_le_max le_rfl h1).trans h2.le

/-- If `w` is sorted and has at least `r` elements `≤ M`, then every element of `w.take r` is `≤ M`. -/
lemma sorted_take_le_of_count_le {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) {r : ℕ} {M : ℝ}
    (hcnt : r ≤ (w.filter (fun y => decide (y ≤ M))).length) :
    ∀ y ∈ w.take r, y ≤ M := by
  induction w generalizing r with
  | nil => intro y hy; simp at hy
  | cons a t ih =>
    cases r with
    | zero => intro y hy; simp at hy
    | succ r' =>
      have ha_le_t : ∀ z ∈ t, a ≤ z := (List.pairwise_cons.mp hw).1
      have ht_pw : t.Pairwise (· ≤ ·) := (List.pairwise_cons.mp hw).2
      have ha_le_M : a ≤ M := by
        by_contra hgt; push Not at hgt
        have hflt_nil : (a :: t).filter (fun y => decide (y ≤ M)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz
          simp only [decide_eq_true_eq, not_le]
          rcases List.mem_cons.mp hz with rfl | hzt
          · exact hgt
          · exact lt_of_lt_of_le hgt (ha_le_t z hzt)
        rw [hflt_nil] at hcnt; simp at hcnt
      intro y hy
      simp only [List.take_succ_cons, List.mem_cons] at hy
      rcases hy with rfl | hyt
      · exact ha_le_M
      · have hcnt' : r' ≤ (t.filter (fun y => decide (y ≤ M))).length := by
          simp only [List.filter_cons, decide_eq_true_eq, if_pos ha_le_M, List.length_cons] at hcnt
          omega
        exact ih ht_pw hcnt' y hyt

/-- Deterministic undersized-pin upper bound (`paper/long-ages.tex`, Subsection 3.3, Case 2):
    Under the good initial, ordinary-service, subinterval gap/service, and final-`h₀` stable-envelope
    events, if `B(-fullAge j₀) ≤ (1 - ε) * fullAge j₀`, then `(fromEmpty (k + m) N A B).headD 0 ≤ x`. -/
theorem det_upper_case2 {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {x ε η c c' δ_e e₀ : ℝ}
    (hx : 0 < x) (hη : 0 < η)
    (_hc_nn : 0 ≤ c) (hc_lt1 : c < 1) (he₀_nn : 0 ≤ e₀)
    (hslope : 0 ≤ c / ((k + 1 : ℕ) : ℝ) + δ_e + e₀)
    (hslope' : c / ((k + 1 : ℕ) : ℝ) + δ_e + e₀ ≤ 1)
    (hstart' : c / (2 * ((k + 1 : ℕ) : ℝ)) ≤ c / ((k + 1 : ℕ) : ℝ) + δ_e)
    (hc' : c / 2 ≤ c')
    (hzero : (((k + 1 : ℕ) : ℝ) - 1) * (c / ((k + 1 : ℕ) : ℝ) + δ_e + e₀) ≤ c')
    (hsmall : c' + (1 + ((k + 1 : ℕ) : ℝ)) * e₀ ≤ c)
    (hdrift : c ≤ ((k + 1 : ℕ) : ℝ) - (k : ℝ))
    {n h₀ : ℕ} (hn : 1 ≤ n) (hh₀_lt : h₀ < n)
    (v : OrderedAbove (m - 1) n) (j₀ : Fin m)
    {N : ℕ} (hN : fullAge hm n v ⟨0, hm⟩ ≤ N)
    (A B : ℤ → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hη_eps : 4 * η * (n : ℝ) + (h₀ : ℝ) ≤ ε * (n : ℝ))
    (hη_start : 4 * η * (n : ℝ) ≤ c / (2 * ((k + 1 : ℕ) : ℝ)) * (x + (h₀ : ℝ)))
    (hunder : B (-(fullAge hm n v j₀ : ℤ)) ≤ (1 - ε) * (fullAge hm n v j₀ : ℝ))
    (hinit : (fromEmpty (k + m) (N - fullAge hm n v ⟨0, hm⟩)
      (fun i => A (i - (fullAge hm n v ⟨0, hm⟩ : ℤ)))
      (fun i => B (i - (fullAge hm n v ⟨0, hm⟩ : ℤ)))).sum ≤ η * (n : ℝ))
    (hord_max : ∀ a : ℤ, -(fullAge hm n v ⟨0, hm⟩ : ℤ) ≤ a → a < 0 →
      (∀ j : Fin m, a ≠ -(fullAge hm n v j : ℤ)) → B a ≤ η * (n : ℝ))
    (hsub_gap : ∀ a b : ℤ, -(fullAge hm n v ⟨0, hm⟩ : ℤ) ≤ a → a ≤ b → b ≤ 0 →
      ((b - a : ℤ) : ℝ) - η * (n : ℝ) ≤ ∑ u ∈ Finset.Ico a b, A u)
    (hsub_serv : ∀ a b : ℤ, -(fullAge hm n v ⟨0, hm⟩ : ℤ) ≤ a → a ≤ b → b ≤ 0 →
      ∑ u ∈ (Finset.Ico a b).filter (fun u => ∀ j : Fin m, u ≠ -(fullAge hm n v j : ℤ)), B u ≤
        (k : ℝ) * ((b - a : ℤ) : ℝ) + η * (n : ℝ))
    (henv_good : (∀ i a : ℕ, a < i → i ≤ h₀ →
        ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), B z ≤ (k : ℝ) * ((i : ℝ) - a) + e₀ * (x + i)) ∧
      (∀ i a : ℕ, a < i → i ≤ h₀ →
        ((i : ℝ) - a) - e₀ * (x + i) ≤ ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A z))
    (henv_B : ∀ l : ℕ, 1 ≤ l → l ≤ h₀ → B (-(l : ℤ)) ≤ δ_e * (x + (l : ℝ))) :
    (fromEmpty (k + m) N A B).headD 0 ≤ x := by
  set s : ℕ := k + m
  have hs : 0 < s := by dsimp only [s]; omega
  set i₀ : ℕ := fullAge hm n v ⟨0, hm⟩
  have hn_le_i₀ : n ≤ i₀ := fullAge_ge_n hm n v ⟨0, hm⟩
  have hage_le_i₀ : ∀ j : Fin m, fullAge hm n v j ≤ i₀ := fun j => by
    by_cases hj : j = ⟨0, hm⟩
    · rw [hj]
    · exact (fullAge_strictAnti hm n v (show (⟨0, hm⟩ : Fin m) < j by
        have hne : 0 ≠ j.1 := fun h => hj (Fin.ext h.symm); change 0 < j.1; omega)).le
  -- Shift to the interval [0, i₀] starting at time -i₀ with initial vector w₀
  set w₀ : List ℝ := fromEmpty s (N - i₀) (fun i => A (i - (i₀ : ℤ))) (fun i => B (i - (i₀ : ℤ)))
  have hw₀_len : w₀.length = s := fromEmpty_length s _ _ _
  have hw₀_sorted : w₀.Pairwise (· ≤ ·) := by
    dsimp only [w₀]; rw [fromEmpty_eq_runFrom]
    exact runFrom_sorted _ _ _ (List.pairwise_replicate.mpr (Or.inr le_rfl)) _
  have hw₀_nn : ∀ y ∈ w₀, 0 ≤ y := by
    dsimp only [w₀]; rw [fromEmpty_eq_runFrom]
    cases N - i₀ with
    | zero => intro y hy; simp [runFrom] at hy; linarith
    | succ r => exact fun y hy => queueStep_nonnegative _ _ _ hy
  have hw₀_le : ∀ y ∈ w₀, y ≤ η * (n : ℝ) := fun y hy =>
    (mem_le_sum_of_nonneg hw₀_nn hy).trans hinit
  let Af : ℕ → ℝ := fun t => A ((t : ℤ) - (i₀ : ℤ))
  let Bf : ℕ → ℝ := fun t => B ((t : ℤ) - (i₀ : ℤ))
  have hfrom_eq : fromEmpty s N A B = runFrom Af Bf w₀ i₀ := by
    rw [fromEmpty_eq_runFrom, show N = (N - i₀) + i₀ by omega, runFrom_add]
    have hw0_run : runFrom (fun j => A ((j : ℤ) - ((N - i₀ + i₀ : ℕ) : ℤ)))
        (fun j => B ((j : ℤ) - ((N - i₀ + i₀ : ℕ) : ℤ))) (List.replicate s 0) (N - i₀) = w₀ := by
      dsimp only [w₀]; rw [fromEmpty_eq_runFrom]
      congr 1 <;> (funext j; congr 1; omega)
    rw [hw0_run]
    congr 1 <;> (funext j; dsimp only [Af, Bf]; congr 1; omega)
  -- Sub-step 2a: For EVERY t ≤ i₀, (runFrom Af Bf w₀ t).headD 0 ≤ 3 * η * n
  let S_pres : Finset ℤ := Finset.univ.image (fun j : Fin m => -(fullAge hm n v j : ℤ))
  let isDel : ℕ → Bool := fun t => decide (((t : ℤ) - (i₀ : ℤ)) ∈ S_pres)
  have hdel_le : ∀ t ≤ i₀, delCount isDel t ≤ m := fun t ht => by
    rw [delCount_eq_card_filter]
    have hsub : (Finset.range t).filter (fun r => isDel r = true) ⊆
        Finset.univ.image (fun j : Fin m => i₀ - fullAge hm n v j) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_range, isDel, decide_eq_true_eq, S_pres,
        Finset.mem_image, Finset.mem_univ, true_and] at hr ⊢
      rcases hr.2 with ⟨j, hj⟩
      have hle := hage_le_i₀ j
      exact ⟨j, by omega⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  have hhead_le_3η : ∀ t ≤ i₀, (runFrom Af Bf w₀ t).headD 0 ≤ 3 * η * (n : ℝ) := fun t ht => by
    let Bf_del : ℕ → ℝ := fun r => if isDel r then 0 else Bf r
    have h0_tr : List.Forall₂ (· ≤ ·)
        (tracked (List.replicate k (η * (n : ℝ))).length w₀.length w₀)
        (List.replicate k (η * (n : ℝ))) := by
      refine forall₂_le_replicate ?_ fun y hy => ?_
      · simp only [List.length_replicate, hw₀_len]
        exact tracked_length (by dsimp only [s]; omega) hw₀_len.ge
      · exact hw₀_le y (List.mem_of_mem_take (List.mem_of_mem_drop hy))
    have h1 := headD_runFrom_le_of_delCount Af Bf isDel w₀ (List.replicate k (η * (n : ℝ)))
      hw₀_sorted (List.pairwise_replicate.mpr (Or.inr le_rfl)) (by simp; omega)
      (fun _ _ => hB _) h0_tr t (by simp [hw₀_len, s]; have := hdel_le t ht; omega)
    have h2 : (runFrom Af Bf_del (List.replicate k (η * (n : ℝ))) t).headD 0 ≤
        (runFrom Af Bf_del (List.replicate k 0) t).headD 0 + η * (n : ℝ) := by
      have habs := runFrom_abs_bound Af Bf_del (η * (n : ℝ)) (by positivity)
        (forall₂_abs_replicate_zero k (by positivity)) t
      exact headD_sub_le_of_forall₂_abs (by positivity) habs
    -- Bound (runFrom Af Bf_del (replicate k 0) t).headD 0 ≤ 2 * η * n via suffix work
    have hBf_del_nn : ∀ r, 0 ≤ Bf_del r := fun r => by
      dsimp only [Bf_del]; split_ifs <;> [exact le_rfl; exact hB _]
    have hBf_del_le : ∀ r < t, Bf_del r ≤ η * (n : ℝ) := fun r hr => by
      dsimp only [Bf_del]
      by_cases hd : isDel r = true
      · rw [if_pos hd]; positivity
      · rw [if_neg hd]
        have hnot : ∀ j : Fin m, (r : ℤ) - (i₀ : ℤ) ≠ -(fullAge hm n v j : ℤ) := by
          intro j heq
          apply hd
          simp only [isDel, decide_eq_true_eq, S_pres, Finset.mem_image, Finset.mem_univ, true_and]
          exact ⟨j, heq.symm⟩
        exact hord_max ((r : ℤ) - (i₀ : ℤ)) (by omega) (by omega) hnot
    have hmaxB : maxService Bf_del t ≤ η * (n : ℝ) := by
      have haux : ∀ r ≤ t, maxService Bf_del r ≤ η * (n : ℝ) := fun r hr => by
        induction r with
        | zero => simp [maxService]; positivity
        | succ q ihq =>
          simp only [maxService]
          exact max_le (ihq (by omega)) (hBf_del_le q (by omega))
      exact haux t le_rfl
    have hmaxSuf : maxSuffix k Af Bf_del t ≤ (1 + (k : ℝ)) * η * (n : ℝ) := by
      unfold maxSuffix
      refine Finset.sup'_le _ _ fun r hr => ?_
      have hrt : r ≤ t := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      unfold suffixSum
      have hgap_r : ((t : ℝ) - (r : ℝ)) - η * (n : ℝ) ≤ ∑ j ∈ Finset.Ico r t, Af j := by
        have hsg := hsub_gap ((r : ℤ) - (i₀ : ℤ)) ((t : ℤ) - (i₀ : ℤ)) (by omega) (by omega) (by omega)
        have hcast : (((t : ℤ) - (i₀ : ℤ) - ((r : ℤ) - (i₀ : ℤ)) : ℤ) : ℝ) = (t : ℝ) - (r : ℝ) := by
          push_cast; ring
        rw [hcast] at hsg
        have hsum_eq : ∑ u ∈ Finset.Ico ((r : ℤ) - (i₀ : ℤ)) ((t : ℤ) - (i₀ : ℤ)), A u =
            ∑ j ∈ Finset.Ico r t, Af j := by
          refine Finset.sum_bij (fun u _ => Int.toNat (u + (i₀ : ℤ))) ?_ ?_ ?_ ?_
          · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
          · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_Ico] at hu₁ hu₂; omega
          · intro j hj; simp only [Finset.mem_Ico] at hj
            exact ⟨(j : ℤ) - (i₀ : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro u hu; simp only [Finset.mem_Ico] at hu
            dsimp only [Af]; congr 1; omega
        rw [← hsum_eq]; exact hsg
      have hserv_r : ∑ j ∈ Finset.Ico r t, Bf_del j ≤ (k : ℝ) * ((t : ℝ) - (r : ℝ)) + η * (n : ℝ) := by
        have hss := hsub_serv ((r : ℤ) - (i₀ : ℤ)) ((t : ℤ) - (i₀ : ℤ)) (by omega) (by omega) (by omega)
        have hcast : (((t : ℤ) - (i₀ : ℤ) - ((r : ℤ) - (i₀ : ℤ)) : ℤ) : ℝ) = (t : ℝ) - (r : ℝ) := by
          push_cast; ring
        rw [hcast] at hss
        have hsum_eq : ∑ j ∈ Finset.Ico r t, Bf_del j =
            ∑ u ∈ (Finset.Ico ((r : ℤ) - (i₀ : ℤ)) ((t : ℤ) - (i₀ : ℤ))).filter
              (fun u => ∀ j : Fin m, u ≠ -(fullAge hm n v j : ℤ)), B u := by
          have h1 : ∑ j ∈ Finset.Ico r t, Bf_del j =
              ∑ j ∈ (Finset.Ico r t).filter (fun j => isDel j = false), Bf j := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ => ?_
            dsimp only [Bf_del]
            cases hd : isDel j <;> simp
          rw [h1]
          refine Finset.sum_bij (fun j _ => (j : ℤ) - (i₀ : ℤ)) ?_ ?_ ?_ ?_
          · intro j hj
            simp only [Finset.mem_filter, Finset.mem_Ico, isDel, decide_eq_false_iff_not, S_pres,
              Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj ⊢
            exact ⟨⟨by omega, by omega⟩, fun l heq => hj.2 l heq.symm⟩
          · intro j₁ _ j₂ _ heq; omega
          · intro u hu
            simp only [Finset.mem_filter, Finset.mem_Ico] at hu
            refine ⟨Int.toNat (u + (i₀ : ℤ)), ?_, by omega⟩
            simp only [Finset.mem_filter, Finset.mem_Ico, isDel, decide_eq_false_iff_not, S_pres,
              Finset.mem_image, Finset.mem_univ, true_and, not_exists]
            refine ⟨⟨by omega, by omega⟩, fun l heq => hu.2 l ?_⟩
            have hcast_u : ((Int.toNat (u + (i₀ : ℤ)) : ℕ) : ℤ) - (i₀ : ℤ) = u := by omega
            rw [hcast_u] at heq; exact heq.symm
          · intro j _; rfl
        rw [hsum_eq]; exact hss
      have hlin : ∑ j ∈ Finset.Ico r t, (Bf_del j - (k : ℝ) * Af j) =
          (∑ j ∈ Finset.Ico r t, Bf_del j) - (k : ℝ) * (∑ j ∈ Finset.Ico r t, Af j) := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hlin]
      have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      nlinarith only [hgap_r, hserv_r, hk_nn]
    have hsum_bd := runFrom_empty_sum_le_maxSuffix_add Af Bf_del k hk (fun _ => hA _) hBf_del_nn t
    have hhead_mul : (k : ℝ) * (runFrom Af Bf_del (List.replicate k 0) t).headD 0 ≤
        (runFrom Af Bf_del (List.replicate k 0) t).sum := by
      have hsorted_u := runFrom_sorted Af Bf_del (List.replicate k (0 : ℝ)) (List.pairwise_replicate.mpr (Or.inr le_rfl)) t
      have hlen_u : (runFrom Af Bf_del (List.replicate k 0) t).length = k :=
        (runFrom_length Af Bf_del _ _).trans List.length_replicate
      have h0 : ∀ y ∈ runFrom Af Bf_del (List.replicate k 0) t,
          (runFrom Af Bf_del (List.replicate k 0) t).headD 0 ≤ y := fun y hy => by
        cases hq : runFrom Af Bf_del (List.replicate k 0) t with
        | nil => rw [hq] at hy; simp at hy
        | cons a l =>
          rw [hq] at hy hsorted_u
          rcases List.mem_cons.mp hy with rfl | hyl
          · exact le_rfl
          · exact (List.pairwise_cons.mp hsorted_u).1 y hyl
      have hsum_ge : ∀ (l : List ℝ) (c : ℝ), (∀ y ∈ l, c ≤ y) → (l.length : ℝ) * c ≤ l.sum := fun l c hc => by
        induction l with
        | nil => simp
        | cons a tl ihtl =>
          simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.sum_cons]
          have := ihtl (fun y hy => hc y (by simp [hy]))
          linarith [hc a (by simp)]
      simpa only [hlen_u] using hsum_ge _ _ h0
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk1_le : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Nat.cast_sub hk
    have h3 : (k : ℝ) * (runFrom Af Bf_del (List.replicate k 0) t).headD 0 ≤ (k : ℝ) * (2 * η * (n : ℝ)) := by
      have h4 : ((k - 1 : ℕ) : ℝ) * maxService Bf_del t ≤ ((k : ℝ) - 1) * (η * (n : ℝ)) := by
        rw [hk1_le]; exact mul_le_mul_of_nonneg_left hmaxB (by linarith)
      nlinarith only [hhead_mul, hsum_bd, hmaxSuf, h4]
    have h4 : (runFrom Af Bf_del (List.replicate k 0) t).headD 0 ≤ 2 * η * (n : ℝ) :=
      le_of_mul_le_mul_left h3 hk_pos
    linarith [h1, h2, h4]
  -- Sub-step 2b: At step t_h = i₀ - h₀, at least k + 1 coordinates of runFrom Af Bf w₀ t_h are ≤ 4 * η * n
  set t_h : ℕ := i₀ - h₀
  have ht_h_le : t_h ≤ i₀ := Nat.sub_le i₀ h₀
  let W₀ : Fin s → ℝ := fun q => w₀.getD q.1 0
  have hW₀_perm : (List.ofFn W₀).Perm w₀ := by
    have heq : List.ofFn W₀ = w₀ := by
      refine List.ext_getElem (by simp [hw₀_len]) fun idx h1 h2 => ?_
      simp [W₀, List.getD_eq_getElem?_getD, h2]
    rw [heq]
  -- Bound every server q with vecRun t_h q > 4 * η * n: its last assignment must be i₀ - fullAge j for j ≠ j₀
  have hbad_server : ∀ q : Fin s, 4 * η * (n : ℝ) < vecRun hs Af Bf W₀ t_h q →
      ∃ j : Fin m, j ≠ j₀ ∧ (i₀ - fullAge hm n v j) < t_h ∧
        minIdx hs (vecRun hs Af Bf W₀ (i₀ - fullAge hm n v j)) = q ∧
        ∀ t, (i₀ - fullAge hm n v j) < t → t < t_h → minIdx hs (vecRun hs Af Bf W₀ t) ≠ q := by
    intro q hq_gt
    by_cases hex : ∃ t < t_h, minIdx hs (vecRun hs Af Bf W₀ t) = q
    · -- Let t* be the largest t < t_h with minIdx (vecRun t) = q
      set S_q : Finset ℕ := (Finset.range t_h).filter (fun t => minIdx hs (vecRun hs Af Bf W₀ t) = q)
      have hSq_ne : S_q.Nonempty := by
        rcases hex with ⟨t, ht, hmin⟩
        exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht, hmin⟩⟩
      set t_last : ℕ := S_q.max' hSq_ne
      have ht_mem := Finset.mem_filter.mp (Finset.max'_mem S_q hSq_ne)
      have ht_lt : t_last < t_h := Finset.mem_range.mp ht_mem.1
      have ht_min : minIdx hs (vecRun hs Af Bf W₀ t_last) = q := ht_mem.2
      have ht_none : ∀ t, t_last < t → t < t_h → minIdx hs (vecRun hs Af Bf W₀ t) ≠ q := by
        intro t ht1 ht2 hmin
        have hmem_t : t ∈ S_q := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hmin⟩
        have hle := Finset.le_max' S_q t hmem_t
        omega
      -- Value at t_last + 1, then decay to t_h
      have hstep_val : vecRun hs Af Bf W₀ (t_last + 1) q =
          max 0 (vecRun hs Af Bf W₀ t_last q + Bf t_last - Af t_last) := by
        change max 0 ((if q = minIdx hs (vecRun hs Af Bf W₀ t_last) then _ else _) - Af t_last) = _
        rw [if_pos ht_min.symm]
      have hdec := vecRun_decay_no_assign hs Af Bf W₀ (fun _ => hA _) q (t₁ := t_last + 1) (t₂ := t_h)
        (by omega) (fun t ht1 ht2 => ht_none t (by omega) ht2)
      have hval_le : vecRun hs Af Bf W₀ t_h q ≤
          max 0 (vecRun hs Af Bf W₀ t_last q + Bf t_last - ∑ u ∈ Finset.Ico t_last t_h, Af u) := by
        rw [hstep_val] at hdec
        have hsum_l : ∑ u ∈ Finset.Ico t_last t_h, Af u = Af t_last + ∑ u ∈ Finset.Ico (t_last + 1) t_h, Af u := by
          rw [Finset.sum_eq_sum_Ico_succ_bot ht_lt]
        rw [hsum_l]
        have hS_nn : 0 ≤ ∑ u ∈ Finset.Ico (t_last + 1) t_h, Af u := Finset.sum_nonneg fun _ _ => hA _
        have hcomb : max 0 (max 0 (vecRun hs Af Bf W₀ t_last q + Bf t_last - Af t_last) -
            ∑ u ∈ Finset.Ico (t_last + 1) t_h, Af u) =
            max 0 (vecRun hs Af Bf W₀ t_last q + Bf t_last - (Af t_last + ∑ u ∈ Finset.Ico (t_last + 1) t_h, Af u)) := by
          by_cases hpos : 0 ≤ vecRun hs Af Bf W₀ t_last q + Bf t_last - Af t_last
          · rw [max_eq_right hpos]; congr 1; ring
          · push Not at hpos
            rw [max_eq_left hpos.le, zero_sub, max_eq_left (neg_nonpos.mpr hS_nn),
              max_eq_left (by linarith)]
        exact hdec.trans hcomb.le
      have hstart_bd : vecRun hs Af Bf W₀ t_last q ≤ 3 * η * (n : ℝ) := by
        rw [← ht_min, vecRun_min_eq_headD hs Af Bf W₀ hw₀_sorted hW₀_perm t_last]
        exact hhead_le_3η t_last (by omega)
      -- Rule out ordinary step t_last!
      have hpres_t : ∃ j : Fin m, t_last = i₀ - fullAge hm n v j := by
        by_contra hord; push Not at hord
        have hnot_pres : ∀ j : Fin m, (t_last : ℤ) - (i₀ : ℤ) ≠ -(fullAge hm n v j : ℤ) := by
          intro j heq; have := hage_le_i₀ j; exact hord j (by omega)
        have hB_le : Bf t_last ≤ η * (n : ℝ) := hord_max _ (by omega) (by omega) hnot_pres
        have hA_nn : 0 ≤ ∑ u ∈ Finset.Ico t_last t_h, Af u := Finset.sum_nonneg fun _ _ => hA _
        have : vecRun hs Af Bf W₀ t_h q ≤ 4 * η * (n : ℝ) :=
          hval_le.trans (max_le (by positivity) (by linarith))
        linarith
      rcases hpres_t with ⟨j, hj⟩
      -- Rule out j = j₀ (undersized pin)!
      have hj_ne : j ≠ j₀ := by
        intro heq; subst heq
        have hB_under : Bf t_last ≤ (1 - ε) * (fullAge hm n v j : ℝ) := by
          have hidx : (t_last : ℤ) - (i₀ : ℤ) = -(fullAge hm n v j : ℤ) := by
            have := hage_le_i₀ j; omega
          dsimp only [Bf]; rw [hidx]; exact hunder
        have hgap_under : ((t_h : ℝ) - (t_last : ℝ)) - η * (n : ℝ) ≤
            ∑ u ∈ Finset.Ico t_last t_h, Af u := by
          have hsg := hsub_gap ((t_last : ℤ) - (i₀ : ℤ)) ((t_h : ℤ) - (i₀ : ℤ))
            (by omega) (by omega) (by omega)
          have hcast : (((t_h : ℤ) - (i₀ : ℤ) - ((t_last : ℤ) - (i₀ : ℤ)) : ℤ) : ℝ) =
              (t_h : ℝ) - (t_last : ℝ) := by push_cast; ring
          rw [hcast] at hsg
          have hsum_eq : ∑ u ∈ Finset.Ico ((t_last : ℤ) - (i₀ : ℤ)) ((t_h : ℤ) - (i₀ : ℤ)), A u =
              ∑ u ∈ Finset.Ico t_last t_h, Af u := by
            refine Finset.sum_bij (fun u _ => Int.toNat (u + (i₀ : ℤ))) ?_ ?_ ?_ ?_
            · intro u hu; simp only [Finset.mem_Ico] at hu ⊢; omega
            · intro u₁ hu₁ u₂ hu₂ heq; simp only [Finset.mem_Ico] at hu₁ hu₂; omega
            · intro r hr; simp only [Finset.mem_Ico] at hr
              exact ⟨(r : ℤ) - (i₀ : ℤ), Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro u hu; simp only [Finset.mem_Ico] at hu; dsimp only [Af]; congr 1; omega
          rw [← hsum_eq]; exact hsg
        have hdiff_eq : (t_h : ℝ) - (t_last : ℝ) = (fullAge hm n v j : ℝ) - (h₀ : ℝ) := by
          have h1 := hage_le_i₀ j
          have h2 : h₀ ≤ fullAge hm n v j := le_trans hh₀_lt.le (fullAge_ge_n hm n v j)
          have h3 : t_h - t_last = fullAge hm n v j - h₀ := by dsimp only [t_h]; omega
          have h4 : (t_h : ℝ) - (t_last : ℝ) = ((t_h - t_last : ℕ) : ℝ) := (Nat.cast_sub ht_lt.le).symm
          have h5 : (fullAge hm n v j : ℝ) - (h₀ : ℝ) = ((fullAge hm n v j - h₀ : ℕ) : ℝ) :=
            (Nat.cast_sub h2).symm
          rw [h4, h5, h3]
        have hage_ge : (n : ℝ) ≤ (fullAge hm n v j : ℝ) := by exact_mod_cast fullAge_ge_n hm n v j
        have hnonpos : vecRun hs Af Bf W₀ t_last q + Bf t_last - ∑ u ∈ Finset.Ico t_last t_h, Af u ≤ 0 := by
          have hε_pos : 0 < ε := by
            have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
            nlinarith only [hη, this, hη_eps, Nat.cast_nonneg (α := ℝ) h₀]
          nlinarith only [hstart_bd, hB_under, hgap_under, hdiff_eq, hage_ge, hη_eps, hε_pos]
        have hle0 : vecRun hs Af Bf W₀ t_h q ≤ 0 := hval_le.trans (max_le le_rfl hnonpos)
        have hpos4 : 0 < 4 * η * (n : ℝ) := by positivity
        linarith
      exact ⟨j, hj_ne, hj ▸ ht_lt, hj ▸ ht_min, fun t ht1 ht2 => ht_none t (hj ▸ ht1) ht2⟩
    · -- Never assigned before t_h: vecRun t_h q ≤ W₀ q ≤ η n ≤ 4 η n
      push Not at hex
      have hdec := vecRun_decay_no_assign hs Af Bf W₀ (fun _ => hA _) q (t₁ := 0) (t₂ := t_h)
        (Nat.zero_le _) (fun t _ ht2 => hex t ht2)
      have hW₀_q : W₀ q ≤ η * (n : ℝ) := by
        dsimp only [W₀]
        have hlt : q.1 < w₀.length := by rw [hw₀_len]; exact q.2
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hw₀_le _ (List.getElem_mem hlt)
      have hS_nn : 0 ≤ ∑ u ∈ Finset.Ico 0 t_h, Af u := Finset.sum_nonneg fun _ _ => hA _
      dsimp only [vecRun] at hdec
      have : vecRun hs Af Bf W₀ t_h q ≤ η * (n : ℝ) :=
        hdec.trans (max_le (by positivity) (by linarith [hW₀_q, hS_nn]))
      have : η * (n : ℝ) < 4 * η * (n : ℝ) := by
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hη, this]
      linarith
  -- Cardinality of bad servers is ≤ m - 1, hence at least k + 1 servers are ≤ 4 * η * n
  set BadQ : Finset (Fin s) := Finset.univ.filter (fun q => 4 * η * (n : ℝ) < vecRun hs Af Bf W₀ t_h q)
  have hBadQ_card : BadQ.card ≤ m - 1 := by
    have hinj : ∃ f : BadQ → {j : Fin m // j ≠ j₀}, Function.Injective f := by
      have hch : ∀ q : BadQ, ∃ j : {j : Fin m // j ≠ j₀},
          minIdx hs (vecRun hs Af Bf W₀ (i₀ - fullAge hm n v j.1)) = q.1 := fun q => by
        obtain ⟨j, hjne, _, hmin, _⟩ := hbad_server q.1 (Finset.mem_filter.mp q.2).2
        exact ⟨⟨j, hjne⟩, hmin⟩
      choose f hf using hch
      refine ⟨f, fun q₁ q₂ heq => Subtype.ext ?_⟩
      have h1 := hf q₁; have h2 := hf q₂
      rw [heq] at h1; exact h1.symm.trans h2
    rcases hinj with ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f hf
    have hcard_rhs : Fintype.card {j : Fin m // j ≠ j₀} = m - 1 := by
      have heq : Fintype.card {j : Fin m // j ≠ j₀} = (Finset.univ.erase j₀).card := by
        rw [Fintype.card_subtype]; congr 1; ext j; simp
      rw [heq, Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    simpa only [Fintype.card_coe, hcard_rhs] using hcard
  have hgood_cnt : k + 1 ≤ ((runFrom Af Bf w₀ t_h).filter (fun y => decide (y ≤ 4 * η * (n : ℝ)))).length := by
    have hperm_h := vecRun_perm_runFrom hs Af Bf W₀ hw₀_sorted hW₀_perm t_h
    have hflt_len := (hperm_h.filter (fun y => decide (y ≤ 4 * η * (n : ℝ)))).length_eq
    rw [← hflt_len]
    have hofFn_flt : ((List.ofFn (vecRun hs Af Bf W₀ t_h)).filter (fun y => decide (y ≤ 4 * η * (n : ℝ)))).length =
        (Finset.univ.filter (fun q : Fin s => vecRun hs Af Bf W₀ t_h q ≤ 4 * η * (n : ℝ))).card := by
      rw [List.ofFn_eq_map, List.filter_map, List.length_map]
      have h1 : ((List.finRange s).filter (fun q => decide (vecRun hs Af Bf W₀ t_h q ≤ 4 * η * (n : ℝ)))).length =
          (Finset.univ.filter (fun q : Fin s => vecRun hs Af Bf W₀ t_h q ≤ 4 * η * (n : ℝ))).card := by
        rw [← Multiset.coe_card]
        rfl
      exact h1
    rw [hofFn_flt]
    have hcomp : (Finset.univ.filter (fun q : Fin s => vecRun hs Af Bf W₀ t_h q ≤ 4 * η * (n : ℝ))).card +
        BadQ.card = s := by
      have hdisj : Disjoint (Finset.univ.filter (fun q : Fin s => vecRun hs Af Bf W₀ t_h q ≤ 4 * η * (n : ℝ))) BadQ := by
        rw [Finset.disjoint_left]; intro q h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2
        linarith
      have hunion : (Finset.univ.filter (fun q : Fin s => vecRun hs Af Bf W₀ t_h q ≤ 4 * η * (n : ℝ))) ∪ BadQ =
          Finset.univ := by
        ext q; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, BadQ]
        exact le_or_gt _ _
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    omega
  have hw_th_take : List.Forall₂ (· ≤ ·) ((runFrom Af Bf w₀ t_h).take (k + 1))
      (List.replicate (k + 1) (4 * η * (n : ℝ))) := by
    have hsorted_h := runFrom_sorted Af Bf w₀ hw₀_sorted t_h
    have hlen_h : (runFrom Af Bf w₀ t_h).length = s := (runFrom_length Af Bf w₀ t_h).trans hw₀_len
    refine forall₂_le_replicate (by simp [List.length_take, hlen_h, s]; omega)
      (sorted_take_le_of_count_le hsorted_h hgood_cnt)
  -- Sub-step 2c: Compare smallest k + 1 coords over final h₀ steps [-h₀, 0) using runFrom_work_envelope!
  let Ah : ℕ → ℝ := fun j => Af (t_h + j)
  let Bh : ℕ → ℝ := fun j => Bf (t_h + j)
  have hstep_final := take_runFrom_le_ordinary Ah Bh (r := k + 1)
    (hw := runFrom_sorted Af Bf w₀ hw₀_sorted t_h) (by omega)
    (by rw [runFrom_length, hw₀_len]; omega) List.length_replicate
    (fun _ => hB _) hw_th_take h₀
  let Th : ℕ → ℝ := fun r => ∑ u ∈ Finset.range r, Ah u
  let Sh : ℕ → ℝ := fun r => ∑ u ∈ Finset.range r, Bh u
  have hAh_eq : ∀ j : ℕ, Ah j = A ((j : ℤ) - (h₀ : ℤ)) := fun j => by
    dsimp only [Ah, Af]; congr 1; omega
  have hBh_eq : ∀ j : ℕ, Bh j = B ((j : ℤ) - (h₀ : ℤ)) := fun j => by
    dsimp only [Bh, Bf]; congr 1; omega
  have henv := runFrom_work_envelope Ah Bh Th Sh (List.replicate (k + 1) (4 * η * (n : ℝ)))
    h₀ (k + 1) x (k : ℝ) c c' δ_e e₀ (by omega) List.length_replicate
    (List.pairwise_replicate.mpr (Or.inr le_rfl))
    (fun y hy => by rw [List.mem_replicate] at hy; rw [hy.2]; positivity)
    (fun _ => hA _) (fun r => Finset.sum_range_succ Ah r) (fun r => Finset.sum_range_succ Bh r)
    hx.le hslope hslope'
    (fun y hy => by rw [List.mem_replicate] at hy; rw [hy.2]; exact hη_start)
    hstart' hc' hzero hsmall hdrift
    (fun j hj => by
      rw [hBh_eq j]
      have hidx : (j : ℤ) - (h₀ : ℤ) = -((h₀ - j : ℕ) : ℤ) := by omega
      have hcast : ((h₀ - j : ℕ) : ℝ) = (h₀ : ℝ) - (j : ℝ) := Nat.cast_sub hj.le
      rw [hidx, ← hcast]
      exact henv_B (h₀ - j) (by omega) (by omega))
    (fun a b hab hbh => by
      by_cases he : a = b
      · subst he
        have ha_le : (a : ℝ) ≤ (h₀ : ℝ) := by exact_mod_cast hbh
        have hnn : 0 ≤ e₀ * (x + ((h₀ : ℝ) - (a : ℝ))) := mul_nonneg he₀_nn (by linarith)
        linarith
      · have hsum : Th b - Th a = ∑ u ∈ Finset.Ico (-((h₀ - a : ℕ) : ℤ)) (-((h₀ - b : ℕ) : ℤ)), A u := by
          have h1 := sum_forward_eq_Ico A h₀ a b hab hbh
          have hA1 : (fun j : ℕ => A ((j : ℤ) - (h₀ : ℤ))) = Ah := funext fun j => (hAh_eq j).symm
          rw [hA1] at h1
          exact h1
        rw [hsum]
        have hg := henv_good.2 (h₀ - a) (h₀ - b) (by omega) (by omega)
        have hc1 : ((h₀ - a : ℕ) : ℝ) - ((h₀ - b : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub (hab.trans hbh), Nat.cast_sub hbh]; ring
        have hc2 : ((h₀ - a : ℕ) : ℝ) = (h₀ : ℝ) - (a : ℝ) := Nat.cast_sub (hab.trans hbh)
        rwa [hc1, hc2] at hg)
    (fun a b hab hbh => by
      by_cases he : a = b
      · subst he
        have ha_le : (a : ℝ) ≤ (h₀ : ℝ) := by exact_mod_cast hbh
        have hnn : 0 ≤ e₀ * (x + ((h₀ : ℝ) - (a : ℝ))) := mul_nonneg he₀_nn (by linarith)
        linarith
      · have hsum : Sh b - Sh a = ∑ u ∈ Finset.Ico (-((h₀ - a : ℕ) : ℤ)) (-((h₀ - b : ℕ) : ℤ)), B u := by
          have h1 := sum_forward_eq_Ico B h₀ a b hab hbh
          have hB1 : (fun j : ℕ => B ((j : ℤ) - (h₀ : ℤ))) = Bh := funext fun j => (hBh_eq j).symm
          rw [hB1] at h1
          exact h1
        rw [hsum]
        have hs' := henv_good.1 (h₀ - a) (h₀ - b) (by omega) (by omega)
        have hc1 : ((h₀ - a : ℕ) : ℝ) - ((h₀ - b : ℕ) : ℝ) = (b : ℝ) - (a : ℝ) := by
          rw [Nat.cast_sub (hab.trans hbh), Nat.cast_sub hbh]; ring
        have hc2 : ((h₀ - a : ℕ) : ℝ) = (h₀ : ℝ) - (a : ℝ) := Nat.cast_sub (hab.trans hbh)
        rwa [hc1, hc2] at hs')
    h₀ le_rfl
  simp only [sub_self, add_zero] at henv
  -- Combine: headD ≤ (k+1)-server headD ≤ (k+1)-server sum ≤ c * x ≤ x!
  have hfinal_eq : runFrom Af Bf w₀ i₀ = runFrom Ah Bh (runFrom Af Bf w₀ t_h) h₀ := by
    rw [show i₀ = t_h + h₀ by dsimp only [t_h]; omega, runFrom_add]
  rw [hfrom_eq, hfinal_eq]
  have hhead_le_v : (runFrom Ah Bh (runFrom Af Bf w₀ t_h) h₀).headD 0 ≤
      (runFrom Ah Bh (List.replicate (k + 1) (4 * η * (n : ℝ))) h₀).headD 0 := by
    have htk : ((runFrom Ah Bh (runFrom Af Bf w₀ t_h) h₀).take (k + 1)).headD 0 =
        (runFrom Ah Bh (runFrom Af Bf w₀ t_h) h₀).headD 0 := by
      cases runFrom Ah Bh (runFrom Af Bf w₀ t_h) h₀ <;> simp
    rw [← htk]
    exact headD_le_of_forall₂_le hstep_final
  have hv_head_le_sum : (runFrom Ah Bh (List.replicate (k + 1) (4 * η * (n : ℝ))) h₀).headD 0 ≤
      (runFrom Ah Bh (List.replicate (k + 1) (4 * η * (n : ℝ))) h₀).sum := by
    have hv_nn : ∀ y ∈ runFrom Ah Bh (List.replicate (k + 1) (4 * η * (n : ℝ))) h₀, 0 ≤ y := by
      cases h₀ with
      | zero => intro y hy; rw [runFrom, List.mem_replicate] at hy; rw [hy.2]; positivity
      | succ r => exact fun y hy => queueStep_nonnegative _ _ _ hy
    cases hq : runFrom Ah Bh (List.replicate (k + 1) (4 * η * (n : ℝ))) h₀ with
    | nil => simp
    | cons a l =>
      rw [hq] at hv_nn
      exact mem_le_sum_of_nonneg hv_nn (by simp)
  have hcx_le : c * x ≤ x := by nlinarith only [hc_lt1, hx]
  linarith [hhead_le_v, hv_head_le_sum, henv, hcx_le]

end DeterministicUpperCase2

section ProbabilisticUpperBounds

/-- Finite-horizon monotone convergence helper: for any measurable event `E_pres` and `i₀ : ℕ`,
    if `μ (E_pres ∩ {x < (fromEmpty s N).headD 0}) ≤ B` for all `N ≥ i₀`, then
    `μ (E_pres ∩ {ofReal x < wait s A B}) ≤ B`. -/
lemma measure_inter_wait_le_of_fromEmpty {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : ℤ → Ω → ℝ} {s i₀ : ℕ} {x : ℝ} (_hx : 0 < x)
    {E_pres : Set Ω} {bound : ℝ≥0∞}
    (hbd : ∀ N ≥ i₀, μ (E_pres ∩ {ω | x < (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0}) ≤ bound) :
    μ (E_pres ∩ {ω | ENNReal.ofReal x < wait s A B ω}) ≤ bound := by
  have hunion : E_pres ∩ {ω | ENNReal.ofReal x < wait s A B ω} ⊆
      ⋃ d : ℕ, (E_pres ∩ {ω | x < (fromEmpty s (i₀ + d) (fun i => A i ω) (fun i => B i ω)).headD 0}) := by
    intro ω ⟨hp, hw⟩
    rw [Set.mem_iUnion]
    change ENNReal.ofReal x < ⨆ N : ℕ, ENNReal.ofReal ((fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0) at hw
    obtain ⟨N, hN⟩ := lt_iSup_iff.mp hw
    have hN_real : x < (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0 := by
      by_contra hle; push Not at hle
      exact not_lt_of_ge (ENNReal.ofReal_le_ofReal hle) hN
    refine ⟨max N i₀ - i₀, hp, ?_⟩
    have hmono := fromEmpty_wait_mono s (fun i => A i ω) (fun i => B i ω)
      (show N ≤ i₀ + (max N i₀ - i₀) by omega)
    exact lt_of_lt_of_le hN_real hmono
  have hmono_set : Monotone (fun d : ℕ =>
      E_pres ∩ {ω | x < (fromEmpty s (i₀ + d) (fun i => A i ω) (fun i => B i ω)).headD 0}) := by
    intro d₁ d₂ hle ω ⟨hp, h1⟩
    exact ⟨hp, lt_of_lt_of_le h1 (fromEmpty_wait_mono s (fun i => A i ω) (fun i => B i ω) (by omega))⟩
  calc μ (E_pres ∩ {ω | ENNReal.ofReal x < wait s A B ω})
      ≤ μ (⋃ d : ℕ, E_pres ∩ {ω | x < (fromEmpty s (i₀ + d) (fun i => A i ω) (fun i => B i ω)).headD 0}) :=
        measure_mono hunion
    _ = ⨆ d : ℕ, μ (E_pres ∩ {ω | x < (fromEmpty s (i₀ + d) (fun i => A i ω) (fun i => B i ω)).headD 0}) :=
        hmono_set.measure_iUnion
    _ ≤ bound := iSup_le fun d => hbd (i₀ + d) (Nat.le_add_right i₀ d)

/-- Case 1 probabilistic upper bound: for any `n ≥ 1`, `v : OrderedAbove (m - 1) n`, and any
    measurable event `U₁` on the `m` prescribed services `{B(-fullAge j)}`,
    `μ (E_pres ∩ {D > x}) ≤ μ E_pres * (ofReal (P_n(1 - ε)) + ofReal (C_init * H(x)))`
    for all large `x` (independent of `n`, `v`, `U₁`!). -/
theorem prob_upper_case1 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℤ → Ω → ℝ} {s k : ℕ} {α ε : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α)
    (hε : 0 < ε) (hε_lt1 : ε < 1)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    let m := s - k
    let hm : 0 < m := by omega
    ∃ C_init > 0, ∀ᶠ x : ℝ in atTop,
      ∀ (n : ℕ), 1 ≤ n → ∀ (v : OrderedAbove (m - 1) n),
        let S_pres : Finset (ℤ ⊕ ℤ) := Finset.univ.image (fun j : Fin m => Sum.inr (-(fullAge hm n v j : ℤ)))
        ∀ (U₁ : Set (S_pres → ℝ)), MeasurableSet U₁ →
          let E_pres : Set Ω := (fun ω (q : S_pres) => Sum.elim A B q.1 ω) ⁻¹' U₁
          μ (E_pres ∩ {ω | ENNReal.ofReal x < wait s A B ω}) ≤
            μ E_pres * (ENNReal.ofReal (critProb μ k n A B (1 - ε) x) +
              ENNReal.ofReal (C_init * H (tail μ (B 0)) x)) := by
  set m : ℕ := s - k
  have hm : 0 < m := by dsimp only [m]; omega
  have hkm : k + m = s := by dsimp only [m]; omega
  -- Apply stationary_sum_tail_O_H to (k + 1) servers at load k with c = ε < 1 = (k + 1) - k!
  obtain ⟨C_init, hC_init_pos, hev_init⟩ :=
    stationary_sum_tail_O_H (s := k + 1) (ρ := (k : ℝ)) (c := ε)
      (by omega) (by exact_mod_cast hk) hε (by push_cast; linarith) hα hQ hF
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 := ae_iff.mp hAB_nn
  have hmeas_all : ∀ i : ℤ ⊕ ℤ, Measurable (Sum.elim A B i) := fun i =>
    Sum.casesOn i hQ.measurableA hQ.measurableB
  refine ⟨C_init, hC_init_pos, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), hev_init] with x hx_pos hinit_x
  intro n hn v S_pres U₁ hU₁_m E_pres
  set i₀ : ℕ := fullAge hm n v ⟨0, hm⟩
  refine measure_inter_wait_le_of_fromEmpty (i₀ := i₀) hx_pos fun N hN => ?_
  let S_old : Finset ℤ := Finset.univ.image (fun j : Fin (m - 1) => -(v.1 j : ℤ))
  let B_old : ℤ → Ω → ℝ := fun a ω => if a ∈ S_old then 0 else B a ω
  let BadInit : Set Ω := {ω | ε * x < (fromEmpty (k + 1) (N - n)
    (fun i => A (i - (n : ℤ)) ω) (fun i => B_old (i - (n : ℤ)) ω)).sum}
  let CritEv : Set Ω := {ω | (1 - ε) * x < (fromEmpty k (n - 1) (fun i => A i ω) (fun i => B i ω)).headD 0}
  let E_nn : Set Ω := {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}
  have hsub : E_pres ∩ {ω | x < (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0} ⊆
      (E_pres ∩ CritEv) ∪ (E_pres ∩ BadInit) ∪ E_nn := by
    intro ω ⟨hp, hw⟩
    by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
    · by_contra hnot
      simp only [Set.mem_union, Set.mem_inter_iff, not_or, not_and] at hnot
      have hcrit_le : (fromEmpty k (n - 1) (fun i => A i ω) (fun i => B i ω)).headD 0 ≤ (1 - ε) * x :=
        not_lt.mp (hnot.1.1 hp)
      have hinit_le : (fromEmpty (k + 1) (N - n) (fun i => A (i - (n : ℤ)) ω)
          (fun i => B_old (i - (n : ℤ)) ω)).sum ≤ ε * x :=
        not_lt.mp (hnot.1.2 hp)
      have hdet := det_upper_case1 hk hm hε hn v hN (fun i => A i ω) (fun i => B i ω)
        hnn.1 hnn.2 hinit_le hcrit_le
      rw [hkm] at hdet
      change x < (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0 at hw
      linarith [hdet, hw]
    · right; exact hnn
  -- 1. E_pres and CritEv are independent (CritEv uses [-n+1, 0), disjoint from S_pres!)
  have hpres_crit : μ (E_pres ∩ CritEv) = μ E_pres * ENNReal.ofReal (critProb μ k n A B (1 - ε) x) := by
    let S_crit : Finset (ℤ ⊕ ℤ) :=
      (Finset.range (n - 1)).image (fun j : ℕ => Sum.inl ((j : ℤ) - ((n - 1 : ℕ) : ℤ))) ∪
      (Finset.range (n - 1)).image (fun j : ℕ => Sum.inr ((j : ℤ) - ((n - 1 : ℕ) : ℤ)))
    have hdisj : Disjoint S_pres S_crit := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨j, _, rfl⟩
      rcases Finset.mem_union.mp hz2 with hA | hB
      · rcases Finset.mem_image.mp hA with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.mp hB with ⟨u, hu, h⟩
        have hu' := Finset.mem_range.mp hu
        have h1 := Sum.inr.inj h
        have hge := fullAge_ge_n hm n v j
        omega
    have hind := hQ.independent.indepFun_finset S_pres S_crit hdisj hmeas_all
    let A_c : ℤ → (S_crit → ℝ) → ℝ := fun i f =>
      if h : Sum.inl i ∈ S_crit then f ⟨Sum.inl i, h⟩ else 0
    let B_c : ℤ → (S_crit → ℝ) → ℝ := fun i f =>
      if h : Sum.inr i ∈ S_crit then f ⟨Sum.inr i, h⟩ else 0
    let U₂ : Set (S_crit → ℝ) := {f | (1 - ε) * x < (fromEmpty k (n - 1) (fun i => A_c i f) (fun i => B_c i f)).headD 0}
    have hU₂_m : MeasurableSet U₂ := by
      have hAc : ∀ i, Measurable (A_c i) := fun i => by
        dsimp only [A_c]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
      have hBc : ∀ i, Measurable (B_c i) := fun i => by
        dsimp only [B_c]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
      simp_rw [U₂, headD_eq_getD_zero]
      exact measurableSet_lt measurable_const
        (measurable_fromEmpty_getD k (n - 1) A_c B_c (fun i _ _ => hAc i) (fun i _ _ => hBc i) 0)
    have h2 : (fun ω (q : S_crit) => Sum.elim A B q.1 ω) ⁻¹' U₂ = CritEv := by
      ext ω; simp only [Set.mem_preimage, Set.mem_setOf_eq, U₂, CritEv]
      have hfe : fromEmpty k (n - 1)
          (fun i => A_c i fun q : S_crit => Sum.elim A B q.1 ω)
          (fun i => B_c i fun q : S_crit => Sum.elim A B q.1 ω) =
          fromEmpty k (n - 1) (fun i => A i ω) (fun i => B i ω) := by
        rw [fromEmpty_eq_runFrom, fromEmpty_eq_runFrom]
        have hstep : ∀ r ≤ n - 1,
            runFrom (fun j => A_c ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) fun q : S_crit => Sum.elim A B q.1 ω)
              (fun j => B_c ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) fun q : S_crit => Sum.elim A B q.1 ω)
              (List.replicate k 0) r =
            runFrom (fun j => A ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) ω)
              (fun j => B ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) ω)
              (List.replicate k 0) r := fun r hr => by
          induction r with
          | zero => rfl
          | succ t iht =>
            simp only [runFrom, iht (Nat.le_of_succ_le hr)]
            have ht : t ∈ Finset.range (n - 1) := Finset.mem_range.mpr hr
            have hmA : Sum.inl ((t : ℤ) - ((n - 1 : ℕ) : ℤ)) ∈ S_crit :=
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
            have hmB : Sum.inr ((t : ℤ) - ((n - 1 : ℕ) : ℤ)) ∈ S_crit :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
            simp [A_c, B_c, hmA, hmB]
        exact hstep (n - 1) le_rfl
      rw [hfe]
    have hmul := hind.measure_inter_preimage_eq_mul U₁ U₂ hU₁_m hU₂_m
    rw [h2] at hmul
    rw [hmul]
    congr 1
    rw [← critProb_eq_fromEmpty hQ k n (1 - ε) x, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top μ _)]
  -- 2. E_pres and BadInit are independent (BadInit uses A on [-N, -n) and B on [-N, -n) \ S_old, disjoint from S_pres!)
  have hpres_init : μ (E_pres ∩ BadInit) ≤ μ E_pres * ENNReal.ofReal (C_init * H (tail μ (B 0)) x) := by
    let S_init : Finset (ℤ ⊕ ℤ) :=
      (Finset.Ico (-(N : ℤ)) (-(n : ℤ))).image Sum.inl ∪
      ((Finset.Ico (-(N : ℤ)) (-(n : ℤ))).filter (· ∉ S_old)).image Sum.inr
    have hdisj : Disjoint S_pres S_init := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_image.mp hz1 with ⟨j, _, rfl⟩
      rcases Finset.mem_union.mp hz2 with hA | hB
      · rcases Finset.mem_image.mp hA with ⟨_, _, h⟩; cases h
      · rcases Finset.mem_image.mp hB with ⟨u, hu, h⟩
        have hu' := Finset.mem_filter.mp hu
        have hu_ico := Finset.mem_Ico.mp hu'.1
        have h1 : u = -(fullAge hm n v j : ℤ) := Sum.inr.inj h
        by_cases hj : j.1 < m - 1
        · apply hu'.2
          rw [h1]
          have hfa : fullAge hm n v j = v.1 ⟨j.1, hj⟩ := by simp [fullAge, hj]
          rw [hfa]
          exact Finset.mem_image_of_mem _ (Finset.mem_univ (⟨j.1, hj⟩ : Fin (m - 1)))
        · have hj_last : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (by have := j.2; dsimp only [m] at *; omega)
          rw [hj_last, fullAge_last] at h1
          omega
    have hind := hQ.independent.indepFun_finset S_pres S_init hdisj hmeas_all
    let A_i : ℤ → (S_init → ℝ) → ℝ := fun i f =>
      if h : Sum.inl i ∈ S_init then f ⟨Sum.inl i, h⟩ else 0
    let B_i : ℤ → (S_init → ℝ) → ℝ := fun i f =>
      if h : Sum.inr i ∈ S_init then f ⟨Sum.inr i, h⟩ else 0
    let U₂ : Set (S_init → ℝ) := {f | ε * x < (fromEmpty (k + 1) (N - n)
      (fun i => A_i (i - (n : ℤ)) f) (fun i => B_i (i - (n : ℤ)) f)).sum}
    have hU₂_m : MeasurableSet U₂ := by
      have hAi : ∀ i, Measurable (A_i i) := fun i => by
        dsimp only [A_i]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
      have hBi : ∀ i, Measurable (B_i i) := fun i => by
        dsimp only [B_i]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
      exact measurableSet_lt measurable_const (measurable_fromEmpty_sum (k + 1) (N - n)
        (fun i => hAi _) (fun i => hBi _))
    have h2 : (fun ω (q : S_init) => Sum.elim A B q.1 ω) ⁻¹' U₂ = BadInit := by
      ext ω; simp only [Set.mem_preimage, Set.mem_setOf_eq, U₂, BadInit]
      have hn_le_N : n ≤ N := (fullAge_ge_n hm n v ⟨0, hm⟩).trans hN
      have hfe : fromEmpty (k + 1) (N - n)
          (fun i => A_i (i - (n : ℤ)) fun q : S_init => Sum.elim A B q.1 ω)
          (fun i => B_i (i - (n : ℤ)) fun q : S_init => Sum.elim A B q.1 ω) =
          fromEmpty (k + 1) (N - n) (fun i => A (i - (n : ℤ)) ω) (fun i => B_old (i - (n : ℤ)) ω) := by
        rw [fromEmpty_eq_runFrom, fromEmpty_eq_runFrom]
        have hstep : ∀ r ≤ N - n,
            runFrom (fun j => A_i (((j : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) fun q : S_init => Sum.elim A B q.1 ω)
              (fun j => B_i (((j : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) fun q : S_init => Sum.elim A B q.1 ω)
              (List.replicate (k + 1) 0) r =
            runFrom (fun j => A (((j : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) ω)
              (fun j => B_old (((j : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) ω)
              (List.replicate (k + 1) 0) r := fun r hr => by
          induction r with
          | zero => rfl
          | succ t iht =>
            simp only [runFrom, iht (Nat.le_of_succ_le hr)]
            have hidx_mem : ((t : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ) ∈ Finset.Ico (-(N : ℤ)) (-(n : ℤ)) := by
              rw [Finset.mem_Ico]; omega
            have hmA : Sum.inl (((t : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) ∈ S_init :=
              Finset.mem_union_left _ (Finset.mem_image_of_mem _ hidx_mem)
            have hBeq : B_i (((t : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ))
                (fun q : S_init => Sum.elim A B q.1 ω) =
                B_old (((t : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) ω := by
              by_cases hmem : (((t : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) ∈ S_old
              · have hnot : Sum.inr (((t : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) ∉ S_init := by
                  intro h; rcases Finset.mem_union.mp h with h1 | h2
                  · rcases Finset.mem_image.mp h1 with ⟨_, _, he⟩; cases he
                  · rcases Finset.mem_image.mp h2 with ⟨u, hu, he⟩
                    have := Sum.inr.inj he; subst this; exact (Finset.mem_filter.mp hu).2 hmem
                simp [B_i, B_old, hnot, hmem]
              · have hyes : Sum.inr (((t : ℤ) - ((N - n : ℕ) : ℤ)) - (n : ℤ)) ∈ S_init :=
                  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hidx_mem, hmem⟩))
                simp [B_i, B_old, hyes, hmem]
            simp only [A_i, dif_pos hmA, Sum.elim_inl, hBeq]
        exact hstep (N - n) le_rfl
      rw [hfe]
    have hmul := hind.measure_inter_preimage_eq_mul U₁ U₂ hU₁_m hU₂_m
    rw [h2] at hmul
    rw [hmul]
    refine mul_le_mul_right ?_ _
    -- Bound μ BadInit ≤ μ {∃ M, (fromEmpty (k + 1) M A_shift B_shift).sum > ε x} = μ {∃ M, (fromEmpty (k + 1) M A B).sum > ε x} ≤ C_init * H(x)
    have hBad_le : μ BadInit ≤ μ {ω | ∃ M : ℕ, ε * x < (fromEmpty (k + 1) M
        (fun i => A (i + -(n : ℤ)) ω) (fun i => B (i + -(n : ℤ)) ω)).sum} := by
      have hsub1 : BadInit ⊆ {ω | ∃ M : ℕ, ε * x < (fromEmpty (k + 1) M
          (fun i => A (i + -(n : ℤ)) ω) (fun i => B (i + -(n : ℤ)) ω)).sum} ∪ E_nn := by
        intro ω hω
        by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
        · left
          refine ⟨N - n, ?_⟩
          have hmono : List.Forall₂ (· ≤ ·)
              (fromEmpty (k + 1) (N - n) (fun i => A (i - (n : ℤ)) ω) (fun i => B_old (i - (n : ℤ)) ω))
              (fromEmpty (k + 1) (N - n) (fun i => A (i + -(n : ℤ)) ω) (fun i => B (i + -(n : ℤ)) ω)) := by
            rw [fromEmpty_eq_runFrom, fromEmpty_eq_runFrom]
            have hAeq : (fun j : ℕ => A ((j : ℤ) - ((N - n : ℕ) : ℤ) - (n : ℤ)) ω) =
                (fun j : ℕ => A ((j : ℤ) - ((N - n : ℕ) : ℤ) + -(n : ℤ)) ω) := by
              funext j; rw [sub_eq_add_neg]
            rw [hAeq]
            refine runFrom_mono_service _ _ _ (fun j => ?_) (List.forall₂_same.mpr fun _ _ => le_rfl) (N - n)
            dsimp only [B_old]
            rw [show ((j : ℤ) - ((N - n : ℕ) : ℤ) - (n : ℤ)) = (j : ℤ) - ((N - n : ℕ) : ℤ) + -(n : ℤ) by ring]
            by_cases hmem : ((j : ℤ) - ((N - n : ℕ) : ℤ) + -(n : ℤ)) ∈ S_old
            · rw [if_pos hmem]; exact hnn.2 _
            · rw [if_neg hmem]
          have hsum_le : (fromEmpty (k + 1) (N - n) (fun i => A (i - (n : ℤ)) ω) (fun i => B_old (i - (n : ℤ)) ω)).sum ≤
              (fromEmpty (k + 1) (N - n) (fun i => A (i + -(n : ℤ)) ω) (fun i => B (i + -(n : ℤ)) ω)).sum :=
            sum_le_sum_of_forall₂ hmono
          exact lt_of_lt_of_le hω hsum_le
        · right; exact hnn
      calc μ BadInit ≤ μ (_ ∪ E_nn) := measure_mono hsub1
        _ ≤ μ _ + μ E_nn := measure_union_le _ _
        _ = μ _ := by rw [hnull, add_zero]
    -- Shift invariance back to 0!
    have hshift_eq : μ {ω | ∃ M : ℕ, ε * x < (fromEmpty (k + 1) M
        (fun i => A (i + -(n : ℤ)) ω) (fun i => B (i + -(n : ℤ)) ω)).sum} =
        μ {ω | ∃ M : ℕ, ε * x < (fromEmpty (k + 1) M (fun i => A i ω) (fun i => B i ω)).sum} := by
      let U_st : Set ((ℤ ⊕ ℤ) → ℝ) := ⋃ M : ℕ, {p | ε * x < (fromEmpty (k + 1) M
        (fun i => p (Sum.inl i)) (fun i => p (Sum.inr i))).sum}
      have hU_st_m : MeasurableSet U_st :=
        MeasurableSet.iUnion fun M => measurableSet_lt measurable_const
          (measurable_fromEmpty_sum (k + 1) M (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _))
      have hme := ((queueInput_add_shift_identDistrib hQ (-(n : ℤ))).measure_mem_eq hU_st_m).symm
      convert hme using 2 <;> (ext ω; simp [U_st])
    exact hBad_le.trans (by rw [hshift_eq]; exact hinit_x)
  calc μ (E_pres ∩ {ω | x < (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0})
      ≤ μ ((E_pres ∩ CritEv) ∪ (E_pres ∩ BadInit) ∪ E_nn) := measure_mono hsub
    _ ≤ μ ((E_pres ∩ CritEv) ∪ (E_pres ∩ BadInit)) + μ E_nn := measure_union_le _ _
    _ = μ ((E_pres ∩ CritEv) ∪ (E_pres ∩ BadInit)) := by rw [hnull, add_zero]
    _ ≤ μ (E_pres ∩ CritEv) + μ (E_pres ∩ BadInit) := measure_union_le _ _
    _ ≤ μ E_pres * ENNReal.ofReal (critProb μ k n A B (1 - ε) x) +
          μ E_pres * ENNReal.ofReal (C_init * H (tail μ (B 0)) x) :=
        add_le_add hpres_crit.le hpres_init
    _ = μ E_pres * (ENNReal.ofReal (critProb μ k n A B (1 - ε) x) +
          ENNReal.ofReal (C_init * H (tail μ (B 0)) x)) := (mul_add _ _ _).symm

set_option maxHeartbeats 600000 in
/-- Case 2 probabilistic upper bound (undersized pin `i_1 ≤ K n` and `B(-i_{j₀}) ≤ (1 - ε) i_{j₀}`):
    For fixed `0 < ε < 1/4`, `2 < K`, there exist `C_under > 0` and `N₀ : ℕ`, `x₀ : ℝ` such that
    for all `x ≥ x₀`, all `n ≥ N₀` with `(8 / ε) * x < n` (or simply `n ≥ N₀` and `0 < x`),
    all `v : OrderedAbove (m - 1) n` with `fullAge hm n v ⟨0, hm⟩ ≤ K * n`, and all `j₀ : Fin m`,
    for any `E_pres` on `S_pres` enforcing `B(-fullAge j₀) ≤ (1 - ε) * fullAge j₀`:
    `μ (E_pres ∩ {D > x}) ≤ μ E_pres * ENNReal.ofReal (C_under * (H(n) + H(x)))`. -/
theorem prob_upper_case2 {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℤ → Ω → ℝ} {s k : ℕ} {α ε K : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α)
    (hε : 0 < ε) (hε_small : ε < 1 / 4) (hK : 2 < K)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    let m := s - k
    let hm : 0 < m := by omega
    ∃ C_under > 0, ∃ N₀ : ℕ, ∀ᶠ x : ℝ in atTop,
      ∀ (n : ℕ), N₀ ≤ n → ∀ (v : OrderedAbove (m - 1) n),
        (fullAge hm n v ⟨0, hm⟩ : ℝ) ≤ K * (n : ℝ) →
        ∀ (j₀ : Fin m),
        let S_pres : Finset (ℤ ⊕ ℤ) := Finset.univ.image (fun j : Fin m => Sum.inr (-(fullAge hm n v j : ℤ)))
        ∀ (U₁ : Set (S_pres → ℝ)), MeasurableSet U₁ →
          (∀ f ∈ U₁, f ⟨Sum.inr (-(fullAge hm n v j₀ : ℤ)),
            Finset.mem_image_of_mem _ (Finset.mem_univ j₀)⟩ ≤ (1 - ε) * (fullAge hm n v j₀ : ℝ)) →
          let E_pres : Set Ω := (fun ω (q : S_pres) => Sum.elim A B q.1 ω) ⁻¹' U₁
          μ (E_pres ∩ {ω | ENNReal.ofReal x < wait s A B ω}) ≤
            μ E_pres * ENNReal.ofReal (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x)) := by
  set m : ℕ := s - k
  have hm : 0 < m := by dsimp only [m]; omega
  have hkm : k + m = s := by dsimp only [m]; omega
  have hanti : Antitone (tail μ (B 0)) := tail_antitone μ (B 0)
  have hF_nn : ∀ t, 0 ≤ tail μ (B 0) t := fun t => tail_nonneg μ (B 0) t
  -- 1. Envelope parameters for (k + 1) servers at load k with c = 1 / 2
  set c : ℝ := 1 / 2
  have hc_pos : 0 < c := by norm_num
  have hc_lt1 : c < 1 := by norm_num
  have hc_drift : c < ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by push_cast; norm_num [c]
  obtain ⟨c', δ₀, e₀, hδ₀, he₀, hparams⟩ :=
    envelope_params_exist (r := k + 1) (ρ := (k : ℝ)) (c := c) (by omega) (by exact_mod_cast hk) hc_pos hc_drift
  obtain ⟨δ_prob, hδ_prob, C_env, hC_env_pos, hev_env⟩ :=
    envelope_good_event_prob (Q := α) hα he₀ (by linarith) hQ hF
  set δ_e : ℝ := min δ₀ δ_prob
  have hδ_e_pos : 0 < δ_e := lt_min hδ₀ hδ_prob
  have hpe := hparams δ_e e₀ hδ_e_pos (min_le_left _ _) he₀ le_rfl
  obtain ⟨C_tail_e, hC_tail_e_pos, hev_tail_e⟩ := riemann_tail_sum_O_H hα hδ_e_pos hanti hF_nn hF
  -- 2. Choose η > 0 small enough for both 4 η + ε/4 ≤ ε and 4 η ≤ c * (ε/8) / (2(k+1))
  set η : ℝ := min (ε / 8) (c * (ε / 8) / (8 * ((k + 1 : ℕ) : ℝ)))
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le1 : η ≤ ε / 8 := min_le_left _ _
  have hη_le2 : 4 * η ≤ c / (2 * ((k + 1 : ℕ) : ℝ)) * (ε / 8) := by
    have h2 : η ≤ c * (ε / 8) / (8 * ((k + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    calc 4 * η ≤ 4 * (c * (ε / 8) / (8 * ((k + 1 : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = c / (2 * ((k + 1 : ℕ) : ℝ)) * (ε / 8) := by field_simp [hk1_pos.ne']; ring
  -- 3. Initial max bound on s servers at load k with c_init = 1/2 (applied at y = 2 η n)
  obtain ⟨C_s_init, hC_s_init_pos, hev_s_init⟩ :=
    stationary_sum_tail_O_H (s := s) (ρ := (k : ℝ)) (c := (1 : ℝ) / 2)
      (by omega) (by exact_mod_cast hk) (by norm_num)
      (by have h1 : (k : ℝ) + 1 ≤ (s : ℝ) := by
            have : (k + 1 : ℕ) ≤ s := Nat.succ_le_of_lt hks
            exact_mod_cast this
          linarith) hα hQ hF
  -- 4. Service Chernoff parameters for subintervals: b ∈ (1, min(α, 2)), Q = α + 2, L' = (Q + 3)/η, δ' = min η ((b - 1)/(2 L'))
  set b : ℝ := (1 + min α 2) / 2
  have hb1 : 1 < b := by have := lt_min hα (by norm_num : (1 : ℝ) < 2); dsimp only [b]; linarith
  have hb2 : b ≤ 2 := by have := min_le_right α 2; dsimp only [b]; linarith
  have hbα : b < α := by have := min_le_left α 2; have := lt_min hα (by norm_num : (1 : ℝ) < 2); dsimp only [b]; linarith
  have hBb_int : Integrable (fun ω => (B 0 ω) ^ b) μ := integrable_rpow_service hb1 hbα hQ hF
  set Mb : ℝ := ∫ ω, (B 0 ω) ^ b ∂μ
  have hMb_nn : 0 ≤ Mb := integral_nonneg_of_ae ((hQ.nonnegativeB 0).mono fun _ h => Real.rpow_nonneg h b)
  set Q_pow : ℝ := α + 2
  have hQ_pow_pos : 0 < Q_pow := by dsimp only [Q_pow]; linarith
  set L' : ℝ := (Q_pow + 3) / η
  have hL'_pos : 0 < L' := div_pos (by dsimp only [Q_pow]; linarith) hη_pos
  set δ' : ℝ := min η ((b - 1) / (2 * L'))
  have hδ'_pos : 0 < δ' := lt_min hη_pos (div_pos (by linarith) (by positivity))
  have hδ'_le_η : δ' ≤ η := min_le_left _ _
  have hL'δ' : L' * δ' ≤ (b - 1) / 2 := by
    have h1 : δ' ≤ (b - 1) / (2 * L') := min_le_right _ _
    calc L' * δ' ≤ L' * ((b - 1) / (2 * L')) := mul_le_mul_of_nonneg_left h1 hL'_pos.le
      _ = (b - 1) / 2 := by field_simp [hL'_pos.ne']
  -- 5. Gap negative-MGF parameter for subintervals with e_gap = η / (2 K)
  set e_gap : ℝ := η / (2 * K)
  have he_gap_pos : 0 < e_gap := by positivity
  obtain ⟨lam, hlam_pos, hmgf_gap⟩ := exists_gap_neg_mgf he_gap_pos hQ
  -- 6. Tail ratios & polynomial/exponential decay vs H(n) and H(x)
  have hpoly_H : ∀ᶠ u : ℝ in atTop, u ^ (-α) ≤ H (tail μ (B 0)) u := by
    obtain ⟨x₀, hx₀, C₁, hC₁, _, _, hpot⟩ :=
      regularServiceTail_potter_ge_one (by linarith) hanti hF (by norm_num : 0 < (1 : ℝ) / 2)
    obtain ⟨x₁, hx₁, hFx₁⟩ := (eventually_ge_atTop x₀ |>.and (regularServiceTail_pos hF)).exists
    have hFx₀ : 0 < tail μ (B 0) x₀ := lt_of_lt_of_le hFx₁ (hanti hx₁)
    have hlow : Tendsto (fun u : ℝ => (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2)) * u ^ ((1 : ℝ) / 2))
        atTop atTop := Tendsto.const_mul_atTop (by positivity) (tendsto_rpow_atTop (by norm_num))
    filter_upwards [eventually_ge_atTop (max x₀ 1), hlow.eventually_ge_atTop 1] with u hu hge1
    have hu0 : x₀ ≤ u := (le_max_left _ _).trans hu
    have hu1 : 1 ≤ u := (le_max_right _ _).trans hu
    have hu_pos : 0 < u := by linarith
    have h1 := (hpot x₀ le_rfl (u / x₀) ((one_le_div hx₀).mpr hu0)).1
    rw [div_mul_cancel₀ u hx₀.ne', le_div_iff₀ hFx₀] at h1
    have hdiv : (u / x₀) ^ (-α - 1 / 2) = u ^ (-α - 1 / 2) * x₀ ^ (α + 1 / 2) := by
      rw [Real.div_rpow hu_pos.le hx₀.le, show -α - 1 / 2 = -(α + 1 / 2) by ring,
        Real.rpow_neg hx₀.le, div_inv_eq_mul]
    rw [hdiv] at h1
    have hpow : u * u ^ (-α - 1 / 2) = u ^ (-α) * u ^ ((1 : ℝ) / 2) := by
      rw [show u * u ^ (-α - 1 / 2) = u ^ (1 + (-α - 1 / 2)) by rw [Real.rpow_add hu_pos, Real.rpow_one],
        ← Real.rpow_add hu_pos]; congr 1; ring
    have hHu : (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2) * u ^ ((1 : ℝ) / 2)) * u ^ (-α) ≤ H (tail μ (B 0)) u := by
      unfold H
      calc (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2) * u ^ ((1 : ℝ) / 2)) * u ^ (-α)
          = (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2)) * (u ^ (-α) * u ^ ((1 : ℝ) / 2)) := by ring
        _ = (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2)) * (u * u ^ (-α - 1 / 2)) := by rw [← hpow]
        _ = u * (C₁ * (u ^ (-α - 1 / 2) * x₀ ^ (α + 1 / 2)) * tail μ (B 0) x₀) := by ring
        _ ≤ u * tail μ (B 0) u := mul_le_mul_of_nonneg_left h1 hu_pos.le
    calc u ^ (-α) = 1 * u ^ (-α) := (one_mul _).symm
      _ ≤ (C₁ * tail μ (B 0) x₀ * x₀ ^ (α + 1 / 2) * u ^ ((1 : ℝ) / 2)) * u ^ (-α) :=
          mul_le_mul_of_nonneg_right hge1 (Real.rpow_nonneg hu_pos.le _)
      _ ≤ H (tail μ (B 0)) u := hHu
  -- Choose N₀ : ℕ large enough for all n-dependent asymptotic bounds
  have hF_2η : ∀ᶠ n : ℕ in atTop, H (tail μ (B 0)) (2 * η * (n : ℝ)) ≤
      (2 * (2 * η) ^ (1 - α)) * H (tail μ (B 0)) (n : ℝ) := by
    have h1 := ((regularServiceTail_ratio hF (by positivity : 0 < 2 * η)).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by linarith [Real.rpow_pos_of_pos (by positivity : 0 < 2 * η) (-α)] :
        (2 * η) ^ (-α) < 2 * (2 * η) ^ (-α)))
    filter_upwards [h1, eventually_ge_atTop 1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)]
      with n hn hn1 hFn
    have hF_le := ((div_lt_iff₀ hFn).mp hn).le
    unfold H
    have hrpow : (2 * η) * (2 * η) ^ (-α) = (2 * η) ^ (1 - α) := by
      rw [sub_eq_add_neg, Real.rpow_add (by positivity : 0 < 2 * η), Real.rpow_one]
    calc (2 * η * (n : ℝ)) * tail μ (B 0) (2 * η * (n : ℝ))
        ≤ (2 * η * (n : ℝ)) * (2 * (2 * η) ^ (-α) * tail μ (B 0) (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hF_le (by positivity)
      _ = 2 * ((2 * η) * (2 * η) ^ (-α)) * ((n : ℝ) * tail μ (B 0) (n : ℝ)) := by ring
      _ = (2 * (2 * η) ^ (1 - α)) * ((n : ℝ) * tail μ (B 0) (n : ℝ)) := by rw [hrpow]
  have hF_δ' : ∀ᶠ n : ℕ in atTop, (K * (n : ℝ)) * tail μ (B 0) (δ' * (n : ℝ)) ≤
      (2 * K * δ' ^ (-α)) * H (tail μ (B 0)) (n : ℝ) := by
    have h1 := ((regularServiceTail_ratio hF hδ'_pos).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by linarith [Real.rpow_pos_of_pos hδ'_pos (-α)] : δ' ^ (-α) < 2 * δ' ^ (-α)))
    filter_upwards [h1, tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)] with n hn hFn
    have hF_le := ((div_lt_iff₀ hFn).mp hn).le
    unfold H
    calc (K * (n : ℝ)) * tail μ (B 0) (δ' * (n : ℝ))
        ≤ (K * (n : ℝ)) * (2 * δ' ^ (-α) * tail μ (B 0) (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hF_le (by positivity)
      _ = (2 * K * δ' ^ (-α)) * ((n : ℝ) * tail μ (B 0) (n : ℝ)) := by ring
  -- Subinterval gap exponential error: (K n + 1)^2 * exp(-(3/4) lam η n) ≤ n^(-α) eventually
  have hgap_exp_ev : ∀ᶠ n : ℕ in atTop,
      (K * (n : ℝ) + 1) ^ (2 : ℕ) * Real.exp (-(3 / 4) * lam * η * (n : ℝ)) ≤ (n : ℝ) ^ (-α) := by
    set γ : ℝ := (3 / 4) * lam * η
    have hγ : 0 < γ := by positivity
    have hlim : Tendsto (fun u : ℝ => ((K * u + 1) ^ (2 : ℕ) * u ^ α) * Real.exp (-(γ * u))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => u ^ (2 + α) * Real.exp (-(γ * u))) atTop (𝓝 0) := by
        have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (⌈2 + α⌉₊)).comp
          (Tendsto.const_mul_atTop hγ tendsto_id)
        refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity) ?_
          (by simpa [mul_zero] using hcomp.const_mul ((γ ^ ⌈2 + α⌉₊)⁻¹))
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu_pos : 0 < u := by linarith
        have hpow_le : u ^ (2 + α) ≤ u ^ (⌈2 + α⌉₊ : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hu (Nat.le_ceil _)
        rw [Real.rpow_natCast] at hpow_le
        have hmul_pow : (γ ^ ⌈2 + α⌉₊)⁻¹ * ((γ * u) ^ ⌈2 + α⌉₊ * Real.exp (-(γ * u))) =
            u ^ ⌈2 + α⌉₊ * Real.exp (-(γ * u)) := by
          rw [mul_pow γ u, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_pos hγ _).ne', one_mul]
        rw [hmul_pow]
        exact mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
      refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with u hu; positivity) ?_
        (by simpa [mul_zero] using h1.const_mul ((K + 1) ^ (2 : ℕ)))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hKu : K * u + 1 ≤ (K + 1) * u := by nlinarith
      have hsq : (K * u + 1) ^ (2 : ℕ) ≤ (K + 1) ^ (2 : ℕ) * u ^ (2 : ℕ) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hKu 2
      have hpow2 : u ^ (2 : ℕ) * u ^ α = u ^ (2 + α) := by
        rw [Real.rpow_add hu_pos, Real.rpow_two]
      calc (K * u + 1) ^ (2 : ℕ) * u ^ α * Real.exp (-(γ * u))
          ≤ ((K + 1) ^ (2 : ℕ) * u ^ (2 : ℕ)) * u ^ α * Real.exp (-(γ * u)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hu_pos.le _)) (Real.exp_pos _).le
        _ = (K + 1) ^ (2 : ℕ) * (u ^ (2 + α) * Real.exp (-(γ * u))) := by rw [← hpow2]; ring
    filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds one_pos),
      eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [Function.comp_def] at hn
    have hmul := mul_le_mul_of_nonneg_right hn.le (Real.rpow_nonneg hn_pos.le (-α))
    rw [one_mul] at hmul
    have hcancel : (n : ℝ) ^ α * (n : ℝ) ^ (-α) = 1 := by
      rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero]
    have hlhs : (K * (n : ℝ) + 1) ^ (2 : ℕ) * (n : ℝ) ^ α * Real.exp (-(γ * (n : ℝ))) * (n : ℝ) ^ (-α) =
        (K * (n : ℝ) + 1) ^ (2 : ℕ) * Real.exp (-(3 / 4) * lam * η * (n : ℝ)) := by
      dsimp only [γ]; calc _ = (K * (n : ℝ) + 1) ^ (2 : ℕ) * Real.exp (-(3 / 4) * lam * η * (n : ℝ)) *
          ((n : ℝ) ^ α * (n : ℝ) ^ (-α)) := by ring_nf
        _ = _ := by rw [hcancel, mul_one]
    linarith
  -- Subinterval service Chernoff remainder: K * (L' log n)^b * n^(-(b - 1)/2) * Mb ≤ 1 eventually
  have hserv_rem_ev : ∀ᶠ n : ℕ in atTop,
      K * (L' * Real.log (n : ℝ)) ^ b * (n : ℝ) ^ (-(b - 1) / 2) * Mb ≤ 1 := by
    have hlim : Tendsto (fun u : ℝ => K * ((L' * Real.log u) ^ b * u ^ (-(b - 1) / 2) * Mb)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun u : ℝ => (L' * Real.log u) ^ b * u ^ (-(b - 1) / 2) * Mb) atTop (𝓝 0) := by
        set ζ : ℝ := (b - 1) / (4 * b)
        have hζ : 0 < ζ := by positivity
        have hdom : Tendsto (fun u : ℝ => (L' / ζ) ^ b * Mb * u ^ (-((b - 1) / 4))) atTop (𝓝 0) := by
          simpa [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < (b - 1) / 4)).const_mul ((L' / ζ) ^ b * Mb)
        refine squeeze_zero'
          (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
              exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (mul_nonneg hL'_pos.le (Real.log_nonneg hu)) b)
                (Real.rpow_nonneg (by linarith) _)) hMb_nn) ?_ hdom
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
        have hu0 : 0 < u := by linarith
        have hlog : Real.log u ≤ u ^ ζ / ζ := by
          have h1 : Real.log (u ^ ζ) ≤ u ^ ζ := by linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu0 ζ)]
          rw [Real.log_rpow hu0] at h1; exact (le_div_iff₀' hζ).mpr h1
        have hpow_log : (L' * Real.log u) ^ b ≤ (L' / ζ) ^ b * u ^ ((b - 1) / 4) := by
          have h1 : L' * Real.log u ≤ (L' / ζ) * u ^ ζ := by
            calc L' * Real.log u ≤ L' * (u ^ ζ / ζ) := mul_le_mul_of_nonneg_left hlog hL'_pos.le
              _ = (L' / ζ) * u ^ ζ := by ring
          calc (L' * Real.log u) ^ b ≤ ((L' / ζ) * u ^ ζ) ^ b :=
                Real.rpow_le_rpow (mul_nonneg hL'_pos.le (Real.log_nonneg hu)) h1 (by linarith)
            _ = (L' / ζ) ^ b * (u ^ ζ) ^ b := Real.mul_rpow (by positivity) (Real.rpow_nonneg hu0.le _)
            _ = (L' / ζ) ^ b * u ^ ((b - 1) / 4) := by
                rw [← Real.rpow_mul hu0.le]; congr 2; dsimp only [ζ]; field_simp
        have hcomb : u ^ ((b - 1) / 4) * u ^ (-(b - 1) / 2) = u ^ (-((b - 1) / 4)) := by
          rw [← Real.rpow_add hu0]; congr 1; ring
        calc (L' * Real.log u) ^ b * u ^ (-(b - 1) / 2) * Mb
            ≤ ((L' / ζ) ^ b * u ^ ((b - 1) / 4)) * u ^ (-(b - 1) / 2) * Mb :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow_log (Real.rpow_nonneg hu0.le _)) hMb_nn
          _ = (L' / ζ) ^ b * Mb * (u ^ ((b - 1) / 4) * u ^ (-(b - 1) / 2)) := by ring
          _ = (L' / ζ) ^ b * Mb * u ^ (-((b - 1) / 4)) := by rw [hcomb]
      simpa [mul_zero] using h0.const_mul K
    filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds one_pos)] with n hn
    dsimp only [Function.comp_def] at hn; linarith
  have hserv_poly_ev : ∀ᶠ n : ℕ in atTop,
      (K * (n : ℝ) + 1) ^ (2 : ℕ) * (Real.exp 1 * (n : ℝ) ^ (-(Q_pow + 3))) ≤ (n : ℝ) ^ (-α) := by
    have hlim : Tendsto (fun u : ℝ => (K * u + 1) ^ (2 : ℕ) * Real.exp 1 * u ^ (-(3 : ℝ))) atTop (𝓝 0) := by
      refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu; positivity) ?_
        (by simpa [mul_zero] using (tendsto_rpow_neg_atTop one_pos).const_mul ((K + 1) ^ (2 : ℕ) * Real.exp 1))
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
      have hu_pos : 0 < u := by linarith
      have hsq : (K * u + 1) ^ (2 : ℕ) ≤ (K + 1) ^ (2 : ℕ) * u ^ (2 : ℕ) := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have hpow : u ^ (2 : ℕ) * u ^ (-(3 : ℝ)) = u ^ (-(1 : ℝ)) := by
        rw [← Real.rpow_two, ← Real.rpow_add hu_pos]; congr 1; ring
      calc (K * u + 1) ^ (2 : ℕ) * Real.exp 1 * u ^ (-(3 : ℝ))
          ≤ ((K + 1) ^ (2 : ℕ) * u ^ (2 : ℕ)) * Real.exp 1 * u ^ (-(3 : ℝ)) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (Real.exp_pos _).le) (Real.rpow_nonneg hu_pos.le _)
        _ = (K + 1) ^ (2 : ℕ) * Real.exp 1 * (u ^ (2 : ℕ) * u ^ (-(3 : ℝ))) := by ring
        _ = (K + 1) ^ (2 : ℕ) * Real.exp 1 * u ^ (-(1 : ℝ)) := by rw [hpow]
    filter_upwards [(hlim.comp tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds one_pos),
      eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
    dsimp only [Function.comp_def] at hn
    have hsplit : (n : ℝ) ^ (-(Q_pow + 3)) = (n : ℝ) ^ (-(3 : ℝ)) * (n : ℝ) ^ (-Q_pow) := by
      rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hQ_le : (n : ℝ) ^ (-Q_pow) ≤ (n : ℝ) ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn1) (by dsimp only [Q_pow]; linarith)
    calc (K * (n : ℝ) + 1) ^ (2 : ℕ) * (Real.exp 1 * (n : ℝ) ^ (-(Q_pow + 3)))
        = ((K * (n : ℝ) + 1) ^ (2 : ℕ) * Real.exp 1 * (n : ℝ) ^ (-(3 : ℝ))) * (n : ℝ) ^ (-Q_pow) := by
            rw [hsplit]; ring
      _ ≤ 1 * (n : ℝ) ^ (-α) :=
          mul_le_mul hn.le hQ_le (Real.rpow_nonneg hn_pos.le _) zero_le_one
      _ = (n : ℝ) ^ (-α) := one_mul _
  -- Combine all n-thresholds into one N₀
  have h2η_atTop : Tendsto (fun n : ℕ => 2 * η * (n : ℝ)) atTop atTop :=
    (Tendsto.const_mul_atTop (by positivity : 0 < 2 * η) tendsto_id).comp tendsto_natCast_atTop_atTop
  have hev_n_all := ((((((h2η_atTop.eventually hev_s_init).and hF_2η).and hF_δ').and
    (hgap_exp_ev.and (hserv_rem_ev.and hserv_poly_ev))).and
    (tendsto_natCast_atTop_atTop.eventually hpoly_H)).and
    (eventually_ge_atTop (max 2 ⌈8 / ε⌉₊)))
  rcases eventually_atTop.mp hev_n_all with ⟨N₀, hN₀⟩
  -- Define C_under
  set C_n : ℝ := C_s_init * (2 * (2 * η) ^ (1 - α)) + (2 * K * δ' ^ (-α)) + 2
  set C_x : ℝ := C_env + C_tail_e
  set C_under : ℝ := max C_n C_x
  have hC_under_pos : 0 < C_under := lt_of_lt_of_le (by positivity : 0 < C_x) (le_max_right _ _)
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 := ae_iff.mp hAB_nn
  have hmeas_all : ∀ i : ℤ ⊕ ℤ, Measurable (Sum.elim A B i) := fun i =>
    Sum.casesOn i hQ.measurableA hQ.measurableB
  refine ⟨C_under, hC_under_pos, N₀, ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hev_env δ_e hδ_e_pos (min_le_right _ _),
    hev_tail_e, hpoly_H] with x hx_pos henv_x htail_x hpoly_x
  intro n hn v hi₀_le j₀ S_pres U₁ hU₁_m hU₁_under E_pres
  have hprops := hN₀ n hn
  have hn2 : 2 ≤ n := le_trans (le_max_left _ _) hprops.2
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hn_8ε : 8 / ε ≤ (n : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (le_max_right _ _) hprops.2)
  set h₀ : ℕ := ⌊ε * (n : ℝ) / 4⌋₊
  have hh₀_ge : ε * (n : ℝ) / 8 ≤ (h₀ : ℝ) := by
    have hlt := Nat.lt_floor_add_one (ε * (n : ℝ) / 4)
    have h1 : 1 ≤ ε * (n : ℝ) / 8 := by
      have hmul := mul_le_mul_of_nonneg_left hn_8ε hε.le
      have h8 : ε * (8 / ε) = 8 := mul_div_cancel₀ 8 hε.ne'
      rw [h8] at hmul
      exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 8)).mpr (by simpa using hmul)
    calc ε * (n : ℝ) / 8 = ε * (n : ℝ) / 4 - ε * (n : ℝ) / 8 := by ring
      _ ≤ ε * (n : ℝ) / 4 - 1 := sub_le_sub_left h1 _
      _ ≤ (h₀ : ℝ) := (sub_lt_iff_lt_add.mpr hlt).le
  have hh₀_le : (h₀ : ℝ) ≤ ε * (n : ℝ) / 4 :=
    Nat.floor_le (div_nonneg (mul_nonneg hε.le (Nat.cast_nonneg n)) (by norm_num))
  have hh₀_lt_n : h₀ < n := by
    have h1 : ε * (n : ℝ) < (1 / 4) * (n : ℝ) := mul_lt_mul_of_pos_right hε_small hn_pos
    have h2 : (h₀ : ℝ) < (n : ℝ) := lt_of_le_of_lt hh₀_le (by
      calc ε * (n : ℝ) / 4 < (1 / 4) * (n : ℝ) / 4 := div_lt_div_of_pos_right h1 (by norm_num)
        _ < (n : ℝ) := by linarith only [hn_pos])
    exact Nat.cast_lt.mp h2
  have hη_eps : 4 * η * (n : ℝ) + (h₀ : ℝ) ≤ ε * (n : ℝ) := by
    have h1 : η * (n : ℝ) ≤ (ε / 8) * (n : ℝ) := mul_le_mul_of_nonneg_right hη_le1 hn_pos.le
    calc 4 * η * (n : ℝ) + (h₀ : ℝ) = 4 * (η * (n : ℝ)) + (h₀ : ℝ) := by ring
      _ ≤ 4 * ((ε / 8) * (n : ℝ)) + ε * (n : ℝ) / 4 := add_le_add (mul_le_mul_of_nonneg_left h1 (by norm_num)) hh₀_le
      _ ≤ ε * (n : ℝ) := by
          have : 4 * ((ε / 8) * (n : ℝ)) + ε * (n : ℝ) / 4 = (3 / 4) * (ε * (n : ℝ)) := by ring
          rw [this]
          exact mul_le_of_le_one_left (mul_nonneg hε.le hn_pos.le) (by norm_num)
  have hη_start : 4 * η * (n : ℝ) ≤ c / (2 * ((k + 1 : ℕ) : ℝ)) * (x + (h₀ : ℝ)) := by
    calc 4 * η * (n : ℝ)
        ≤ (c / (2 * ((k + 1 : ℕ) : ℝ)) * (ε / 8)) * (n : ℝ) :=
          mul_le_mul_of_nonneg_right hη_le2 hn_pos.le
      _ = c / (2 * ((k + 1 : ℕ) : ℝ)) * (ε * (n : ℝ) / 8) := by ring
      _ ≤ c / (2 * ((k + 1 : ℕ) : ℝ)) * (x + (h₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (le_trans hh₀_ge (le_add_of_nonneg_left hx_pos.le)) (by positivity)
  set i₀ : ℕ := fullAge hm n v ⟨0, hm⟩
  refine measure_inter_wait_le_of_fromEmpty (i₀ := i₀) hx_pos fun N hN => ?_
  -- Define the 5 bad events, ALL living on coordinates DISJOINT from S_pres!
  let S_presZ : Finset ℤ := Finset.univ.image (fun j : Fin m => -(fullAge hm n v j : ℤ))
  let BadInit : Set Ω := {ω | η * (n : ℝ) < (fromEmpty s (N - i₀)
    (fun i => A (i - (i₀ : ℤ)) ω) (fun i => B (i - (i₀ : ℤ)) ω)).sum}
  let OrdSet : Finset ℤ := (Finset.Ico (-(i₀ : ℤ)) 0).filter (· ∉ S_presZ)
  let BadOrdMax : Set Ω := ⋃ a ∈ OrdSet, {ω | δ' * (n : ℝ) < B a ω}
  let Pairs : Finset (ℤ × ℤ) :=
    ((Finset.Icc (-(i₀ : ℤ)) 0) ×ˢ (Finset.Icc (-(i₀ : ℤ)) 0)).filter (fun p => p.1 < p.2)
  let BadSubGap : Set Ω := ⋃ p ∈ Pairs,
    {ω | ∑ u ∈ Finset.Ico p.1 p.2, A u ω < ((p.2 - p.1 : ℤ) : ℝ) - η * (n : ℝ)}
  let BadSubServ : Set Ω := ⋃ p ∈ Pairs,
    {ω | (k : ℝ) * ((p.2 - p.1 : ℤ) : ℝ) + η * (n : ℝ) <
      ∑ u ∈ (Finset.Ico p.1 p.2).filter (· ∉ S_presZ),
        Set.indicator {ω' | B u ω' ≤ δ' * (n : ℝ)} (B u) ω}
  let BadEnvGood : Set Ω := (EnvelopeGoodEventBounded A B (k : ℝ) δ_e e₀ x h₀)ᶜ
  let BadEnvB : Set Ω := ⋃ l ∈ Finset.Icc (1 : ℕ) h₀, {ω | δ_e * (x + (l : ℝ)) < B (-(l : ℤ)) ω}
  let E_nn : Set Ω := {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}
  -- Deterministic inclusion via det_upper_case2!
  have hsub : E_pres ∩ {ω | x < (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0} ⊆
      (E_pres ∩ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB)) ∪ E_nn := by
    intro ω ⟨hp, hw⟩
    by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
    · left
      refine ⟨hp, ?_⟩
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
      have hinit_ok : (fromEmpty s (N - i₀) (fun i => A (i - (i₀ : ℤ)) ω)
          (fun i => B (i - (i₀ : ℤ)) ω)).sum ≤ η * (n : ℝ) := not_lt.mp h1
      have hord_δ' : ∀ a ∈ OrdSet, B a ω ≤ δ' * (n : ℝ) := by
        intro a ha
        by_contra hgt; push Not at hgt; exact h2 (Set.mem_biUnion ha hgt)
      have hord_ok : ∀ a : ℤ, -(i₀ : ℤ) ≤ a → a < 0 →
          (∀ j : Fin m, a ≠ -(fullAge hm n v j : ℤ)) → B a ω ≤ η * (n : ℝ) := by
        intro a ha1 ha2 hnotj
        have ha_mem : a ∈ OrdSet := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ha1, ha2⟩, by
          simp only [S_presZ, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
          exact fun j heq => hnotj j heq.symm⟩
        exact (hord_δ' a ha_mem).trans (mul_le_mul_of_nonneg_right hδ'_le_η hn_pos.le)
      have hgap_ok : ∀ a b : ℤ, -(i₀ : ℤ) ≤ a → a ≤ b → b ≤ 0 →
          ((b - a : ℤ) : ℝ) - η * (n : ℝ) ≤ ∑ u ∈ Finset.Ico a b, A u ω := by
        intro a b ha hab hb
        by_cases he : a = b
        · subst he; simp; positivity
        · have hp_mem : (a, b) ∈ Pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hab.trans hb⟩,
              Finset.mem_Icc.mpr ⟨ha.trans hab, hb⟩⟩, lt_of_le_of_ne hab he⟩
          by_contra hlt; push Not at hlt
          exact h3 (Set.mem_biUnion hp_mem hlt)
      have hserv_ok : ∀ a b : ℤ, -(i₀ : ℤ) ≤ a → a ≤ b → b ≤ 0 →
          ∑ u ∈ (Finset.Ico a b).filter (fun u => ∀ j : Fin m, u ≠ -(fullAge hm n v j : ℤ)), B u ω ≤
            (k : ℝ) * ((b - a : ℤ) : ℝ) + η * (n : ℝ) := by
        intro a b ha hab hb
        by_cases he : a = b
        · subst he; simp; positivity
        · have hp_mem : (a, b) ∈ Pairs :=
            Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha, hab.trans hb⟩,
              Finset.mem_Icc.mpr ⟨ha.trans hab, hb⟩⟩, lt_of_le_of_ne hab he⟩
          have hnot4 : ∑ u ∈ (Finset.Ico a b).filter (· ∉ S_presZ),
              Set.indicator {ω' | B u ω' ≤ δ' * (n : ℝ)} (B u) ω ≤
              (k : ℝ) * ((b - a : ℤ) : ℝ) + η * (n : ℝ) := by
            by_contra hgt; push Not at hgt; exact h4 (Set.mem_biUnion hp_mem hgt)
          have hflt_eq : (Finset.Ico a b).filter (fun u => ∀ j : Fin m, u ≠ -(fullAge hm n v j : ℤ)) =
              (Finset.Ico a b).filter (· ∉ S_presZ) := by
            ext u; simp only [Finset.mem_filter, S_presZ, Finset.mem_image, Finset.mem_univ,
              true_and, not_exists]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j heq => h2 j heq.symm⟩,
              fun ⟨h1, h2⟩ => ⟨h1, fun j heq => h2 j heq.symm⟩⟩
          rw [hflt_eq]
          have hind_eq : ∑ u ∈ (Finset.Ico a b).filter (· ∉ S_presZ), B u ω =
              ∑ u ∈ (Finset.Ico a b).filter (· ∉ S_presZ),
                Set.indicator {ω' | B u ω' ≤ δ' * (n : ℝ)} (B u) ω := by
            refine Finset.sum_congr rfl fun u hu => ?_
            have hu' := Finset.mem_filter.mp hu
            have hu_ico := Finset.mem_Ico.mp hu'.1
            have hu_ord : u ∈ OrdSet := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hu'.2⟩
            rw [Set.indicator_of_mem (show ω ∈ {ω' | B u ω' ≤ δ' * (n : ℝ)} from hord_δ' u hu_ord)]
          rw [hind_eq]; exact hnot4
      have henvB_ok : ∀ l : ℕ, 1 ≤ l → l ≤ h₀ → B (-(l : ℤ)) ω ≤ δ_e * (x + (l : ℝ)) := by
        intro l hl1 hl2
        by_contra hgt; push Not at hgt
        exact h6 (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hl1, hl2⟩) hgt)
      have henv_ok : ω ∈ EnvelopeGoodEventBounded A B (k : ℝ) δ_e e₀ x h₀ := by
        by_contra hc'; exact h5 hc'
      have henv_untrunc :
          (∀ i a : ℕ, a < i → i ≤ h₀ →
            ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), B z ω ≤ (k : ℝ) * ((i : ℝ) - a) + e₀ * (x + i)) ∧
          (∀ i a : ℕ, a < i → i ≤ h₀ →
            ((i : ℝ) - a) - e₀ * (x + i) ≤ ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A z ω) := by
        refine ⟨fun i a hai hih => ?_, henv_ok.2⟩
        have h1 := henv_ok.1 i a hai hih
        have heq : ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)),
            Set.indicator {ω' | B z ω' ≤ δ_e * (x + ((-z : ℤ) : ℝ))} (B z) ω =
            ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), B z ω := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hz' := Finset.mem_Ico.mp hz
          set l : ℕ := Int.toNat (-z)
          have hl1 : 1 ≤ l := by omega
          have hl2 : l ≤ h₀ := by omega
          have hz_eq : z = -(l : ℤ) := by omega
          have hmem : ω ∈ {ω' | B z ω' ≤ δ_e * (x + ((-z : ℤ) : ℝ))} := by
            show B z ω ≤ δ_e * (x + ((-z : ℤ) : ℝ))
            rw [hz_eq, neg_neg, Int.cast_natCast]
            exact henvB_ok l hl1 hl2
          exact Set.indicator_of_mem hmem _
        rwa [heq] at h1
      have hunder_ω : B (-(fullAge hm n v j₀ : ℤ)) ω ≤ (1 - ε) * (fullAge hm n v j₀ : ℝ) :=
        hU₁_under _ hp
      have hdet := det_upper_case2 hk hm hx_pos hη_pos hc_pos.le hc_lt1 he₀.le
        hpe.1 hpe.2.1 hpe.2.2.1 hpe.2.2.2.1 hpe.2.2.2.2.1 hpe.2.2.2.2.2.1 hpe.2.2.2.2.2.2
        hn1 hh₀_lt_n v j₀ hN (fun i => A i ω) (fun i => B i ω) hnn.1 hnn.2
        hη_eps hη_start hunder_ω (hkm.symm ▸ hinit_ok) hord_ok hgap_ok hserv_ok henv_untrunc henvB_ok
      rw [hkm] at hdet
      exact not_lt.mpr hdet hw
    · right; exact hnn
  -- Put ALL 6 bad events on ONE single finite index set S_all disjoint from S_pres!
  let S_all : Finset (ℤ ⊕ ℤ) :=
    (Finset.Ico (-(N : ℤ)) 0).image Sum.inl ∪
    ((Finset.Ico (-(N : ℤ)) 0).filter (· ∉ S_presZ)).image Sum.inr
  have hdisj_all : Disjoint S_pres S_all := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases Finset.mem_image.mp hz1 with ⟨j, _, rfl⟩
    rcases Finset.mem_union.mp hz2 with hA | hB
    · rcases Finset.mem_image.mp hA with ⟨_, _, h⟩; cases h
    · rcases Finset.mem_image.mp hB with ⟨u, hu, h⟩
      have h1 : u = -(fullAge hm n v j : ℤ) := Sum.inr.inj h
      apply (Finset.mem_filter.mp hu).2
      rw [h1]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hind_all := hQ.independent.indepFun_finset S_pres S_all hdisj_all hmeas_all
  let A_a : ℤ → (S_all → ℝ) → ℝ := fun i f => if h : Sum.inl i ∈ S_all then f ⟨Sum.inl i, h⟩ else 0
  let B_a : ℤ → (S_all → ℝ) → ℝ := fun i f => if h : Sum.inr i ∈ S_all then f ⟨Sum.inr i, h⟩ else 0
  have hAa_m : ∀ i, Measurable (A_a i) := fun i => by
    dsimp only [A_a]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
  have hBa_m : ∀ i, Measurable (B_a i) := fun i => by
    dsimp only [B_a]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
  let U_init : Set (S_all → ℝ) := {f | η * (n : ℝ) < (fromEmpty s (N - i₀)
    (fun i => A_a (i - (i₀ : ℤ)) f) (fun i => B_a (i - (i₀ : ℤ)) f)).sum}
  let U_ord : Set (S_all → ℝ) := ⋃ a ∈ OrdSet, {f | δ' * (n : ℝ) < B_a a f}
  let U_gap : Set (S_all → ℝ) := ⋃ p ∈ Pairs,
    {f | ∑ u ∈ Finset.Ico p.1 p.2, A_a u f < ((p.2 - p.1 : ℤ) : ℝ) - η * (n : ℝ)}
  let U_serv : Set (S_all → ℝ) := ⋃ p ∈ Pairs,
    {f | (k : ℝ) * ((p.2 - p.1 : ℤ) : ℝ) + η * (n : ℝ) <
      ∑ u ∈ (Finset.Ico p.1 p.2).filter (· ∉ S_presZ),
        Set.indicator {f' | B_a u f' ≤ δ' * (n : ℝ)} (B_a u) f}
  let U_envG : Set (S_all → ℝ) := (EnvelopeGoodEventBounded A_a B_a (k : ℝ) δ_e e₀ x h₀)ᶜ
  let U_envB : Set (S_all → ℝ) := ⋃ l ∈ Finset.Icc (1 : ℕ) h₀, {f | δ_e * (x + (l : ℝ)) < B_a (-(l : ℤ)) f}
  let U_bad : Set (S_all → ℝ) := U_init ∪ U_ord ∪ U_gap ∪ U_serv ∪ U_envG ∪ U_envB
  have hU_bad_m : MeasurableSet U_bad := by
    have hm1 : MeasurableSet U_init :=
      measurableSet_lt measurable_const (measurable_fromEmpty_sum s (N - i₀) (fun _ => hAa_m _) (fun _ => hBa_m _))
    have hm2 : MeasurableSet U_ord :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun a _ => measurableSet_lt measurable_const (hBa_m a)
    have hm3 : MeasurableSet U_gap :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ =>
        measurableSet_lt (Finset.measurable_sum _ fun u _ => hAa_m u) measurable_const
    have hm4 : MeasurableSet U_serv :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun p _ =>
        measurableSet_lt measurable_const (Finset.measurable_sum _ fun u _ =>
          (hBa_m u).indicator (measurableSet_le (hBa_m u) measurable_const))
    have hm5 : MeasurableSet U_envG := by
      refine MeasurableSet.compl ?_
      have heq : EnvelopeGoodEventBounded A_a B_a (k : ℝ) δ_e e₀ x h₀ =
          (⋂ i ∈ Finset.Icc (0 : ℕ) h₀, ⋂ a ∈ Finset.range i,
            {f | ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)),
                Set.indicator {f' | B_a z f' ≤ δ_e * (x + ((-z : ℤ) : ℝ))} (B_a z) f ≤
                  (k : ℝ) * ((i : ℝ) - a) + e₀ * (x + i)}) ∩
          (⋂ i ∈ Finset.Icc (0 : ℕ) h₀, ⋂ a ∈ Finset.range i,
            {f | ((i : ℝ) - a) - e₀ * (x + i) ≤ ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A_a z f}) := by
        ext f; simp only [EnvelopeGoodEventBounded, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter,
          Finset.mem_Icc, Finset.mem_range, zero_le, true_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨fun i hi a ha => h1 i a ha hi, fun i hi a ha => h2 i a ha hi⟩,
          fun ⟨h1, h2⟩ => ⟨fun i a ha hi => h1 i hi a ha, fun i a ha hi => h2 i hi a ha⟩⟩
      rw [heq]
      refine (MeasurableSet.biInter (Finset.countable_toSet _) fun i _ =>
          MeasurableSet.biInter (Finset.countable_toSet _) fun a _ =>
            measurableSet_le (Finset.measurable_sum _ fun z _ =>
              (hBa_m z).indicator (measurableSet_le (hBa_m z) measurable_const)) measurable_const).inter
        (MeasurableSet.biInter (Finset.countable_toSet _) fun i _ =>
          MeasurableSet.biInter (Finset.countable_toSet _) fun a _ =>
            measurableSet_le measurable_const (Finset.measurable_sum _ fun z _ => hAa_m z))
    have hm6 : MeasurableSet U_envB :=
      MeasurableSet.biUnion (Finset.countable_toSet _) fun l _ => measurableSet_lt measurable_const (hBa_m _)
    exact ((((hm1.union hm2).union hm3).union hm4).union hm5).union hm6
  -- Verify preimage of U_bad equals the union of the 6 bad events!
  have hpre_bad : (fun ω (q : S_all) => Sum.elim A B q.1 ω) ⁻¹' U_bad =
      BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB := by
    let X : Ω → (S_all → ℝ) := fun ω q => Sum.elim A B q.1 ω
    have hA_eq : ∀ u : ℤ, -(N : ℤ) ≤ u → u < 0 → ∀ ω, A_a u (X ω) = A u ω := fun u h1 h2 ω => by
      have hmA : Sum.inl u ∈ S_all := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_Ico.mpr ⟨h1, h2⟩))
      simp [A_a, X, hmA]
    have hB_eq : ∀ u : ℤ, -(N : ℤ) ≤ u → u < 0 → u ∉ S_presZ → ∀ ω, B_a u (X ω) = B u ω := fun u h1 h2 h3 ω => by
      have hmB : Sum.inr u ∈ S_all :=
        Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, h3⟩))
      simp [B_a, X, hmB]
    have hage_le_i₀ : ∀ j : Fin m, fullAge hm n v j ≤ i₀ := fun j => by
      dsimp only [i₀]
      rcases eq_or_lt_of_le (Nat.zero_le j.1) with h0 | hpos
      · have : j = ⟨0, hm⟩ := Fin.ext h0.symm
        rw [this]
      · exact (fullAge_strictAnti hm n v (show (⟨0, hm⟩ : Fin m) < j from hpos)).le
    have hi₀_ge_n : n ≤ i₀ := fullAge_ge_n hm n v ⟨0, hm⟩
    have h1 : X ⁻¹' U_init = BadInit := by
      ext ω; simp only [Set.mem_preimage, Set.mem_setOf_eq, U_init, BadInit]
      have hfe : fromEmpty s (N - i₀) (fun i => A_a (i - (i₀ : ℤ)) (X ω)) (fun i => B_a (i - (i₀ : ℤ)) (X ω)) =
          fromEmpty s (N - i₀) (fun i => A (i - (i₀ : ℤ)) ω) (fun i => B (i - (i₀ : ℤ)) ω) := by
        rw [fromEmpty_eq_runFrom, fromEmpty_eq_runFrom]
        have hstep : ∀ r ≤ N - i₀,
            runFrom (fun j => A_a (((j : ℤ) - ((N - i₀ : ℕ) : ℤ)) - (i₀ : ℤ)) (X ω))
              (fun j => B_a (((j : ℤ) - ((N - i₀ : ℕ) : ℤ)) - (i₀ : ℤ)) (X ω)) (List.replicate s 0) r =
            runFrom (fun j => A (((j : ℤ) - ((N - i₀ : ℕ) : ℤ)) - (i₀ : ℤ)) ω)
              (fun j => B (((j : ℤ) - ((N - i₀ : ℕ) : ℤ)) - (i₀ : ℤ)) ω) (List.replicate s 0) r := fun r hr => by
          induction r with
          | zero => rfl
          | succ t iht =>
            simp only [runFrom, iht (Nat.le_of_succ_le hr)]
            have hlt_i₀ : ((t : ℤ) - ((N - i₀ : ℕ) : ℤ)) - (i₀ : ℤ) < -(i₀ : ℤ) := by omega
            have hnot_pres : ((t : ℤ) - ((N - i₀ : ℕ) : ℤ)) - (i₀ : ℤ) ∉ S_presZ := by
              intro h; rcases Finset.mem_image.mp h with ⟨j, _, he⟩
              have := hage_le_i₀ j; omega
            rw [hA_eq _ (by omega) (by omega) ω, hB_eq _ (by omega) (by omega) hnot_pres ω]
        exact hstep (N - i₀) le_rfl
      rw [hfe]
    have h2 : X ⁻¹' U_ord = BadOrdMax := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, U_ord, BadOrdMax]
      refine exists_congr fun a => exists_congr fun ha => ?_
      have ha' := Finset.mem_filter.mp ha; have ha_i := Finset.mem_Ico.mp ha'.1
      rw [hB_eq a (by omega) ha_i.2 ha'.2 ω]
    have h3 : X ⁻¹' U_gap = BadSubGap := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, U_gap, BadSubGap]
      refine exists_congr fun p => exists_congr fun hp => ?_
      have hp' := Finset.mem_filter.mp hp; have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1
      have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2
      have hs_eq : ∑ u ∈ Finset.Ico p.1 p.2, A_a u (X ω) = ∑ u ∈ Finset.Ico p.1 p.2, A u ω :=
        Finset.sum_congr rfl fun u hu => by
          have hu' := Finset.mem_Ico.mp hu; exact hA_eq u (by omega) (by omega) ω
      rw [hs_eq]
    have h4 : X ⁻¹' U_serv = BadSubServ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, U_serv, BadSubServ]
      refine exists_congr fun p => exists_congr fun hp => ?_
      have hp' := Finset.mem_filter.mp hp; have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1
      have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2
      have hs_eq : ∑ u ∈ (Finset.Ico p.1 p.2).filter (· ∉ S_presZ),
          Set.indicator {f' | B_a u f' ≤ δ' * (n : ℝ)} (B_a u) (X ω) =
          ∑ u ∈ (Finset.Ico p.1 p.2).filter (· ∉ S_presZ),
          Set.indicator {ω' | B u ω' ≤ δ' * (n : ℝ)} (B u) ω := by
        refine Finset.sum_congr rfl fun u hu => ?_
        have hu' := Finset.mem_filter.mp hu; have hu_i := Finset.mem_Ico.mp hu'.1
        have hBu := hB_eq u (by omega) (by omega) hu'.2 ω
        by_cases hle : B u ω ≤ δ' * (n : ℝ)
        · rw [Set.indicator_of_mem (show X ω ∈ {f' | B_a u f' ≤ δ' * (n : ℝ)} by simpa [hBu] using hle),
            Set.indicator_of_mem (show ω ∈ {ω' | B u ω' ≤ δ' * (n : ℝ)} from hle), hBu]
        · rw [Set.indicator_of_notMem (show X ω ∉ {f' | B_a u f' ≤ δ' * (n : ℝ)} by simpa [hBu] using hle),
            Set.indicator_of_notMem (show ω ∉ {ω' | B u ω' ≤ δ' * (n : ℝ)} from hle)]
      rw [hs_eq]
    have h5 : X ⁻¹' U_envG = BadEnvGood := by
      ext ω; simp only [Set.mem_preimage, Set.mem_compl_iff, U_envG, BadEnvGood, EnvelopeGoodEventBounded,
        Set.mem_setOf_eq]
      refine not_congr (and_congr (forall_congr' fun i => forall_congr' fun a =>
        forall_congr' fun hai => forall_congr' fun hih => ?_)
        (forall_congr' fun i => forall_congr' fun a =>
        forall_congr' fun hai => forall_congr' fun hih => ?_))
      · have hs_eq : ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)),
            Set.indicator {f' | B_a z f' ≤ δ_e * (x + ((-z : ℤ) : ℝ))} (B_a z) (X ω) =
            ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)),
            Set.indicator {ω' | B z ω' ≤ δ_e * (x + ((-z : ℤ) : ℝ))} (B z) ω := by
          refine Finset.sum_congr rfl fun z hz => ?_
          have hz' := Finset.mem_Ico.mp hz
          have hz_not : z ∉ S_presZ := by
            intro h; rcases Finset.mem_image.mp h with ⟨j, _, he⟩
            have := fullAge_ge_n hm n v j; omega
          have hBz := hB_eq z (by omega) (by omega) hz_not ω
          by_cases hle : B z ω ≤ δ_e * (x + ((-z : ℤ) : ℝ))
          · rw [Set.indicator_of_mem (show X ω ∈ _ by simpa [hBz] using hle),
              Set.indicator_of_mem (show ω ∈ _ from hle), hBz]
          · rw [Set.indicator_of_notMem (show X ω ∉ _ by simpa [hBz] using hle),
              Set.indicator_of_notMem (show ω ∉ _ from hle)]
        rw [hs_eq]
      · have hs_eq : ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A_a z (X ω) =
            ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A z ω :=
          Finset.sum_congr rfl fun z hz => by
            have hz' := Finset.mem_Ico.mp hz; exact hA_eq z (by omega) (by omega) ω
        rw [hs_eq]
    have h6 : X ⁻¹' U_envB = BadEnvB := by
      ext ω; simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, U_envB, BadEnvB]
      refine exists_congr fun l => exists_congr fun hl => ?_
      have hl' := Finset.mem_Icc.mp hl
      have hl_not : -(l : ℤ) ∉ S_presZ := by
        intro h; rcases Finset.mem_image.mp h with ⟨j, _, he⟩
        have := fullAge_ge_n hm n v j; omega
      rw [hB_eq (-(l : ℤ)) (by omega) (by omega) hl_not ω]
    change X ⁻¹' U_bad = _
    simp only [U_bad, Set.preimage_union, h1, h2, h3, h4, h5, h6]
  have hmul_all := hind_all.measure_inter_preimage_eq_mul U₁ U_bad hU₁_m hU_bad_m
  rw [hpre_bad] at hmul_all
  -- Now bound each of the 6 bad event probabilities!
  -- (a) BadInit ≤ C_s_init * H(2 η n) ≤ C_s_init * 2 * (2 η)^(1 - α) * H(n)
  have hP_init : μ BadInit ≤ ENNReal.ofReal (C_s_init * (2 * (2 * η) ^ (1 - α)) * H (tail μ (B 0)) (n : ℝ)) := by
    have hsub1 : BadInit ⊆ {ω | ∃ M : ℕ, (1 / 2 : ℝ) * (2 * η * (n : ℝ)) <
        (fromEmpty s M (fun i => A (i + -(i₀ : ℤ)) ω) (fun i => B (i + -(i₀ : ℤ)) ω)).sum} := by
      intro ω hω
      refine ⟨N - i₀, ?_⟩
      have h1 : (1 / 2 : ℝ) * (2 * η * (n : ℝ)) = η * (n : ℝ) := by ring
      rw [h1]
      have heq : (fun i : ℤ => A (i + -(i₀ : ℤ)) ω) = (fun i : ℤ => A (i - (i₀ : ℤ)) ω) :=
        funext fun i => by rw [sub_eq_add_neg]
      have heq2 : (fun i : ℤ => B (i + -(i₀ : ℤ)) ω) = (fun i : ℤ => B (i - (i₀ : ℤ)) ω) :=
        funext fun i => by rw [sub_eq_add_neg]
      rw [heq, heq2]; exact hω
    have hshift : μ {ω | ∃ M : ℕ, (1 / 2 : ℝ) * (2 * η * (n : ℝ)) <
        (fromEmpty s M (fun i => A (i + -(i₀ : ℤ)) ω) (fun i => B (i + -(i₀ : ℤ)) ω)).sum} =
        μ {ω | ∃ M : ℕ, (1 / 2 : ℝ) * (2 * η * (n : ℝ)) <
          (fromEmpty s M (fun i => A i ω) (fun i => B i ω)).sum} := by
      let U_st : Set ((ℤ ⊕ ℤ) → ℝ) := ⋃ M : ℕ, {p | (1 / 2 : ℝ) * (2 * η * (n : ℝ)) <
        (fromEmpty s M (fun i => p (Sum.inl i)) (fun i => p (Sum.inr i))).sum}
      have hU_st_m : MeasurableSet U_st :=
        MeasurableSet.iUnion fun M => measurableSet_lt measurable_const
          (measurable_fromEmpty_sum s M (fun _ => measurable_pi_apply _) (fun _ => measurable_pi_apply _))
      have hp1 : (fun ω (j : ℤ ⊕ ℤ) => Sum.elim (fun i => A (i + -(i₀ : ℤ))) (fun i => B (i + -(i₀ : ℤ))) j ω) ⁻¹' U_st =
          {ω | ∃ M : ℕ, (1 / 2 : ℝ) * (2 * η * (n : ℝ)) <
            (fromEmpty s M (fun i => A (i + -(i₀ : ℤ)) ω) (fun i => B (i + -(i₀ : ℤ)) ω)).sum} := by
        ext ω; simp [U_st]
      have hp2 : (fun ω (j : ℤ ⊕ ℤ) => Sum.elim A B j ω) ⁻¹' U_st =
          {ω | ∃ M : ℕ, (1 / 2 : ℝ) * (2 * η * (n : ℝ)) <
            (fromEmpty s M (fun i => A i ω) (fun i => B i ω)).sum} := by
        ext ω; simp [U_st]
      rw [← hp1, ← hp2]
      exact ((queueInput_add_shift_identDistrib hQ (-(i₀ : ℤ))).measure_mem_eq hU_st_m).symm
    calc μ BadInit ≤ μ _ := measure_mono hsub1
      _ = μ {ω | ∃ M : ℕ, (1 / 2 : ℝ) * (2 * η * (n : ℝ)) <
            (fromEmpty s M (fun i => A i ω) (fun i => B i ω)).sum} := hshift
      _ ≤ ENNReal.ofReal (C_s_init * H (tail μ (B 0)) (2 * η * (n : ℝ))) := hprops.1.1.1.1.1
      _ ≤ ENNReal.ofReal (C_s_init * (2 * (2 * η) ^ (1 - α)) * H (tail μ (B 0)) (n : ℝ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          calc C_s_init * H (tail μ (B 0)) (2 * η * (n : ℝ))
              ≤ C_s_init * ((2 * (2 * η) ^ (1 - α)) * H (tail μ (B 0)) (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hprops.1.1.1.1.2 hC_s_init_pos.le
            _ = C_s_init * (2 * (2 * η) ^ (1 - α)) * H (tail μ (B 0)) (n : ℝ) := by ring
  -- (b) BadOrdMax ≤ (K * n) * F(δ' n) ≤ (2 * K * δ'^(-α)) * H(n)
  have hP_ord : μ BadOrdMax ≤ ENNReal.ofReal ((2 * K * δ' ^ (-α)) * H (tail μ (B 0)) (n : ℝ)) := by
    have hcard : (OrdSet.card : ℝ) ≤ K * (n : ℝ) := by
      have h1 : OrdSet.card ≤ i₀ :=
        (Finset.card_filter_le _ _).trans (by simp [Int.card_Ico])
      exact (by exact_mod_cast h1 : (OrdSet.card : ℝ) ≤ (i₀ : ℝ)).trans hi₀_le
    calc μ BadOrdMax
        ≤ ∑ a ∈ OrdSet, μ {ω | δ' * (n : ℝ) < B a ω} := measure_biUnion_finset_le _ _
      _ = ∑ _a ∈ OrdSet, ENNReal.ofReal (tail μ (B 0) (δ' * (n : ℝ))) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [tail, ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact (hQ.identDistribB a).measure_mem_eq measurableSet_Ioi
      _ = (OrdSet.card : ℝ≥0∞) * ENNReal.ofReal (tail μ (B 0) (δ' * (n : ℝ))) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal ((OrdSet.card : ℝ) * tail μ (B 0) (δ' * (n : ℝ))) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((K * (n : ℝ)) * tail μ (B 0) (δ' * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard (hF_nn _))
      _ ≤ ENNReal.ofReal ((2 * K * δ' ^ (-α)) * H (tail μ (B 0)) (n : ℝ)) :=
          ENNReal.ofReal_le_ofReal hprops.1.1.1.2
  -- Pair count bound: Pairs.card ≤ (K * n + 1)^2
  have hPairs_card : (Pairs.card : ℝ) ≤ (K * (n : ℝ) + 1) ^ (2 : ℕ) := by
    have h1 : Pairs.card ≤ (i₀ + 1) * (i₀ + 1) := by
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product]
      have hcard_icc : (Finset.Icc (-(i₀ : ℤ)) 0).card = i₀ + 1 := by
        rw [Int.card_Icc]; omega
      rw [hcard_icc]
    have h2 : (Pairs.card : ℝ) ≤ ((i₀ : ℝ) + 1) ^ (2 : ℕ) := by
      rw [sq]; exact_mod_cast h1
    exact h2.trans (pow_le_pow_left₀ (by positivity) (by linarith) 2)
  -- (c) BadSubGap ≤ (K n + 1)^2 * exp(-(3/4) lam η n) ≤ n^(-α) ≤ H(n)
  have hP_gap : μ BadSubGap ≤ ENNReal.ofReal (H (tail μ (B 0)) (n : ℝ)) := by
    have hterm : ∀ p ∈ Pairs,
        μ {ω | ∑ u ∈ Finset.Ico p.1 p.2, A u ω < ((p.2 - p.1 : ℤ) : ℝ) - η * (n : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(3 / 4) * lam * η * (n : ℝ))) := fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1
      have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2
      have hch := chernoff_interval_gaps hlam_pos hQ hmgf_gap (Finset.Ico p.1 p.2)
        (t := ((p.2 - p.1 : ℤ) : ℝ) - η * (n : ℝ))
      refine hch.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
      have hcard_eq : ((Finset.Ico p.1 p.2).card : ℝ) = ((p.2 - p.1 : ℤ) : ℝ) := by
        rw [Int.card_Ico]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ p.2 - p.1)
      have hcard_le : ((p.2 - p.1 : ℤ) : ℝ) ≤ K * (n : ℝ) := by
        have h1 : (p.2 - p.1 : ℤ) ≤ (i₀ : ℤ) := by omega
        exact (by exact_mod_cast h1 : ((p.2 - p.1 : ℤ) : ℝ) ≤ (i₀ : ℝ)).trans hi₀_le
      rw [hcard_eq]
      have hmid : ((p.2 - p.1 : ℤ) : ℝ) * (e_gap * lam / 2) ≤ (K * (n : ℝ)) * (e_gap * lam / 2) :=
        mul_le_mul_of_nonneg_right hcard_le (by positivity)
      have heval : (K * (n : ℝ)) * (e_gap * lam / 2) = (1 / 4) * lam * η * (n : ℝ) := by
        dsimp only [e_gap]; field_simp [(by linarith : (0 : ℝ) < K).ne']; ring
      linarith
    calc μ BadSubGap
        ≤ ∑ p ∈ Pairs, μ {ω | ∑ u ∈ Finset.Ico p.1 p.2, A u ω < ((p.2 - p.1 : ℤ) : ℝ) - η * (n : ℝ)} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ Pairs, ENNReal.ofReal (Real.exp (-(3 / 4) * lam * η * (n : ℝ))) :=
          Finset.sum_le_sum hterm
      _ = ENNReal.ofReal ((Pairs.card : ℝ) * Real.exp (-(3 / 4) * lam * η * (n : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((K * (n : ℝ) + 1) ^ (2 : ℕ) * Real.exp (-(3 / 4) * lam * η * (n : ℝ))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPairs_card (Real.exp_pos _).le)
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (-α)) := ENNReal.ofReal_le_ofReal hprops.1.1.2.1
      _ ≤ ENNReal.ofReal (H (tail μ (B 0)) (n : ℝ)) := ENNReal.ofReal_le_ofReal hprops.1.2
  -- (d) BadSubServ ≤ (K n + 1)^2 * exp(1) * n^(-(Q_pow + 3)) ≤ n^(-α) ≤ H(n)
  have hP_serv : μ BadSubServ ≤ ENNReal.ofReal (H (tail μ (B 0)) (n : ℝ)) := by
    set θ : ℝ := L' * Real.log (n : ℝ) / (n : ℝ)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn2)
    have hθ_pos : 0 < θ := div_pos (mul_pos hL'_pos hlog_pos) hn_pos
    have hterm : ∀ p ∈ Pairs,
        μ {ω | (k : ℝ) * ((p.2 - p.1 : ℤ) : ℝ) + η * (n : ℝ) <
            ∑ u ∈ (Finset.Ico p.1 p.2).filter (· ∉ S_presZ),
              Set.indicator {ω' | B u ω' ≤ δ' * (n : ℝ)} (B u) ω} ≤
          ENNReal.ofReal (Real.exp 1 * (n : ℝ) ^ (-(Q_pow + 3))) := fun p hp => by
      have hp' := Finset.mem_filter.mp hp
      have hp1 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).1
      have hp2 := Finset.mem_Icc.mp (Finset.mem_product.mp hp'.1).2
      set Sp : Finset ℤ := (Finset.Ico p.1 p.2).filter (· ∉ S_presZ)
      have hch := chernoff_interval_services hb1.le hb2 hθ_pos (by positivity : 0 ≤ δ' * (n : ℝ))
        hQ hBb_int Sp (fun _ => δ' * (n : ℝ)) (fun _ _ => by positivity) (fun _ _ => le_rfl)
        (t := (k : ℝ) * ((p.2 - p.1 : ℤ) : ℝ) + η * (n : ℝ))
      refine hch.trans (ENNReal.ofReal_le_ofReal ?_)
      have hSp_le_l : (Sp.card : ℝ) ≤ ((p.2 - p.1 : ℤ) : ℝ) := by
        have h1 : Sp.card ≤ (Finset.Ico p.1 p.2).card := Finset.card_filter_le _ _
        have h2 : ((Finset.Ico p.1 p.2).card : ℝ) = ((p.2 - p.1 : ℤ) : ℝ) := by
          rw [Int.card_Ico]; exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ p.2 - p.1)
        exact (by exact_mod_cast h1 : (Sp.card : ℝ) ≤ ((Finset.Ico p.1 p.2).card : ℝ)).trans h2.le
      have hSp_le_Kn : (Sp.card : ℝ) ≤ K * (n : ℝ) :=
        hSp_le_l.trans ((by exact_mod_cast (by omega : p.2 - p.1 ≤ (i₀ : ℤ)) : ((p.2 - p.1 : ℤ) : ℝ) ≤ (i₀ : ℝ)).trans hi₀_le)
      have hexp_M : Real.exp (θ * (δ' * (n : ℝ))) ≤ (n : ℝ) ^ ((b - 1) / 2) := by
        have h1 : θ * (δ' * (n : ℝ)) = (L' * δ') * Real.log (n : ℝ) := by
          dsimp only [θ]; field_simp [hn_pos.ne']
        rw [h1, Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hL'δ' hlog_pos.le)
      have hrem_le : (Sp.card : ℝ) * (θ ^ b * Real.exp (θ * (δ' * (n : ℝ))) * Mb) ≤ 1 := by
        have hθb : θ ^ b = (L' * Real.log (n : ℝ)) ^ b * (n : ℝ) ^ (-b) := by
          dsimp only [θ]
          rw [Real.div_rpow (mul_nonneg hL'_pos.le hlog_pos.le) hn_pos.le,
            div_eq_mul_inv, ← Real.rpow_neg hn_pos.le]
        have hpow_comb : (n : ℝ) * ((n : ℝ) ^ (-b) * (n : ℝ) ^ ((b - 1) / 2)) =
            (n : ℝ) ^ (-(b - 1) / 2) := by
          rw [← Real.rpow_add hn_pos, ← Real.rpow_one_add' hn_pos.le (by linarith)]
          congr 1; ring
        calc (Sp.card : ℝ) * (θ ^ b * Real.exp (θ * (δ' * (n : ℝ))) * Mb)
            ≤ (K * (n : ℝ)) * (θ ^ b * (n : ℝ) ^ ((b - 1) / 2) * Mb) := by
              have h1 := mul_le_mul_of_nonneg_left hexp_M (Real.rpow_nonneg hθ_pos.le b)
              have h2 := mul_le_mul_of_nonneg_right h1 hMb_nn
              exact mul_le_mul hSp_le_Kn h2 (by positivity) (by positivity)
          _ = K * (L' * Real.log (n : ℝ)) ^ b *
                ((n : ℝ) * ((n : ℝ) ^ (-b) * (n : ℝ) ^ ((b - 1) / 2))) * Mb := by rw [hθb]; ring
          _ = K * (L' * Real.log (n : ℝ)) ^ b * (n : ℝ) ^ (-(b - 1) / 2) * Mb := by rw [hpow_comb]
          _ ≤ 1 := hprops.1.1.2.2.1
      have hlead : -θ * ((k : ℝ) * ((p.2 - p.1 : ℤ) : ℝ) + η * (n : ℝ)) +
          (Sp.card : ℝ) * (θ * (k : ℝ)) ≤ -(Q_pow + 3) * Real.log (n : ℝ) := by
        have h1 : (Sp.card : ℝ) * (θ * (k : ℝ)) ≤ ((p.2 - p.1 : ℤ) : ℝ) * (θ * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hSp_le_l (by positivity)
        have h2 : θ * (η * (n : ℝ)) = (Q_pow + 3) * Real.log (n : ℝ) := by
          dsimp only [θ, L']; field_simp [hn_pos.ne', hη_pos.ne']
        linarith
      have htot : -θ * ((k : ℝ) * ((p.2 - p.1 : ℤ) : ℝ) + η * (n : ℝ)) +
          (Sp.card : ℝ) * (θ * (k : ℝ) + θ ^ b * Real.exp (θ * (δ' * (n : ℝ))) * Mb) ≤
          1 + -(Q_pow + 3) * Real.log (n : ℝ) := by
        rw [mul_add]; linarith
      calc Real.exp (-θ * ((k : ℝ) * ((p.2 - p.1 : ℤ) : ℝ) + η * (n : ℝ)) +
              (Sp.card : ℝ) * (θ * (k : ℝ) + θ ^ b * Real.exp (θ * (δ' * (n : ℝ))) * Mb))
          ≤ Real.exp (1 + -(Q_pow + 3) * Real.log (n : ℝ)) := Real.exp_le_exp.mpr htot
        _ = Real.exp 1 * Real.exp (-(Q_pow + 3) * Real.log (n : ℝ)) := Real.exp_add _ _
        _ = Real.exp 1 * (n : ℝ) ^ (-(Q_pow + 3)) := by
            rw [Real.rpow_def_of_pos hn_pos, mul_comm (Real.log (n : ℝ))]
    calc μ BadSubServ
        ≤ ∑ p ∈ Pairs, μ {ω | (k : ℝ) * ((p.2 - p.1 : ℤ) : ℝ) + η * (n : ℝ) <
            ∑ u ∈ (Finset.Ico p.1 p.2).filter (· ∉ S_presZ),
              Set.indicator {ω' | B u ω' ≤ δ' * (n : ℝ)} (B u) ω} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _p ∈ Pairs, ENNReal.ofReal (Real.exp 1 * (n : ℝ) ^ (-(Q_pow + 3))) := Finset.sum_le_sum hterm
      _ = ENNReal.ofReal ((Pairs.card : ℝ) * (Real.exp 1 * (n : ℝ) ^ (-(Q_pow + 3)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      _ ≤ ENNReal.ofReal ((K * (n : ℝ) + 1) ^ (2 : ℕ) * (Real.exp 1 * (n : ℝ) ^ (-(Q_pow + 3)))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hPairs_card (by positivity))
      _ ≤ ENNReal.ofReal ((n : ℝ) ^ (-α)) := ENNReal.ofReal_le_ofReal hprops.1.1.2.2.2
      _ ≤ ENNReal.ofReal (H (tail μ (B 0)) (n : ℝ)) := ENNReal.ofReal_le_ofReal hprops.1.2
  -- (e) BadEnvGood ≤ C_env * x^(-α) ≤ C_env * H(x)
  have hP_envG : μ BadEnvGood ≤ ENNReal.ofReal (C_env * H (tail μ (B 0)) x) := by
    have hsubG : BadEnvGood ⊆ (EnvelopeGoodEvent A B (k : ℝ) δ_e e₀ x)ᶜ :=
      Set.compl_subset_compl.mpr (envelopeGoodEvent_subset_bounded A B (k : ℝ) δ_e e₀ x h₀)
    exact (measure_mono hsubG).trans (henv_x.trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpoly_x hC_env_pos.le)))
  -- (f) BadEnvB ≤ ∑_{l=1}^{h₀} F(δ_e (x + l)) ≤ C_tail_e * H(x)
  have hP_envB : μ BadEnvB ≤ ENNReal.ofReal (C_tail_e * H (tail μ (B 0)) x) := by
    calc μ BadEnvB
        ≤ ∑ l ∈ Finset.Icc (1 : ℕ) h₀, μ {ω | δ_e * (x + (l : ℝ)) < B (-(l : ℤ)) ω} :=
          measure_biUnion_finset_le _ _
      _ = ∑ l ∈ Finset.Icc (1 : ℕ) h₀, ENNReal.ofReal (tail μ (B 0) (δ_e * (x + (l : ℝ)))) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [tail, ENNReal.ofReal_toReal (measure_ne_top μ _)]
          exact (hQ.identDistribB _).measure_mem_eq measurableSet_Ioi
      _ ≤ ∑' d : ℕ, ENNReal.ofReal (tail μ (B 0) (δ_e * (x + ((d + 1 : ℕ) : ℝ)))) := by
          have h1 : ∑ l ∈ Finset.Icc (1 : ℕ) h₀, ENNReal.ofReal (tail μ (B 0) (δ_e * (x + (l : ℝ)))) =
              ∑ d ∈ Finset.range h₀, ENNReal.ofReal (tail μ (B 0) (δ_e * (x + ((d + 1 : ℕ) : ℝ)))) := by
            refine Finset.sum_bij (fun l _ => l - 1) ?_ ?_ ?_ ?_
            · intro l hl; rw [Finset.mem_Icc] at hl; rw [Finset.mem_range]; omega
            · intro l₁ hl₁ l₂ hl₂ h; rw [Finset.mem_Icc] at hl₁ hl₂; omega
            · intro d hd; rw [Finset.mem_range] at hd
              exact ⟨d + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro l hl; rw [Finset.mem_Icc] at hl; congr 4; exact_mod_cast (by omega : l = l - 1 + 1)
          rw [h1]
          exact ENNReal.sum_le_tsum (Finset.range h₀)
      _ ≤ ENNReal.ofReal (C_tail_e * H (tail μ (B 0)) x) := htail_x
  -- Sum all 6 bad probabilities!
  have hbad_sum : μ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB) ≤
      ENNReal.ofReal (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x)) := by
    have h6 : μ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB) ≤
        μ BadInit + μ BadOrdMax + μ BadSubGap + μ BadSubServ + μ BadEnvGood + μ BadEnvB := by
      calc μ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB)
          ≤ μ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood) + μ BadEnvB := measure_union_le _ _
        _ ≤ μ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ) + μ BadEnvGood + μ BadEnvB := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ (BadInit ∪ BadOrdMax ∪ BadSubGap) + μ BadSubServ + μ BadEnvGood + μ BadEnvB := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ (BadInit ∪ BadOrdMax) + μ BadSubGap + μ BadSubServ + μ BadEnvGood + μ BadEnvB := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ BadInit + μ BadOrdMax + μ BadSubGap + μ BadSubServ + μ BadEnvGood + μ BadEnvB := by
            gcongr; exact measure_union_le _ _
    have hHn_nn : 0 ≤ H (tail μ (B 0)) (n : ℝ) := mul_nonneg hn_pos.le (hF_nn _)
    have hHx_nn : 0 ≤ H (tail μ (B 0)) x := mul_nonneg hx_pos.le (hF_nn _)
    calc μ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB)
        ≤ ENNReal.ofReal (C_s_init * (2 * (2 * η) ^ (1 - α)) * H (tail μ (B 0)) (n : ℝ)) +
          ENNReal.ofReal ((2 * K * δ' ^ (-α)) * H (tail μ (B 0)) (n : ℝ)) +
          ENNReal.ofReal (H (tail μ (B 0)) (n : ℝ)) +
          ENNReal.ofReal (H (tail μ (B 0)) (n : ℝ)) +
          ENNReal.ofReal (C_env * H (tail μ (B 0)) x) +
          ENNReal.ofReal (C_tail_e * H (tail μ (B 0)) x) :=
          h6.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hP_init hP_ord) hP_gap) hP_serv) hP_envG) hP_envB)
      _ = ENNReal.ofReal (C_n * H (tail μ (B 0)) (n : ℝ) + C_x * H (tail μ (B 0)) x) := by
          have ha1 : 0 ≤ C_s_init * (2 * (2 * η) ^ (1 - α)) * H (tail μ (B 0)) (n : ℝ) :=
            mul_nonneg (mul_nonneg hC_s_init_pos.le (mul_nonneg (by norm_num) (Real.rpow_nonneg (by linarith) _))) hHn_nn
          have ha2 : 0 ≤ (2 * K * δ' ^ (-α)) * H (tail μ (B 0)) (n : ℝ) :=
            mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (Real.rpow_nonneg hδ'_pos.le _)) hHn_nn
          have ha5 : 0 ≤ C_env * H (tail μ (B 0)) x := mul_nonneg hC_env_pos.le hHx_nn
          have ha6 : 0 ≤ C_tail_e * H (tail μ (B 0)) x := mul_nonneg hC_tail_e_pos.le hHx_nn
          rw [← ENNReal.ofReal_add ha1 ha2, ← ENNReal.ofReal_add (add_nonneg ha1 ha2) hHn_nn,
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg ha1 ha2) hHn_nn) hHn_nn,
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg ha1 ha2) hHn_nn) hHn_nn) ha5,
            ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg (add_nonneg ha1 ha2) hHn_nn) hHn_nn) ha5) ha6]
          congr 1; dsimp only [C_n, C_x]; ring
      _ ≤ ENNReal.ofReal (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : C_n * H (tail μ (B 0)) (n : ℝ) ≤ C_under * H (tail μ (B 0)) (n : ℝ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hHn_nn
          have h2 : C_x * H (tail μ (B 0)) x ≤ C_under * H (tail μ (B 0)) x :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hHx_nn
          linarith
  calc μ (E_pres ∩ {ω | x < (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0})
      ≤ μ ((E_pres ∩ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB)) ∪ E_nn) :=
        measure_mono hsub
    _ ≤ μ (E_pres ∩ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB)) + μ E_nn :=
        measure_union_le _ _
    _ = μ E_pres * μ (BadInit ∪ BadOrdMax ∪ BadSubGap ∪ BadSubServ ∪ BadEnvGood ∪ BadEnvB) := by
        rw [hnull, add_zero, hmul_all]
    _ ≤ μ E_pres * ENNReal.ofReal (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x)) :=
        mul_le_mul_right hbad_sum _

end ProbabilisticUpperBounds

section LongAgesUpperBound

/-- Unified termwise/band upper bound (`paper/long-ages.tex`, `\eqref{eq:long-upper}` and last sentence):
    For fixed `0 < δ ≤ 1/2`, there exists `C_K > 0` (independent of `ε, K, L, θ, P`), and for fixed
    `0 < ε < 1/4`, `2 < K`, there exist `L₀ ≥ 1` and `C_err > 0` (independent of `L, θ, P`) such that
    for every `θ > 0` and every `L ≥ L₀`, eventually as `x → ∞`, for EVERY predicate `P : ℕ → Prop`
    with `∀ n, P n → L * x < (n : ℝ)`:
    `P(D > x, n ∈ P) ≤ (b_m (1 - ε)^(-m α) + C_K * K^(-(α - 1)/2) + θ) * S_band(P, 1 - ε) +
      C_err * (H(L x)^m * H(x) + H(L x)^(m + 1))`. -/
theorem long_ages_upper_band {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℤ → Ω → ℝ} {s k : ℕ} {α δ : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α)
    (hδ : 0 < δ)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    let m := s - k
    let hm : 0 < m := by omega
    ∃ C_K > 0, ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ K : ℝ, 2 < K →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ C_err > 0, ∀ θ > 0, ∀ L ≥ L₀,
        ∀ᶠ x : ℝ in atTop, ∀ (P : ℕ → Prop), (∀ n : ℕ, P n → L * x < (n : ℝ)) →
          μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩
            {ω | mthOldestCoarseIn δ x P hm B ω}) ≤
            (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ) *
              Sband μ k m A B P (1 - ε) x +
            C_err * (H (tail μ (B 0)) (L * x) ^ m * H (tail μ (B 0)) x +
              H (tail μ (B 0)) (L * x) ^ (m + 1)) := by
  set m : ℕ := s - k
  have hm : 0 < m := by dsimp only [m]; omega
  have hm1 : 1 ≤ m := hm
  have hanti : Antitone (tail μ (B 0)) := tail_antitone μ (B 0)
  have hF_nn : ∀ t, 0 ≤ tail μ (B 0) t := fun t => tail_nonneg μ (B 0) t
  -- Obtain C_K independent of ε, K, L, θ, P!
  have hC_K_ex : ∃ C_K > 0, ∃ n_K : ℕ, ∀ K : ℝ, 2 ≤ K → ∀ n : ℕ, n_K ≤ n →
      tail μ (B 0) (δ * (n : ℝ)) * (∑' v : OrderedAbove (m - 1) n,
        if K * (n : ℝ) < (fullAge hm n v ⟨0, hm⟩ : ℝ) then
          ∏ j : Fin (m - 1), tail μ (B 0) (δ * (v.1 j : ℝ)) else 0) ≤
        C_K * K ^ (-(α - 1) / 2) * (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) := by
    by_cases hm2 : 2 ≤ m
    · obtain ⟨C_K, hC_K_pos, n_K, hK_bd⟩ := orderedAgeWeight_gt_K_le hα hδ hm2 hanti hF_nn hF
      refine ⟨C_K, hC_K_pos, n_K, fun K hK n hn => ?_⟩
      have heq : ∀ v : OrderedAbove (m - 1) n,
          fullAge hm n v ⟨0, hm⟩ = v.1 ⟨0, by omega⟩ := fun v => by
        simp [fullAge, show 0 < m - 1 by omega]
      simp_rw [heq]
      exact hK_bd K hK n hn
    · have hm_eq1 : m = 1 := by omega
      refine ⟨1, one_pos, 1, fun K hK n hn => ?_⟩
      have h0 : ∀ v : OrderedAbove (m - 1) n, ¬ (K * (n : ℝ) < (fullAge hm n v ⟨0, hm⟩ : ℝ)) := fun v => by
        have hfa : fullAge hm n v ⟨0, hm⟩ = n := by simp [fullAge, hm_eq1]
        rw [hfa]; push Not
        have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
        nlinarith only [hK, this]
      simp_rw [if_neg (h0 _), tsum_zero, mul_zero]
      have hHn_nn : 0 ≤ H (tail μ (B 0)) (n : ℝ) := mul_nonneg (Nat.cast_nonneg _) (hF_nn _)
      exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg (by linarith) _))
        (div_nonneg (pow_nonneg hHn_nn m) (Nat.cast_nonneg _))
  obtain ⟨C_K, hC_K_pos, n_K, hK_bd⟩ := hC_K_ex
  -- Coarse weight constant W_δ independent of ε, K, L, θ, P
  have hwt_δ := orderedAgeWeight_asymp hα hδ hm1 hanti hF_nn hF
  set W_δ : ℝ := bm m (α - 1) * δ ^ (-(m : ℝ) * α) + 1
  have hW_δ_pos : 0 < W_δ := by
    have hbm_pos : 0 < bm m (α - 1) := by
      unfold bm; positivity [Nat.factorial_pos (m - 1), show (0 : ℝ) < α - 1 by linarith]
    have hδr : 0 < δ ^ (-(m : ℝ) * α) := Real.rpow_pos_of_pos hδ _
    dsimp only [W_δ]; positivity
  -- Summation constants C_sum0 (j = m) and C_sum1 (j = m + 1)
  obtain ⟨C_sum0, hC_sum0_pos, hev_sum0⟩ := sum_H_pow_div_n_O_H_pow (j := m) hα hm1 hanti hF_nn hF
  obtain ⟨C_sum1, hC_sum1_pos, hev_sum1⟩ := sum_H_pow_div_n_O_H_pow (j := m + 1) hα (by omega) hanti hF_nn hF
  -- Summability of F(δ * i)
  have hsum_Fδ : Summable (fun i : ℕ => tail μ (B 0) (δ * (i : ℝ))) := by
    obtain ⟨C, _, hev⟩ := riemann_tail_sum_O_H hα hδ hanti hF_nn hF
    obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hev
    set M : ℕ := ⌈max y₀ 1⌉₊
    have hlt : (∑' d : ℕ, ENNReal.ofReal (tail μ (B 0) (δ * ((M : ℝ) + ((d + 1 : ℕ) : ℝ))))) < ∞ :=
      lt_of_le_of_lt (hy₀ (M : ℝ) (le_trans (le_max_left _ _) (Nat.le_ceil _))) ENNReal.ofReal_lt_top
    have hs : Summable (fun d : ℕ => tail μ (B 0) (δ * ((M + 1 + d : ℕ) : ℝ))) := by
      have h1 := ENNReal.summable_toReal hlt.ne
      refine h1.congr fun d => ?_; rw [ENNReal.toReal_ofReal (hF_nn _)]; congr 2; push_cast; ring
    exact (summable_nat_add_iff (M + 1)).mp (hs.congr fun d => by congr 2; push_cast; ring)
  refine ⟨C_K, hC_K_pos, fun ε hε hε_small K hK => ?_⟩
  have h1mε_pos : 0 < 1 - ε := by linarith
  -- Obtain Case 1 and Case 2 probabilistic bounds
  obtain ⟨C_init, hC_init_pos, hev_c1⟩ := prob_upper_case1 hk hks hα hε (by linarith) hQ hF
  obtain ⟨C_under, hC_under_pos, N_under, hev_c2⟩ := prob_upper_case2 hk hks hα hε hε_small hK hQ hF
  have hwt_1mε := orderedAgeWeight_asymp hα h1mε_pos hm1 hanti hF_nn hF
  have hsum_F1 : Summable (fun i : ℕ => tail μ (B 0) ((1 - ε) * (i : ℝ))) := by
    obtain ⟨C, _, hev⟩ := riemann_tail_sum_O_H hα h1mε_pos hanti hF_nn hF
    obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hev
    set M : ℕ := ⌈max y₀ 1⌉₊
    have hlt : (∑' d : ℕ, ENNReal.ofReal (tail μ (B 0) ((1 - ε) * ((M : ℝ) + ((d + 1 : ℕ) : ℝ))))) < ∞ :=
      lt_of_le_of_lt (hy₀ (M : ℝ) (le_trans (le_max_left _ _) (Nat.le_ceil _))) ENNReal.ofReal_lt_top
    have hs : Summable (fun d : ℕ => tail μ (B 0) ((1 - ε) * ((M + 1 + d : ℕ) : ℝ))) := by
      have h1 := ENNReal.summable_toReal hlt.ne
      refine h1.congr fun d => ?_; rw [ENNReal.toReal_ofReal (hF_nn _)]; congr 2; push_cast; ring
    exact (summable_nat_add_iff (M + 1)).mp (hs.congr fun d => by congr 2; push_cast; ring)
  -- Define C_err independent of L, θ, P
  set W_1mε : ℝ := bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + 1
  set C_H0 : ℝ := (W_1mε + C_K * K ^ (-(α - 1) / 2)) * C_init + (m : ℝ) * W_δ * C_under
  set C_H1 : ℝ := (m : ℝ) * W_δ * C_under
  set C_err : ℝ := max (C_H0 * C_sum0) (C_H1 * C_sum1)
  have hC_err_pos : 0 < C_err := by
    have h1 : 0 < C_H1 * C_sum1 := by positivity
    exact lt_of_lt_of_le h1 (le_max_right _ _)
  refine ⟨1, le_rfl, C_err, hC_err_pos, fun θ hθ L hL => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le one_pos hL
  -- Threshold N_min : ℕ for weight bounds and Case 2
  have hwt1_ev := hwt_1mε.eventually (gt_mem_nhds (by
    have hmin : 0 < min θ 1 := lt_min hθ one_pos
    linarith : bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) <
      bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + min θ 1))
  have hwtδ_ev := hwt_δ.eventually (gt_mem_nhds (by linarith :
    bm m (α - 1) * δ ^ (-(m : ℝ) * α) < W_δ))
  have hF_nat := tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)
  have hev_n := ((hwt1_ev.and hwtδ_ev).and hF_nat).and (eventually_ge_atTop (max 1 (max n_K N_under)))
  rcases eventually_atTop.mp hev_n with ⟨N_min, hN_min⟩
  have hLx_atTop : Tendsto (fun x : ℝ => L * x) atTop atTop :=
    Tendsto.const_mul_atTop hL_pos tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hev_c1, hev_c2,
    hLx_atTop.eventually (eventually_ge_atTop (N_min : ℝ)),
    hLx_atTop.eventually hev_sum0,
    hLx_atTop.eventually hev_sum1] with x hx_pos hc1_x hc2_x hLx_ge hsum0_x hsum1_x
  intro P hP_gt
  classical
  -- Cover {D > x} ∩ {mthOldestCoarseIn δ x P} by ⋃ n with P n, ⋃ v : OrderedAbove (m - 1) n, E_coarse(n, v) ∩ {D > x}
  let EvTuple : (n : ℕ) → OrderedAbove (m - 1) n → Set Ω := fun n v =>
    (⋂ j : Fin m, {ω | δ * (x + (fullAge hm n v j : ℝ)) < B (-(fullAge hm n v j : ℤ)) ω}) ∩
      {ω | ENNReal.ofReal x < wait s A B ω}
  have hcov : ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseIn δ x P hm B ω}) ⊆
      ⋃ p : Σ n : {n : ℕ // P n}, OrderedAbove (m - 1) n.1, EvTuple p.1.1 p.2 := by
    rintro ω ⟨hD, ord, hco, _, hPn⟩
    set n_val : ℕ := ord.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
    let v_val : OrderedAbove (m - 1) n_val :=
      ⟨fun j => ord.1 ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le m 1)⟩,
        fun a b hab => ord.2.1 hab,
        fun j => ord.2.1 (show (⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le m 1)⟩ : Fin m) <
          ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ from by change j.1 < m - 1; exact j.2)⟩
    have hfa_eq : ∀ j : Fin m, fullAge hm n_val v_val j = ord.1 j := fun j => by
      dsimp only [fullAge, v_val]
      split_ifs with h
      · rfl
      · dsimp only [n_val]
        have hj_eq : (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m) = j :=
          Fin.ext (by change m - 1 = j.1; have hj2 : j.1 < m := j.2; omega)
        rw [hj_eq]
    refine Set.mem_iUnion.mpr ⟨⟨⟨n_val, hPn⟩, v_val⟩, Set.mem_iInter.mpr fun j => ?_, hD⟩
    rw [hfa_eq j]; exact hco j
  -- Helper: exact product measure of a box on S_pres
  have hprod_box : ∀ (n : ℕ) (v : OrderedAbove (m - 1) n) (c_lo : Fin m → ℝ),
      μ (⋂ j : Fin m, {ω | c_lo j < B (-(fullAge hm n v j : ℤ)) ω}) =
        ∏ j : Fin m, ENNReal.ofReal (tail μ (B 0) (c_lo j)) := fun n v c_lo => by
    have hindB : iIndepFun (fun j : Fin m => B (-(fullAge hm n v j : ℤ))) μ := by
      have hinj : Function.Injective (fun j : Fin m => Sum.inr (-(fullAge hm n v j : ℤ)) : Fin m → ℤ ⊕ ℤ) := by
        intro j₁ j₂ heq
        have h1 : (fullAge hm n v j₁ : ℤ) = (fullAge hm n v j₂ : ℤ) := by have := Sum.inr.inj heq; omega
        exact (fullAge_strictAnti hm n v).injective (by exact_mod_cast h1)
      exact hQ.independent.precomp hinj
    have hpre : (⋂ j : Fin m, {ω | c_lo j < B (-(fullAge hm n v j : ℤ)) ω}) =
        ⋂ j ∈ (Finset.univ : Finset (Fin m)),
          (fun ω => B (-(fullAge hm n v j : ℤ)) ω) ⁻¹' Set.Ioi (c_lo j) := by ext ω; simp
    rw [hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindB Finset.univ
      (sets := fun j => Set.Ioi (c_lo j)) (fun _ _ => measurableSet_Ioi)]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [tail, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact (hQ.identDistribB _).measure_mem_eq measurableSet_Ioi
  -- Split each EvTuple n v into:
  --  (1) i₀ > K * n -> Case 1 with coarse threshold δ * fullAge j
  --  (2) i₀ ≤ K * n -> (2a) all B(-fullAge j) > (1 - ε) * fullAge j (Case 1)
  --                  ∪ (2b) ⋃ j₀, coarse ∧ B(-fullAge j₀) ≤ (1 - ε) * fullAge j₀ (Case 2)
  have htuple_ub : ∀ (n : ℕ), P n → ∀ v : OrderedAbove (m - 1) n,
      μ (EvTuple n v) ≤
        if K * (n : ℝ) < (fullAge hm n v ⟨0, hm⟩ : ℝ) then
          ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n v j : ℝ))) *
            (critProb μ k n A B (1 - ε) x + C_init * H (tail μ (B 0)) x))
        else
          ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) ((1 - ε) * (fullAge hm n v j : ℝ))) *
              (critProb μ k n A B (1 - ε) x + C_init * H (tail μ (B 0)) x) +
            (m : ℝ) * (∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n v j : ℝ))) *
              (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x))) := by
    intro n hPn v
    have hn_gt : L * x < (n : ℝ) := hP_gt n hPn
    have hn_ge : N_min ≤ n := by
      have : (N_min : ℝ) < (n : ℝ) := lt_of_le_of_lt hLx_ge hn_gt
      exact_mod_cast this.le
    have hprops := hN_min n hn_ge
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hprops.2
    have hn_under : N_under ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hprops.2
    let S_pres : Finset (ℤ ⊕ ℤ) := Finset.univ.image (fun j : Fin m => Sum.inr (-(fullAge hm n v j : ℤ)))
    let X_p : Ω → (S_pres → ℝ) := fun ω q => Sum.elim A B q.1 ω
    have hHx_nn : 0 ≤ H (tail μ (B 0)) x := mul_nonneg hx_pos.le (hF_nn _)
    have hHn_nn : 0 ≤ H (tail μ (B 0)) (n : ℝ) := mul_nonneg (Nat.cast_nonneg _) (hF_nn _)
    have hcrit_nn : 0 ≤ critProb μ k n A B (1 - ε) x := measureReal_nonneg
    split_ifs with hgtK
    · -- Case 1a: i₀ > K * n
      let U_c : Set (S_pres → ℝ) := ⋂ j : Fin m,
        {f | δ * (fullAge hm n v j : ℝ) <
          f ⟨Sum.inr (-(fullAge hm n v j : ℤ)), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩}
      have hU_c_m : MeasurableSet U_c :=
        MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply _)
      have hsub_c : EvTuple n v ⊆ (X_p ⁻¹' U_c) ∩ {ω | ENNReal.ofReal x < wait s A B ω} := by
        intro ω ⟨hco, hD⟩
        refine ⟨Set.mem_iInter.mpr fun j => ?_, hD⟩
        have h1 := Set.mem_iInter.mp hco j
        have h2 : δ * (fullAge hm n v j : ℝ) < δ * (x + (fullAge hm n v j : ℝ)) := by nlinarith only [hδ, hx_pos]
        exact lt_trans h2 h1
      have hc1 := hc1_x n hn1 v U_c hU_c_m
      have hpre_eq : X_p ⁻¹' U_c = ⋂ j : Fin m, {ω | δ * (fullAge hm n v j : ℝ) < B (-(fullAge hm n v j : ℤ)) ω} := by
        ext ω; simp [U_c, X_p]
      calc μ (EvTuple n v)
          ≤ μ ((X_p ⁻¹' U_c) ∩ {ω | ENNReal.ofReal x < wait s A B ω}) := measure_mono hsub_c
        _ ≤ μ (X_p ⁻¹' U_c) * (ENNReal.ofReal (critProb μ k n A B (1 - ε) x) +
              ENNReal.ofReal (C_init * H (tail μ (B 0)) x)) := hc1
        _ = (∏ j : Fin m, ENNReal.ofReal (tail μ (B 0) (δ * (fullAge hm n v j : ℝ)))) *
              ENNReal.ofReal (critProb μ k n A B (1 - ε) x + C_init * H (tail μ (B 0)) x) := by
            rw [hpre_eq, hprod_box, ← ENNReal.ofReal_add hcrit_nn (by positivity)]
        _ = ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n v j : ℝ))) *
              (critProb μ k n A B (1 - ε) x + C_init * H (tail μ (B 0)) x)) := by
            rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => hF_nn _),
              ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => hF_nn _)]
    · -- Case 1b + Case 2: i₀ ≤ K * n
      push Not at hgtK
      let U_hi : Set (S_pres → ℝ) := ⋂ j : Fin m,
        {f | (1 - ε) * (fullAge hm n v j : ℝ) <
          f ⟨Sum.inr (-(fullAge hm n v j : ℤ)), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩}
      have hU_hi_m : MeasurableSet U_hi :=
        MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply _)
      let U_u : Fin m → Set (S_pres → ℝ) := fun j₀ =>
        (⋂ j : Fin m, {f | δ * (fullAge hm n v j : ℝ) <
            f ⟨Sum.inr (-(fullAge hm n v j : ℤ)), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩}) ∩
        {f | f ⟨Sum.inr (-(fullAge hm n v j₀ : ℤ)), Finset.mem_image_of_mem _ (Finset.mem_univ j₀)⟩ ≤
            (1 - ε) * (fullAge hm n v j₀ : ℝ)}
      have hU_u_m : ∀ j₀ : Fin m, MeasurableSet (U_u j₀) := fun j₀ =>
        (MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply _)).inter
          (measurableSet_le (measurable_pi_apply _) measurable_const)
      have hsub_sp : EvTuple n v ⊆
          ((X_p ⁻¹' U_hi) ∩ {ω | ENNReal.ofReal x < wait s A B ω}) ∪
          ⋃ j₀ : Fin m, ((X_p ⁻¹' U_u j₀) ∩ {ω | ENNReal.ofReal x < wait s A B ω}) := by
        intro ω ⟨hco, hD⟩
        by_cases hall : ∀ j : Fin m, (1 - ε) * (fullAge hm n v j : ℝ) < B (-(fullAge hm n v j : ℤ)) ω
        · left; exact ⟨Set.mem_iInter.mpr hall, hD⟩
        · push Not at hall
          rcases hall with ⟨j₀, hj₀⟩
          right
          refine Set.mem_iUnion.mpr ⟨j₀, ⟨Set.mem_iInter.mpr fun j => ?_, hj₀⟩, hD⟩
          have h1 := Set.mem_iInter.mp hco j
          have h2 : δ * (fullAge hm n v j : ℝ) < δ * (x + (fullAge hm n v j : ℝ)) := by nlinarith only [hδ, hx_pos]
          exact lt_trans h2 h1
      have hbd_hi : μ ((X_p ⁻¹' U_hi) ∩ {ω | ENNReal.ofReal x < wait s A B ω}) ≤
          ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) ((1 - ε) * (fullAge hm n v j : ℝ))) *
            (critProb μ k n A B (1 - ε) x + C_init * H (tail μ (B 0)) x)) := by
        have hc1 := hc1_x n hn1 v U_hi hU_hi_m
        have hpre : X_p ⁻¹' U_hi = ⋂ j : Fin m, {ω | (1 - ε) * (fullAge hm n v j : ℝ) <
            B (-(fullAge hm n v j : ℤ)) ω} := by ext ω; simp [U_hi, X_p]
        refine hc1.trans_eq ?_
        rw [hpre, hprod_box, ← ENNReal.ofReal_add hcrit_nn (by positivity),
          ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => hF_nn _),
          ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => hF_nn _)]
      have hbd_u : ∀ j₀ : Fin m, μ ((X_p ⁻¹' U_u j₀) ∩ {ω | ENNReal.ofReal x < wait s A B ω}) ≤
          ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n v j : ℝ))) *
            (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x))) := fun j₀ => by
        have hc2 := hc2_x n hn_under v hgtK j₀ (U_u j₀) (hU_u_m j₀) (fun _ hf => hf.2)
        have hU_le : μ (X_p ⁻¹' U_u j₀) ≤
            ∏ j : Fin m, ENNReal.ofReal (tail μ (B 0) (δ * (fullAge hm n v j : ℝ))) := by
          rw [← hprod_box n v (fun j => δ * (fullAge hm n v j : ℝ))]
          exact measure_mono fun ω hω => Set.mem_iInter.mpr fun j => Set.mem_iInter.mp hω.1 j
        calc μ ((X_p ⁻¹' U_u j₀) ∩ {ω | ENNReal.ofReal x < wait s A B ω})
            ≤ μ (X_p ⁻¹' U_u j₀) * ENNReal.ofReal (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x)) := hc2
          _ ≤ (∏ j : Fin m, ENNReal.ofReal (tail μ (B 0) (δ * (fullAge hm n v j : ℝ)))) *
                ENNReal.ofReal (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x)) :=
              mul_le_mul_left hU_le _
          _ = ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n v j : ℝ))) *
                (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x))) := by
              rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => hF_nn _),
                ← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => hF_nn _)]
      calc μ (EvTuple n v)
          ≤ μ (((X_p ⁻¹' U_hi) ∩ {ω | ENNReal.ofReal x < wait s A B ω}) ∪
              ⋃ j₀ : Fin m, ((X_p ⁻¹' U_u j₀) ∩ {ω | ENNReal.ofReal x < wait s A B ω})) := measure_mono hsub_sp
        _ ≤ μ ((X_p ⁻¹' U_hi) ∩ {ω | ENNReal.ofReal x < wait s A B ω}) +
              ∑ j₀ : Fin m, μ ((X_p ⁻¹' U_u j₀) ∩ {ω | ENNReal.ofReal x < wait s A B ω}) :=
            (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_fintype_le _ _))
        _ ≤ ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) ((1 - ε) * (fullAge hm n v j : ℝ))) *
              (critProb μ k n A B (1 - ε) x + C_init * H (tail μ (B 0)) x)) +
            ∑ _j₀ : Fin m, ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n v j : ℝ))) *
              (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x))) :=
            add_le_add hbd_hi (Finset.sum_le_sum fun j₀ _ => hbd_u j₀)
        _ = ENNReal.ofReal ((∏ j : Fin m, tail μ (B 0) ((1 - ε) * (fullAge hm n v j : ℝ))) *
              (critProb μ k n A B (1 - ε) x + C_init * H (tail μ (B 0)) x) +
            (m : ℝ) * (∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n v j : ℝ))) *
              (C_under * (H (tail μ (B 0)) (n : ℝ) + H (tail μ (B 0)) x))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
              ← ENNReal.ofReal_add (mul_nonneg (Finset.prod_nonneg fun _ _ => hF_nn _) (by positivity))
                (mul_nonneg (Nat.cast_nonneg m) (mul_nonneg (Finset.prod_nonneg fun _ _ => hF_nn _) (by positivity)))]
            congr 1; ring
  -- Helper: split fullAge product into factor at n times OrderedAbove (m - 1) n product
  have hprod_split : ∀ (c : ℝ) (n : ℕ) (v : OrderedAbove (m - 1) n),
      (∏ j : Fin m, tail μ (B 0) (c * (fullAge hm n v j : ℝ))) =
        tail μ (B 0) (c * (n : ℝ)) * ∏ j : Fin (m - 1), tail μ (B 0) (c * (v.1 j : ℝ)) := fun c n v => by
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm1)
    have hs : (∏ j : Fin m, tail μ (B 0) (c * (fullAge hm n v j : ℝ))) =
        (∏ j : Fin (m - 1), tail μ (B 0) (c * (fullAge hm n v (e j.castSucc) : ℝ))) *
          tail μ (B 0) (c * (fullAge hm n v (e (Fin.last (m - 1))) : ℝ)) := by
      rw [← Fintype.prod_equiv e (fun j => tail μ (B 0) (c * (fullAge hm n v (e j) : ℝ)))
        (fun j => tail μ (B 0) (c * (fullAge hm n v j : ℝ))) (fun _ => rfl)]
      exact Fin.prod_univ_castSucc _
    have hlast : e (Fin.last (m - 1)) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext rfl
    rw [hs, hlast, fullAge_last, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hcast : e j.castSucc = ⟨j.1, by omega⟩ := Fin.ext rfl
    rw [hcast]; simp [fullAge, j.2]
  -- Sum over v : OrderedAbove (m - 1) n for each fixed n with P n
  have hfiber_ub : ∀ n : {n : ℕ // P n},
      (∑' v : OrderedAbove (m - 1) n.1, μ (EvTuple n.1 v)) ≤
        ENNReal.ofReal (
          (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ) *
            ((H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B (1 - ε) x) +
          C_H0 * H (tail μ (B 0)) x * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) +
          C_H1 * (H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ))) := by
    intro n
    have hn_gt : L * x < (n.1 : ℝ) := hP_gt n.1 n.2
    have hn_ge : N_min ≤ n.1 := by
      have : (N_min : ℝ) < (n.1 : ℝ) := lt_of_le_of_lt hLx_ge hn_gt
      exact_mod_cast this.le
    have hprops := hN_min n.1 hn_ge
    have hn1 : 1 ≤ n.1 := le_trans (le_max_left _ _) hprops.2
    have hn_K : n_K ≤ n.1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hprops.2
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast hn1
    have hFn_pos : 0 < tail μ (B 0) (n.1 : ℝ) := hprops.1.2
    have hHn_pos : 0 < H (tail μ (B 0)) (n.1 : ℝ) := mul_pos hn_pos hFn_pos
    have hHx_nn : 0 ≤ H (tail μ (B 0)) x := mul_nonneg hx_pos.le (hF_nn _)
    have hcrit_nn : 0 ≤ critProb μ k n.1 A B (1 - ε) x := measureReal_nonneg
    -- Pointwise dominating real summand over v : OrderedAbove (m - 1) n.1
    let g1 : OrderedAbove (m - 1) n.1 → ℝ := fun v =>
      (if K * (n.1 : ℝ) < (fullAge hm n.1 v ⟨0, hm⟩ : ℝ) then
        ∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n.1 v j : ℝ)) else 0) *
      (critProb μ k n.1 A B (1 - ε) x + C_init * H (tail μ (B 0)) x)
    let g2 : OrderedAbove (m - 1) n.1 → ℝ := fun v =>
      (∏ j : Fin m, tail μ (B 0) ((1 - ε) * (fullAge hm n.1 v j : ℝ))) *
      (critProb μ k n.1 A B (1 - ε) x + C_init * H (tail μ (B 0)) x)
    let g3 : OrderedAbove (m - 1) n.1 → ℝ := fun v =>
      (m : ℝ) * (∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n.1 v j : ℝ))) *
      (C_under * (H (tail μ (B 0)) (n.1 : ℝ) + H (tail μ (B 0)) x))
    have hg1_nn : ∀ v, 0 ≤ g1 v := fun v => by
      dsimp only [g1]; split_ifs
      · exact mul_nonneg (Finset.prod_nonneg fun _ _ => hF_nn _) (by positivity)
      · simp
    have hg2_nn : ∀ v, 0 ≤ g2 v := fun v =>
      mul_nonneg (Finset.prod_nonneg fun _ _ => hF_nn _) (by positivity)
    have hg3_nn : ∀ v, 0 ≤ g3 v := fun v =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg m) (Finset.prod_nonneg fun _ _ => hF_nn _)) (by positivity)
    have hsum_δv : Summable (fun v : OrderedAbove (m - 1) n.1 =>
        ∏ j : Fin (m - 1), tail μ (B 0) (δ * (v.1 j : ℝ))) :=
      (orderedAbove_prod_bounds (r := m - 1) (n := n.1) (f := fun i => tail μ (B 0) (δ * (i : ℝ)))
        (fun _ => hF_nn _) (fun _ _ h => hanti (mul_le_mul_of_nonneg_left (by exact_mod_cast h) hδ.le))
        hsum_Fδ).1
    have hsum_1v : Summable (fun v : OrderedAbove (m - 1) n.1 =>
        ∏ j : Fin (m - 1), tail μ (B 0) ((1 - ε) * (v.1 j : ℝ))) :=
      (orderedAbove_prod_bounds (r := m - 1) (n := n.1) (f := fun i => tail μ (B 0) ((1 - ε) * (i : ℝ)))
        (fun _ => hF_nn _) (fun _ _ h => hanti (mul_le_mul_of_nonneg_left (by exact_mod_cast h) h1mε_pos.le))
        hsum_F1).1
    have hg1_sum : Summable g1 := by
      have hdom : Summable (fun v : OrderedAbove (m - 1) n.1 =>
          (∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n.1 v j : ℝ))) *
            (critProb μ k n.1 A B (1 - ε) x + C_init * H (tail μ (B 0)) x)) := by
        simp_rw [hprod_split δ]; exact (hsum_δv.mul_left _).mul_right _
      refine Summable.of_nonneg_of_le hg1_nn (fun v => ?_) hdom
      dsimp only [g1]; split_ifs
      · exact le_rfl
      · rw [zero_mul]
        exact mul_nonneg (Finset.prod_nonneg fun _ _ => hF_nn _) (by positivity)
    have hg2_sum : Summable g2 := by
      dsimp only [g2]; simp_rw [hprod_split (1 - ε)]; exact (hsum_1v.mul_left _).mul_right _
    have hg3_sum : Summable g3 := by
      dsimp only [g3]; simp_rw [hprod_split δ]
      have h1 := ((hsum_δv.mul_left (tail μ (B 0) (δ * (n.1 : ℝ)))).mul_left (m : ℝ)).mul_right
        (C_under * (H (tail μ (B 0)) (n.1 : ℝ) + H (tail μ (B 0)) x))
      exact h1.congr fun v => by ring
    have hpt : ∀ v : OrderedAbove (m - 1) n.1, μ (EvTuple n.1 v) ≤ ENNReal.ofReal (g1 v + g2 v + g3 v) := fun v => by
      refine (htuple_ub n.1 n.2 v).trans ?_
      split_ifs with hgtK
      · refine ENNReal.ofReal_le_ofReal ?_
        have h1 : g1 v = (∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n.1 v j : ℝ))) *
            (critProb μ k n.1 A B (1 - ε) x + C_init * H (tail μ (B 0)) x) := by
          dsimp only [g1]; rw [if_pos hgtK]
        linarith [hg2_nn v, hg3_nn v]
      · refine ENNReal.ofReal_le_ofReal ?_
        linarith [hg1_nn v]
    have hts_enn : (∑' v : OrderedAbove (m - 1) n.1, μ (EvTuple n.1 v)) ≤
        ENNReal.ofReal (∑' v : OrderedAbove (m - 1) n.1, (g1 v + g2 v + g3 v)) := by
      calc (∑' v, μ (EvTuple n.1 v))
          ≤ ∑' v, ENNReal.ofReal (g1 v + g2 v + g3 v) := ENNReal.tsum_le_tsum hpt
        _ = ENNReal.ofReal (∑' v, (g1 v + g2 v + g3 v)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun v => by linarith [hg1_nn v, hg2_nn v, hg3_nn v])
              ((hg1_sum.add hg2_sum).add hg3_sum)).symm
    refine hts_enn.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [Summable.tsum_add (hg1_sum.add hg2_sum) hg3_sum, Summable.tsum_add hg1_sum hg2_sum]
    -- Bound each of the 3 sums using hK_bd, hwt1_ev, hwtδ_ev!
    have hsum1_bd : (∑' v, g1 v) ≤
        (C_K * K ^ (-(α - 1) / 2) * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ))) *
          (critProb μ k n.1 A B (1 - ε) x + C_init * H (tail μ (B 0)) x) := by
      dsimp only [g1]
      rw [tsum_mul_right]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have heq : (∑' v : OrderedAbove (m - 1) n.1,
          if K * (n.1 : ℝ) < (fullAge hm n.1 v ⟨0, hm⟩ : ℝ) then
            ∏ j : Fin m, tail μ (B 0) (δ * (fullAge hm n.1 v j : ℝ)) else 0) =
          tail μ (B 0) (δ * (n.1 : ℝ)) * (∑' v : OrderedAbove (m - 1) n.1,
            if K * (n.1 : ℝ) < (fullAge hm n.1 v ⟨0, hm⟩ : ℝ) then
              ∏ j : Fin (m - 1), tail μ (B 0) (δ * (v.1 j : ℝ)) else 0) := by
        rw [← tsum_mul_left]
        congr 1; funext v; split_ifs
        · exact hprod_split δ n.1 v
        · ring
      rw [heq]
      exact hK_bd K hK.le n.1 hn_K
    have hsum2_bd : (∑' v, g2 v) ≤
        ((bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + min θ 1) * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ))) *
          (critProb μ k n.1 A B (1 - ε) x + C_init * H (tail μ (B 0)) x) := by
      dsimp only [g2]; simp_rw [hprod_split (1 - ε)]
      rw [tsum_mul_right, tsum_mul_left]
      have hW1 := ((div_lt_iff₀ (div_pos (pow_pos hHn_pos m) hn_pos)).mp hprops.1.1.1).le
      exact mul_le_mul_of_nonneg_right hW1 (by positivity)
    have hsum3_bd : (∑' v, g3 v) ≤
        ((m : ℝ) * W_δ * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ))) *
          (C_under * (H (tail μ (B 0)) (n.1 : ℝ) + H (tail μ (B 0)) x)) := by
      dsimp only [g3]; simp_rw [hprod_split δ]
      have hre : ∀ v : OrderedAbove (m - 1) n.1,
          (m : ℝ) * (tail μ (B 0) (δ * (n.1 : ℝ)) * ∏ j : Fin (m - 1), tail μ (B 0) (δ * (v.1 j : ℝ))) *
            (C_under * (H (tail μ (B 0)) (n.1 : ℝ) + H (tail μ (B 0)) x)) =
          ((m : ℝ) * (C_under * (H (tail μ (B 0)) (n.1 : ℝ) + H (tail μ (B 0)) x))) *
            (tail μ (B 0) (δ * (n.1 : ℝ)) * ∏ j : Fin (m - 1), tail μ (B 0) (δ * (v.1 j : ℝ))) := fun _ => by ring
      simp_rw [hre, tsum_mul_left]
      have hWδ := ((div_lt_iff₀ (div_pos (pow_pos hHn_pos m) hn_pos)).mp hprops.1.1.2).le
      have h1 := mul_le_mul_of_nonneg_left hWδ (by positivity : 0 ≤ (m : ℝ) * (C_under * (H (tail μ (B 0)) (n.1 : ℝ) + H (tail μ (B 0)) x)))
      linarith
    have hpow_succ : (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * H (tail μ (B 0)) (n.1 : ℝ) =
        H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ) := by rw [pow_succ]; ring
    have hmin_le_θ : min θ 1 ≤ θ := min_le_left _ _
    have hmin_le_1 : min θ 1 ≤ 1 := min_le_right _ _
    have hHm_nn : 0 ≤ H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ) := div_nonneg (pow_nonneg hHn_pos.le m) hn_pos.le
    have hpart_crit : (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + min θ 1) *
          (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B (1 - ε) x ≤
        (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + θ) *
          ((H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B (1 - ε) x) := by
      have h1 := mul_le_mul_of_nonneg_right
        (add_le_add_left hmin_le_θ (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α))) (mul_nonneg hHm_nn hcrit_nn)
      linarith
    have hpart_init : (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + min θ 1) *
          (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * (C_init * H (tail μ (B 0)) x) ≤
        W_1mε * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * (C_init * H (tail μ (B 0)) x) := by
      have h1 := mul_le_mul_of_nonneg_right
        (add_le_add_left hmin_le_1 (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α)))
        (mul_nonneg hHm_nn (mul_nonneg hC_init_pos.le hHx_nn))
      dsimp only [W_1mε]; linarith
    have hsum3_bd' : (∑' v, g3 v) ≤
        C_H1 * (H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) +
        ((m : ℝ) * W_δ * C_under) * H (tail μ (B 0)) x * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) := by
      refine hsum3_bd.trans_eq ?_
      dsimp only [C_H1]; rw [← hpow_succ]; ring
    dsimp only [C_H0]
    linarith [hsum1_bd, hsum2_bd, hsum3_bd', hpart_crit, hpart_init]
  -- Sum over all n : {n : ℕ // P n} via countable union bound + ENNReal.tsum_sigma'!
  have hcov_meas : μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseIn δ x P hm B ω}) ≤
      ∑' n : {n : ℕ // P n}, ∑' v : OrderedAbove (m - 1) n.1, μ (EvTuple n.1 v) := by
    haveI : Countable (Σ n : {n : ℕ // P n}, OrderedAbove (m - 1) n.1) := by
      haveI : ∀ n : {n : ℕ // P n}, Countable (OrderedAbove (m - 1) n.1) := fun _ =>
        inferInstanceAs (Countable {v : Fin (m - 1) → ℕ // StrictAnti v ∧ ∀ j, _ < v j})
      infer_instance
    calc μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseIn δ x P hm B ω})
        ≤ μ (⋃ p : Σ n : {n : ℕ // P n}, OrderedAbove (m - 1) n.1, EvTuple p.1.1 p.2) := measure_mono hcov
      _ ≤ ∑' p : Σ n : {n : ℕ // P n}, OrderedAbove (m - 1) n.1, μ (EvTuple p.1.1 p.2) := measure_iUnion_le _
      _ = ∑' n : {n : ℕ // P n}, ∑' v : OrderedAbove (m - 1) n.1, μ (EvTuple n.1 v) := ENNReal.tsum_sigma' _
  -- Summability of the 3 real terms over n : {n : ℕ // P n}
  have hsum_P0 : Summable (fun n : {n : ℕ // P n} => H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) := by
    refine (hsum0_x.1.comp_injective Subtype.val_injective).congr fun n => ?_
    simp [hP_gt n.1 n.2]
  have hsum_P1 : Summable (fun n : {n : ℕ // P n} => H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) := by
    refine (hsum1_x.1.comp_injective Subtype.val_injective).congr fun n => ?_
    simp [hP_gt n.1 n.2]
  have hsum_PS : Summable (fun n : {n : ℕ // P n} =>
      (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B (1 - ε) x) := by
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _))
        measureReal_nonneg)
      (fun n => by
        have h1 : critProb μ k n.1 A B (1 - ε) x ≤ 1 := by
          unfold critProb; rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
        calc _ ≤ (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left h1 (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _))
          _ = H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ) := mul_one _)
      hsum_P0
  have hcoeff_nn : 0 ≤ bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ := by
    have hbm_pos : 0 < bm m (α - 1) := by
      unfold bm; positivity [Nat.factorial_pos (m - 1), show (0 : ℝ) < α - 1 by linarith]
    have h1 : 0 < (1 - ε) ^ (-(m : ℝ) * α) := Real.rpow_pos_of_pos h1mε_pos _
    have h2 : 0 < K ^ (-(α - 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hHx_nn : 0 ≤ H (tail μ (B 0)) x := mul_nonneg hx_pos.le (hF_nn _)
  have hsum_tot_r : Summable (fun n : {n : ℕ // P n} =>
      (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ) *
        ((H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B (1 - ε) x) +
      C_H0 * H (tail μ (B 0)) x * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) +
      C_H1 * (H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ))) :=
    ((hsum_PS.mul_left _).add (hsum_P0.mul_left _)).add (hsum_P1.mul_left _)
  have htot_enn : μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseIn δ x P hm B ω}) ≤
      ENNReal.ofReal (∑' n : {n : ℕ // P n}, (
        (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ) *
          ((H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B (1 - ε) x) +
        C_H0 * H (tail μ (B 0)) x * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) +
        C_H1 * (H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)))) := by
    refine hcov_meas.trans ((ENNReal.tsum_le_tsum hfiber_ub).trans ?_)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by
      have hHm : 0 ≤ H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ) :=
        div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _)
      have hHm1 : 0 ≤ H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ) :=
        div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _)
      have hcr : 0 ≤ critProb μ k n.1 A B (1 - ε) x := measureReal_nonneg
      have hCH0 : 0 ≤ C_H0 := by
        dsimp only [C_H0, W_1mε]
        have hbm_pos : 0 < bm m (α - 1) := by
          unfold bm; positivity [Nat.factorial_pos (m - 1), show (0 : ℝ) < α - 1 by linarith]
        have h1 : 0 < (1 - ε) ^ (-(m : ℝ) * α) := Real.rpow_pos_of_pos h1mε_pos _
        have h2 : 0 < K ^ (-(α - 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
        positivity
      have hCH1 : 0 ≤ C_H1 := by dsimp only [C_H1]; positivity
      positivity) hsum_tot_r]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htot_enn
  rw [ENNReal.toReal_ofReal (tsum_nonneg fun n => by
    have hHm : 0 ≤ H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ) :=
      div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _)
    have hHm1 : 0 ≤ H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ) :=
      div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _)
    have hcr : 0 ≤ critProb μ k n.1 A B (1 - ε) x := measureReal_nonneg
    have hCH0 : 0 ≤ C_H0 := by
      dsimp only [C_H0, W_1mε]
      have hbm_pos : 0 < bm m (α - 1) := by
        unfold bm; positivity [Nat.factorial_pos (m - 1), show (0 : ℝ) < α - 1 by linarith]
      have h1 : 0 < (1 - ε) ^ (-(m : ℝ) * α) := Real.rpow_pos_of_pos h1mε_pos _
      have h2 : 0 < K ^ (-(α - 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
      positivity
    have hCH1 : 0 ≤ C_H1 := by dsimp only [C_H1]; positivity
    positivity)] at hto
  rw [Summable.tsum_add ((hsum_PS.mul_left _).add (hsum_P0.mul_left _)) (hsum_P1.mul_left _),
    Summable.tsum_add (hsum_PS.mul_left _) (hsum_P0.mul_left _),
    tsum_mul_left, tsum_mul_left, tsum_mul_left] at hto
  -- Identify the three subtype tsums with Sband and the L * x tail sums!
  have hS_eq : (∑' n : {n : ℕ // P n},
      (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B (1 - ε) x) =
      Sband μ k m A B P (1 - ε) x := by
    unfold Sband
    change (∑' n : ↑{n : ℕ | P n},
      (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B (1 - ε) x) = _
    rw [tsum_subtype {n : ℕ | P n}
      (fun n => (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B (1 - ε) x)]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  have hH_nn : ∀ n : ℕ, 0 ≤ H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ) := fun n =>
    div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _)
  have hH1_nn : ∀ n : ℕ, 0 ≤ H (tail μ (B 0)) (n : ℝ) ^ (m + 1) / (n : ℝ) := fun n =>
    div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _)
  have hP0_le : (∑' n : {n : ℕ // P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) ≤
      C_sum0 * H (tail μ (B 0)) (L * x) ^ m := by
    have h1 : (∑' n : {n : ℕ // P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) =
        ∑' n : ℕ, if P n then H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ) else 0 := by
      change (∑' n : ↑{n : ℕ | P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) = _
      rw [tsum_subtype {n : ℕ | P n} (fun n => H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ))]
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [h1]
    have hsum_P0' : Summable (fun n : ℕ => if P n then H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ) else 0) := by
      refine Summable.of_nonneg_of_le
        (fun n => by by_cases hp : P n <;> simp [hp, hH_nn])
        (fun n => by by_cases h1' : P n
                     · rw [if_pos h1', if_pos (hP_gt n h1')]
                     · rw [if_neg h1']; by_cases h2' : L * x < (n : ℝ) <;> simp [h2', hH_nn])
        hsum0_x.1
    refine (Summable.tsum_le_tsum (fun n => by
      by_cases h1' : P n
      · rw [if_pos h1', if_pos (hP_gt n h1')]
      · rw [if_neg h1']; by_cases h2' : L * x < (n : ℝ) <;> simp [h2', hH_nn])
      hsum_P0' hsum0_x.1).trans hsum0_x.2
  have hP1_le : (∑' n : {n : ℕ // P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) ≤
      C_sum1 * H (tail μ (B 0)) (L * x) ^ (m + 1) := by
    have h1 : (∑' n : {n : ℕ // P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) =
        ∑' n : ℕ, if P n then H (tail μ (B 0)) (n : ℝ) ^ (m + 1) / (n : ℝ) else 0 := by
      change (∑' n : ↑{n : ℕ | P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) = _
      rw [tsum_subtype {n : ℕ | P n} (fun n => H (tail μ (B 0)) (n : ℝ) ^ (m + 1) / (n : ℝ))]
      simp only [Set.indicator_apply, Set.mem_setOf_eq]
    rw [h1]
    have hsum_P1' : Summable (fun n : ℕ => if P n then H (tail μ (B 0)) (n : ℝ) ^ (m + 1) / (n : ℝ) else 0) := by
      refine Summable.of_nonneg_of_le
        (fun n => by by_cases hp : P n <;> simp [hp, hH1_nn])
        (fun n => by by_cases h1' : P n
                     · rw [if_pos h1', if_pos (hP_gt n h1')]
                     · rw [if_neg h1']; by_cases h2' : L * x < (n : ℝ) <;> simp [h2', hH1_nn])
        hsum1_x.1
    refine (Summable.tsum_le_tsum (fun n => by
      by_cases h1' : P n
      · rw [if_pos h1', if_pos (hP_gt n h1')]
      · rw [if_neg h1']; by_cases h2' : L * x < (n : ℝ) <;> simp [h2', hH1_nn])
      hsum_P1' hsum1_x.1).trans hsum1_x.2
  rw [hS_eq] at hto
  have hCH0_nn : 0 ≤ C_H0 := by
    dsimp only [C_H0, W_1mε]
    have hbm_pos : 0 < bm m (α - 1) := by
      unfold bm; positivity [Nat.factorial_pos (m - 1), show (0 : ℝ) < α - 1 by linarith]
    have h1 : 0 < (1 - ε) ^ (-(m : ℝ) * α) := Real.rpow_pos_of_pos h1mε_pos _
    have h2 : 0 < K ^ (-(α - 1) / 2) := Real.rpow_pos_of_pos (by linarith) _
    positivity
  have hCH1_nn : 0 ≤ C_H1 := by dsimp only [C_H1]; positivity
  have hHLx_nn : 0 ≤ H (tail μ (B 0)) (L * x) := mul_nonneg (mul_nonneg hL_pos.le hx_pos.le) (hF_nn _)
  have herr0 : C_H0 * H (tail μ (B 0)) x *
      (∑' n : {n : ℕ // P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) ≤
      C_err * (H (tail μ (B 0)) (L * x) ^ m * H (tail μ (B 0)) x) := by
    calc C_H0 * H (tail μ (B 0)) x * (∑' n : {n : ℕ // P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ))
        ≤ C_H0 * H (tail μ (B 0)) x * (C_sum0 * H (tail μ (B 0)) (L * x) ^ m) :=
          mul_le_mul_of_nonneg_left hP0_le (mul_nonneg hCH0_nn hHx_nn)
      _ = (C_H0 * C_sum0) * (H (tail μ (B 0)) (L * x) ^ m * H (tail μ (B 0)) x) := by ring
      _ ≤ C_err * (H (tail μ (B 0)) (L * x) ^ m * H (tail μ (B 0)) x) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (mul_nonneg (pow_nonneg hHLx_nn m) hHx_nn)
  have herr1 : C_H1 * (∑' n : {n : ℕ // P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) ≤
      C_err * H (tail μ (B 0)) (L * x) ^ (m + 1) := by
    calc C_H1 * (∑' n : {n : ℕ // P n}, H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ))
        ≤ C_H1 * (C_sum1 * H (tail μ (B 0)) (L * x) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hP1_le hCH1_nn
      _ = (C_H1 * C_sum1) * H (tail μ (B 0)) (L * x) ^ (m + 1) := by ring
      _ ≤ C_err * H (tail μ (B 0)) (L * x) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hHLx_nn _)
  rw [measureReal_def]
  linarith [hto, herr0, herr1]

/-- Long-age upper bound (`paper/long-ages.tex`, `\eqref{eq:long-upper}`): specialization of
    `long_ages_upper_band` to `P n := L * x < n`. -/
theorem long_ages_upper {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℤ → Ω → ℝ} {s k : ℕ} {α δ : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α)
    (hδ : 0 < δ)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    let m := s - k
    let hm : 0 < m := by omega
    ∃ C_K > 0, ∀ ε : ℝ, 0 < ε → ε < 1 / 4 → ∀ K : ℝ, 2 < K →
      ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ C_err > 0, ∀ θ > 0, ∀ L ≥ L₀,
        ∀ᶠ x : ℝ in atTop,
          μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩
            {ω | mthOldestCoarseGt δ x L hm B ω}) ≤
            (bm m (α - 1) * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ) *
              Slong μ k m A B L (1 - ε) x +
            C_err * (H (tail μ (B 0)) (L * x) ^ m * H (tail μ (B 0)) x +
              H (tail μ (B 0)) (L * x) ^ (m + 1)) := by
  obtain ⟨C_K, hC_K, hband⟩ := long_ages_upper_band hk hks hα hδ hQ hF
  refine ⟨C_K, hC_K, fun ε hε hεs K hK => ?_⟩
  obtain ⟨L₀, hL₀, C_err, hC_err, hrest⟩ := hband ε hε hεs K hK
  refine ⟨L₀, hL₀, C_err, hC_err, fun θ hθ L hL => ?_⟩
  filter_upwards [hrest θ hθ L hL] with x hx
  exact hx (fun n => L * x < (n : ℝ)) (fun _ h => h)

end LongAgesUpperBound

end

end FossHalfLoad

#print axioms FossHalfLoad.det_upper_case1
#print axioms FossHalfLoad.det_upper_case2
#print axioms FossHalfLoad.long_ages_upper_band
#print axioms FossHalfLoad.long_ages_upper
