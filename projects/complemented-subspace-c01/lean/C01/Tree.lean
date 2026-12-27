import C01.Chain
import C01.Gain
set_option linter.all false

/-! # Trees: invariance of the rules, structure of the generator, restriction, linear functionals -/

open Filter Topology Set

noncomputable section

namespace C01

namespace Tree

/-- Number of leaves plus the sum of the arities. -/
def size : Tree → ℕ
  | empty => 0
  | leaf _ _ => 1
  | node _ n c => n + ∑ j, (c j).size

/-- `v` can replace `u` as a child without breaking the rules. -/
def Sub (v u : Tree) : Prop :=
  v.support ⊆ u.support ∧ ∀ r m d, v = node r m d → ∃ r' m' d', u = node r' m' d' ∧ r' ≤ r

lemma Sub.refl (u : Tree) : Sub u u := ⟨subset_rfl, fun r m d h => ⟨r, m, d, h, le_rfl⟩⟩

lemma sub_empty (u : Tree) : Sub empty u := ⟨by simp [support], fun r m d h => by cases h⟩

lemma support_node (p : ℕ∞) (n : ℕ) (c : Fin n → Tree) :
    (node p n c).support = ⋃ j, (c j).support := rfl

lemma admissible_node {p : ℕ∞} {n : ℕ} {c : Fin n → Tree} : (node p n c).Admissible ↔
    1 ≤ p ∧ 2 ≤ n ∧ (∀ j, (c j).Admissible) ∧
      (∀ j k, j < k → ∀ i ∈ (c j).support, ∀ i' ∈ (c k).support, i < i') ∧
      (∀ k r m d, c k = node r m d →
        p + 1 ≤ r ∧ ∀ j < k, ∀ i ∈ (c j).support, (((i : ℕ+) : ℕ) : ℕ∞) < r) := Iff.rfl

/-- Replace all children by subtrees that fit. -/
lemma Admissible.map {p : ℕ∞} {n : ℕ} {c c' : Fin n → Tree} (h : (node p n c).Admissible)
    (hc : ∀ j, (c' j).Admissible) (hs : ∀ j, Sub (c' j) (c j)) : (node p n c').Admissible := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, hc, fun j k hjk i hi i' hi' => h4 j k hjk i ((hs j).1 hi) i' ((hs k).1 hi'), ?_⟩
  intro k r m d hk
  obtain ⟨r', m', d', hk', hr⟩ := (hs k).2 r m d hk
  obtain ⟨h6, h7⟩ := h5 k r' m' d' hk'
  exact ⟨h6.trans hr, fun j hj i hi => (h7 j hj i ((hs j).1 hi)).trans_le hr⟩

lemma sub_node {p : ℕ∞} {n : ℕ} {c c' : Fin n → Tree} (hs : ∀ j, Sub (c' j) (c j)) :
    Sub (node p n c') (node p n c) :=
  ⟨iUnion_mono fun j => (hs j).1, fun r m d h => by cases h; exact ⟨p, n, c, rfl, le_rfl⟩⟩

lemma sub_update {n : ℕ} {c : Fin n → Tree} {j : Fin n} {v : Tree} (h : Sub v (c j)) (k : Fin n) :
    Sub (Function.update c j v k) (c k) := by
  rcases eq_or_ne k j with rfl | hk
  · simpa using h
  · simpa [Function.update_of_ne hk] using Sub.refl _

lemma admissible_update {n : ℕ} {c : Fin n → Tree} (hc : ∀ j, (c j).Admissible) {j : Fin n} {v : Tree}
    (h : v.Admissible) (k : Fin n) : (Function.update c j v k).Admissible := by
  rcases eq_or_ne k j with rfl | hk
  · simpa using h
  · simpa [Function.update_of_ne hk] using hc k

lemma keep_one {p : ℕ∞} {n : ℕ} (c : Fin n → Tree) (e : Fin 1 ↪o Fin n) : keep p c e = c (e 0) := by
  simp [keep]

lemma keep_ne {p : ℕ∞} {n m : ℕ} (hm : m ≠ 1) (c : Fin n → Tree) (e : Fin m ↪o Fin n) :
    keep p c e = node p m (c ∘ e) := by simp [keep, hm]

lemma sub_child {p : ℕ∞} {n : ℕ} {c : Fin n → Tree} (h : (node p n c).Admissible) (j : Fin n) :
    Sub (c j) (node p n c) :=
  ⟨subset_iUnion (fun j => (c j).support) j, fun r m d hj =>
    ⟨p, n, c, rfl, le_self_add.trans (h.2.2.2.2 j r m d hj).1⟩⟩

lemma admissible_keep {p : ℕ∞} {n m : ℕ} {c : Fin n → Tree} (h : (node p n c).Admissible)
    (hm : 1 ≤ m) (e : Fin m ↪o Fin n) : (keep p c e).Admissible ∧ Sub (keep p c e) (node p n c) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [keep_one]; exact ⟨h.2.2.1 _, sub_child h _⟩
  · rw [keep_ne hm1]
    refine ⟨⟨h.1, by omega, fun j => h.2.2.1 _, fun j k hjk => h.2.2.2.1 _ _ (e.strictMono hjk),
      fun k r m d hk => ⟨(h.2.2.2.2 (e k) r m d hk).1, fun j hj =>
        (h.2.2.2.2 (e k) r m d hk).2 _ (e.strictMono hj)⟩⟩, ?_, fun r m d hk => ?_⟩
    · exact iUnion_subset fun k => subset_iUnion (fun j => (c j).support) (e k)
    · cases hk; exact ⟨p, n, c, rfl, le_rfl⟩

lemma size_keep_lt {p : ℕ∞} {n m : ℕ} (c : Fin n → Tree) (hm : 1 ≤ m) (hmn : m < n)
    (e : Fin m ↪o Fin n) : (keep p c e).size < (node p n c).size := by
  have h1 : ∑ k, (c (e k)).size ≤ ∑ j, (c j).size := by
    have := Finset.sum_map (Finset.univ : Finset (Fin m)) e.toEmbedding (fun j => (c j).size)
    rw [show ∑ k, (c (e k)).size = ∑ k, (c (e.toEmbedding k)).size from rfl, ← this]
    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [keep_one]; simp only [size]; simp at h1; omega
  · rw [keep_ne hm1]; simp only [size, Function.comp]; omega

lemma size_update_lt {p : ℕ∞} {n : ℕ} (c : Fin n → Tree) {j : Fin n} {v : Tree}
    (h : v.size < (c j).size) : (node p n (Function.update c j v)).size < (node p n c).size := by
  simp only [size]
  refine Nat.add_lt_add_left (Finset.sum_lt_sum (fun k _ => ?_) ⟨j, Finset.mem_univ _, by simpa⟩) _
  rcases eq_or_ne k j with rfl | hk
  · simpa using h.le
  · simp [Function.update_of_ne hk]

/-- What a jump does. -/
lemma jumps_spec (u : Tree) : ∀ l, u.Admissible → ∀ q ∈ u.jumps l,
    q.2.Admissible ∧ Sub q.2 u ∧ q.2.size < u.size := by
  induction u with
  | empty => intro l _ q hq; simp [jumps] at hq
  | leaf s i =>
    intro l _ q hq
    simp only [jumps, List.mem_singleton] at hq
    subst hq; exact ⟨trivial, sub_empty _, by simp [size]⟩
  | node p n c ih =>
    intro l h q hq
    have hn := h.2.1
    simp only [jumps, List.mem_append, List.mem_map, List.mem_flatMap] at hq
    rcases hq with ⟨e, _, rfl⟩ | ⟨j, _, q', hq', rfl⟩
    · obtain ⟨h1, h2⟩ := admissible_keep h (by omega) e
      exact ⟨h1, h2, size_keep_lt c (by omega) (by omega) e⟩
    · obtain ⟨h1, h2, h3⟩ := ih j _ (h.2.2.1 j) q' hq'
      exact ⟨h.map (admissible_update h.2.2.1 h1) (sub_update h2), sub_node (sub_update h2),
        size_update_lt c h3⟩

/-! ### Rates -/

/-- The losses on every path below stay at most `1 - l`, strictly. -/
def Room (l : ℝ) : Tree → Prop
  | empty => True
  | leaf _ _ => l < 1
  | node p _ _ => l + 4 * gainExponent p < 1

lemma room_child {l : ℝ} {p : ℕ∞} {n : ℕ} {c : Fin n → Tree} (h : (node p n c).Admissible)
    (hr : Room l (node p n c)) (j : Fin n) : Room (l + loss p n) (c j) := by
  have h1 := loss_le p h.2.1
  have h2 := gainExponent_nonneg p
  simp only [Room] at hr
  cases hc : c j with
  | empty => trivial
  | leaf s i => simp only [Room]; linarith
  | node r m d =>
    have := gainExponent_succ_le (h.2.2.2.2 j r m d hc).1
    simp only [Room]; linarith

lemma room_zero {u : Tree} (h : u.Admissible) : Room 0 u := by
  cases u with
  | empty => trivial
  | leaf s i => simp [Room]
  | node p n c => have := gainExponent_le h.1; simp only [Room]; linarith

lemma jumps_nonneg (u : Tree) : ∀ l, u.Admissible → Room l u → ∀ q ∈ u.jumps l, 0 ≤ q.1 := by
  induction u with
  | empty => intro l _ _ q hq; simp [jumps] at hq
  | leaf s i =>
    intro l _ hr q hq
    simp only [jumps, List.mem_singleton] at hq
    subst hq; simp only [Room] at hr; simp; linarith
  | node p n c ih =>
    intro l h hr q hq
    simp only [jumps, List.mem_append, List.mem_map, List.mem_flatMap] at hq
    rcases hq with ⟨e, _, rfl⟩ | ⟨j, _, q', hq', rfl⟩
    · positivity
    · exact ih j _ (h.2.2.1 j) (room_child h hr j) q' hq'

/-- The total rate below a vertex. -/
def rate (l : ℝ) (u : Tree) : ℝ := ((u.jumps l).map Prod.fst).sum

instance (n : ℕ) : Nonempty (Fin (n / 2) ↪o Fin n) := ⟨Fin.castLEOrderEmb (Nat.div_le_self _ _)⟩

lemma sum_flatMap' {α M : Type*} [AddCommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).sum = (l.map fun a => (f a).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

lemma sum_jumps_node {M : Type*} [AddCommMonoid M] (l : ℝ) (p : ℕ∞) (n : ℕ) (c : Fin n → Tree)
    (f : ℝ × Tree → M) : (((node p n c).jumps l).map f).sum =
      ∑ e : Fin (n / 2) ↪o Fin n, f ((Fintype.card (Fin (n / 2) ↪o Fin n) : ℝ)⁻¹, keep p c e) +
      ∑ j, (((c j).jumps (l + loss p n)).map fun q => f (q.1, node p n (Function.update c j q.2))).sum := by
  rw [jumps, List.map_append, List.sum_append, List.map_map, Finset.sum_map_toList]
  congr 1
  rw [List.map_flatMap, sum_flatMap', Fin.sum_univ_def]
  simp [List.map_map, Function.comp_def]

lemma rate_node (l : ℝ) (p : ℕ∞) (n : ℕ) (c : Fin n → Tree) :
    rate l (node p n c) = 1 + ∑ j, rate (l + loss p n) (c j) := by
  rw [rate, sum_jumps_node]
  congr 1
  simp

lemma rate_le_size (u : Tree) : ∀ l, u.Admissible → Room l u → 0 ≤ l → rate l u ≤ u.size := by
  induction u with
  | empty => intro l _ _ _; simp [rate, jumps, size]
  | leaf s i => intro l _ _ hl; simp [rate, jumps, size]; exact hl
  | node p n c ih =>
    intro l h hr hl
    rw [rate_node, size]
    push_cast
    have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by have := h.2.1; omega : 1 ≤ n)
    exact add_le_add h1 (Finset.sum_le_sum fun j _ => ih j _ (h.2.2.1 j) (room_child h hr j)
      (add_nonneg hl (loss_nonneg p h.2.1)))

/-- The finite chain satisfies the hypotheses of the general theory. -/
theorem good : Chain.Good (jumps 0) {u | u.Admissible} size where
  nonneg u hu := jumps_nonneg u 0 hu (room_zero hu)
  mem u hu q hq := (jumps_spec u 0 hu q hq).1
  lt u hu q hq := (jumps_spec u 0 hu q hq).2.2
  total u hu := rate_le_size u 0 hu (room_zero hu) le_rfl

section gen

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The generator below a vertex with accumulated loss `l`. -/
def genL (l : ℝ) (h : Tree → V) (u : Tree) : V := Chain.gen (jumps l) h u

@[simp] lemma genL_empty (l : ℝ) (h : Tree → V) : genL l h empty = 0 := by simp [genL, Chain.gen, jumps]

@[simp] lemma genL_leaf (l : ℝ) (h : Tree → V) (s : Bool) (i : ℕ+) :
    genL l h (leaf s i) = (1 - l) • (h empty - h (leaf s i)) := by simp [genL, Chain.gen, jumps]

lemma genL_node (l : ℝ) (h : Tree → V) (p : ℕ∞) (n : ℕ) (c : Fin n → Tree) :
    genL l h (node p n c) =
      (Fintype.card (Fin (n / 2) ↪o Fin n) : ℝ)⁻¹ •
        ∑ e : Fin (n / 2) ↪o Fin n, (h (keep p c e) - h (node p n c)) +
      ∑ j, genL (l + loss p n) (fun v => h (node p n (Function.update c j v))) (c j) := by
  rw [genL, Chain.gen, sum_jumps_node, Finset.smul_sum]
  simp [genL, Chain.gen]

end gen

end Tree

end C01
