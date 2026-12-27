import C01.Tree
set_option linter.all false

/-! # The generator on trees: eigenfunctions, restriction to a list of indices, invisible subtrees -/

open Filter Topology Set

noncomputable section

namespace C01

namespace Tree

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-! ### Linear functionals of the leaves -/

/-- The functional with leaf values `α` and weights `a_p(n)`. -/
def lin (α : Bool → ℕ+ → V) : Tree → V
  | empty => 0
  | leaf s i => α s i
  | node p n c => slotWeight p n • ∑ j, lin α (c j)

lemma lin_eval (u : Tree) (x : ℕ+ → ℝ) : u.eval x = lin (fun s i => if s then x i else -x i) u := by
  induction u with
  | empty => rfl
  | leaf s i => rfl
  | node p n c ih => simp [eval, lin, ih]

lemma genL_affine (l : ℝ) (a : ℝ) (h : Tree → V) (b : V) (u : Tree) :
    genL l (fun v => a • h v + b) u = a • genL l h u := by
  have := Chain.gen_comp_clm (J := jumps l) (a • ContinuousLinearMap.id ℝ V) h u
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.id_apply] at this
  rw [genL, genL, ← this]
  simp [Chain.gen]

lemma lin_keep (α : Bool → ℕ+ → V) (p : ℕ∞) {n m : ℕ} (hm : 1 ≤ m) (c : Fin n → Tree)
    (e : Fin m ↪o Fin n) : lin α (keep p c e) = slotWeight p m • ∑ k, lin α (c (e k)) := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [keep_one]; simp
  · rw [keep_ne hm1]; rfl

/-- The expected multiplier at a vertex: `(m / n) a_p(m) = g_p(m) / n = (1 - d_p(n)) a_p(n)`. -/
lemma weight_identity (p : ℕ∞) {n : ℕ} (hn : 2 ≤ n) :
    slotWeight p (n / 2) * (((n / 2 : ℕ) : ℝ) / n) = (1 - loss p n) * slotWeight p n := by
  have hm : ((n / 2 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n / 2 ≠ 0)
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have := (gain_pos p (by omega : 1 ≤ n)).ne'
  simp only [slotWeight, loss]
  field_simp
  ring

/-- Each linear functional is an eigenfunction. -/
lemma genL_lin (α : Bool → ℕ+ → V) (u : Tree) : ∀ l, u.Admissible →
    genL l (lin α) u = -(1 - l) • lin α u := by
  induction u with
  | empty => intro l _; simp [lin]
  | leaf s i => intro l _; simp only [genL_leaf, lin]; module
  | node p n c ih =>
    intro l h
    have hn := h.2.1
    have hcard : (Fintype.card (Fin (n / 2) ↪o Fin n) : ℝ) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [genL_node]
    have h1 : ∑ e : Fin (n / 2) ↪o Fin n, (lin α (keep p c e) - lin α (node p n c)) =
        (Fintype.card (Fin (n / 2) ↪o Fin n) : ℝ) • (-loss p n • lin α (node p n c)) := by
      rw [Finset.sum_sub_distrib]
      simp_rw [lin_keep α p (by omega : 1 ≤ n / 2)]
      rw [← Finset.smul_sum, sum_orderEmb_sum (by omega : 1 ≤ n) (fun j => lin α (c j))]
      simp only [Finset.sum_const, Finset.card_univ, lin, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← sub_smul]
      congr 1
      have := weight_identity p hn
      linear_combination (Fintype.card (Fin (n / 2) ↪o Fin n) : ℝ) * this
    have h2 : ∀ j, genL (l + loss p n) (fun v => lin α (node p n (Function.update c j v))) (c j) =
        slotWeight p n • (-(1 - (l + loss p n)) • lin α (c j)) := by
      intro j
      rw [← ih j _ (h.2.2.1 j), ← genL_affine _ _ _ (slotWeight p n • ∑ k ∈ Finset.univ.erase j, lin α (c k))]
      congr 1; funext v
      rw [lin, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), smul_add]
      congr 2
      · simp
      · refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [h1, smul_smul, inv_mul_cancel₀ hcard, one_smul]
    simp_rw [h2]
    rw [← Finset.smul_sum, ← Finset.smul_sum, lin]
    module

lemma expectation_eq (t : ℝ) (h : Tree → V) (u : Tree) :
    expectation t h u = Chain.semi (jumps 0) t h u := rfl

theorem expectation_lin [CompleteSpace V] (α : Bool → ℕ+ → V) {u : Tree} (h : u.Admissible) (t : ℝ) :
    expectation t (lin α) u = Real.exp (-t) • lin α u := by
  have := Chain.semi_eigen good (h := lin α) (c := -1)
    (fun x hx => by have := genL_lin α x 0 hx; simpa [genL] using this) h t
  rwa [neg_one_mul] at this

/-! ### Restriction -/

open Classical in
/-- Delete the leaves with index outside `J`, without renumbering the slots. -/
def restrict (J : Set ℕ+) : Tree → Tree
  | empty => empty
  | leaf s i => if i ∈ J then leaf s i else empty
  | node p n c => node p n fun j => (c j).restrict J

lemma restrict_keep (J : Set ℕ+) (p : ℕ∞) {n m : ℕ} (c : Fin n → Tree) (e : Fin m ↪o Fin n) :
    (keep p c e).restrict J = keep p (fun j => (c j).restrict J) e := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [keep_one, keep_one]
  · rw [keep_ne hm1, keep_ne hm1]; rfl

lemma restrict_update (J : Set ℕ+) (p : ℕ∞) {n : ℕ} (c : Fin n → Tree) (j : Fin n) (v : Tree) :
    (node p n (Function.update c j v)).restrict J =
      node p n (Function.update (fun j => (c j).restrict J) j (v.restrict J)) := by
  rw [restrict]; congr 1; funext k
  rcases eq_or_ne k j with rfl | hk
  · simp
  · simp [Function.update_of_ne hk]

/-- Restriction commutes with the generator. -/
lemma genL_restrict (J : Set ℕ+) (u : Tree) : ∀ (l : ℝ) (h : Tree → V),
    genL l (fun v => h (v.restrict J)) u = genL l h (u.restrict J) := by
  induction u with
  | empty => intro l h; simp [restrict]
  | leaf s i =>
    intro l h
    by_cases hi : i ∈ J <;> simp [restrict, hi]
  | node p n c ih =>
    intro l h
    rw [genL_node, restrict, genL_node]
    congr 1
    · simp [restrict_keep, restrict]
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [restrict_update]
      exact ih j _ fun v => h (node p n (Function.update (fun j => (c j).restrict J) j v))

theorem expectation_restrict (J : Set ℕ+) (h : Tree → V) (u : Tree) (t : ℝ) :
    expectation t (fun v => h (v.restrict J)) u = expectation t h (u.restrict J) :=
  Chain.semi_comp (J := jumps 0) (J' := jumps 0) (restrict J) (fun h u => genL_restrict J u 0 h) h u t

lemma restrict_sub (J : Set ℕ+) (u : Tree) : Sub (u.restrict J) u := by
  induction u with
  | empty => exact Sub.refl _
  | leaf s i =>
    by_cases hi : i ∈ J
    · simp [restrict, hi, Sub.refl]
    · simp [restrict, hi, sub_empty]
  | node p n c ih => exact sub_node ih

lemma Admissible.restrict (J : Set ℕ+) {u : Tree} (h : u.Admissible) : (u.restrict J).Admissible := by
  induction u with
  | empty => trivial
  | leaf s i => by_cases hi : i ∈ J <;> simp [Tree.restrict, hi, Admissible]
  | node p n c ih => exact h.map (fun j => ih j (h.2.2.1 j)) fun j => restrict_sub J (c j)

lemma support_restrict (J : Set ℕ+) (u : Tree) : (u.restrict J).support = u.support ∩ J := by
  induction u with
  | empty => simp [restrict, support]
  | leaf s i =>
    by_cases hi : i ∈ J
    · simp [restrict, hi, support]
    · ext k; simp only [restrict, hi, support, if_false]; simp; rintro rfl; exact hi
  | node p n c ih => simp [restrict, support, ih, iUnion_inter]

/-! ### Subtrees without leaves are invisible -/

open Classical in
/-- Replace every subtree without leaves by the empty tree. -/
def normal : Tree → Tree
  | empty => empty
  | leaf s i => leaf s i
  | node p n c => if (node p n c).support = ∅ then empty else node p n fun j => (c j).normal

/-- `h` does not see subtrees without leaves. -/
def Blind (h : Tree → V) : Prop := ∀ u, h u = h u.normal

lemma support_normal (u : Tree) : u.normal.support = u.support := by
  induction u with
  | empty => rfl
  | leaf s i => rfl
  | node p n c ih =>
    by_cases h : (node p n c).support = ∅
    · rw [normal, if_pos h, h]; rfl
    · rw [normal, if_neg h, support_node, support_node]; simp [ih]

lemma normal_eq_empty {u : Tree} (h : u.support = ∅) : u.normal = empty := by
  cases u with
  | empty => rfl
  | leaf s i => simp [support] at h
  | node p n c => rw [normal, if_pos h]

lemma normal_normal (u : Tree) : u.normal.normal = u.normal := by
  induction u with
  | empty => rfl
  | leaf s i => rfl
  | node p n c ih =>
    by_cases h : (node p n c).support = ∅
    · rw [normal, if_pos h]; rfl
    · have h' : (node p n fun j => (c j).normal).support ≠ ∅ := by
        simpa [support_node, support_normal] using h
      rw [normal, if_neg h, normal, if_neg h']; simp [ih]

lemma normal_node_congr {p : ℕ∞} {n : ℕ} {c c' : Fin n → Tree} (h : ∀ j, (c j).normal = (c' j).normal) :
    (node p n c).normal = (node p n c').normal := by
  have h1 : (node p n c).support = (node p n c').support := by
    rw [support_node, support_node]
    exact iUnion_congr fun j => by rw [← support_normal, h, support_normal]
  rw [normal, normal, h1]; simp [h]

lemma normal_keep_congr {p : ℕ∞} {n m : ℕ} {c c' : Fin n → Tree}
    (h : ∀ j, (c j).normal = (c' j).normal) (e : Fin m ↪o Fin n) :
    (keep p c e).normal = (keep p c' e).normal := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [keep_one, keep_one, h]
  · rw [keep_ne hm1, keep_ne hm1]; exact normal_node_congr fun j => h _

lemma normal_update_congr {n : ℕ} {c c' : Fin n → Tree} (h : ∀ j, (c j).normal = (c' j).normal)
    (j : Fin n) {v v' : Tree} (hv : v.normal = v'.normal) (k : Fin n) :
    (Function.update c j v k).normal = (Function.update c' j v' k).normal := by
  rcases eq_or_ne k j with rfl | hk
  · simpa using hv
  · simpa [Function.update_of_ne hk] using h k

lemma support_keep_subset (p : ℕ∞) {n m : ℕ} (c : Fin n → Tree) (e : Fin m ↪o Fin n) :
    (keep p c e).support ⊆ (node p n c).support := by
  rcases eq_or_ne m 1 with rfl | hm1
  · rw [keep_one]; exact subset_iUnion (fun j => (c j).support) _
  · rw [keep_ne hm1]; exact iUnion_subset fun k => subset_iUnion (fun j => (c j).support) (e k)

lemma support_update_subset (p : ℕ∞) {n : ℕ} (c : Fin n → Tree) (j : Fin n) (v : Tree)
    (hv : v.support ⊆ (c j).support) :
    (node p n (Function.update c j v)).support ⊆ (node p n c).support := by
  refine iUnion_subset fun k => Subset.trans ?_ (subset_iUnion (fun j => (c j).support) k)
  rcases eq_or_ne k j with rfl | hk
  · simpa using hv
  · simp [Function.update_of_ne hk]

lemma Blind.eq {h : Tree → V} (hh : Blind h) {u v : Tree} (huv : u.normal = v.normal) : h u = h v := by
  rw [hh u, huv, ← hh v]

lemma genL_of_support_empty (u : Tree) : ∀ (l : ℝ) (h : Tree → V), Blind h → u.support = ∅ →
    genL l h u = 0 := by
  induction u with
  | empty => intro l h _ _; simp
  | leaf s i => intro l h _ hu; simp [support] at hu
  | node p n c ih =>
    intro l h hh hu
    have hc : ∀ j, (c j).support = ∅ := fun j =>
      subset_eq_empty (subset_iUnion (fun j => (c j).support) j) hu
    rw [genL_node]
    have h1 : ∀ e : Fin (n / 2) ↪o Fin n, h (keep p c e) - h (node p n c) = 0 := fun e => by
      rw [sub_eq_zero]
      refine hh.eq ?_
      rw [normal_eq_empty hu, normal_eq_empty (subset_eq_empty (support_keep_subset p c e) hu)]
    have h2 : ∀ j, genL (l + loss p n) (fun v => h (node p n (Function.update c j v))) (c j) = 0 :=
      fun j => ih j _ _ (fun v => hh.eq (normal_node_congr fun k =>
        normal_update_congr (fun _ => rfl) j (normal_normal v).symm k)) (hc j)
    simp [h1, h2]

/-- The generator does not see subtrees without leaves. -/
lemma genL_normal (u : Tree) : ∀ (l : ℝ) (h : Tree → V), Blind h → genL l h u = genL l h u.normal := by
  induction u with
  | empty => intro l h _; rfl
  | leaf s i => intro l h _; rfl
  | node p n c ih =>
    intro l h hh
    by_cases hu : (node p n c).support = ∅
    · rw [genL_of_support_empty _ l h hh hu, normal_eq_empty hu]; simp
    · rw [normal, if_neg hu, genL_node, genL_node]
      have hc : ∀ j, (c j).normal = ((c j).normal).normal := fun j => (normal_normal _).symm
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [hh.eq (normal_keep_congr hc e), hh.eq (normal_node_congr hc)]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [ih j _ _ fun v => hh.eq (normal_node_congr fun k =>
          normal_update_congr (fun _ => rfl) j (normal_normal v).symm k)]
        congr 1; funext v
        exact hh.eq (normal_node_congr fun k => normal_update_congr hc j rfl k)

theorem expectation_normal {h : Tree → V} (hh : Blind h) (u : Tree) (t : ℝ) :
    expectation t h u = expectation t h u.normal := by
  have key : ∀ k, Blind (generator^[k] h) := by
    intro k; induction k with
    | zero => exact hh
    | succ k ih => rw [Function.iterate_succ_apply']; exact fun u => genL_normal u 0 _ ih
  exact tsum_congr fun k => by rw [key k u]

end Tree

end C01
