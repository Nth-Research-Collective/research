import C01.TreeGen
set_option linter.all false

/-! # Survival below a long single branch

`sv s u` bounds the probability that some leaf of `u` is still present at time `s`. A vertex with exactly
one nonempty slot gives the factor `ρ(s) = (1 + e^{-s}) / 2`. The bound does not depend on the number of
leaves below the branch. -/

open Filter Topology Set

noncomputable section

namespace C01.Tree

/-- The nonempty slots. -/
def occ {n : ℕ} (c : Fin n → Tree) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun j => (c j).support.Nonempty

lemma mem_occ {n : ℕ} {c : Fin n → Tree} {j : Fin n} : j ∈ occ c ↔ (c j).support.Nonempty := by
  classical simp [occ]

/-- `(1 + e^{-s}) / 2`: the clock does not ring, or the first sample retains the slot. -/
def rho (s : ℝ) : ℝ := (1 + Real.exp (-s)) / 2

lemma rho_pos (s : ℝ) : 0 < rho s := by unfold rho; positivity

lemma rho_le_one {s : ℝ} (hs : 0 ≤ s) : rho s ≤ 1 := by
  have : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  unfold rho; linarith

lemma rho_lt_one {s : ℝ} (hs : 0 < s) : rho s < 1 := by
  have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  unfold rho; linarith

def sv (s : ℝ) : Tree → ℝ
  | empty => 0
  | leaf _ _ => 1
  | node _ n c => if (occ c).card ≤ 1 then rho s * ∑ j, sv s (c j) else 1

/-- The time derivative of `sv`. -/
def dsv (s : ℝ) : Tree → ℝ
  | empty => 0
  | leaf _ _ => 0
  | node _ n c => if (occ c).card ≤ 1 then
      -(Real.exp (-s) / 2) * ∑ j, sv s (c j) + rho s * ∑ j, dsv s (c j) else 0

lemma hasDerivAt_sv (u : Tree) (s : ℝ) : HasDerivAt (fun s => sv s u) (dsv s u) s := by
  induction u with
  | empty => simpa [sv, dsv] using hasDerivAt_const s (0 : ℝ)
  | leaf _ _ => simpa [sv, dsv] using hasDerivAt_const s (1 : ℝ)
  | node p n c ih =>
    simp only [sv, dsv]
    split_ifs with h
    · have h1 : HasDerivAt rho (-(Real.exp (-s) / 2)) s := by
        have h2 : HasDerivAt rho (Real.exp (-s) * -1 / 2) s := ((hasDerivAt_neg s).exp.const_add 1).div_const 2
        rwa [show Real.exp (-s) * -1 / 2 = -(Real.exp (-s) / 2) by ring] at h2
      exact h1.mul (HasDerivAt.fun_sum fun j _ => ih j)
    · exact hasDerivAt_const s (1 : ℝ)

lemma sv_eq_zero (s : ℝ) (u : Tree) : u.support = ∅ → sv s u = 0 := by
  induction u with
  | empty => intro _; rfl
  | leaf _ i => intro h; exact absurd h (singleton_ne_empty i)
  | node p n c ih =>
    intro h
    have h1 : ∀ j, (c j).support = ∅ := by simpa [support_node] using h
    have h2 : occ c = ∅ := Finset.eq_empty_of_forall_notMem fun j hj => by
      rw [mem_occ, h1 j] at hj; exact not_nonempty_empty hj
    simp [sv, h2, fun j => ih j (h1 j)]

/-- With at most one nonempty slot the sum over the slots has at most one term. -/
lemma sum_sv_le {s : ℝ} {n : ℕ} {c : Fin n → Tree} (hc : (occ c).card ≤ 1) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, sv s (c j) ≤ B) : ∑ j, sv s (c j) ≤ B := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (occ c)) fun j _ hj => sv_eq_zero s _ (by
    rwa [mem_occ, not_nonempty_iff_eq_empty] at hj)]
  exact (Finset.sum_le_card_nsmul _ _ B fun j _ => h j).trans (by
    rw [nsmul_eq_mul]; exact mul_le_of_le_one_left hB (by exact_mod_cast hc))

lemma sv_nonneg (s : ℝ) (u : Tree) : 0 ≤ sv s u := by
  induction u with
  | empty => exact le_rfl
  | leaf _ _ => exact zero_le_one
  | node p n c ih =>
    simp only [sv]; split_ifs
    · exact mul_nonneg (rho_pos s).le (Finset.sum_nonneg fun j _ => ih j)
    · exact zero_le_one

lemma sv_le_one {s : ℝ} (hs : 0 ≤ s) (u : Tree) : sv s u ≤ 1 := by
  induction u with
  | empty => exact zero_le_one
  | leaf _ _ => exact le_rfl
  | node p n c ih =>
    simp only [sv]; split_ifs with h
    · exact mul_le_one₀ (rho_le_one hs) (Finset.sum_nonneg fun j _ => sv_nonneg s _)
        (sum_sv_le h zero_le_one ih)
    · exact le_rfl

lemma occ_mono {n : ℕ} {c c' : Fin n → Tree} (h : ∀ j, (c' j).support ⊆ (c j).support) : occ c' ⊆ occ c :=
  fun j hj => mem_occ.2 ((mem_occ.1 hj).mono (h j))

lemma card_occ_comp {n m : ℕ} (c : Fin n → Tree) (e : Fin m ↪o Fin n) : (occ (c ∘ e)).card ≤ (occ c).card :=
  Finset.card_le_card_of_injOn e (fun k hk => mem_occ.2 (mem_occ (c := c ∘ e).1 hk)) e.injective.injOn

lemma sv_keep_le {s : ℝ} (hs : 0 ≤ s) {p : ℕ∞} {n m : ℕ} {c : Fin n → Tree} (hc : (occ c).card ≤ 1)
    (e : Fin m ↪o Fin n) : sv s (keep p c e) ≤ ∑ k, sv s (c (e k)) := by
  rcases eq_or_ne m 1 with rfl | hm
  · rw [keep_one]; simp
  · rw [keep_ne hm, sv, if_pos ((card_occ_comp c e).trans hc)]
    exact mul_le_of_le_one_left (Finset.sum_nonneg fun k _ => sv_nonneg s _) (rho_le_one hs)

lemma list_sum_nonpos {l : List ℝ} (h : ∀ x ∈ l, x ≤ 0) : l.sum ≤ 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons]
    exact add_nonpos (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

lemma one_le_sv_zero (u : Tree) : u.support ≠ ∅ → 1 ≤ sv 0 u := by
  induction u with
  | empty => intro h; exact absurd rfl h
  | leaf _ _ => intro _; exact le_rfl
  | node p n c ih =>
    intro h
    have h1 : ∃ j, (c j).support ≠ ∅ := by
      by_contra h2; push Not at h2; exact h (by simp [support_node, h2])
    obtain ⟨j, hj⟩ := h1
    rw [sv]; split_ifs
    · have h2 : rho 0 = 1 := by simp [rho]
      rw [h2, one_mul]
      exact (ih j hj).trans (Finset.single_le_sum (f := fun j => sv 0 (c j)) (fun j _ => sv_nonneg 0 _) (Finset.mem_univ j))
    · exact le_rfl

/-- `sv` is a supersolution. -/
lemma genL_sv_le {s : ℝ} (hs : 0 ≤ s) (u : Tree) : ∀ l, u.Admissible → Room l u →
    genL l (sv s) u ≤ dsv s u := by
  induction u with
  | empty => intro l _ _; simp [dsv]
  | leaf _ _ => intro l _ hr; simp only [genL_leaf, sv, dsv, Room] at *; simp; exact hr.le
  | node p n c ih =>
    intro l h hr
    by_cases hc : (occ c).card ≤ 1
    · have hn : 2 ≤ n := h.2.1
      have hS : 0 ≤ ∑ j, sv s (c j) := Finset.sum_nonneg fun j _ => sv_nonneg s _
      have hcard : (0 : ℝ) < Fintype.card (Fin (n / 2) ↪o Fin n) := by exact_mod_cast Fintype.card_pos
      have hsv : sv s (node p n c) = rho s * ∑ j, sv s (c j) := by rw [sv, if_pos hc]
      rw [genL_node, dsv, if_pos hc]
      refine add_le_add ?_ ?_
      · -- the clock of the vertex
        have h1 : ∑ e : Fin (n / 2) ↪o Fin n, (sv s (keep p c e) - sv s (node p n c)) ≤
            (Fintype.card (Fin (n / 2) ↪o Fin n) : ℝ) * (-(Real.exp (-s) / 2) * ∑ j, sv s (c j)) := by
          rw [Finset.sum_sub_distrib]
          have h2 := Finset.sum_le_sum fun (e : Fin (n / 2) ↪o Fin n) (_ : e ∈ Finset.univ) => sv_keep_le (p := p) hs hc e
          rw [sum_orderEmb_sum (by omega : 1 ≤ n) fun j => sv s (c j)] at h2
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hsv]
          have h3 : (((n / 2 : ℕ) : ℝ) / n) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            have : (n / 2) * 2 ≤ 1 * n := by omega
            exact_mod_cast this
          have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h3 hS) hcard.le
          rw [smul_eq_mul] at h2
          unfold rho
          nlinarith
        rw [smul_eq_mul, inv_mul_le_iff₀ hcard]
        exact h1
      · rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        have hr' := room_child h hr j
        have hval : ∀ v : Tree, v.support ⊆ (c j).support → sv s (node p n (Function.update c j v)) =
            rho s • sv s v + rho s * ∑ k ∈ Finset.univ.erase j, sv s (c k) := by
          intro v hv
          have h1 : (occ (Function.update c j v)).card ≤ 1 := by
            refine (Finset.card_le_card (occ_mono fun k => ?_)).trans hc
            rcases eq_or_ne k j with rfl | hk
            · simpa using hv
            · simp [Function.update_of_ne hk]
          rw [sv, if_pos h1, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), mul_add, smul_eq_mul]
          congr 2
          · simp
          · exact Finset.sum_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        have h2 : genL (l + loss p n) (fun v => sv s (node p n (Function.update c j v))) (c j) =
            rho s • genL (l + loss p n) (sv s) (c j) := by
          rw [← genL_affine]
          exact Chain.gen_congr (hval _ subset_rfl) fun q hq => hval _ (jumps_spec _ _ (h.2.2.1 j) q hq).2.1.1
        rw [h2, smul_eq_mul]
        exact mul_le_mul_of_nonneg_left (ih j _ (h.2.2.1 j) hr') (rho_pos s).le
    · have h1 : sv s (node p n c) = 1 := by rw [sv, if_neg hc]
      rw [dsv, if_neg hc, genL, Chain.gen]
      refine list_sum_nonpos fun x hx => ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hx
      rw [h1, smul_eq_mul]
      exact mul_nonpos_of_nonneg_of_nonpos (jumps_nonneg _ l h hr q hq) (by linarith [sv_le_one hs q.2])

/-- The survival bound for the chain. -/
theorem expectation_le_sv {h : Tree → ℝ} (hb : Chain.LBdd {u | u.Admissible} size h) (h1 : ∀ u, u.Admissible → h u ≤ 1)
    (h0 : ∀ u, u.Admissible → u.support = ∅ → h u ≤ 0) {u : Tree} (hu : u.Admissible) {t : ℝ} (ht : 0 ≤ t) :
    expectation t h u ≤ sv t u := by
  have key := Chain.nonneg_of_supersolution good (D := fun s x => sv s x - Chain.semi (jumps 0) s h x)
    (D' := fun s x => dsv s x - Chain.gen (jumps 0) (Chain.semi (jumps 0) s h) x)
    (fun x hx s => (hasDerivAt_sv x s).sub (Chain.hasDerivAt_semi good hb hx s))
    (fun x hx s hs => by
      rw [Chain.gen_sub]
      exact sub_le_sub_right (genL_sv_le hs x 0 hx (room_zero hx)) _)
    (fun x hx => by
      simp only [Chain.semi_zero, sub_nonneg]
      by_cases hs : x.support = ∅
      · exact (h0 x hx hs).trans (sv_nonneg _ _)
      · exact (h1 x hx).trans (one_le_sv_zero x hs)) u hu t ht
  rw [expectation_eq]; linarith

/-- All leaves are below a branch of `k` slots. -/
def Thin : ℕ → Tree → Prop
  | 0, _ => True
  | _ + 1, empty => True
  | _ + 1, leaf _ _ => False
  | k + 1, node _ _ c => ∃ j, (∀ i ≠ j, (c i).support = ∅) ∧ Thin k (c j)

lemma sv_le_of_thin {s : ℝ} (hs : 0 ≤ s) (k : ℕ) : ∀ u, Thin k u → sv s u ≤ rho s ^ k := by
  induction k with
  | zero => intro u _; simpa using sv_le_one hs u
  | succ k ih =>
    intro u hu
    cases u with
    | empty => exact pow_nonneg (rho_pos s).le _
    | leaf _ _ => exact hu.elim
    | node p n c =>
      obtain ⟨j, hj, hk⟩ := hu
      have h1 : occ c ⊆ {j} := fun i hi => by
        by_contra h; rw [Finset.mem_singleton] at h
        rw [mem_occ, hj i h] at hi; exact not_nonempty_empty hi
      rw [sv, if_pos ((Finset.card_le_card h1).trans (by simp)), pow_succ']
      refine mul_le_mul_of_nonneg_left ?_ (rho_pos s).le
      rw [Finset.sum_eq_single j (fun i _ hi => sv_eq_zero s _ (hj i hi)) (by simp)]
      exact ih _ hk

end C01.Tree
