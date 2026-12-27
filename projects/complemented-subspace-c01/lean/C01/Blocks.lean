import C01.Omega
import C01.Survive
set_option linter.all false

/-! # The tree norm and Lemma 5: large block sums -/

open Filter Topology Set

noncomputable section

namespace C01

namespace Tree

lemma lin_congr {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {α β : Bool → ℕ+ → V} {u : Tree}
    (h : ∀ s, ∀ i ∈ u.support, α s i = β s i) : lin α u = lin β u := by
  induction u with
  | empty => rfl
  | leaf s i => exact h s i rfl
  | node p n c ih =>
    simp only [lin]
    congr 1
    exact Finset.sum_congr rfl fun j _ => ih j fun s i hi => h s i (mem_iUnion.2 ⟨j, hi⟩)

/-- The value of a tree at `|x|`. -/
def val (x : ℕ+ →₀ ℝ) (u : Tree) : ℝ := lin (fun _ i => |x i|) u

@[simp] lemma val_empty (x : ℕ+ →₀ ℝ) : val x empty = 0 := rfl

lemma val_node (x : ℕ+ →₀ ℝ) (p : ℕ∞) (n : ℕ) (c : Fin n → Tree) :
    val x (node p n c) = slotWeight p n * ∑ j, val x (c j) := rfl

lemma val_nonneg (x : ℕ+ →₀ ℝ) {u : Tree} (h : u.Admissible) : 0 ≤ val x u := by
  induction u with
  | empty => exact le_rfl
  | leaf s i => exact abs_nonneg _
  | node p n c ih =>
    exact mul_nonneg (slotWeight_nonneg p n) (Finset.sum_nonneg fun j _ => ih j (h.2.2.1 j))

lemma abs_eval_le_val (x : ℕ+ →₀ ℝ) {u : Tree} (h : u.Admissible) : |u.eval x| ≤ val x u := by
  induction u with
  | empty => simp [eval]
  | leaf s i => cases s <;> simp [eval, val, lin]
  | node p n c ih =>
    rw [val_node, eval, abs_mul, abs_of_nonneg (slotWeight_nonneg p n)]
    exact mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun j _ => ih j (h.2.2.1 j))) (slotWeight_nonneg p n)

/-- Choose the signs of the leaves according to `x`. -/
def sgn (x : ℕ+ →₀ ℝ) : Tree → Tree
  | empty => empty
  | leaf _ i => leaf (decide (0 ≤ x i)) i
  | node p n c => node p n fun j => (c j).sgn x

lemma sgn_spec (x : ℕ+ →₀ ℝ) {u : Tree} : u.Admissible →
    (u.sgn x).Admissible ∧ Sub (u.sgn x) u ∧ (u.sgn x).eval x = val x u := by
  induction u with
  | empty => exact fun _ => ⟨trivial, Sub.refl _, rfl⟩
  | leaf s i =>
    refine fun _ => ⟨trivial, ⟨subset_rfl, fun r m d h => by cases h⟩, ?_⟩
    by_cases hx : 0 ≤ x i
    · simp [sgn, eval, val, lin, hx, abs_of_nonneg hx]
    · simp [sgn, eval, val, lin, hx, abs_of_neg (not_le.1 hx)]
  | node p n c ih =>
    intro h
    refine ⟨h.map (fun j => (ih j (h.2.2.1 j)).1) fun j => (ih j (h.2.2.1 j)).2.1,
      sub_node fun j => (ih j (h.2.2.1 j)).2.1, ?_⟩
    rw [val_node, sgn, eval]
    congr 1
    exact Finset.sum_congr rfl fun j _ => (ih j (h.2.2.1 j)).2.2

lemma lin_finset_sum (S : Finset ℕ+) (a : ℕ+ → ℝ) (β : ℕ+ → Bool → ℕ+ → ℝ) (u : Tree) :
    lin (fun s i => ∑ k ∈ S, a k * β k s i) u = ∑ k ∈ S, a k * lin (β k) u := by
  induction u with
  | empty => simp [lin]
  | leaf s i => simp [lin]
  | node p n c ih =>
    simp only [lin, ih, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.mul_sum]; ring

/-- The functional of a tree in coordinates. -/
lemma eval_eq_sum (x : ℕ+ →₀ ℝ) {u : Tree} (h : u.Admissible) :
    u.eval x = x.sum fun i a => a * coordF i u.code := by
  have h1 : ∀ (s : Bool) (i : ℕ+), (if s then x i else -x i) =
      x.sum fun k a => a * (if i = k then (if s then (1 : ℝ) else -1) else 0) := by
    intro s i
    rw [Finsupp.sum]
    by_cases hi : i ∈ x.support
    · rw [Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (fun h => absurd hi h)]
      cases s <;> simp
    · have : x i = 0 := by simpa using hi
      rw [Finset.sum_eq_zero]
      · simp [this]
      · intro k hk; have : i ≠ k := by rintro rfl; exact hi hk
        simp [this]
  rw [lin_eval, lin_congr (fun s i _ => h1 s i)]
  simp only [Finsupp.sum]
  rw [lin_finset_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [coordF_code k h]

lemma abs_coordF_le_one (i : ℕ+) (v : Omega) : |coordF i v| ≤ 1 := by
  by_cases hv : (v : ℕ+ → Letter) i = OnePoint.infty
  · simp [coordF, hv]
  · obtain ⟨w, hw⟩ := OnePoint.ne_infty_iff_exists.1 hv
    rw [coordF, ← hw, OnePoint.elim_some]
    exact ((goodWord v.2 hw.symm).abs_weight_le).trans (pow_le_one₀ (by norm_num) (by norm_num))

lemma abs_eval_le_sum (x : ℕ+ →₀ ℝ) {u : Tree} (h : u.Admissible) : |u.eval x| ≤ ∑ i ∈ x.support, |x i| := by
  rw [eval_eq_sum x h, Finsupp.sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_coordF_le_one i (pt u h))

lemma bddAbove_norm (x : ℕ+ →₀ ℝ) : BddAbove (range fun u : {u : Tree // u.Admissible} => |u.1.eval x|) :=
  ⟨_, by rintro _ ⟨u, rfl⟩; exact abs_eval_le_sum x u.2⟩

lemma abs_eval_le_norm (x : ℕ+ →₀ ℝ) {u : Tree} (h : u.Admissible) : |u.eval x| ≤ treeNorm x :=
  le_ciSup (bddAbove_norm x) ⟨u, h⟩

lemma val_le_norm (x : ℕ+ →₀ ℝ) {u : Tree} (h : u.Admissible) : val x u ≤ treeNorm x := by
  obtain ⟨h1, -, h3⟩ := sgn_spec x h
  rw [← h3]; exact (le_abs_self _).trans (abs_eval_le_norm x h1)

lemma exists_val_gt {x : ℕ+ →₀ ℝ} {c : ℝ} (hc : c < treeNorm x) : ∃ u : Tree, u.Admissible ∧ c < val x u := by
  haveI : Nonempty {u : Tree // u.Admissible} := ⟨⟨empty, trivial⟩⟩
  obtain ⟨u, hu⟩ := exists_lt_of_lt_ciSup hc
  exact ⟨u.1, u.2, hu.trans_le (abs_eval_le_val x u.2)⟩

lemma val_restrict (x : ℕ+ →₀ ℝ) (u : Tree) : val x (u.restrict x.support) = val x u := by
  induction u with
  | empty => rfl
  | leaf s i =>
    by_cases hi : i ∈ (x.support : Set ℕ+)
    · simp only [restrict, if_pos hi]
    · simp only [restrict, if_neg hi, val_empty]
      have : x i = 0 := by simpa using hi
      simp [val, lin, this]
  | node p n c ih => rw [restrict, val_node, val_node]; congr 1; exact Finset.sum_congr rfl fun j _ => ih j

lemma val_eq_zero (x : ℕ+ →₀ ℝ) {u : Tree} (h : u.support = ∅) : val x u = 0 := by
  have h1 : val x u = lin (fun _ _ => (0 : ℝ)) u := lin_congr fun s i hi => by rw [h] at hi; exact absurd hi (notMem_empty _)
  rw [h1]
  clear h h1
  induction u with
  | empty => rfl
  | leaf _ _ => rfl
  | node p n c ih => simp [lin, ih]

/-! ### A good tree on one block -/

/-- A leaf, or a root label greater than `d`. -/
def Late (d : ℕ) (u : Tree) : Prop := ∀ r m c, u = node r m c → (d : ℕ∞) < r

lemma sum_split {n : ℕ} (f : Fin n → ℝ) (j0 : Fin n) (h0 : ∀ j < j0, f j = 0) :
    ∑ j, f j = f j0 + ∑ j, if j0 < j then f j else 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j0)]
  congr 1
  rw [← Finset.add_sum_erase _ (fun j => if j0 < j then f j else 0) (Finset.mem_univ j0)]
  simp only [lt_irrefl, if_false, zero_add]
  refine Finset.sum_congr rfl fun j hj => ?_
  split_ifs with h
  · rfl
  · exact h0 j (lt_of_le_of_ne (not_lt.1 h) (Finset.ne_of_mem_erase hj))

/-- The later children carry more than `1/4`, and their labels exceed an index of the block. -/
lemma later_children {x : ℕ+ →₀ ℝ} (hx : treeNorm x ≤ 1) {p : ℕ∞} {n : ℕ} {c : Fin n → Tree}
    (hu : (node p n c).Admissible) (hv : 7 / 8 < val x (node p n c)) :
    ∃ j0, (c j0).support.Nonempty ∧ 1 / 4 < slotWeight p n * ∑ j, if j0 < j then val x (c j) else 0 := by
  classical
  have hne : (occ c).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 : ∀ j, val x (c j) = 0 := fun j => val_eq_zero x (by
      rw [← not_nonempty_iff_eq_empty, ← mem_occ, h]; simp)
    rw [val_node] at hv; simp [h1] at hv; linarith
  refine ⟨(occ c).min' hne, mem_occ.1 ((occ c).min'_mem hne), ?_⟩
  set j0 := (occ c).min' hne
  have h1 := sum_split (fun j => val x (c j)) j0 fun j hj => val_eq_zero x (by
    rw [← not_nonempty_iff_eq_empty, ← mem_occ]
    exact fun h => absurd ((occ c).min'_le j h) (not_le.2 hj))
  rw [val_node, h1, mul_add] at hv
  have h2 : slotWeight p n * val x (c j0) ≤ 5 / 8 * 1 :=
    mul_le_mul (slotWeight_le hu.1 hu.2.1) ((val_le_norm x (hu.2.2.1 j0)).trans hx) (val_nonneg x (hu.2.2.1 j0)) (by norm_num)
  linarith

lemma eventually_gain_eq (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ p, gain p n ≤ gain d n := by
  have h1 : 0 < gainExponent d := by rw [gainExponent_coe]; positivity
  have h2 : (fun x : ℝ => 1 + Real.log x) =o[atTop] fun x => x ^ gainExponent d :=
    ((Asymptotics.isLittleO_const_left (F'' := ℝ)).2 (Or.inr (tendsto_norm_atTop_atTop.comp (tendsto_rpow_atTop h1)))).add
      (isLittleO_log_rpow_atTop h1)
  have h3 := (h2.bound one_pos).and (eventually_ge_atTop (1 : ℝ))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h3] with n hn p
  obtain ⟨hn, hn1⟩ := hn
  have h4 : 1 + Real.log n ≤ (n : ℝ) ^ gainExponent d := by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ gainExponent d)] at hn
    exact (le_abs_self _).trans hn
  rw [gain, gain, min_eq_right h4]; exact min_le_right _ _

/-- The property in the proof: a constant `c`, and for each `d` arbitrarily late blocks with a tree of value at
least `c` that is a leaf or has a root label greater than `d`. -/
lemma exists_good_blocks {x : ℕ → ℕ+ →₀ ℝ} (hx : ∀ k, treeNorm (x k) = 1)
    (hidx : ∀ k, ∀ i ∈ (x k).support, k < (i : ℕ)) :
    ∃ c : ℝ, 0 < c ∧ ∀ d K : ℕ, ∃ k, K ≤ k ∧ ∃ v : Tree, v.Admissible ∧ v.support ⊆ (x k).support ∧
      c ≤ val (x k) v ∧ Late d v := by
  have hu : ∀ k, ∃ u : Tree, u.Admissible ∧ u.support ⊆ (x k).support ∧ 7 / 8 < val (x k) u := by
    intro k
    obtain ⟨u, hu, hv⟩ := exists_val_gt (x := x k) (c := 7 / 8) (by rw [hx]; norm_num)
    exact ⟨u.restrict (x k).support, hu.restrict _, by rw [support_restrict]; exact inter_subset_right, by rwa [val_restrict]⟩
  choose u hadm hsupp hval using hu
  -- a later child of a vertex has a large label
  have hlate : ∀ (k : ℕ) (p : ℕ∞) (n : ℕ) (c : Fin n → Tree), u k = node p n c → ∀ j0 j, (c j0).support.Nonempty → j0 < j →
      Late k (c j) := by
    intro k p n c hk j0 j ⟨i, hi⟩ hj r m d hd
    have h1 := hadm k; rw [hk] at h1
    have h2 := hsupp k; rw [hk] at h2
    have h3 : k < (i : ℕ) := hidx k i (h2 (mem_iUnion.2 ⟨j0, hi⟩))
    exact (by exact_mod_cast h3 : (k : ℕ∞) < ((i : ℕ) : ℕ∞)).trans ((h1.2.2.2.2 j r m d hd).2 j0 hj i hi)
  have late_mono : ∀ {d k : ℕ} {v : Tree}, d ≤ k → Late k v → Late d v := fun hdk h r m c hc =>
    (by exact_mod_cast hdk : (_ : ℕ∞) ≤ _).trans_lt (h r m c hc)
  by_cases hA : ∃ᶠ k in atTop, ∃ s i, u k = leaf s i
  · refine ⟨7 / 8, by norm_num, fun d K => ?_⟩
    obtain ⟨k, ⟨s, i, hk⟩, hK⟩ := (hA.and_eventually (eventually_ge_atTop K)).exists
    exact ⟨k, hK, u k, hadm k, hsupp k, (hval k).le, fun r m c h => by rw [hk] at h; cases h⟩
  by_cases hB : ∃ M : ℕ, ∃ᶠ k in atTop, ∃ p n c, u k = node p n c ∧ n ≤ M
  · obtain ⟨M, hB⟩ := hB
    have hM : 0 < M := by
      obtain ⟨k, p, n, c, hk, hn⟩ := hB.exists
      have := hadm k; rw [hk] at this; have := this.2.1; omega
    have hM' : (0 : ℝ) < M := by exact_mod_cast hM
    refine ⟨1 / (4 * M), by positivity, fun d K => ?_⟩
    obtain ⟨k, ⟨p, n, c, hk, hn⟩, hK⟩ := (hB.and_eventually (eventually_ge_atTop (max K d))).exists
    have ha := hadm k; have hv := hval k; have hs := hsupp k
    rw [hk] at ha hv hs
    obtain ⟨j0, hj0, h1⟩ := later_children (hx k).le ha hv
    have h2 : 1 / 4 < ∑ j, if j0 < j then val (x k) (c j) else 0 := by
      refine h1.trans_le (mul_le_of_le_one_left (Finset.sum_nonneg fun j _ => ?_) ((slotWeight_le ha.1 ha.2.1).trans (by norm_num)))
      split_ifs; exacts [val_nonneg _ (ha.2.2.1 j), le_rfl]
    have h3 : ∃ j, 1 / (4 * M : ℝ) < if j0 < j then val (x k) (c j) else 0 := by
      by_contra h; push Not at h
      have h4 := Finset.sum_le_card_nsmul Finset.univ _ _ fun j _ => h j
      rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
      have h5 : (n : ℝ) * (1 / (4 * M)) ≤ M * (1 / (4 * M)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
      have h6 : (M : ℝ) * (1 / (4 * M)) = 1 / 4 := by field_simp
      linarith
    obtain ⟨j, hj⟩ := h3
    split_ifs at hj with hjj
    · exact ⟨k, (le_max_left _ _).trans hK, c j, ha.2.2.1 j, (subset_iUnion (fun j => (c j).support) j).trans hs, hj.le,
        late_mono ((le_max_right _ _).trans hK) (hlate k p n c hk j0 j hj0 hjj)⟩
    · exact absurd hj (not_lt.2 (by positivity))
  · refine ⟨1 / 4, by norm_num, fun d K => ?_⟩
    push Not at hA hB
    obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_gain_eq (d + 1))
    obtain ⟨k, hkA, hkB, hK⟩ := (hA.and ((hB N).and (eventually_ge_atTop (max K (d + 1))))).exists
    have ha := hadm k; have hv := hval k; have hs := hsupp k
    rcases hk : u k with _ | ⟨s, i⟩ | ⟨p, n, c⟩
    · rw [hk] at hv; norm_num at hv
    · exact absurd hk (hkA s i)
    rw [hk] at ha hv hs
    have hn : N < n := hkB p n c hk
    obtain ⟨j0, hj0, h1⟩ := later_children (hx k).le ha hv
    refine ⟨k, (le_max_left _ _).trans hK, node ((d + 1 : ℕ) : ℕ∞) n fun j => if j0 < j then c j else empty, ?_, ?_, ?_, ?_⟩
    · refine ⟨by exact_mod_cast Nat.le_add_left 1 d, ha.2.1, fun j => ?_, fun j j' hjj i hi i' hi' => ?_, fun j r m e he => ?_⟩
      · beta_reduce; split_ifs; exacts [ha.2.2.1 j, trivial]
      · beta_reduce at hi hi'; split_ifs at hi hi'
        · exact ha.2.2.2.1 j j' hjj i hi i' hi'
        all_goals first | exact absurd hi (notMem_empty _) | exact absurd hi' (notMem_empty _)
      · beta_reduce at he; split_ifs at he with hj
        refine ⟨?_, fun j' hjj i hi => ?_⟩
        · have h2 := late_mono ((le_max_right _ _).trans hK) (hlate k p n c hk j0 j hj0 hj) r m e he
          exact Order.add_one_le_of_lt h2
        · beta_reduce at hi; split_ifs at hi
          · exact (ha.2.2.2.2 j r m e he).2 j' hjj i hi
          · exact absurd hi (notMem_empty _)
    · refine iUnion_subset fun j => ?_
      by_cases hj : j0 < j
      · simp only [if_pos hj]; exact (subset_iUnion (fun j => (c j).support) j).trans hs
      · simp only [if_neg hj]; exact empty_subset _
    · rw [val_node]
      have h2 : ∀ j, val (x k) (if j0 < j then c j else empty) = if j0 < j then val (x k) (c j) else 0 := fun j => by
        split_ifs <;> rfl
      simp only [h2]
      refine h1.le.trans (mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => ?_))
      · exact div_le_div_of_nonneg_right (hN n hn.le p) (Nat.cast_nonneg n)
      · split_ifs; exacts [val_nonneg _ (ha.2.2.1 j), le_rfl]
    · intro r m e he; cases he; exact_mod_cast Nat.lt_succ_self d

end Tree

/-! ### Joining the trees -/

open Tree in
theorem lemma5 : Lemma5 := by
  classical
  intro x hx hsucc M
  have hne : ∀ k, (x k).support.Nonempty := by
    intro k; rw [Finset.nonempty_iff_ne_empty]; intro h
    have h1 : x k = 0 := Finsupp.support_eq_empty.1 h
    have h2 : treeNorm (x k) = 0 := by
      rw [h1, treeNorm]
      have : ∀ u : {u : Tree // u.Admissible}, |u.1.eval ((0 : ℕ+ →₀ ℝ) : ℕ+ → ℝ)| = 0 := fun u =>
        le_antisymm (by simpa using abs_eval_le_sum 0 u.2) (abs_nonneg _)
      haveI h0 : Nonempty {u : Tree // u.Admissible} := ⟨⟨.empty, trivial⟩⟩
      exact (iSup_congr ‹∀ u : {u : Tree // u.Admissible}, _›).trans ciSup_const
    rw [hx] at h2; exact one_ne_zero h2
  have hlt : ∀ k k', k < k' → ∀ i ∈ (x k).support, ∀ i' ∈ (x k').support, i < i' := by
    intro k k' h
    induction k', h using Nat.le_induction with
    | base => exact hsucc k
    | succ k' _ ih =>
      intro i hi i' hi'
      obtain ⟨j, hj⟩ := hne k'
      exact (ih i hi j hj).trans (hsucc k' j hj i' hi')
  have hidx : ∀ k, ∀ i ∈ (x k).support, k < (i : ℕ) := by
    intro k; induction k with
    | zero => intro i _; exact i.pos
    | succ k ih =>
      intro i hi
      obtain ⟨j, hj⟩ := hne k
      have h1 := ih j hj
      have h2 : (j : ℕ) < i := hsucc k j hj i hi
      omega
  obtain ⟨c, hc, H⟩ := exists_good_blocks hx hidx
  choose κ hκ v hadm hsupp hval hlate using H
  -- the choices, one after another
  let B : ℕ → ℕ := fun k => (x k).support.sup fun i => (i : ℕ)
  let st : ℕ → ℕ × ℕ := fun n => Nat.rec (1, 0) (fun _ q => (1 + B (κ q.1 q.2), κ q.1 q.2 + 1)) n
  let k : ℕ → ℕ := fun n => κ (st n).1 (st n).2
  let w : ℕ → Tree := fun n => v (st n).1 (st n).2
  have hst : ∀ n, st (n + 1) = (1 + B (k n), k n + 1) := fun n => rfl
  have hk : StrictMono k := strictMono_nat_of_lt_succ fun n => by
    have := hκ (st (n + 1)).1 (st (n + 1)).2
    rw [hst] at this
    exact this
  have hB : ∀ m n, m < n → ∀ i ∈ (x (k m)).support, (i : ℕ) < (st n).1 := by
    intro m n hmn i hi
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [hst]
    have h1 : (i : ℕ) ≤ B (k n) := by
      rcases (Nat.lt_succ_iff.1 hmn).eq_or_lt with rfl | h
      · exact Finset.le_sup (f := fun i : ℕ+ => (i : ℕ)) hi
      · obtain ⟨j, hj⟩ := hne (k n)
        have h2 : (i : ℕ) < j := hlt _ _ (hk h) i hi j hj
        exact h2.le.trans (Finset.le_sup (f := fun i : ℕ+ => (i : ℕ)) hj)
    simp only; omega
  have hd1 : ∀ n, 1 ≤ (st n).1 := by
    intro n; cases n with
    | zero => exact le_rfl
    | succ n => rw [hst]; simp
  -- one root
  have htree : ∀ m, 2 ≤ m → (node 1 m fun j : Fin m => w j).Admissible := by
    intro m hm
    refine ⟨le_rfl, hm, fun j => hadm _ _, fun j j' hjj i hi i' hi' => ?_, fun j r q e he => ⟨?_, fun j' hjj i hi => ?_⟩⟩
    · exact hlt _ _ (hk hjj) i (hsupp _ _ hi) i' (hsupp _ _ hi')
    · have h1 := hlate _ _ r q e he
      refine Order.add_one_le_of_lt (lt_of_le_of_lt ?_ h1)
      exact_mod_cast hd1 j
    · have h1 := hlate _ _ r q e he
      refine lt_trans ?_ h1
      exact_mod_cast hB j' j hjj i (hsupp _ _ hi)
  -- the value
  have hbig : ∀ m, 2 ≤ m → c * gain 1 m ≤ treeNorm (∑ l ∈ (Finset.range m).image k, x l) := by
    intro m hm
    refine le_trans ?_ (val_le_norm _ (htree m hm))
    rw [val_node]
    have h1 : ∀ j : Fin m, c ≤ val (∑ l ∈ (Finset.range m).image k, x l) (w j) := by
      intro j
      refine (hval (st j).1 (st j).2).trans (le_of_eq (lin_congr fun s i hi => ?_))
      have hi' : i ∈ (x (k j)).support := hsupp _ _ hi
      congr 1
      rw [Finsupp.finset_sum_apply, Finset.sum_eq_single (k j)]
      · intro l hl hlk
        by_contra h
        have h3 : i ∈ (x l).support := Finsupp.mem_support_iff.2 h
        rcases lt_or_gt_of_ne hlk with h4 | h4
        · exact lt_irrefl _ (hlt _ _ h4 i h3 i hi')
        · exact lt_irrefl _ (hlt _ _ h4 i hi' i h3)
      · intro h; exact absurd (Finset.mem_image_of_mem k (Finset.mem_range.2 j.2)) h
    have h2 := Finset.card_nsmul_le_sum Finset.univ _ c fun j _ => h1 j
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have hm0 : (m : ℝ) ≠ 0 := by positivity
    calc c * gain 1 m = slotWeight 1 m * (m * c) := by rw [slotWeight]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (slotWeight_nonneg _ _)
  -- the gain tends to infinity
  have hg : Tendsto (fun m : ℕ => gain 1 m) atTop atTop := by
    have h1 : (0 : ℝ) < gainExponent 1 := by
      have := gainExponent_coe 1; simp only [Nat.cast_one] at this; rw [this]; positivity
    have h2 := (tendsto_rpow_atTop h1).comp tendsto_natCast_atTop_atTop
    have h3 := tendsto_atTop_add_const_left _ (1 : ℝ) (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [h2.eventually_ge_atTop b, h3.eventually_ge_atTop b] with m h4 h5 using le_min h4 h5
  obtain ⟨m, hm, hm2⟩ := (((hg.const_mul_atTop hc).eventually_gt_atTop M).and (eventually_ge_atTop 2)).exists
  exact ⟨_, hm.trans_le (hbig m hm2)⟩

end C01
