import C01.Reflexive
set_option linter.all false

/-! # Proposition 11: the whole eigenspace

`h` is *represented* by leaf values `β` if `h(u) = lin β u` for each finite tree `u`. The eigenfunctions
of `A_t` with eigenvalue `e^{-t}` are exactly the represented functions, and these form `Y`. -/

open Filter Topology Set
open scoped NNReal

noncomputable section

namespace C01

/-! ### Uniqueness of eigenfunctions of the chain -/

namespace Chain

variable {X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {J : X → List (ℝ × X)}

lemma gen_shift {F G : X → V} {x : X} {e : V} (hx : F x = G x + e) (hq : ∀ q ∈ J x, F q.2 = G q.2) :
    gen J F x = gen J G x - ((J x).map Prod.fst).sum • e := by
  simp only [gen, hx]
  revert hq
  induction J x with
  | nil => intro _; simp
  | cons a l ih =>
    intro hq
    simp only [List.map_cons, List.sum_cons]
    rw [ih fun q hq' => hq q (List.mem_cons_of_mem _ hq'), hq a List.mem_cons_self]
    module

/-- If `H = L` on the states below `x`, and `L` is an eigenfunction of the generator for `-1`, then
`H(x) = L(x)` as soon as `H` is an eigenfunction at `x` and the exit rate of `x` is not one. -/
lemma eigen_unique {S : Set X} {H L : X → V} {x : X} {t : ℝ} (ht : t ≠ 0) (hS : ∀ y ∈ S, ∀ q ∈ J y, q.2 ∈ S)
    (hx : ∀ q ∈ J x, q.2 ∈ S) (hHL : ∀ y ∈ S, H y = L y) (hL : ∀ y ∈ S, gen J L y = (-1 : ℝ) • L y)
    (hLx : gen J L x = (-1 : ℝ) • L x) (hr : ((J x).map Prod.fst).sum ≠ 1)
    (hH : semi J t H x = Real.exp (-t) • H x) : H x = L x := by
  set r := ((J x).map Prod.fst).sum with hrdef
  have key : ∀ k : ℕ, (∀ y ∈ S, ((gen J)^[k] H) y = (-1 : ℝ) ^ k • L y) ∧
      ((gen J)^[k] H) x = (-1 : ℝ) ^ k • L x + (-r) ^ k • (H x - L x) := by
    intro k
    induction k with
    | zero => exact ⟨fun y hy => by simpa using hHL y hy, by simp⟩
    | succ k ih =>
      have hc : ∀ y, gen J (fun y => (-1 : ℝ) ^ k • L y) y = (-1 : ℝ) ^ k • gen J L y := fun y =>
        gen_comp_clm (((-1 : ℝ) ^ k) • ContinuousLinearMap.id ℝ V) L y
      constructor
      · intro y hy
        rw [Function.iterate_succ_apply', gen_congr (h' := fun y => (-1 : ℝ) ^ k • L y) (ih.1 y hy)
          fun q hq => ih.1 _ (hS y hy q hq), hc, hL y hy, smul_smul, pow_succ]
      · rw [Function.iterate_succ_apply', gen_shift (G := fun y => (-1 : ℝ) ^ k • L y) ih.2
          fun q hq => ih.1 _ (hx q hq), hc, hLx, ← hrdef, pow_succ, pow_succ]
        module
  have hexp : ∀ (a : ℝ) (v : V), HasSum (fun k : ℕ => (t ^ k / (k.factorial : ℝ)) • (a ^ k • v)) (Real.exp (a * t) • v) := by
    intro a v
    have h1 := (NormedSpace.expSeries_div_hasSum_exp (a * t)).smul_const v
    rw [← Real.exp_eq_exp_ℝ] at h1
    refine h1.congr_fun fun k => ?_
    rw [smul_smul, mul_pow]; congr 1; ring
  have h2 := (hexp (-1) (L x)).add (hexp (-r) (H x - L x))
  have h3 : semi J t H x = Real.exp (-1 * t) • L x + Real.exp (-r * t) • (H x - L x) := by
    rw [semi, ← h2.tsum_eq]
    exact tsum_congr fun k => by rw [(key k).2, smul_add]
  rw [hH, neg_one_mul] at h3
  have h4 : (Real.exp (-t) - Real.exp (-r * t)) • (H x - L x) = 0 := by
    have : Real.exp (-t) • (H x - L x) = Real.exp (-r * t) • (H x - L x) := by
      rw [smul_sub, h3]; abel
    rw [sub_smul, this, sub_self]
  rcases smul_eq_zero.1 h4 with h5 | h5
  · have h6 : -t = -r * t := Real.exp_injective (sub_eq_zero.1 h5)
    exact absurd (mul_right_cancel₀ ht (by linarith : r * t = 1 * t)) hr
  · exact sub_eq_zero.1 h5

end Chain

/-! ### Changing the signs of the leaves -/

namespace Tree

/-- Change the sign of each leaf by `f`, and delete the leaf if `f` gives no sign. -/
def relabel (f : Bool → Option Bool) : Tree → Tree
  | empty => empty
  | leaf s i => (f s).elim empty fun s' => leaf s' i
  | node p n c => node p n fun j => (c j).relabel f

lemma relabel_spec (f : Bool → Option Bool) {u : Tree} : u.Admissible → (u.relabel f).Admissible ∧ Sub (u.relabel f) u := by
  induction u with
  | empty => exact fun _ => ⟨trivial, Sub.refl _⟩
  | leaf s i =>
    intro _
    simp only [relabel]
    rcases f s with _ | s'
    · exact ⟨trivial, sub_empty _⟩
    · exact ⟨trivial, ⟨subset_rfl, fun r m d h => by cases h⟩⟩
  | node p n c ih =>
    intro h
    exact ⟨h.map (fun j => (ih j (h.2.2.1 j)).1) fun j => (ih j (h.2.2.1 j)).2, sub_node fun j => (ih j (h.2.2.1 j)).2⟩

lemma lin_relabel {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : Bool → Option Bool) (β : Bool → ℕ+ → V)
    (u : Tree) : lin β (u.relabel f) = lin (fun s i => (f s).elim 0 fun s' => β s' i) u := by
  induction u with
  | empty => rfl
  | leaf s i => simp only [relabel, lin]; rcases f s with _ | s' <;> rfl
  | node p n c ih => simp only [relabel, lin, ih]

end Tree

/-- Change the sign of a word. -/
def Word.setSign (s : Bool) (w : Word) : Word := ⟨(s, w.1.2), w.2⟩

lemma Word.setSign_setSign (s s' : Bool) (w : Word) : Word.setSign s (Word.setSign s' w) = Word.setSign s w := rfl
lemma Word.setSign_self (w : Word) : Word.setSign w.1.1 w = w := rfl

lemma Word.continuous_setSign (s : Bool) : Continuous (Word.setSign s) :=
  continuous_sigma fun q => (continuous_sigmaMk (σ := fun s : Bool × List (ℕ × ℕ) => Fin s.2.length → ℕ∞) (i := (s, q.2)))

lemma Word.setSign_cons (s : Bool) (n j : ℕ) (p : ℕ∞) (w : Word) :
    Word.setSign s (Word.cons n j p w) = Word.cons n j p (Word.setSign s w) := rfl

/-- The change of signs on words. -/
def wordRel (f : Bool → Option Bool) (w : Word) : Letter :=
  (f w.1.1).elim OnePoint.infty fun s => (Word.setSign s w : Word)

def letterRel (f : Bool → Option Bool) (y : Letter) : Letter := y.elim OnePoint.infty (wordRel f)

@[simp] lemma letterRel_infty (f : Bool → Option Bool) : letterRel f OnePoint.infty = OnePoint.infty := rfl
@[simp] lemma letterRel_coe (f : Bool → Option Bool) (w : Word) : letterRel f (w : Letter) = wordRel f w := rfl

lemma continuous_letterRel (f : Bool → Option Bool) : Continuous (letterRel f) := by
  rw [OnePoint.continuous_iff]
  constructor
  · rw [letterRel_infty]
    intro U hU
    have h1 := OnePoint.tendsto_coe_infty (X := Word) hU
    rw [mem_map, Filter.coclosedCompact_eq_cocompact, Filter.mem_cocompact] at h1
    obtain ⟨S, hS, hSU⟩ := h1
    rw [mem_map, Filter.coclosedCompact_eq_cocompact, Filter.mem_cocompact]
    refine ⟨Word.setSign true '' S ∪ Word.setSign false '' S, (hS.image (Word.continuous_setSign _)).union
      (hS.image (Word.continuous_setSign _)), fun w hw => ?_⟩
    change wordRel f w ∈ U
    rw [wordRel]
    rcases f w.1.1 with _ | s
    · exact mem_of_mem_nhds hU
    · refine hSU fun h => hw ?_
      have h2 : Word.setSign w.1.1 (Word.setSign s w) = w := rfl
      rcases hb : w.1.1 with _ | _
      · exact Or.inr ⟨_, h, by rw [← hb]; exact h2⟩
      · exact Or.inl ⟨_, h, by rw [← hb]; exact h2⟩
  · refine continuous_sigma fun q => ?_
    change Continuous fun g : Fin q.2.length → ℕ∞ => wordRel f ⟨q, g⟩
    simp only [wordRel]
    rcases f q.1 with _ | s
    · exact continuous_const
    · exact OnePoint.continuous_coe.comp ((Word.continuous_setSign s).comp
        (continuous_sigmaMk (σ := fun s : Bool × List (ℕ × ℕ) => Fin s.2.length → ℕ∞) (i := q)))

lemma letterRel_cons (f : Bool → Option Bool) (n j : ℕ) (p : ℕ∞) (y : Letter) :
    letterRel f (OnePoint.map (Word.cons n j p) y) = OnePoint.map (Word.cons n j p) (letterRel f y) := by
  induction y using OnePoint.rec with
  | infty => rfl
  | coe w =>
    rw [OnePoint.map_some, letterRel_coe, letterRel_coe, wordRel, wordRel]
    change (f w.1.1).elim _ _ = _
    rcases f w.1.1 with _ | s <;> rfl

lemma code_relabel (f : Bool → Option Bool) {u : Tree} : u.Admissible → (u.relabel f).code = fun i => letterRel f (u.code i) := by
  induction u with
  | empty => intro _; rfl
  | leaf s i =>
    intro _; funext k
    simp only [Tree.relabel, Tree.code]
    by_cases hk : k = i
    · rw [if_pos hk, letterRel_coe, wordRel]
      change _ = (f s).elim _ _
      rcases f s with _ | s'
      · rfl
      · change (if k = i then _ else _) = _; rw [if_pos hk]; rfl
    · rw [if_neg hk, letterRel_infty]
      rcases f s with _ | s'
      · rfl
      · change (if k = i then _ else _) = _; rw [if_neg hk]
  | node p n c ih =>
    intro h; funext i
    have h' := (Tree.relabel_spec f h).1
    by_cases hi : i ∈ (Tree.node p n c).support
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hi
      rw [Tree.code_node h hj, letterRel_cons, ← congrFun (ih j (h.2.2.1 j)) i]
      by_cases hij : i ∈ ((c j).relabel f).support
      · exact Tree.code_node (c := fun j => (c j).relabel f) h' hij
      · rw [(Tree.code_eq_infty _ _).2 hij]
        refine (Tree.code_eq_infty _ _).2 fun h2 => ?_
        obtain ⟨k, hk⟩ := mem_iUnion.1 h2
        have h3 := (Tree.relabel_spec f (h.2.2.1 k)).2.1 hk
        rw [Tree.child_unique h h3 hj] at hk
        exact hij hk
    · rw [(Tree.code_eq_infty _ _).2 hi, letterRel_infty]
      exact (Tree.code_eq_infty _ _).2 fun h2 => hi ((Tree.relabel_spec f h).2.1 h2)

lemma rel_mem (f : Bool → Option Bool) {u : ℕ+ → Letter} (hu : u ∈ Omega) : (fun i => letterRel f (u i)) ∈ Omega := by
  have hc : Continuous fun (u : ℕ+ → Letter) i => letterRel f (u i) :=
    continuous_pi fun i => (continuous_letterRel f).comp (continuous_apply i)
  refine map_mem_closure hc hu ?_
  rintro _ ⟨w, hw, rfl⟩
  exact ⟨w.relabel f, (Tree.relabel_spec f hw).1, code_relabel f hw⟩

/-- The change of signs on `Ω`. -/
def relO (f : Bool → Option Bool) : C(Omega, Omega) :=
  ⟨fun u => ⟨_, rel_mem f u.2⟩, Continuous.subtype_mk (continuous_pi fun i =>
    (continuous_letterRel f).comp ((continuous_apply i).comp continuous_subtype_val)) _⟩

lemma relO_pt (f : Bool → Option Bool) {u : Tree} (hu : u.Admissible) :
    relO f (pt u hu) = pt (u.relabel f) (Tree.relabel_spec f hu).1 := Subtype.ext (code_relabel f hu).symm

/-! ### Represented functions -/

variable {𝕜 : Type} [RCLike 𝕜]

/-- `h(u) = lin β u` for each finite tree `u`. -/
def Rep (h : C(Omega, 𝕜)) (β : Bool → ℕ+ → 𝕜) : Prop := ∀ u (hu : u.Admissible), h (pt u hu) = Tree.lin β u

lemma Rep.eq {h g : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (hh : Rep h β) (hg : Rep g β) : h = g :=
  ext_codes fun u hu => (hh u hu).trans (hg u hu).symm

lemma lin_add (β γ : Bool → ℕ+ → 𝕜) (u : Tree) : Tree.lin (fun s i => β s i + γ s i) u = Tree.lin β u + Tree.lin γ u := by
  induction u with
  | empty => simp [Tree.lin]
  | leaf s i => rfl
  | node p n c ih => simp only [Tree.lin, ih, Finset.sum_add_distrib, smul_add]

lemma lin_smul (a : 𝕜) (β : Bool → ℕ+ → 𝕜) (u : Tree) : Tree.lin (fun s i => a * β s i) u = a * Tree.lin β u := by
  induction u with
  | empty => simp [Tree.lin]
  | leaf s i => rfl
  | node p n c ih => simp only [Tree.lin, ih, ← Finset.mul_sum, mul_smul_comm]

lemma Rep.add {h g : C(Omega, 𝕜)} {β γ : Bool → ℕ+ → 𝕜} (hh : Rep h β) (hg : Rep g γ) :
    Rep (h + g) fun s i => β s i + γ s i := fun u hu => by rw [lin_add, ← hh u hu, ← hg u hu]; rfl

lemma Rep.smul {h : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (a : 𝕜) (hh : Rep h β) :
    Rep (a • h) fun s i => a * β s i := fun u hu => by rw [lin_smul, ← hh u hu]; rfl

lemma Rep.sub {h g : C(Omega, 𝕜)} {β γ : Bool → ℕ+ → 𝕜} (hh : Rep h β) (hg : Rep g γ) :
    Rep (h - g) fun s i => β s i - γ s i := by
  have := hh.add (hg.smul (-1))
  intro u hu
  have h1 := this u hu
  simp only [neg_one_smul, neg_one_mul, ← sub_eq_add_neg] at h1
  exact h1

variable (𝕜) in
/-- Composition with the change of signs. -/
def relF (f : Bool → Option Bool) : C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜) := compOp 𝕜 (relO f)

lemma Rep.rel {h : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (hh : Rep h β) (f : Bool → Option Bool) :
    Rep (relF 𝕜 f h) fun s i => (f s).elim 0 fun s' => β s' i := fun u hu => by
  change h (relO f (pt u hu)) = _
  rw [relO_pt, hh, Tree.lin_relabel]

/-- The leaf values of a function. -/
def leafVal (h : C(Omega, 𝕜)) (s : Bool) (i : ℕ+) : 𝕜 := h (pt (.leaf s i) trivial)

lemma Rep.leafVal_eq {h : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (hh : Rep h β) : leafVal h = β := by
  funext s i; exact hh (.leaf s i) trivial

variable (𝕜) in
/-- The closed space of represented functions. -/
def RepS : Submodule 𝕜 C(Omega, 𝕜) where
  carrier := {h | Rep h (leafVal h)}
  add_mem' {a b} ha hb := by
    have := Rep.add ha hb
    rwa [mem_setOf_eq, Rep.leafVal_eq this]
  zero_mem' := by
    have h0 : Rep (0 : C(Omega, 𝕜)) fun _ _ => 0 := fun u hu => by
      have := lin_smul (0 : 𝕜) (fun _ _ => 0) u
      simp only [mul_zero, zero_mul] at this
      rw [this]; rfl
    rw [mem_setOf_eq, h0.leafVal_eq]; exact h0
  smul_mem' a h hh := by
    have := Rep.smul a hh
    rwa [mem_setOf_eq, Rep.leafVal_eq this]

lemma Rep.mem {h : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (hh : Rep h β) : h ∈ RepS 𝕜 := by
  change Rep h (leafVal h); rwa [hh.leafVal_eq]

lemma continuous_lin_leafVal (u : Tree) : Continuous fun h : C(Omega, 𝕜) => Tree.lin (leafVal h) u := by
  induction u with
  | empty => exact continuous_const
  | leaf s i => exact continuous_eval_const _
  | node p n c ih => exact (continuous_finset_sum _ fun j _ => ih j).const_smul _

lemma isClosed_RepS : IsClosed (RepS 𝕜 : Set C(Omega, 𝕜)) := by
  have : (RepS 𝕜 : Set C(Omega, 𝕜)) = ⋂ u : {u : Tree // u.Admissible}, {h | h (pt u.1 u.2) = Tree.lin (leafVal h) u.1} := by
    ext h; simp only [mem_iInter]; exact ⟨fun H u => H u.1 u.2, fun H u hu => H ⟨u, hu⟩⟩
  rw [this]
  exact isClosed_iInter fun u => isClosed_eq (continuous_eval_const _) (continuous_lin_leafVal _)

/-! ### Eigenfunctions are represented -/

namespace Tree

lemma rate_pos (u : Tree) : ∀ l, u.Admissible → Room l u → u.support.Nonempty → 0 < rate l u := by
  induction u with
  | empty => intro l _ _ h; exact absurd h (by simp [support])
  | leaf s i => intro l _ hr _; simp only [Room] at hr; simp [rate, jumps]; linarith
  | node p n c ih =>
    intro l h hr _
    rw [rate_node]
    have : 0 ≤ ∑ j, rate (l + loss p n) (c j) := Finset.sum_nonneg fun j _ => List.sum_nonneg fun a ha => by
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
      exact jumps_nonneg _ _ (h.2.2.1 j) (room_child h hr j) q hq
    linarith

/-- The exit rate of a vertex with a leaf below it is larger than one. -/
lemma one_lt_rate {p : ℕ∞} {n : ℕ} {c : Fin n → Tree} (h : (node p n c).Admissible) (hs : (node p n c).support.Nonempty) :
    1 < rate 0 (node p n c) := by
  rw [rate_node]
  have h0 : ∀ j ∈ Finset.univ, 0 ≤ rate (0 + loss p n) (c j) := fun j _ => List.sum_nonneg fun a ha => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.1 ha
    exact jumps_nonneg _ _ (h.2.2.1 j) (room_child h (room_zero h) j) q hq
  obtain ⟨i, hi⟩ := hs
  obtain ⟨j, hj⟩ := mem_iUnion.1 hi
  have h1 := Finset.sum_pos' h0 ⟨j, Finset.mem_univ j, rate_pos _ _ (h.2.2.1 j) (room_child h (room_zero h) j) ⟨i, hj⟩⟩
  linarith

end Tree

lemma onTrees_of_support_empty (h : C(Omega, 𝕜)) {u : Tree} (hu : u.Admissible) (hs : u.support = ∅) :
    onTrees h u = onTrees h .empty := by
  rw [onTrees_pt h hu, onTrees_pt h (u := .empty) trivial]
  congr 1
  refine Subtype.ext (funext fun i => ?_)
  change u.code i = Tree.empty.code i
  rw [(Tree.code_eq_infty _ _).2 (by rw [hs]; exact notMem_empty i)]; rfl

/-- The formula (6.2) of the paper. -/
theorem rep_of_eigen {t : ℝ≥0} (ht : 0 < t) {h : C(Omega, 𝕜)} (hh : treeOp 𝕜 t h = (Real.exp (-t) : 𝕜) • h) :
    Rep h (leafVal h) := by
  have hH : ∀ u : Tree, u.Admissible → Chain.semi (Tree.jumps 0) t (onTrees h) u = Real.exp (-t) • onTrees h u := by
    intro u hu
    rw [← Tree.expectation_eq, ← treeOp_pt t h hu, hh, onTrees_pt h hu, RCLike.real_smul_eq_coe_mul]; rfl
  have hL : ∀ u : Tree, u.Admissible → Chain.gen (Tree.jumps 0) (Tree.lin (leafVal h)) u = (-1 : ℝ) • Tree.lin (leafVal h) u := by
    intro u hu
    have := Tree.genL_lin (leafVal h) u 0 hu; simpa [Tree.genL] using this
  have main : ∀ N, ∀ u : Tree, u.Admissible → Tree.size u < N → onTrees h u = Tree.lin (leafVal h) u := by
    intro N
    induction N with
    | zero => intro u _ h; omega
    | succ N ih =>
      intro u hu hN
      have step : Tree.rate 0 u ≠ 1 → onTrees h u = Tree.lin (leafVal h) u := fun hr =>
        Chain.eigen_unique (S := {v | v.Admissible ∧ Tree.size v < N}) (t := t) (by exact_mod_cast ht.ne')
          (fun y hy q hq => ⟨Tree.good.mem y hy.1 q hq, (Tree.good.lt y hy.1 q hq).trans hy.2⟩)
          (fun q hq => ⟨Tree.good.mem u hu q hq, by have := Tree.good.lt u hu q hq; omega⟩)
          (fun y hy => ih y hy.1 hy.2) (fun y hy => hL y hy.1) (hL u hu) hr (hH u hu)
      have h0 : onTrees h .empty = 0 := by
        have := Chain.eigen_unique (J := Tree.jumps 0) (S := ∅) (H := onTrees h) (L := Tree.lin (leafVal h)) (x := .empty) (t := t)
          (by exact_mod_cast ht.ne') (fun y hy => hy.elim) (fun q hq => by simp [Tree.jumps] at hq) (fun y hy => hy.elim)
          (fun y hy => hy.elim) (hL _ trivial) (by simp [Tree.jumps]) (hH _ trivial)
        rw [this]; rfl
      cases u with
      | empty => exact step (by simp [Tree.rate, Tree.jumps])
      | leaf s i => rw [onTrees_pt h (u := .leaf s i) trivial]; rfl
      | node p n c =>
        rcases (Tree.node p n c).support.eq_empty_or_nonempty with hs | hs
        · rw [onTrees_of_support_empty h hu hs, h0, Tree.lin_congr (β := fun _ _ => 0) fun s i hi => by rw [hs] at hi; exact hi.elim]
          have := lin_smul (0 : 𝕜) (fun _ _ => 0) (.node p n c)
          simp only [mul_zero, zero_mul] at this
          exact this.symm
        · exact step (Tree.one_lt_rate hu hs).ne'
  intro u hu
  rw [← onTrees_pt h hu]
  exact main _ u hu (Nat.lt_succ_self _)

lemma Rep.eigen (t : ℝ≥0) {h : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (hh : Rep h β) :
    treeOp 𝕜 t h = (Real.exp (-t) : 𝕜) • h := by
  refine ext_codes fun w hw => ?_
  rw [treeOp_pt, Tree.expectation_eq, Chain.semi_congr Tree.good (h' := Tree.lin β)
    (fun v hv => by rw [onTrees_pt _ hv]; exact hh v hv) hw, ← Tree.expectation_eq, Tree.expectation_lin _ hw, ← hh w hw,
    RCLike.real_smul_eq_coe_mul]; rfl

lemma E_le_RepS : E 𝕜 ≤ RepS 𝕜 := fun h hh => rep_of_eigen (t := 1) one_pos (treeOp_E 1 hh)

/-! ### Odd represented functions form `E` -/

lemma Rep.trunc {h : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (hh : Rep h β) (J : Finset ℕ+) :
    Rep (trunc 𝕜 J h) fun s i => if i ∈ J then β s i else 0 := by
  classical
  intro u hu
  have h1 : restr J (pt u hu) = pt (u.restrict J) (hu.restrict J) := Subtype.ext (Tree.code_restrict J hu).symm
  rw [trunc_apply, h1, hh]
  clear h1 hu
  induction u with
  | empty => rfl
  | leaf s i => by_cases hi : i ∈ J <;> simp [Tree.restrict, Tree.lin, hi]
  | node p n c ih => simp only [Tree.restrict, Tree.lin, ih]

lemma Rep.sum {ι : Type*} (S : Finset ι) {h : ι → C(Omega, 𝕜)} {β : ι → Bool → ℕ+ → 𝕜} (hh : ∀ i, Rep (h i) (β i)) :
    Rep (∑ i ∈ S, h i) fun s k => ∑ i ∈ S, β i s k := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro u hu
    have := lin_smul (0 : 𝕜) (fun _ _ => 0) u
    simp only [mul_zero, zero_mul] at this
    simp [this]
  | insert a S ha ih => simp only [Finset.sum_insert ha]; exact (hh a).add ih

lemma rep_Fk (i : ℕ+) : Rep (Fk 𝕜 i) fun s k => if k = i then (if s then 1 else -1) else 0 := by
  have h := E_le_RepS (Fk_mem (𝕜 := 𝕜) i)
  have h1 : leafVal (Fk 𝕜 i) = fun s k => if k = i then (if s then (1 : 𝕜) else -1) else 0 := by
    funext s k
    change ((coordF i (Tree.leaf s k).code : ℝ) : 𝕜) = _
    rw [Tree.coordF_code i (u := .leaf s k) trivial]
    simp only [Tree.lin]
    split_ifs <;> simp
  rw [← h1]; exact h

/-- Bounded completeness: a represented function with `β(-, i) = -β(+, i)` is in `E`. -/
lemma mem_E_of_odd {h : C(Omega, 𝕜)} {b : ℕ+ → 𝕜} (hh : Rep h fun s i => if s then b i else -b i) : h ∈ E 𝕜 := by
  have h1 : ∀ n, C01.trunc 𝕜 (Finset.Iic n) h = psum b n := fun n => by
    refine (hh.trunc _).eq ?_
    have h2 := Rep.sum (Finset.Iic n) (h := fun i => b i • Fk 𝕜 i) fun i => (rep_Fk (𝕜 := 𝕜) i).smul (b i)
    have h3 : (fun s k => if k ∈ Finset.Iic n then (if s then b k else -b k) else 0) =
        fun (s : Bool) k => ∑ i ∈ Finset.Iic n, b i * (if k = i then (if s then 1 else -1) else 0) := by
      funext s k
      simp only [mul_ite, mul_zero, Finset.sum_ite_eq]
      split_ifs <;> simp
    rw [h3]; exact h2
  have h2 : CauchySeq (psum b) := psum_cauchy (M := ‖h‖) fun n => by rw [← h1]; exact norm_trunc_le _ _
  obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete h2
  have hgE : g ∈ E 𝕜 := (isClosed_E 𝕜).mem_of_tendsto hg (Eventually.of_forall fun n =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Fk_mem i))
  have hgr : Rep g (leafVal g) := E_le_RepS hgE
  have hlim : Tendsto (fun n => leafVal (psum b n)) atTop (𝓝 (leafVal g)) :=
    tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun i => ((continuous_eval_const _).tendsto g).comp hg
  have h3 : leafVal g = fun s i => if s then b i else -b i := by
    refine tendsto_nhds_unique hlim (tendsto_pi_nhds.2 fun s => tendsto_pi_nhds.2 fun i => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop i] with n hn
    rw [← h1, (hh.trunc _).leafVal_eq]; beta_reduce; rw [if_pos (Finset.mem_Iic.2 hn)]
  rw [h3] at hgr
  rw [hh.eq hgr]; exact hgE

/-! ### The space `Y` -/

/-- Keep the leaves of sign `s`, and give them the sign `s'`. -/
def pick (s s' : Bool) (r : Bool) : Option Bool := if r = s then some s' else none

lemma Rep.pick {h : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (hh : Rep h β) (s s' : Bool) :
    Rep (relF 𝕜 (pick s s') h) fun r i => if r = s then β s' i else 0 := by
  have h1 := hh.rel (C01.pick s s')
  have h2 : (fun r i => (C01.pick s s' r).elim 0 fun s' => β s' i) = fun r i => if r = s then β s' i else 0 := by
    funext r i; simp only [C01.pick]; split_ifs <;> rfl
  rwa [h2] at h1

lemma weight_eq (w : Word) : w.weight = (if w.1.1 then 1 else -1) * |w.weight| := by
  have h : 0 ≤ ∏ k, slotWeight (w.2 k) (w.1.2.get k).1 := Finset.prod_nonneg fun k _ => slotWeight_nonneg _ _
  rw [Word.weight, abs_mul, abs_of_nonneg h]
  split_ifs <;> simp

lemma weight_setSign (s : Bool) (w : Word) : (Word.setSign s w).weight = (if s then 1 else -1) * |w.weight| := by
  have h : 0 ≤ ∏ k, slotWeight (w.2 k) (w.1.2.get k).1 := Finset.prod_nonneg fun k _ => slotWeight_nonneg _ _
  rw [Word.weight, Word.weight, abs_mul, abs_of_nonneg h]
  change (if s then 1 else -1) * ∏ k, slotWeight (w.2 k) (w.1.2.get k).1 = _
  split_ifs <;> simp

lemma relF_pos (i : ℕ+) (u : Omega) : relF 𝕜 (pick true true) (Fk 𝕜 i) u = (coordPos i u : 𝕜) := by
  change ((coordF i (fun k => letterRel (pick true true) ((u : ℕ+ → Letter) k)) : ℝ) : 𝕜) = _
  congr 1
  rw [coordPos, coordF, coordF]
  induction (u : ℕ+ → Letter) i using OnePoint.rec with
  | infty => simp [letterRel]
  | coe w =>
    rw [letterRel_coe, wordRel, pick]
    change _ = (|w.weight| + w.weight) / 2
    rw [weight_eq w]
    by_cases hb : w.1.1 = true
    · rw [if_pos hb, if_pos hb]
      change (Word.setSign true w).weight = _
      rw [weight_setSign]; simp
    · rw [if_neg hb, if_neg hb]
      change (0 : ℝ) = _
      simp

lemma relF_neg (i : ℕ+) (u : Omega) : relF 𝕜 (pick false true) (Fk 𝕜 i) u = (coordNeg i u : 𝕜) := by
  change ((coordF i (fun k => letterRel (pick false true) ((u : ℕ+ → Letter) k)) : ℝ) : 𝕜) = _
  congr 1
  rw [coordNeg, coordF, coordF]
  induction (u : ℕ+ → Letter) i using OnePoint.rec with
  | infty => simp [letterRel]
  | coe w =>
    rw [letterRel_coe, wordRel, pick]
    change _ = (|w.weight| - w.weight) / 2
    rw [weight_eq w]
    by_cases hb : w.1.1 = true
    · rw [if_neg (by simp [hb]), if_pos hb]
      change (0 : ℝ) = _
      simp
    · rw [if_pos (by simpa using hb), if_neg hb]
      change (Word.setSign true w).weight = _
      rw [weight_setSign]; simp

variable (𝕜) in
/-- `W(b, c)`, as an operator on pairs of functions. -/
def Wmap : C(Omega, 𝕜) × C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜) :=
  (relF 𝕜 (pick true true)).comp (ContinuousLinearMap.fst 𝕜 _ _) + (relF 𝕜 (pick false true)).comp (ContinuousLinearMap.snd 𝕜 _ _)

variable (𝕜) in
/-- The part of `h` on the leaves of sign `s`, as an odd function. -/
def part (s : Bool) : C(Omega, 𝕜) →L[𝕜] C(Omega, 𝕜) := relF 𝕜 (pick true s) - relF 𝕜 (pick false s)

lemma Rep.part {h : C(Omega, 𝕜)} {β : Bool → ℕ+ → 𝕜} (hh : Rep h β) (s : Bool) :
    Rep (part 𝕜 s h) fun r i => if r then β s i else -β s i := by
  have h1 := (hh.pick true s).sub (hh.pick false s)
  have h2 : (fun (r : Bool) i => (if r = true then β s i else 0) - if r = false then β s i else 0) =
      fun (r : Bool) i => if r then β s i else -β s i := by funext r i; cases r <;> simp
  rwa [h2] at h1

lemma Rep.W {g h : C(Omega, 𝕜)} {b c : ℕ+ → 𝕜} (hg : Rep g fun r i => if r then b i else -b i)
    (hh : Rep h fun r i => if r then c i else -c i) : Rep (Wmap 𝕜 (g, h)) fun r i => if r then b i else c i := by
  have h1 := (hg.pick true true).add (hh.pick false true)
  have h2 : (fun (r : Bool) i => (if r = true then (if true then b i else -b i) else 0) +
      if r = false then (if true then c i else -c i) else 0) = fun (r : Bool) i => if r then b i else c i := by
    funext r i; cases r <;> simp
  rw [h2] at h1; exact h1

/-- An element of `E` is odd. -/
lemma odd_of_mem_E {h : C(Omega, 𝕜)} (hh : h ∈ E 𝕜) : Rep h fun s i => if s then leafVal h true i else -leafVal h true i := by
  have h1 : ∀ i, leafVal h false i = -leafVal h true i := fun i => by
    have hc : ∀ s, Continuous fun h : C(Omega, 𝕜) => leafVal h s i := fun s => continuous_eval_const _
    let S : Submodule 𝕜 C(Omega, 𝕜) :=
      { carrier := {h | leafVal h false i = -leafVal h true i}
        add_mem' := fun {a b} ha hb => by
          change leafVal a false i + leafVal b false i = -(leafVal a true i + leafVal b true i)
          rw [show leafVal a false i = _ from ha, show leafVal b false i = _ from hb]; ring
        zero_mem' := by change (0 : 𝕜) = -0; simp
        smul_mem' := fun a h hh => by
          change a * leafVal h false i = -(a * leafVal h true i)
          rw [show leafVal h false i = _ from hh]; ring }
    refine E_le (S := S) (isClosed_eq (hc false) (hc true).neg) (fun k => ?_) hh
    change leafVal (Fk 𝕜 k) false i = -leafVal (Fk 𝕜 k) true i
    rw [(rep_Fk k).leafVal_eq]; beta_reduce; split_ifs <;> simp_all
  have h2 : leafVal h = fun s i => if s then leafVal h true i else -leafVal h true i := by
    funext s i; cases s
    · simpa using h1 i
    · simp
  have h3 : Rep h (leafVal h) := E_le_RepS hh
  rwa [h2] at h3

lemma part_mem (s : Bool) {h : C(Omega, 𝕜)} (hh : h ∈ RepS 𝕜) : part 𝕜 s h ∈ E 𝕜 := mem_E_of_odd (Rep.part hh s)

lemma W_part {h : C(Omega, 𝕜)} (hh : h ∈ RepS 𝕜) : Wmap 𝕜 (part 𝕜 true h, part 𝕜 false h) = h := by
  refine (Rep.W (Rep.part hh true) (Rep.part hh false)).eq ?_
  have h2 : (fun (r : Bool) i => if r then leafVal h true i else leafVal h false i) = leafVal h := by
    funext r i; cases r <;> simp
  rw [h2]; exact hh

lemma part_W {g h : C(Omega, 𝕜)} (hg : g ∈ E 𝕜) (hh : h ∈ E 𝕜) :
    part 𝕜 true (Wmap 𝕜 (g, h)) = g ∧ part 𝕜 false (Wmap 𝕜 (g, h)) = h := by
  have h1 := Rep.W (odd_of_mem_E hg) (odd_of_mem_E hh)
  exact ⟨(h1.part true).eq (odd_of_mem_E hg), (h1.part false).eq (odd_of_mem_E hh)⟩

lemma W_mem {g h : C(Omega, 𝕜)} (hg : g ∈ E 𝕜) (hh : h ∈ E 𝕜) : Wmap 𝕜 (g, h) ∈ Y 𝕜 := by
  have hY : IsClosed (Y 𝕜 : Set C(Omega, 𝕜)) := Submodule.isClosed_topologicalClosure _
  have h1 : E 𝕜 ≤ (Y 𝕜).comap (relF 𝕜 (pick true true)).toLinearMap :=
    E_le (hY.preimage (relF 𝕜 (pick true true)).continuous) fun i =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, Or.inl (relF_pos i)⟩)
  have h2 : E 𝕜 ≤ (Y 𝕜).comap (relF 𝕜 (pick false true)).toLinearMap :=
    E_le (hY.preimage (relF 𝕜 (pick false true)).continuous) fun i =>
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, Or.inr (relF_neg i)⟩)
  exact Submodule.add_mem _ (h1 hg) (h2 hh)

variable (𝕜) in
theorem RepS_eq_Y : RepS 𝕜 = Y 𝕜 := by
  apply le_antisymm
  · intro h hh
    rw [← W_part hh]; exact W_mem (part_mem true hh) (part_mem false hh)
  · refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) isClosed_RepS
    rintro h ⟨i, hi | hi⟩
    · rw [show h = relF 𝕜 (pick true true) (Fk 𝕜 i) from ContinuousMap.ext fun u => (hi u).trans (relF_pos i u).symm]
      exact ((rep_Fk i).pick _ _).mem
    · rw [show h = relF 𝕜 (pick false true) (Fk 𝕜 i) from ContinuousMap.ext fun u => (hi u).trans (relF_neg i u).symm]
      exact ((rep_Fk i).pick _ _).mem

variable (𝕜) in
/-- `Y ≃ E × E`. -/
def YequivE : Y 𝕜 ≃L[𝕜] E 𝕜 × E 𝕜 :=
  ContinuousLinearEquiv.equivOfInverse
    ((((part 𝕜 true).comp (Y 𝕜).subtypeL).codRestrict (E 𝕜) fun h => part_mem true (by rw [RepS_eq_Y]; exact h.2)).prod
      (((part 𝕜 false).comp (Y 𝕜).subtypeL).codRestrict (E 𝕜) fun h => part_mem false (by rw [RepS_eq_Y]; exact h.2)))
    (((Wmap 𝕜).comp ((E 𝕜).subtypeL.prodMap (E 𝕜).subtypeL)).codRestrict (Y 𝕜) fun q => W_mem q.1.2 q.2.2)
    (fun h => Subtype.ext (W_part (by rw [RepS_eq_Y]; exact h.2)))
    (fun q => Prod.ext (Subtype.ext (part_W q.1.2 q.2.2).1) (Subtype.ext (part_W q.1.2 q.2.2).2))

variable (𝕜) in
theorem proposition11 : Proposition11 𝕜 := by
  intro A hA
  obtain rfl : A = treeOp 𝕜 := hA.eq
  refine ⟨fun t ht => ?_, ⟨YequivE 𝕜⟩⟩
  ext h
  rw [← RepS_eq_Y]
  have h1 : h ∈ (treeOp 𝕜 t - (Real.exp (-t) : 𝕜) • ContinuousLinearMap.id 𝕜 C(Omega, 𝕜)).toLinearMap.ker ↔
      treeOp 𝕜 t h = (Real.exp (-t) : 𝕜) • h := by
    rw [LinearMap.mem_ker]; exact sub_eq_zero
  rw [h1]
  exact ⟨fun h => rep_of_eigen ht h, fun hh => Rep.eigen t hh⟩

end C01
