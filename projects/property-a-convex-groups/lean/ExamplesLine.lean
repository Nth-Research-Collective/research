import Quadric
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Examples: trees, and the line graph on the integers

A tree is a simply connected complex. The line on the integers is systolic, Helly and quadric.
-/

open Set Metric

universe u

namespace PropA.Examples

/-! ### Trees are simply connected -/

section Tree

variable {V : Type u} (G : SimpleGraph V)

open scoped Classical in
/-- A graph as a simplicial complex of dimension at most one. -/
def graphSimplicial : AbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ v w, (v = w ∨ G.Adj v w) ∧ s ⊆ {v, w}}
  isRelLowerSet_faces := by
    rintro s ⟨hs, v, w, h, h'⟩
    exact ⟨hs, fun t hts ht => ⟨ht, v, w, h, hts.trans h'⟩⟩
  singleton_mem v := ⟨by simp, v, v, Or.inl rfl, by simp⟩

lemma oneSkeleton_graphSimplicial : oneSkeleton (graphSimplicial G) = G := by
  classical
  ext a b
  constructor
  · rintro ⟨hab, -, v, w, h, h'⟩
    have ha : a ∈ ({v, w} : Finset V) := by convert h' (by simp : a ∈ _)
    have hb : b ∈ ({v, w} : Finset V) := by convert h' (by simp : b ∈ _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases h with rfl | h
    · exact absurd ((or_self_iff.1 ha).trans (or_self_iff.1 hb).symm) hab
    · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      exacts [absurd rfl hab, h, h.symm, absurd rfl hab]
  · intro h
    exact ⟨h.ne, by simp, a, b, Or.inr h, by intro x hx; convert hx⟩

/-- A graph as a 2-complex without faces. -/
def graphComplex : TwoComplex V where
  Dart := G.Dart
  src d := d.fst
  tgt d := d.snd
  rev d := d.symm
  rev_rev d := d.symm_symm
  rev_ne d := d.symm_ne
  src_rev _ := rfl
  Face := PEmpty
  len := PEmpty.elim
  len_pos f := f.elim
  bd f := f.elim
  closed f := f.elim

lemma graph_graphComplex : (graphComplex G).graph = G := by
  ext a b
  constructor
  · rintro ⟨-, d, rfl, rfl⟩; exact d.adj
  · intro h; exact ⟨h.ne, ⟨(a, b), h⟩, rfl, rfl⟩

variable {G}

/-- In a tree a path from a neighbour of `a` either avoids `a` or starts with the edge to `a`. -/
lemma tree_step (hG : G.IsAcyclic) {a b c : V} (h : G.Adj a b) {q : G.Walk b c} (hq : q.IsPath) :
    (SimpleGraph.Walk.cons h q).IsPath ∨ ∃ q' : G.Walk a c, q'.IsPath ∧ q = .cons h.symm q' := by
  by_cases ha : a ∈ q.support
  · right
    classical
    have h1 : q.takeUntil a ha = .cons h.symm .nil := by
      have := (hG.subsingleton_path b a).elim ⟨q.takeUntil a ha, hq.takeUntil ha⟩
        ⟨.cons h.symm .nil, by simp [SimpleGraph.Walk.cons_isPath_iff, h.ne']⟩
      exact congrArg Subtype.val this
    refine ⟨q.dropUntil a ha, hq.dropUntil ha, ?_⟩
    conv_lhs => rw [← q.take_spec ha, h1]
    rfl
  · exact Or.inl (hq.cons ha)

/-- A tree, as a 2-complex, is simply connected. -/
theorem graphComplex_isSimplyConnected (hG : G.IsTree) : (graphComplex G).IsSimplyConnected := by
  refine ⟨by rw [graph_graphComplex]; exact hG.1, ?_⟩
  -- each edge path is homotopic to a path
  have key : ∀ {v w l}, (graphComplex G).IsPath v l w → ∃ q : G.Walk v w, q.IsPath ∧
      (graphComplex G).Homotopic v l q.darts := by
    intro v w l h
    induction h with
    | nil v => exact ⟨.nil, .nil, .refl _ _⟩
    | @cons w d l _ ih =>
      obtain ⟨q, hq, h⟩ := ih
      have h1 : (graphComplex G).Homotopic d.fst (d :: l) (d :: q.darts) := .cons (d := d) h
      rcases tree_step hG.2 d.adj hq with h2 | ⟨q', h2, rfl⟩
      · exact ⟨_, h2, h1⟩
      · exact ⟨q', h2, h1.trans (.backtrack (X := graphComplex G) d q'.darts)⟩
  intro v l h
  obtain ⟨q, hq, h1⟩ := key h
  obtain rfl := SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 hq)
  exact h1

/-- A tree, as a simplicial complex, is simply connected. -/
theorem graphSimplicial_isSimplyConnected (hG : G.IsTree) :
    IsSimplyConnected (graphSimplicial G) := by
  have hS : (oneSkeleton (graphSimplicial G)).IsTree := by rw [oneSkeleton_graphSimplicial]; exact hG
  refine ⟨hS.1, ?_⟩
  have key : ∀ {v w} (p : (oneSkeleton (graphSimplicial G)).Walk v w), ∃ q, q.IsPath ∧
      EdgeHomotopic (graphSimplicial G) p q := by
    intro v w p
    induction p with
    | nil => exact ⟨.nil, .nil, .refl _⟩
    | cons h p ih =>
      obtain ⟨q, hq, h1⟩ := ih
      rcases tree_step hS.2 h hq with h2 | ⟨q', h2, rfl⟩
      · exact ⟨_, h2, .cons h h1⟩
      · exact ⟨q', h2, (EdgeHomotopic.cons h h1).trans (.backtrack h q')⟩
  intro v p
  obtain ⟨q, hq, h⟩ := key p
  obtain rfl := SimpleGraph.Walk.eq_nil_iff_nil.2 (SimpleGraph.Walk.isPath_iff_nil.1 hq)
  exact h

/-- Trees are systolic. -/
theorem graphSimplicial_isSystolic (hG : G.IsTree) : IsSystolic (graphSimplicial G) := by
  classical
  refine ⟨graphSimplicial_isSimplyConnected hG, fun σ hσ => ?_⟩
  -- the link of a simplex has no edge
  have key : ∀ a b : V, a ≠ b → ({a, b} : Finset V) ∉ linkFaces (graphSimplicial G) σ := by
    rintro a b hab ⟨-, h1, -, v, w, -, h2⟩
    obtain ⟨c, hc⟩ := hσ.1
    have h3 : ({c, a, b} : Finset V) ⊆ {v, w} := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      have h4 : x ∈ σ ∪ {a, b} := by
        rcases hx with rfl | rfl | rfl <;> simp [hc]
      convert h2 (by convert h4)
    have hca : c ≠ a := fun e => Finset.disjoint_left.1 h1 hc (by simp [e])
    have hcb : c ≠ b := fun e => Finset.disjoint_left.1 h1 hc (by simp [e])
    have h5 := Finset.card_le_card h3
    rw [Finset.card_insert_of_notMem (by simp [hca, hcb]), Finset.card_pair hab] at h5
    exact absurd (h5.trans Finset.card_le_two) (by norm_num)
  refine ⟨fun s hs h => ?_, fun n hn _ c hc h => ?_⟩
  · obtain ⟨a, ha⟩ := hs
    have : s = {a} := Finset.eq_singleton_iff_unique_mem.2 ⟨ha, fun b hb => by
      by_contra hab
      exact key b a hab (by convert h b hb a ha)⟩
    have h1 := h a ha a ha
    rw [this]
    convert h1
    simp
  · have : Fact (1 < n) := ⟨by omega⟩
    refine absurd (h 0) (fun h => key _ _ (hc.ne ?_) (by convert h))
    rw [zero_add]; exact zero_ne_one

/-- Trees are quadric complexes. -/
theorem graphComplex_isQuadric (hG : G.IsTree) : (graphComplex G).IsQuadric :=
  ⟨graphComplex_isSimplyConnected hG,
    { square := fun f => f.elim
      immersed := fun f => f.elim
      fold := fun c => c.1.elim
      two := fun c => c.1.elim
      three := fun c => (c 0).1.elim }⟩

end Tree

/-! ### The line -/

/-- The line on the integers. -/
def line : SimpleGraph ℤ where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun a h => by omega⟩

lemma line_connected : line.Connected := by
  have h : ∀ (n : ℕ) (a : ℤ), line.Reachable a (a + n) := fun n a => by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih => exact ih.trans (SimpleGraph.Adj.reachable (Or.inl (by push_cast; ring)))
  refine ⟨fun a b => ?_⟩
  rcases le_total a b with hab | hab
  · have := h (b - a).toNat a
    rwa [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
  · have := h (a - b).toNat b
    rw [Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
    exact this.symm

lemma line_dist (a b : ℤ) : line.dist a b = (a - b).natAbs := by
  have h1 : ∀ {a b : ℤ} (p : line.Walk a b), (a - b).natAbs ≤ p.length := fun p => by
    induction p with
    | nil => simp
    | cons h p ih =>
      rw [SimpleGraph.Walk.length_cons]
      rcases h with h | h <;> omega
  have h2 : ∀ (n : ℕ) (a : ℤ), ∃ p : line.Walk a (a + n), p.length = n := fun n => by
    induction n with
    | zero => intro a; exact ⟨(SimpleGraph.Walk.nil : line.Walk a a).copy rfl (by simp), by simp⟩
    | succ n ih =>
      intro a
      obtain ⟨p, hp⟩ := ih (a + 1)
      refine ⟨(SimpleGraph.Walk.cons (show line.Adj a (a + 1) from Or.inl rfl) p).copy rfl (by push_cast; ring), ?_⟩
      rw [SimpleGraph.Walk.length_copy, SimpleGraph.Walk.length_cons, hp]
  obtain ⟨q, hq⟩ := line_connected.exists_walk_length_eq_dist a b
  refine le_antisymm ?_ (hq ▸ h1 q)
  rcases le_total a b with hab | hab
  · obtain ⟨p, hp⟩ := h2 (b - a).toNat a
    have e : a + ((b - a).toNat : ℤ) = b := by omega
    have := SimpleGraph.dist_le (p.copy rfl e)
    rw [SimpleGraph.Walk.length_copy, hp] at this
    omega
  · obtain ⟨p, hp⟩ := h2 (a - b).toNat b
    have e : b + ((a - b).toNat : ℤ) = a := by omega
    have := SimpleGraph.dist_le (p.copy rfl e)
    rw [SimpleGraph.Walk.length_copy, hp, SimpleGraph.dist_comm] at this
    omega

theorem line_boundedDegree : BoundedDegree line := ⟨2, fun v => by
  refine (Set.encard_le_encard (t := {v + 1, v - 1}) ?_).trans (by
    refine (Set.encard_insert_le _ _).trans ?_
    rw [Set.encard_singleton]; exact le_rfl)
  rintro w (h | h)
  · exact Or.inl h
  · exact Or.inr (by rw [h]; ring_nf; rfl)⟩

theorem line_isHelly : IsHellyGraph line := by
  refine ⟨line_connected, fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨s₀, h₀⟩
  · exact ⟨0, fun a ha => absurd ha (Set.notMem_empty a)⟩
  -- the largest left end of the balls
  have hb : ∀ a ∈ S, ∀ b ∈ S, a.1 - a.2 ≤ b.1 + b.2 := fun a ha b hb => by
    obtain ⟨v, h1, h2⟩ := hS a ha b hb
    rw [line_dist] at h1 h2
    omega
  obtain ⟨m, ⟨a, ha, h1⟩, h2⟩ := Int.exists_greatest_of_bdd (P := fun m => ∃ a ∈ S, m = a.1 - a.2)
    ⟨s₀.1 + s₀.2, by rintro _ ⟨a, ha, rfl⟩; exact hb a ha s₀ h₀⟩ ⟨_, s₀, h₀, rfl⟩
  refine ⟨m, fun b hb' => ?_⟩
  have h3 := h2 _ ⟨b, hb', rfl⟩
  have h4 := hb a ha b hb'
  rw [line_dist]
  omega

theorem line_isTree : line.IsTree := by
  refine ⟨line_connected, SimpleGraph.isAcyclic_iff_forall_isBridge.2 fun e => ?_⟩
  -- without the edge from `a` to `a + 1` the set of numbers up to `a` is closed
  have key : ∀ a : ℤ, line.IsBridge s(a, a + 1) := by
    intro a
    rw [SimpleGraph.isBridge_iff]
    rintro ⟨p⟩
    have : ∀ {x y : ℤ} (_ : (line \ SimpleGraph.fromEdgeSet {s(a, a + 1)}).Walk x y),
        x ≤ a → y ≤ a := fun p => by
      induction p with
      | nil => exact id
      | @cons x y z h p ih =>
        intro hx
        refine ih ?_
        obtain ⟨h1, h2⟩ := h
        rcases h1 with h1 | h1
        · by_contra hy
          obtain rfl : x = a := by omega
          subst h1
          exact h2 (by simp [SimpleGraph.fromEdgeSet_adj])
        · omega
    have := this p le_rfl
    omega
  induction e with
  | h a b =>
    rintro (h | h)
    · obtain rfl : b = a + 1 := h
      exact key a
    · obtain rfl : a = b + 1 := h
      rw [Sym2.eq_swap]; exact key b

/-- The hypotheses of the graph clauses of Corollary 3.2 hold for the line. -/
theorem corollary_3_2_graph_examples :
    (∃ h : IsSystolic (graphSimplicial line), @UniformlyLocallyFinite ℤ (graphMetric _ h.1.1)) ∧
    IsHellyGraph line ∧ IsFinitelyHellyGraph line ∧ BoundedDegree line ∧
    (graphComplex line).IsQuadric ∧ BoundedDegree (graphComplex line).graph := by
  refine ⟨⟨graphSimplicial_isSystolic line_isTree, ?_⟩, line_isHelly,
    ⟨line_connected, fun S _ => line_isHelly.2 S⟩, line_boundedDegree,
    graphComplex_isQuadric line_isTree, by rw [graph_graphComplex]; exact line_boundedDegree⟩
  have h := (IsHellyGraph.graphConclusion line_isHelly line_boundedDegree).1
  have key : ∀ (G : SimpleGraph ℤ) (hG : G.Connected), G = line →
      @UniformlyLocallyFinite ℤ (graphMetric G hG) := by
    rintro _ hG rfl; exact h
  exact key _ _ (oneSkeleton_graphSimplicial line)

end PropA.Examples
