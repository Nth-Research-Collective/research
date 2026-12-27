import DevTri
import SystolicGraph

/-!
# Systolic complexes

The 1-skeleton of a systolic complex has the projection property for all base vertices. The proof
applies the local-to-global theorem of `DevTri.lean`.
-/

open Set Metric

universe u

namespace PropA

/-- A level function is the distance to its zero. -/
lemma dist_eq_level {V : Type u} {G : SimpleGraph V} (hG : G.Connected) {p : V} {lev : V → ℕ}
    (h0 : ∀ v, lev v = 0 ↔ v = p) (h1 : ∀ v w, G.Adj v w → lev w ≤ lev v + 1)
    (h2 : ∀ v n, lev v = n + 1 → ∃ w, G.Adj v w ∧ lev w = n) (v : V) : G.dist p v = lev v := by
  apply le_antisymm
  · obtain ⟨n, hn⟩ : ∃ n, lev v = n := ⟨_, rfl⟩
    rw [hn]
    induction n generalizing v with
    | zero => rw [(h0 v).1 hn, SimpleGraph.dist_self]
    | succ n ih =>
      obtain ⟨w, h3, h4⟩ := h2 v n hn
      have t := hG.dist_triangle (u := p) (v := w) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h3.symm] at t
      have := ih w h4
      omega
  · have key : ∀ {a b : V} (q : G.Walk a b), lev a ≤ lev b + q.length := by
      intro a b q
      induction q with
      | nil => simp
      | cons h q ih =>
        have := h1 _ _ h.symm
        rw [SimpleGraph.Walk.length_cons]; omega
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v p
    have := key q
    rw [(h0 p).2 rfl, hq, G.dist_comm] at this
    omega

/-- The graph of a simply connected locally 6-large complex has the projection property. -/
theorem TriCx.isBridgedLike {V D : Type u} (X : TriCx V D) (hX : X.SimplyConnected)
    {G : SimpleGraph V} (hG : G.Connected)
    (hadj : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ∃ d, X.src d = v ∧ X.tgt d = w) : IsBridgedLike G := by
  have lev : ∀ p : V, ∃ lev : V → ℕ, (∀ v, G.dist p v = lev v) ∧
      (∀ d e, X.src d = X.src e → lev (X.tgt d) < lev (X.src d) → lev (X.tgt e) < lev (X.src e) →
        X.tgt d = X.tgt e ∨ ∃ g, X.src g = X.tgt d ∧ X.tgt g = X.tgt e) ∧
      (∀ d, lev (X.src d) = lev (X.tgt d) → ∃ a g h, X.src g = X.src d ∧ X.tgt g = a ∧
        X.src h = X.tgt d ∧ X.tgt h = a ∧ lev a + 1 = lev (X.src d)) := fun p => by
    obtain ⟨lev, h0, h1, h2, h3, h4⟩ := X.exists_level hX p
    refine ⟨lev, dist_eq_level hG h0 ?_ ?_, h3, h4⟩
    · intro v w h
      obtain ⟨-, d, rfl, rfl⟩ := (hadj v w).1 h
      exact h1 d
    · intro v n hv
      obtain ⟨d, rfl, hd⟩ := h2 v n hv
      refine ⟨X.tgt d, (hadj _ _).2 ⟨fun e => ?_, d, rfl, rfl⟩, hd⟩
      rw [e] at hv; omega
  constructor
  · intro p v a b ha hb h1 h2
    obtain ⟨lev, hl, h3, -⟩ := lev p
    obtain ⟨-, d, rfl, rfl⟩ := (hadj _ _).1 ha
    obtain ⟨-, e, he, rfl⟩ := (hadj _ _).1 hb
    simp only [hl] at h1 h2
    by_cases hne : X.tgt d = X.tgt e
    · exact Or.inl hne
    · refine Or.inr ((hadj _ _).2 ⟨hne, ?_⟩)
      exact (h3 d e he.symm (by omega) (by rw [he]; omega)).resolve_left hne
  · intro p v w h h1
    obtain ⟨lev, hl, -, h4⟩ := lev p
    obtain ⟨-, d, rfl, rfl⟩ := (hadj _ _).1 h
    simp only [hl] at h1
    obtain ⟨a, g, k, h5, h6, h7, h8, h9⟩ := h4 d h1
    refine ⟨a, ((hadj _ _).2 ⟨?_, g, h5, h6⟩).symm, ((hadj _ _).2 ⟨?_, k, h7, h8⟩).symm, ?_⟩
    · rintro rfl; omega
    · intro e; rw [← e] at h9; omega
    · simp only [hl]; exact h9

section Complex

open scoped Classical

variable {V : Type u} (K : AbstractSimplicialComplex V)

/-- `a` and `b` are adjacent in the link of `v`. -/
def LinkAdj (v a b : V) : Prop := v ≠ a ∧ v ≠ b ∧ a ≠ b ∧ {v, a, b} ∈ K.faces

variable {K}

lemma face_mono {s t : Finset V} (h : s ∈ K.faces) (hts : t ⊆ s) (ht : t.Nonempty) :
    t ∈ K.faces := (K.isRelLowerSet_faces h).2 hts ht

lemma LinkAdj.symm {v a b : V} (h : LinkAdj K v a b) : LinkAdj K v b a :=
  ⟨h.2.1, h.1, h.2.2.1.symm, by rw [Finset.pair_comm b a]; exact h.2.2.2⟩

lemma LinkAdj.rot {v a b : V} (h : LinkAdj K v a b) : LinkAdj K a b v :=
  ⟨h.2.2.1, h.1.symm, h.2.1.symm, face_mono h.2.2.2 (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto) (by simp)⟩

lemma pair_mem_link {v a b : V} (ha : v ≠ a) (hb : v ≠ b) :
    ({a, b} : Finset V) ∈ linkFaces K {v} ↔ {v, a, b} ∈ K.faces := by
  constructor
  · rintro ⟨-, -, h⟩
    exact h
  · intro h
    exact ⟨by simp, by simp [ha, hb], h⟩

lemma LinkAdj.vertex {v a b : V} (h : LinkAdj K v a b) : ({a, a} : Finset V) ∈ linkFaces K {v} :=
  (pair_mem_link h.1 h.1).2 (face_mono h.2.2.2 (by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto) (by simp))

lemma LinkAdj.pair {v a b : V} (h : LinkAdj K v a b) : ({a, b} : Finset V) ∈ linkFaces K {v} :=
  (pair_mem_link h.1 h.2.1).2 h.2.2.2

variable (hK : ∀ σ ∈ K.faces, IsSixLarge (linkFaces K σ))
include hK

lemma link_tetra {v a b c : V} (h1 : LinkAdj K v a b) (h2 : LinkAdj K v b c)
    (h3 : LinkAdj K v a c) : LinkAdj K a b c := by
  refine ⟨h1.2.2.1, h3.2.2.1, h2.2.2.1, ?_⟩
  have := (hK {v} (K.singleton_mem v)).1 {a, b, c} (by simp) (by
    intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    exacts [h1.vertex, h1.pair, h3.pair, h1.symm.pair, h2.vertex, h2.pair, h3.symm.pair,
      h2.symm.pair, h2.symm.vertex])
  exact face_mono this.2.2 Finset.subset_union_right (by simp)

lemma link_four {v a b c d : V} (h1 : LinkAdj K v a b) (h2 : LinkAdj K v b c)
    (h3 : LinkAdj K v c d) (h4 : LinkAdj K v d a) :
    a = c ∨ b = d ∨ LinkAdj K v a c ∨ LinkAdj K v b d := by
  by_cases hac : a = c
  · exact Or.inl hac
  by_cases hbd : b = d
  · exact Or.inr (Or.inl hbd)
  have a1 := h1.2.2.1
  have a2 := h2.2.2.1
  have a3 := h3.2.2.1
  have a4 := h4.2.2.1
  have hinj : Function.Injective (![a, b, c, d] : Fin 4 → V) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  obtain ⟨i, j, h5, h6, h7, h8⟩ := (hK {v} (K.singleton_mem v)).2 4 le_rfl (by norm_num)
    (![a, b, c, d] : Fin 4 → V) hinj (by
      intro i
      fin_cases i
      exacts [h1.pair, h2.pair, h3.pair, h4.pair])
  have hac' : ({a, c} : Finset V) ∈ linkFaces K {v} → LinkAdj K v a c := fun h =>
    ⟨h1.1, h2.2.1, hac, (pair_mem_link h1.1 h2.2.1).1 h⟩
  have hbd' : ({b, d} : Finset V) ∈ linkFaces K {v} → LinkAdj K v b d := fun h =>
    ⟨h2.1, h3.2.1, hbd, (pair_mem_link h2.1 h3.2.1).1 h⟩
  right; right
  revert h5 h6 h7 h8
  fin_cases i <;> fin_cases j <;> intro h5 h6 h7 h8
  all_goals first
    | exact absurd rfl h5
    | exact absurd rfl h6
    | exact absurd rfl h7
    | exact Or.inl (hac' h8)
    | exact Or.inr (hbd' h8)
    | exact Or.inl (hac' (by rw [Finset.pair_comm]; exact h8))
    | exact Or.inr (hbd' (by rw [Finset.pair_comm]; exact h8))

lemma link_five {v a b c d e : V} (h1 : LinkAdj K v a b) (h2 : LinkAdj K v b c)
    (h3 : LinkAdj K v c d) (h4 : LinkAdj K v d e) (h5 : LinkAdj K v e a) :
    (a = c ∨ LinkAdj K v a c) ∨ (b = d ∨ LinkAdj K v b d) ∨ (c = e ∨ LinkAdj K v c e) ∨
      (d = a ∨ LinkAdj K v d a) ∨ (e = b ∨ LinkAdj K v e b) := by
  by_cases n1 : a = c
  · exact Or.inl (Or.inl n1)
  by_cases n2 : b = d
  · exact Or.inr (Or.inl (Or.inl n2))
  by_cases n3 : c = e
  · exact Or.inr (Or.inr (Or.inl (Or.inl n3)))
  by_cases n4 : d = a
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inl n4))))
  by_cases n5 : e = b
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl n5))))
  have a1 := h1.2.2.1
  have a2 := h2.2.2.1
  have a3 := h3.2.2.1
  have a4 := h4.2.2.1
  have a5 := h5.2.2.1
  have hinj : Function.Injective (![a, b, c, d, e] : Fin 5 → V) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by assumption) |
      exact absurd h.symm (by assumption)
  obtain ⟨i, j, h6, h7, h8, h9⟩ := (hK {v} (K.singleton_mem v)).2 5 (by norm_num) (by norm_num)
    (![a, b, c, d, e] : Fin 5 → V) hinj (by
      intro i
      fin_cases i
      exacts [h1.pair, h2.pair, h3.pair, h4.pair, h5.pair])
  have m1 : ({a, c} : Finset V) ∈ linkFaces K {v} → LinkAdj K v a c := fun h =>
    ⟨h1.1, h2.2.1, n1, (pair_mem_link h1.1 h2.2.1).1 h⟩
  have m2 : ({b, d} : Finset V) ∈ linkFaces K {v} → LinkAdj K v b d := fun h =>
    ⟨h2.1, h3.2.1, n2, (pair_mem_link h2.1 h3.2.1).1 h⟩
  have m3 : ({c, e} : Finset V) ∈ linkFaces K {v} → LinkAdj K v c e := fun h =>
    ⟨h3.1, h4.2.1, n3, (pair_mem_link h3.1 h4.2.1).1 h⟩
  have m4 : ({d, a} : Finset V) ∈ linkFaces K {v} → LinkAdj K v d a := fun h =>
    ⟨h4.1, h5.2.1, n4, (pair_mem_link h4.1 h5.2.1).1 h⟩
  have m5 : ({e, b} : Finset V) ∈ linkFaces K {v} → LinkAdj K v e b := fun h =>
    ⟨h5.1, h1.2.1, n5, (pair_mem_link h5.1 h1.2.1).1 h⟩
  revert h6 h7 h8 h9
  fin_cases i <;> fin_cases j <;> intro h6 h7 h8 h9
  all_goals first
    | exact absurd rfl h6
    | exact absurd rfl h7
    | exact absurd rfl h8
    | exact Or.inl (Or.inr (m1 h9))
    | exact Or.inr (Or.inl (Or.inr (m2 h9)))
    | exact Or.inr (Or.inr (Or.inl (Or.inr (m3 h9))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (m4 h9)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (m5 h9)))))
    | exact Or.inl (Or.inr (m1 (by rw [Finset.pair_comm]; exact h9)))
    | exact Or.inr (Or.inl (Or.inr (m2 (by rw [Finset.pair_comm]; exact h9))))
    | exact Or.inr (Or.inr (Or.inl (Or.inr (m3 (by rw [Finset.pair_comm]; exact h9)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (Or.inr (m4 (by rw [Finset.pair_comm]; exact h9))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (m5 (by rw [Finset.pair_comm]; exact h9))))))

/-- The triangle complex of a simplicial complex with 6-large links. -/
def triCx : TriCx V {q : V × V // (oneSkeleton K).Adj q.1 q.2} where
  src d := d.1.1
  tgt d := d.1.2
  rev d := ⟨(d.1.2, d.1.1), d.2.symm⟩
  T d e g := g.1.1 = d.1.1 ∧ e.1.1 = d.1.2 ∧ g.1.2 = e.1.2 ∧ LinkAdj K d.1.1 d.1.2 e.1.2
  rev_rev _ := rfl
  src_rev _ := rfl
  T_src h := h.1
  T_mid h := h.2.1
  T_tgt h := h.2.2.1
  T_left := by
    rintro ⟨⟨a, b⟩, hd⟩ ⟨⟨b', c⟩, he⟩ ⟨⟨a', c'⟩, hg⟩ ⟨rfl, rfl, rfl, h⟩
    exact ⟨rfl, rfl, rfl, h.rot.symm⟩
  T_right := by
    rintro ⟨⟨a, b⟩, hd⟩ ⟨⟨b', c⟩, he⟩ ⟨⟨a', c'⟩, hg⟩ ⟨rfl, rfl, rfl, h⟩
    exact ⟨rfl, rfl, rfl, h.symm⟩
  T_uniq := by
    rintro ⟨⟨a, b⟩, hd⟩ ⟨⟨b', c⟩, he⟩ ⟨⟨a', c'⟩, hg⟩ ⟨⟨a'', c''⟩, hg'⟩ ⟨rfl, rfl, rfl, h⟩
      ⟨rfl, -, rfl, h'⟩
    rfl
  T_irrefl := by
    rintro ⟨⟨a, b⟩, hd⟩ ⟨⟨b', c⟩, he⟩ ⟨-, -, h, h'⟩
    exact h'.2.2.1 h
  tetra := by
    rintro ⟨⟨v, a⟩, ha⟩ ⟨⟨v', b⟩, hb⟩ ⟨⟨v'', c⟩, hc⟩ ⟨⟨x, x'⟩, hx⟩ ⟨⟨y, y'⟩, hy⟩ ⟨⟨z, z'⟩, hz⟩
      ⟨h1, h2, h3, h4⟩ ⟨h5, h6, h7, h8⟩ ⟨h9, h10, h11, h12⟩
    dsimp only at *
    subst h1 h2 h3 h6 h7 h10 h11
    exact ⟨rfl, rfl, rfl, link_tetra hK h4 h8 h12⟩
  four := by
    have key : ∀ {v x y : V}, LinkAdj K v x y →
        ∃ e : {q : V × V // (oneSkeleton K).Adj q.1 q.2}, v = v ∧ e.1.1 = x ∧
          y = e.1.2 ∧ LinkAdj K v x e.1.2 := fun {v x y} h =>
      ⟨⟨(x, y), h.2.2.1, face_mono h.2.2.2 (by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
        (by simp)⟩, rfl, rfl, rfl, h⟩
    rintro ⟨⟨v, a⟩, ha⟩ ⟨⟨v1, b⟩, hb⟩ ⟨⟨v2, c⟩, hc⟩ ⟨⟨v3, d⟩, hd⟩ ⟨⟨⟨x, x'⟩, hx⟩, h1, h2, h3, h4⟩
      ⟨⟨⟨y, y'⟩, hy⟩, h5, h6, h7, h8⟩ ⟨⟨⟨z, z'⟩, hz⟩, h9, h10, h11, h12⟩
      ⟨⟨⟨w, w'⟩, hw⟩, h13, h14, h15, h16⟩
    dsimp only at *
    subst h1 h5 h9 h3 h7 h11 h15
    rcases link_four hK h4 h8 h12 h16 with rfl | rfl | h | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl (key h)))
    · exact Or.inr (Or.inr (Or.inr (key h)))
  five := by
    have key : ∀ {a b : {q : V × V // (oneSkeleton K).Adj q.1 q.2}} (v x y : V),
        a.1 = (v, x) → b.1 = (v, y) → (x = y ∨ LinkAdj K v x y) → a = b ∨
        ∃ e : {q : V × V // (oneSkeleton K).Adj q.1 q.2}, b.1.1 = a.1.1 ∧ e.1.1 = a.1.2 ∧
          b.1.2 = e.1.2 ∧ LinkAdj K a.1.1 a.1.2 e.1.2 := by
      rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ v x y h1 h2 h3
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
      rcases h3 with rfl | h3
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨(b, b'), h3.2.2.1, face_mono h3.2.2.2 (by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto)
          (by simp)⟩, rfl, rfl, rfl, h3⟩
    rintro ⟨⟨v, a⟩, ha⟩ ⟨⟨v1, b⟩, hb⟩ ⟨⟨v2, c⟩, hc⟩ ⟨⟨v3, d⟩, hd⟩ ⟨⟨v4, e⟩, he⟩
      ⟨⟨⟨x, x'⟩, hx⟩, h1, h2, h3, h4⟩ ⟨⟨⟨y, y'⟩, hy⟩, h5, h6, h7, h8⟩
      ⟨⟨⟨z, z'⟩, hz⟩, h9, h10, h11, h12⟩ ⟨⟨⟨w, w'⟩, hw⟩, h13, h14, h15, h16⟩
      ⟨⟨⟨t, t'⟩, ht⟩, h17, h18, h19, h20⟩
    dsimp only at *
    subst h1 h5 h9 h13 h3 h7 h11 h15 h19
    rcases link_five hK h4 h8 h12 h16 h20 with h | h | h | h | h
    · exact Or.inl (key _ _ _ rfl rfl h)
    · exact Or.inr (Or.inl (key _ _ _ rfl rfl h))
    · exact Or.inr (Or.inr (Or.inl (key _ _ _ rfl rfl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (key _ _ _ rfl rfl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (key _ _ _ rfl rfl h))))

omit hK in
/-- The darts of a walk. -/
def dartList : ∀ {a b : V}, (oneSkeleton K).Walk a b →
    List {q : V × V // (oneSkeleton K).Adj q.1 q.2}
  | _, _, .nil => []
  | _, _, .cons (u := u) (v := v) h p => ⟨(u, v), h⟩ :: dartList p

lemma isPath_dartList {a b : V} (p : (oneSkeleton K).Walk a b) :
    IsPath (triCx hK) a (dartList p) b := by
  induction p with
  | nil => exact IsPath.nil _
  | cons h p ih => exact IsPath.cons (X := triCx hK) (d := ⟨(_, _), h⟩) ih

lemma exists_walk_of_isPath {a b : V} {l} (h : IsPath (triCx hK) a l b) :
    ∃ p : (oneSkeleton K).Walk a b, l = dartList p := by
  induction h with
  | nil v => exact ⟨.nil, rfl⟩
  | cons h ih =>
    rename_i d l
    obtain ⟨p, rfl⟩ := ih
    exact ⟨.cons d.2 p, rfl⟩

lemma hty_of_edgeHomotopic {a b : V} {p q : (oneSkeleton K).Walk a b} (h : EdgeHomotopic K p q) :
    Hty (triCx hK) a (dartList p) (dartList q) := by
  induction h with
  | refl => exact Hty.refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons h _ ih => exact Hty.cons (X := triCx hK) (d := ⟨(_, _), h⟩) ih
  | backtrack h p => exact Hty.back (X := triCx hK) (d := ⟨(_, _), h⟩)
  | triangle h₁ h₂ h₃ p hf =>
    exact Hty.tri (X := triCx hK) (d := ⟨(_, _), h₁⟩) (e := ⟨(_, _), h₂⟩) (g := ⟨(_, _), h₃⟩)
      ⟨rfl, rfl, rfl, h₁.1, h₃.1, h₂.1, hf⟩

end Complex

/-- The 1-skeleton of a systolic complex has the projection property of bridged graphs. -/
theorem IsSystolic.isBridgedLike {V : Type u} {K : AbstractSimplicialComplex V}
    (h : IsSystolic K) : IsBridgedLike (oneSkeleton K) := by
  refine (triCx h.2).isBridgedLike ⟨fun v w => ?_, fun v l hl => ?_⟩ h.1.1 fun v w => ?_
  · obtain ⟨p⟩ := h.1.1.preconnected v w
    exact ⟨_, isPath_dartList h.2 p⟩
  · obtain ⟨p, rfl⟩ := exists_walk_of_isPath h.2 hl
    exact hty_of_edgeHomotopic h.2 (h.1.2 v p)
  · constructor
    · intro h'
      exact ⟨h'.ne, ⟨(v, w), h'⟩, rfl, rfl⟩
    · rintro ⟨-, d, rfl, rfl⟩
      exact d.2

/-- Corollary 3.2 for systolic complexes. -/
theorem IsSystolic.graphConclusion {V : Type u} {K : AbstractSimplicialComplex V}
    (h : IsSystolic K) (hD : BoundedDegree (oneSkeleton K)) :
    GraphConclusion (oneSkeleton K) h.1.1 := by
  have := h.1.1.nonempty
  obtain ⟨D, hD'⟩ := id hD
  exact (h.isBridgedLike.hasLabels h.1.1 fun v => finite_of_encard_le_coe (hD' v)).graphConclusion
    h.1.1 hD

end PropA
