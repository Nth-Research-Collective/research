import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Tauto

/-!
# Development of a locally 6-large triangle complex

`TriCx` is a complex of vertices, oriented edges ("darts") and triangles, whose vertex links are
flag and have no full 4-cycle or 5-cycle. `Layer` is one sphere of its universal cover, together
with the darts that go down and the horizontal edges. `Layer.step` builds the next sphere.
-/

universe u

namespace PropA

/-- Vertices, oriented edges and triangles. `T d e g` says that `d`, `e` and the reverse of `g`
bound a triangle, so that `d` followed by `e` is homotopic to `g`. -/
structure TriCx (V D : Type u) where
  src : D → V
  tgt : D → V
  rev : D → D
  T : D → D → D → Prop
  rev_rev : ∀ d, rev (rev d) = d
  src_rev : ∀ d, src (rev d) = tgt d
  T_src : ∀ {d e g}, T d e g → src g = src d
  T_mid : ∀ {d e g}, T d e g → src e = tgt d
  T_tgt : ∀ {d e g}, T d e g → tgt g = tgt e
  T_left : ∀ {d e g}, T d e g → T (rev d) g e
  T_right : ∀ {d e g}, T d e g → T g (rev e) d
  T_uniq : ∀ {d e g g'}, T d e g → T d e g' → g = g'
  T_irrefl : ∀ {d e}, ¬ T d e d
  /-- links are flag, part one: three pairwise adjacent link vertices span a tetrahedron -/
  tetra : ∀ {a b c x y z}, T a x b → T b y c → T a z c → T x y z
  /-- links have no full 4-cycle -/
  four : ∀ a b c d, (∃ e, T a e b) → (∃ e, T b e c) → (∃ e, T c e d) → (∃ e, T d e a) →
    a = c ∨ b = d ∨ (∃ e, T a e c) ∨ ∃ e, T b e d
  /-- links have no full 5-cycle -/
  five : ∀ a b c d e, (∃ i, T a i b) → (∃ i, T b i c) → (∃ i, T c i d) → (∃ i, T d i e) →
    (∃ i, T e i a) → (a = c ∨ ∃ i, T a i c) ∨ (b = d ∨ ∃ i, T b i d) ∨ (c = e ∨ ∃ i, T c i e) ∨
      (d = a ∨ ∃ i, T d i a) ∨ (e = b ∨ ∃ i, T e i b)

namespace TriCx

variable {V D : Type u} (X : TriCx V D)

/-- Adjacency in a vertex link. -/
def A (a b : D) : Prop := ∃ e, X.T a e b

variable {X}

lemma A.symm {a b : D} (h : X.A a b) : X.A b a := let ⟨_, h⟩ := h; ⟨_, X.T_right h⟩

lemma tgt_rev (d : D) : X.tgt (X.rev d) = X.src d := by
  rw [← X.src_rev, X.rev_rev]

lemma rev_inj {d e : D} (h : X.rev d = X.rev e) : d = e := by
  rw [← X.rev_rev d, h, X.rev_rev]

/-- The edge is determined by the two link vertices. -/
lemma uniq_mid {d e e' g : D} (h : X.T d e g) (h' : X.T d e' g) : e = e' :=
  X.T_uniq (X.T_left h) (X.T_left h')

lemma uniq_left {d d' e g : D} (h : X.T d e g) (h' : X.T d' e g) : d = d' :=
  X.T_uniq (X.T_right h) (X.T_right h')

/-- The triangle seen from its last vertex. -/
lemma last {d e g : D} (h : X.T d e g) : X.T (X.rev g) d (X.rev e) :=
  X.T_left (X.T_right h)

/-- The triangle seen from its last vertex, other order. -/
lemma last' {d e g : D} (h : X.T d e g) : X.T (X.rev e) (X.rev d) (X.rev g) := by
  have := X.T_right (last h)
  exact this

/-- Rotation: `T d e g → T e (rev g) (rev d)`. -/
lemma rot {d e g : D} (h : X.T d e g) : X.T e (X.rev g) (X.rev d) := X.T_right (X.T_left h)

lemma not_T_same {g e : D} : ¬ X.T g e e := fun h => X.T_irrefl (X.T_left (X.T_right h))

lemma not_T_rev {d e : D} : ¬ X.T d (X.rev d) e := fun h => X.T_irrefl (X.T_left h)

end TriCx

open TriCx

/-- Closes a goal that is one of the six forms of the triangle `h`. -/
macro "tri" h:term : tactic => `(tactic| first
  | exact $h | exact TriCx.T_left _ $h | exact TriCx.T_right _ $h | exact last $h
  | exact last' $h | exact rot $h
  | simpa only [TriCx.rev_rev] using $h
  | simpa only [TriCx.rev_rev] using TriCx.T_left _ $h
  | simpa only [TriCx.rev_rev] using TriCx.T_right _ $h
  | simpa only [TriCx.rev_rev] using last $h
  | simpa only [TriCx.rev_rev] using last' $h
  | simpa only [TriCx.rev_rev] using rot $h)

/-- One sphere of the development. `H x y g`: the dart `g` joins `x` to `y` inside the sphere.
`N x g`: the dart `g` at `x` goes down to the previous sphere. -/
structure Layer {V D : Type u} (X : TriCx V D) where
  S : Type u
  f : S → V
  H : S → S → D → Prop
  N : S → D → Prop
  H_src : ∀ {x y g}, H x y g → X.src g = f x
  H_symm : ∀ {x y g}, H x y g → H y x (X.rev g)
  H_fun : ∀ {x y y' g}, H x y g → H x y' g → y = y'
  H_inj : ∀ {x y g g'}, H x y g → H x y g' → g = g'
  H_irr : ∀ {x g}, ¬ H x x g
  N_src : ∀ {x g}, N x g → X.src g = f x
  disj : ∀ {x y g}, H x y g → ¬ N x g
  occ : ∀ {x q d}, N x q → X.A q d → N x d ∨ ∃ y, H x y d
  fullN : ∀ {x y g h k}, H x y g → N x h → X.T g k h → N y k
  fullH : ∀ {x y c g h k}, H x y g → H x c h → X.T g k h → H y c k
  pent : ∀ {x y u g h d}, H x y g → H x u h → ¬ (N x d ∨ ∃ y, H x y d) → X.A g d → X.A h d →
    y = u ∨ ∃ k, H y u k ∧ X.T g k h

namespace Layer

variable {V D : Type u} {X : TriCx V D} (L : Layer X)

/-- The darts at `x` that lead to this sphere or to the previous one. -/
def Occ (x : L.S) (d : D) : Prop := L.N x d ∨ ∃ y, L.H x y d

variable {L}

lemma H_tgt {x y : L.S} {g : D} (h : L.H x y g) : X.tgt g = L.f y := by
  rw [← X.src_rev]; exact L.H_src (L.H_symm h)

lemma full {x y : L.S} {g h k : D} (hg : L.H x y g) (hh : L.Occ x h) (hk : X.T g k h) :
    L.Occ y k := by
  rcases hh with hh | ⟨c, hh⟩
  · exact Or.inl (L.fullN hg hh hk)
  · exact Or.inr ⟨c, L.fullH hg hh hk⟩

variable (L)

/-- The pairs (vertex of the sphere, dart that leaves the ball there). -/
def Out : Type u := {q : L.S × D // X.src q.2 = L.f q.1 ∧ ¬ L.Occ q.1 q.2}

/-- Two outgoing darts have the same end. -/
def Same (p q : L.Out) : Prop := p = q ∨ ∃ g, L.H p.1.1 q.1.1 g ∧ X.T g q.1.2 p.1.2

variable {L}

lemma Same.symm {p q : L.Out} (h : L.Same p q) : L.Same q p := by
  rcases h with rfl | ⟨g, h1, h2⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, L.H_symm h1, X.T_left h2⟩

lemma Same.trans {p q r : L.Out} (h : L.Same p q) (h' : L.Same q r) : L.Same p r := by
  rcases h with rfl | ⟨g, h1, h2⟩
  · exact h'
  rcases h' with rfl | ⟨h, h3, h4⟩
  · exact Or.inr ⟨g, h1, h2⟩
  have hs := L.H_symm h1
  rcases L.pent hs h3 q.2.2 ⟨_, X.T_left h2⟩ ⟨_, h4⟩ with e | ⟨k, h5, h6⟩
  · left
    have e2 : X.rev g = h := L.H_inj hs (e ▸ h3)
    have : p.1.2 = r.1.2 := uniq_mid (X.T_left h2) (e2 ▸ h4)
    exact Subtype.ext (Prod.ext e this)
  · exact Or.inr ⟨k, h5, X.tetra h6 h4 (X.T_left h2)⟩

variable (L)

/-- Outgoing darts up to equality of their ends. -/
def outSetoid : Setoid L.Out where
  r := L.Same
  iseqv := ⟨fun _ => Or.inl rfl, Same.symm, Same.trans⟩

/-- The next sphere. -/
def Next : Type u := Quotient L.outSetoid

variable {L}

/-- The end of the dart `d` that leaves the ball at `x`. -/
def cls (x : L.S) (d : D) (h : X.src d = L.f x ∧ ¬ L.Occ x d) : L.Next :=
  Quotient.mk L.outSetoid ⟨(x, d), h⟩

lemma exists_cls (u : L.Next) : ∃ x d h, u = cls x d h := by
  induction u using Quotient.ind with
  | _ q => exact ⟨q.1.1, q.1.2, q.2, rfl⟩

lemma cls_eq {x y : L.S} {d e : D} {h h'} (H : cls x d h = cls y e h') :
    (x = y ∧ d = e) ∨ ∃ g, L.H x y g ∧ X.T g e d := by
  rcases Quotient.exact H with h | h
  · exact Or.inl ⟨congrArg (·.1.1) h, congrArg (·.1.2) h⟩
  · exact Or.inr h

lemma cls_eq_of {x y : L.S} {d e g : D} {h h'} (h1 : L.H x y g) (h2 : X.T g e d) :
    cls x d h = cls y e h' := Quotient.sound (Or.inr ⟨g, h1, h2⟩)

variable (L)

/-- The vertex of the base under a new vertex. -/
def nf : L.Next → V := Quotient.lift (fun q : L.Out => X.tgt q.1.2) (by
  rintro p q (rfl | ⟨g, -, h⟩)
  · rfl
  · exact X.T_tgt h)

/-- Horizontal darts of the next sphere. -/
def nH (u v : L.Next) (g : D) : Prop :=
  ∃ x d h e h', u = cls x d h ∧ v = cls x e h' ∧ X.T d g e

/-- Down darts of the next sphere. -/
def nN (u : L.Next) (g : D) : Prop := ∃ x d h, u = cls x d h ∧ g = X.rev d

/-- Occupied darts of the next sphere. -/
def nOcc (u : L.Next) (g : D) : Prop := L.nN u g ∨ ∃ v, L.nH u v g

variable {L}

/-- A neighbor of an outgoing dart, across a horizontal edge, is outgoing. -/
lemma out_move {x y : L.S} {g d e : D} (h : X.src d = L.f x ∧ ¬ L.Occ x d) (hg : L.H x y g)
    (ht : X.T g e d) : X.src e = L.f y ∧ ¬ L.Occ y e :=
  ⟨by rw [X.T_mid ht, H_tgt hg], fun ho => h.2 (full (L.H_symm hg) ho (by tri ht))⟩

/-- An unoccupied third side at a representative gives a horizontal edge. -/
lemma nH_of {x : L.S} {d q g : D} (h : X.src d = L.f x ∧ ¬ L.Occ x d) (hq : ¬ L.Occ x q)
    (ht : X.T d g q) : L.nH (cls x d h) (cls x q ⟨(X.T_src ht).trans h.1, hq⟩) g :=
  ⟨x, d, h, q, _, rfl, rfl, ht⟩

lemma nH_symm {u v : L.Next} {g : D} (h : L.nH u v g) : L.nH v u (X.rev g) := by
  obtain ⟨x, d, h, e, h', rfl, rfl, ht⟩ := h
  exact ⟨x, e, h', d, h, rfl, rfl, by tri ht⟩

lemma nH_fun {u v v' : L.Next} {g : D} (h1 : L.nH u v g) (h2 : L.nH u v' g) : v = v' := by
  obtain ⟨x, d, h, e, he, rfl, rfl, ht⟩ := h1
  obtain ⟨y, d', h', e', he', H, rfl, ht'⟩ := h2
  rcases cls_eq H with ⟨rfl, rfl⟩ | ⟨m, hm, h3⟩
  · obtain rfl := X.T_uniq ht ht'
    rfl
  · -- link of `u`
    have h4 : X.T (X.rev d) m (X.rev d') := by tri h3
    have h5 : X.T (X.rev d') e' g := by tri ht'
    have h6 : X.T (X.rev d) e g := by tri ht
    exact cls_eq_of hm (X.tetra h4 h5 h6)

lemma nH_inj {u v : L.Next} {g g' : D} (h1 : L.nH u v g) (h2 : L.nH u v g') : g = g' := by
  obtain ⟨x, d, h, e, he, rfl, rfl, ht⟩ := h1
  obtain ⟨y, d', h', e', he', H, H', ht'⟩ := h2
  rcases cls_eq H with ⟨rfl, rfl⟩ | ⟨m, hm, h3⟩
  · rcases cls_eq H' with ⟨-, rfl⟩ | ⟨m, hm, -⟩
    · exact uniq_mid ht ht'
    · exact absurd hm L.H_irr
  · rcases cls_eq H' with ⟨rfl, -⟩ | ⟨m', hm', h4⟩
    · exact absurd hm L.H_irr
    · obtain rfl := L.H_inj hm hm'
      -- link of `x`: `m`, `d`, `e`
      exact uniq_mid (X.tetra h3 ht h4) ht'

lemma nH_irr {u : L.Next} {g : D} : ¬ L.nH u u g := by
  rintro ⟨x, d, h, e, he, rfl, H, ht⟩
  rcases cls_eq H with ⟨-, rfl⟩ | ⟨m, hm, -⟩
  · exact X.T_irrefl ht
  · exact L.H_irr hm

lemma nN_src {u : L.Next} {g : D} (h : L.nN u g) : X.src g = L.nf u := by
  obtain ⟨x, d, h, rfl, rfl⟩ := h
  exact X.src_rev d

lemma nH_src {u v : L.Next} {g : D} (h : L.nH u v g) : X.src g = L.nf u := by
  obtain ⟨x, d, h, e, he, rfl, rfl, ht⟩ := h
  exact X.T_mid ht

lemma nH_not_N {u v : L.Next} {g : D} (h1 : L.nH u v g) : ¬ L.nN u g := by
  rintro ⟨y, d', h', H, rfl⟩
  obtain ⟨x, d, h, e, he, rfl, rfl, ht⟩ := h1
  rcases cls_eq H with ⟨rfl, rfl⟩ | ⟨m, hm, h3⟩
  · exact not_T_rev ht
  · obtain rfl := X.T_uniq ht (X.T_right h3)
    exact he.2 (Or.inr ⟨_, hm⟩)

/-- A dart next to a down dart of a new vertex is occupied. -/
lemma n_occ {u : L.Next} {q d₀ : D} (h1 : L.nN u q) (h2 : X.A q d₀) : L.nOcc u d₀ := by
  obtain ⟨x, d, h, rfl, rfl⟩ := h1
  obtain ⟨q, h2⟩ := h2
  -- `q` is the third side, a dart at `x`
  have h3 : X.T d d₀ q := by tri h2
  by_cases hq : L.Occ x q
  · rcases hq with hq | ⟨y, hq⟩
    · exact absurd (L.occ hq ⟨_, X.T_right h3⟩) h.2
    · have h4 : X.T q (X.rev d₀) d := by tri h3
      exact Or.inl ⟨y, X.rev d₀, out_move h hq h4, cls_eq_of hq h4, (X.rev_rev _).symm⟩
  · exact Or.inr ⟨_, nH_of h hq h3⟩

lemma n_fullN {u v : L.Next} {g h k : D} (h1 : L.nH u v g) (h2 : L.nN u h) (h3 : X.T g k h) :
    L.nN v k := by
  obtain ⟨x, d, hd, e, he, rfl, rfl, ht⟩ := h1
  obtain ⟨y, d', hd', H, rfl⟩ := h2
  -- link of `u`: `g`, `rev d`, `rev d'`
  have h6 : X.T g (X.rev e) (X.rev d) := by tri ht
  rcases cls_eq H with ⟨rfl, rfl⟩ | ⟨m, hm, h4⟩
  · exact ⟨x, e, he, rfl, uniq_mid h3 h6⟩
  · have h5 : X.T (X.rev d) m (X.rev d') := by tri h4
    have h7 : X.T (X.rev e) m k := X.tetra h6 h5 h3
    have h8 : X.T m (X.rev k) e := by tri h7
    exact ⟨y, X.rev k, out_move he hm h8, cls_eq_of hm h8, (X.rev_rev _).symm⟩

/-- A horizontal dart next to `rev d` is seen from the representative `(x,d)`. -/
lemma move_rep {x : L.S} {d h : D} {hd} {v : L.Next} (hv : L.nH (cls x d hd) v h)
    (ha : X.A (X.rev d) h) : ∃ q hq, v = cls x q hq ∧ X.T d h q := by
  obtain ⟨q, h2⟩ := ha
  have h3 : X.T d h q := by tri h2
  by_cases hq : L.Occ x q
  · rcases hq with hq | ⟨y, hq⟩
    · exact absurd (L.occ hq ⟨_, X.T_right h3⟩) hd.2
    · have h4 : X.T q (X.rev h) d := by tri h3
      exact absurd ⟨y, X.rev h, out_move hd hq h4, cls_eq_of hq h4, (X.rev_rev _).symm⟩
        (nH_not_N hv)
  · exact ⟨q, _, nH_fun hv (nH_of hd hq h3), h3⟩

lemma n_fullH {u v v' : L.Next} {g h k : D} (h1 : L.nH u v g) (h2 : L.nH u v' h)
    (h3 : X.T g k h) : L.nH v v' k := by
  -- the case of one representative
  have key : ∀ {x d e e' hd he he'}, u = cls (L := L) x d hd → v = cls x e he →
      v' = cls x e' he' → X.T d g e → X.T d h e' → L.nH v v' k := by
    rintro x d e e' hd he he' rfl rfl rfl h1 h2
    refine ⟨x, e, he, e', he', rfl, rfl, ?_⟩
    have h4 : X.T g (X.rev e) (X.rev d) := by tri h1
    have h5 : X.T h (X.rev e') (X.rev d) := by tri h2
    have h6 : X.T k (X.rev e') (X.rev e) := X.tetra h3 h5 h4
    tri h6
  have h1' := h1
  have h2' := h2
  obtain ⟨x, d, hd, e, he, hu, hv, ht⟩ := h1
  obtain ⟨y, d', hd', e', he', hu', hv', ht'⟩ := h2
  rcases cls_eq (hu.symm.trans hu') with ⟨rfl, rfl⟩ | ⟨m, hm, h4⟩
  · exact key hu hv hv' ht ht'
  have a1 : X.A (X.rev d) (X.rev d') := ⟨m, by tri h4⟩
  have a2 : X.A (X.rev d') h := ⟨e', by tri ht'⟩
  have a3 : X.A h g := ⟨X.rev k, by tri h3⟩
  have a4 : X.A g (X.rev d) := ⟨X.rev e, by tri ht⟩
  rcases X.four _ _ _ _ a1 a2 a3 a4 with c | c | c | c
  · exact absurd ⟨x, d, hd, hu, c.symm⟩ (nH_not_N h2')
  · exact absurd ⟨y, d', hd', hu', c.symm⟩ (nH_not_N h1')
  · obtain ⟨q, hq, h5, h6⟩ := move_rep (hu ▸ h2') c
    exact key hu hv h5 ht h6
  · obtain ⟨q, hq, h5, h6⟩ := move_rep (hu' ▸ h1') c
    exact key hu' h5 hv' h6 ht'

lemma n_pent {u v w : L.Next} {g h d₀ : D} (h1 : L.nH u v g) (h2 : L.nH u w h)
    (h0 : ¬ L.nOcc u d₀) (hg : X.A g d₀) (hh : X.A h d₀) :
    v = w ∨ ∃ k, L.nH v w k ∧ X.T g k h := by
  have fin : (h = g ∨ X.A h g) → v = w ∨ ∃ k, L.nH v w k ∧ X.T g k h := by
    rintro (rfl | c)
    · exact Or.inl (nH_fun h1 h2)
    · obtain ⟨k, hk⟩ := c.symm
      exact Or.inr ⟨k, n_fullH h1 h2 hk, hk⟩
  have no : ∀ {p}, L.nN u p → ¬ X.A p d₀ := fun hp ha => h0 (n_occ hp ha)
  have no' : ∀ {p}, L.nN u p → p ≠ d₀ := fun hp e => h0 (Or.inl (e ▸ hp))
  have quad : ∀ {p}, L.nN u p → X.A p g → X.A p h → v = w ∨ ∃ k, L.nH v w k ∧ X.T g k h := by
    intro p hp a1 a2
    rcases X.four _ _ _ _ a1 hg hh.symm a2.symm with c | c | c | c
    · exact absurd c (no' hp)
    · exact fin (Or.inl c.symm)
    · exact absurd c (no hp)
    · exact fin (Or.inr (A.symm c))
  have h1' := h1
  have h2' := h2
  obtain ⟨x, d, hd, e, he, hu, hv, ht⟩ := h1
  obtain ⟨y, d', hd', e', he', hu', hv', ht'⟩ := h2
  have hp : L.nN u (X.rev d) := ⟨x, d, hd, hu, rfl⟩
  have hp' : L.nN u (X.rev d') := ⟨y, d', hd', hu', rfl⟩
  have a1 : X.A (X.rev d) g := ⟨e, by tri ht⟩
  have a2 : X.A (X.rev d') h := ⟨e', by tri ht'⟩
  rcases cls_eq (hu.symm.trans hu') with ⟨rfl, rfl⟩ | ⟨m, hm, h4⟩
  · exact quad hp a1 a2
  have a3 : X.A (X.rev d) (X.rev d') := ⟨m, by tri h4⟩
  rcases X.five d₀ g (X.rev d) (X.rev d') h hg.symm a1.symm a3 a2 hh with
    c | c | c | c | c
  · rcases c with c | c
    · exact absurd c.symm (no' hp)
    · exact absurd (A.symm c) (no hp)
  · rcases c with c | c
    · exact absurd (c ▸ hp') (nH_not_N h1')
    · exact quad hp' (A.symm c) a2
  · rcases c with c | c
    · exact absurd (c ▸ hp) (nH_not_N h2')
    · exact quad hp a1 c
  · rcases c with c | c
    · exact absurd c (no' hp')
    · exact absurd c (no hp')
  · exact fin c

variable (L)

/-- The next sphere as a `Layer`. -/
def step : Layer X where
  S := L.Next
  f := L.nf
  H := L.nH
  N := L.nN
  H_src := nH_src
  H_symm := nH_symm
  H_fun := nH_fun
  H_inj := nH_inj
  H_irr := nH_irr
  N_src := nN_src
  disj := nH_not_N
  occ := n_occ
  fullN := n_fullN
  fullH := n_fullH
  pent := n_pent

/-- The sphere of radius `0`. -/
def base (X : TriCx V D) (p : V) : Layer X where
  S := PUnit
  f _ := p
  H _ _ _ := False
  N _ _ := False
  H_src h := h.elim
  H_symm h := h.elim
  H_fun h := h.elim
  H_inj h := h.elim
  H_irr h := h
  N_src h := h.elim
  disj h := h.elim
  occ h := h.elim
  fullN h := h.elim
  fullH h := h.elim
  pent h := h.elim

/-- The spheres around `p` in the development. -/
def sphere (X : TriCx V D) (p : V) : ℕ → Layer X
  | 0 => base X p
  | n + 1 => (sphere X p n).step

end Layer

/-! ### The whole development -/

section Dev

variable {V D : Type u} (X : TriCx V D) (p : V)

/-- The vertices of the development. -/
def Dev : Type u := Σ n, (Layer.sphere X p n).S

variable {X p}

/-- The map to the base. -/
def Dev.f (w : Dev X p) : V := (Layer.sphere X p w.1).f w.2

/-- `Act w d w'`: the dart `d` leads from `w` to `w'`. -/
inductive Act : Dev X p → D → Dev X p → Prop
  | hor {n x y d} : (Layer.sphere X p n).H x y d → Act ⟨n, x⟩ d ⟨n, y⟩
  | up {n x d h} {y : (Layer.sphere X p (n + 1)).S} :
      y = Layer.cls (L := Layer.sphere X p n) x d h → Act ⟨n, x⟩ d ⟨n + 1, y⟩
  | down {n x d h} {y : (Layer.sphere X p (n + 1)).S} {e : D} :
      y = Layer.cls (L := Layer.sphere X p n) x d h → e = X.rev d → Act ⟨n + 1, y⟩ e ⟨n, x⟩

lemma Act.src {w w' : Dev X p} {d : D} (h : Act w d w') : X.src d = w.f := by
  cases h with
  | hor h => exact Layer.H_src _ h
  | up h => rename_i h'; exact h'.1
  | down h h' => subst h h'; exact X.src_rev _

lemma Act.symm {w w' : Dev X p} {d : D} (h : Act w d w') : Act w' (X.rev d) w := by
  cases h with
  | hor h => exact Act.hor (Layer.H_symm _ h)
  | up h => exact Act.down h rfl
  | down h h' => subst h'; rw [X.rev_rev]; exact Act.up h

lemma Act.tgt {w w' : Dev X p} {d : D} (h : Act w d w') : X.tgt d = w'.f := by
  rw [← h.symm.src, X.src_rev]

lemma Act.exists (w : Dev X p) {d : D} (h : X.src d = w.f) : ∃ w', Act w d w' := by
  obtain ⟨n, x⟩ := w
  by_cases ho : (Layer.sphere X p n).Occ x d
  · rcases ho with ho | ⟨y, ho⟩
    · cases n with
      | zero => exact ho.elim
      | succ n =>
        obtain ⟨y, e, h1, h2, h3⟩ := ho
        exact ⟨_, Act.down h2 h3⟩
    · exact ⟨_, Act.hor ho⟩
  · exact ⟨_, Act.up (h := ⟨h, ho⟩) rfl⟩

lemma Act.unique {w w' w'' : Dev X p} {d : D} (h : Act w d w') (h' : Act w d w'') : w' = w'' := by
  cases h with
  | hor h =>
    cases h' with
    | hor h' => rw [Layer.H_fun _ h h']
    | up h' => rename_i h2; exact absurd (Or.inr ⟨_, h⟩) h2.2
    | down h' h2 => exact absurd ⟨_, _, _, h', h2⟩ (Layer.disj _ h)
  | up h =>
    rename_i h1
    cases h' with
    | hor h' => exact absurd (Or.inr ⟨_, h'⟩) h1.2
    | up h' => rw [h, h']
    | down h' h2 => exact absurd (Or.inl ⟨_, _, _, h', h2⟩) h1.2
  | down h h2 =>
    cases h' with
    | hor h' => exact absurd ⟨_, _, _, h, h2⟩ (Layer.disj _ h')
    | up h' => rename_i h1; exact absurd (Or.inl ⟨_, _, _, h, h2⟩) h1.2
    | down h' h3 =>
      obtain rfl := rev_inj (h2.symm.trans h3)
      rcases Layer.cls_eq (h.symm.trans h') with ⟨rfl, -⟩ | ⟨g, -, hg⟩
      · rfl
      · exact absurd hg not_T_same

/-- Triangles of the base lift to triangles. -/
lemma Act.tri : ∀ (n : ℕ) {w y z : Dev X p} {d e g : D}, w.1 = n → Act w d y → Act y e z →
    X.T d e g → Act w g z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w y z d e g hn h1 h2 ht
    obtain ⟨z', h3⟩ := Act.exists w (d := g) ((X.T_src ht).trans h1.src)
    suffices h : Act y e z' by rwa [Act.unique h2 h]
    have h1' := h1
    have h3' := h3
    cases h1 with
    | down a b =>
      exact ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl h1'.symm h3 (X.T_left ht)
    | hor a =>
      cases h3 with
      | down c c' =>
        have := ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl h3'.symm h1' (last ht)
        simpa only [X.rev_rev] using this.symm
      | hor c => exact Act.hor (Layer.fullH _ a c ht)
      | up c =>
        rename_i h4
        exact Act.up (h := Layer.out_move h4 a ht) (c.trans (Layer.cls_eq_of a ht))
    | up a =>
      rename_i h5
      cases h3 with
      | down c c' =>
        have := ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl h3'.symm h1' (last ht)
        simpa only [X.rev_rev] using this.symm
      | hor c =>
        have h6 := X.T_right ht
        exact Act.down (h := Layer.out_move h5 c h6) (a.trans (Layer.cls_eq_of c h6))
          (X.rev_rev e).symm
      | up c => exact Act.hor ⟨_, _, _, _, _, a, c, ht⟩

lemma Act.level_le {w w' : Dev X p} {d : D} (h : Act w d w') : w'.1 ≤ w.1 + 1 := by
  cases h <;> simp only <;> omega

/-- Each vertex off the root has a neighbor one level lower. -/
lemma Dev.exists_lower {n : ℕ} (w : Dev X p) (h : w.1 = n + 1) : ∃ d w', Act w d w' ∧ w'.1 = n := by
  obtain ⟨m, w⟩ := w
  obtain rfl : m = n + 1 := h
  obtain ⟨x, d, hd, e⟩ := Layer.exists_cls (L := Layer.sphere X p n) w
  exact ⟨_, ⟨n, x⟩, Act.down e rfl, rfl⟩

/-- Two lower neighbors of one vertex are equal or adjacent. -/
lemma Act.lower_adj {w a b : Dev X p} {d e : D} (h1 : Act w d a) (h2 : Act w e b)
    (ha : a.1 < w.1) (hb : b.1 < w.1) : a = b ∨ ∃ g, Act a g b := by
  cases h1 with
  | hor h => simp at ha
  | up h => exact absurd ha (Nat.not_lt.2 (Nat.le_succ _))
  | down h h' =>
    cases h2 with
    | hor h => simp at hb
    | up h => exact absurd hb (Nat.not_lt.2 (Nat.le_succ _))
    | down k k' =>
      rcases Layer.cls_eq (h.symm.trans k) with ⟨rfl, -⟩ | ⟨g, hg, -⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨g, Act.hor hg⟩

/-- The two ends of an edge inside a sphere have a common lower neighbor. -/
lemma Act.exists_common {w w' : Dev X p} {d : D} (h : Act w d w') (hl : w.1 = w'.1) :
    ∃ a g h, Act w g a ∧ Act w' h a ∧ a.1 + 1 = w.1 := by
  cases h with
  | up h => simp at hl
  | down h => simp at hl
  | hor h =>
    rename_i n x y
    cases n with
    | zero => exact h.elim
    | succ n =>
      obtain ⟨a, d, hd, e, he, h1, h2, -⟩ := h
      exact ⟨⟨n, a⟩, _, _, Act.down h1 rfl, Act.down h2 rfl, rfl⟩

/-- The root. -/
def Dev.root (X : TriCx V D) (p : V) : Dev X p := ⟨0, PUnit.unit⟩

/-- `Run w l w'`: the edge path `l` leads from `w` to `w'`. -/
inductive Run : Dev X p → List D → Dev X p → Prop
  | nil (w) : Run w [] w
  | cons {w m w' d l} : Act w d m → Run m l w' → Run w (d :: l) w'

lemma Run.append {w m w' : Dev X p} {l l' : List D} (h : Run w l m) (h' : Run m l' w') :
    Run w (l ++ l') w' := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact Run.cons h1 (ih h')

lemma Run.symm {w w' : Dev X p} {l : List D} (h : Run w l w') : ∃ l', Run w' l' w := by
  induction h with
  | nil w => exact ⟨[], Run.nil w⟩
  | cons h1 _ ih =>
    obtain ⟨l', h'⟩ := ih
    exact ⟨_, h'.append (Run.cons h1.symm (Run.nil _))⟩

lemma Dev.exists_run (w : Dev X p) : ∃ l, Run w l (Dev.root X p) := by
  obtain ⟨n, h⟩ : ∃ n, w.1 = n := ⟨_, rfl⟩
  induction n generalizing w with
  | zero =>
    obtain ⟨m, x⟩ := w
    obtain rfl : m = 0 := h
    exact ⟨[], Run.nil _⟩
  | succ n ih =>
    obtain ⟨d, w', h1, h2⟩ := w.exists_lower h
    obtain ⟨l, hl⟩ := ih w' h2
    exact ⟨_, Run.cons h1 hl⟩

end Dev

/-! ### Edge paths in the base -/

section Base

variable {V D : Type u} (X : TriCx V D)

/-- `l` is an edge path from `v` to `w`. -/
inductive IsPath : V → List D → V → Prop
  | nil (v) : IsPath v [] v
  | cons {w d l} : IsPath (X.tgt d) l w → IsPath (X.src d) (d :: l) w

/-- Homotopy of edge paths that start at `v`: generated by backtracks and triangles. -/
inductive Hty : V → List D → List D → Prop
  | refl (v l) : Hty v l l
  | symm {v l l'} : Hty v l l' → Hty v l' l
  | trans {v l l' l''} : Hty v l l' → Hty v l' l'' → Hty v l l''
  | cons {d l l'} : Hty (X.tgt d) l l' → Hty (X.src d) (d :: l) (d :: l')
  | back {d l} : Hty (X.src d) (d :: X.rev d :: l) l
  | tri {d e g l} : X.T d e g → Hty (X.src d) (d :: e :: l) (g :: l)

/-- Connected, and each closed edge path is homotopic to the constant path. -/
def TriCx.SimplyConnected : Prop :=
  (∀ v w, ∃ l, IsPath X v l w) ∧ ∀ v l, IsPath X v l v → Hty X v l []

variable {X} {p : V}

lemma Run.isPath {w w' : Dev X p} {l : List D} (h : Run w l w') : IsPath X w.f l w'.f := by
  induction h with
  | nil w => exact IsPath.nil _
  | cons h1 _ ih =>
    rw [← h1.src]
    rw [← h1.tgt] at ih
    exact IsPath.cons ih

lemma Run.exists {v v' : V} {l : List D} (h : IsPath X v l v') :
    ∀ w : Dev X p, w.f = v → ∃ w', Run w l w' ∧ w'.f = v' := by
  induction h with
  | nil v => exact fun w hw => ⟨w, Run.nil w, hw⟩
  | cons _ ih =>
    intro w hw
    obtain ⟨m, hm⟩ := Act.exists w hw.symm
    obtain ⟨w', h1, h2⟩ := ih m hm.tgt.symm
    exact ⟨w', Run.cons hm h1, h2⟩

lemma Hty.run_iff {v : V} {l l' : List D} (h : Hty X v l l') :
    ∀ w w' : Dev X p, w.f = v → (Run w l w' ↔ Run w l' w') := by
  induction h with
  | refl => exact fun _ _ _ => Iff.rfl
  | symm _ ih => exact fun w w' hw => (ih w w' hw).symm
  | trans _ _ ih1 ih2 => exact fun w w' hw => (ih1 w w' hw).trans (ih2 w w' hw)
  | cons _ ih =>
    intro w w' hw
    constructor
    · rintro (_ | ⟨h1, h2⟩)
      exact Run.cons h1 ((ih _ _ h1.tgt.symm).1 h2)
    · rintro (_ | ⟨h1, h2⟩)
      exact Run.cons h1 ((ih _ _ h1.tgt.symm).2 h2)
  | back =>
    intro w w' hw
    constructor
    · rintro (_ | ⟨h1, _ | ⟨h2, h3⟩⟩)
      rwa [Act.unique h1.symm h2]
    · intro h
      obtain ⟨m, hm⟩ := Act.exists w hw.symm
      exact Run.cons hm (Run.cons hm.symm h)
  | tri ht =>
    intro w w' hw
    constructor
    · rintro (_ | ⟨h1, _ | ⟨h2, h3⟩⟩)
      exact Run.cons (Act.tri _ rfl h1 h2 ht) h3
    · rintro (_ | ⟨h1, h3⟩)
      obtain ⟨m, hm⟩ := Act.exists w hw.symm
      have := Act.tri _ rfl hm.symm h1 (X.T_left ht)
      exact Run.cons hm (Run.cons this h3)

/-- Over a simply connected base the development is injective. -/
lemma Dev.f_injective (hX : X.SimplyConnected) : Function.Injective (Dev.f (X := X) (p := p)) := by
  intro a b hab
  obtain ⟨l, hl⟩ := a.exists_run
  obtain ⟨l', hl'⟩ := b.exists_run
  obtain ⟨l'', hl''⟩ := hl'.symm
  have h := hl.append hl''
  have hc := h.isPath
  rw [← hab] at hc
  have h2 := ((hX.2 _ _ hc).run_iff a b rfl).1 h
  cases h2
  rfl

lemma Dev.f_surjective (hX : X.SimplyConnected) :
    Function.Surjective (Dev.f (X := X) (p := p)) := by
  intro v
  obtain ⟨l, hl⟩ := hX.1 p v
  obtain ⟨w, -, h⟩ := Run.exists hl (Dev.root X p) rfl
  exact ⟨w, h⟩

/-- The local-to-global theorem: in a simply connected locally 6-large complex, each vertex `p`
has a level function with the projection property of bridged graphs. -/
theorem TriCx.exists_level (hX : X.SimplyConnected) (p : V) : ∃ lev : V → ℕ,
    (∀ v, lev v = 0 ↔ v = p) ∧
    (∀ d, lev (X.tgt d) ≤ lev (X.src d) + 1) ∧
    (∀ v n, lev v = n + 1 → ∃ d, X.src d = v ∧ lev (X.tgt d) = n) ∧
    (∀ d e, X.src d = X.src e → lev (X.tgt d) < lev (X.src d) → lev (X.tgt e) < lev (X.src e) →
      X.tgt d = X.tgt e ∨ ∃ g, X.src g = X.tgt d ∧ X.tgt g = X.tgt e) ∧
    (∀ d, lev (X.src d) = lev (X.tgt d) → ∃ a g h, X.src g = X.src d ∧ X.tgt g = a ∧
      X.src h = X.tgt d ∧ X.tgt h = a ∧ lev a + 1 = lev (X.src d)) := by
  let F : Dev X p ≃ V := Equiv.ofBijective _ ⟨Dev.f_injective hX, Dev.f_surjective hX⟩
  have hF : ∀ w, F w = w.f := fun _ => rfl
  have key : ∀ {w w' : Dev X p} {d : D}, Act w d w' → X.src d = F w ∧ X.tgt d = F w' :=
    fun h => ⟨h.src, h.tgt⟩
  have lift : ∀ d : D, Act (F.symm (X.src d)) d (F.symm (X.tgt d)) := fun d => by
    obtain ⟨w', h⟩ := Act.exists (F.symm (X.src d)) (d := d) (F.apply_symm_apply _).symm
    have := (key h).2
    rwa [this, F.symm_apply_apply]
  refine ⟨fun v => (F.symm v).1, ?_, fun d => (lift d).level_le, ?_, ?_, ?_⟩
  · intro v
    constructor
    · intro h
      have h0 : ∀ w : Dev X p, w.1 = 0 → F w = p := by
        rintro ⟨m, x⟩ h
        obtain rfl : m = 0 := h
        rfl
      rw [← F.apply_symm_apply v]
      exact h0 _ h
    · rintro rfl
      have : F.symm v = Dev.root X v := F.symm_apply_eq.2 rfl
      show (F.symm v).1 = 0
      rw [this]; rfl
  · intro v n h
    obtain ⟨d, w', h1, h2⟩ := (F.symm v).exists_lower h
    refine ⟨d, (key h1).1.trans (F.apply_symm_apply v), ?_⟩
    show (F.symm (X.tgt d)).1 = n
    rw [(key h1).2, F.symm_apply_apply, h2]
  · intro d e hde h1 h2
    have a1 := lift d
    have a2 := lift e
    rw [← hde] at a2 h2
    rcases a1.lower_adj a2 h1 h2 with h | ⟨g, h⟩
    · exact Or.inl (F.symm.injective h)
    · refine Or.inr ⟨g, ?_, ?_⟩
      · rw [(key h).1, F.apply_symm_apply]
      · rw [(key h).2, F.apply_symm_apply]
  · intro d h
    obtain ⟨a, g, k, h1, h2, h3⟩ := (lift d).exists_common h
    refine ⟨F a, g, k, ?_, (key h1).2, ?_, (key h2).2, ?_⟩
    · rw [(key h1).1, F.apply_symm_apply]
    · rw [(key h2).1, F.apply_symm_apply]
    · show (F.symm (F a)).1 + 1 = _
      rw [F.symm_apply_apply, h3]

end Base

end PropA
