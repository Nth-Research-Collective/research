import RelSquareSC
import Systolic

/-!
# Property A for `C(6)` relator systems

The nerve of the relators is a triangle complex. Its vertices are the relators. An oriented edge is
a component of the intersection of two relators. Three relators with a common point span a triangle.
-/

open List

universe u

namespace PropA

namespace RelSys

variable {V D : Type u} {S : RelSys V D}

/-- Two different positions over one vertex. -/
def Pair (S : RelSys V D) : Type u := {p : S.P × S.P // p.1 ≠ p.2 ∧ S.pt p.1 = S.pt p.2}

/-- Two pairs are in one component if a path leads from one to the other. -/
def pairSetoid (S : RelSys V D) : Setoid S.Pair where
  r p q := ∃ l, S.Run p.1.1 l q.1.1 ∧ S.Run p.1.2 l q.1.2
  iseqv := ⟨fun _ => ⟨[], .nil _, .nil _⟩, fun ⟨_, h1, h2⟩ => ⟨_, h1.inv, h2.inv⟩,
    fun ⟨_, h1, h2⟩ ⟨_, h3, h4⟩ => ⟨_, h1.append h3, h2.append h4⟩⟩

/-- The oriented edges of the nerve. -/
def NDart (S : RelSys V D) : Type u := Quotient S.pairSetoid

/-- The edge through the common point of `x` and `y`. -/
def ed (x y : S.P) (h : x ≠ y) (h' : S.pt x = S.pt y) : S.NDart :=
  Quotient.mk S.pairSetoid ⟨(x, y), h, h'⟩

lemma ed_eq {x y x' y' : S.P} {h h' k k'} :
    ed x y h h' = ed x' y' k k' ↔ ∃ l, S.Run x l x' ∧ S.Run y l y' := Quotient.eq

lemma exists_ed (d : S.NDart) : ∃ x y h h', d = ed (S := S) x y h h' := by
  induction d using Quotient.ind with
  | _ p => exact ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩

lemma run_pt {x y x' y' : S.P} {l : List D} (h : S.Run x l x') (h' : S.Run y l y')
    (e : S.pt x = S.pt y) : S.pt x' = S.pt y' := by
  induction h generalizing y with
  | nil => rwa [run_nil.1 h'] at e
  | cons hd _ ih =>
    obtain ⟨z, h1, h2⟩ := run_cons.1 h'
    exact ih h2 ((E_tgt hd).symm.trans (E_tgt h1))

/-- The triangles of the nerve. -/
def Tri (S : RelSys V D) (d e g : S.NDart) : Prop :=
  ∃ (x y z : S.P) (h1 : x ≠ y) (h2 : y ≠ z) (h3 : x ≠ z) (h4 : S.pt x = S.pt y)
    (h5 : S.pt y = S.pt z), d = ed x y h1 h4 ∧ e = ed y z h2 h5 ∧ g = ed x z h3 (h4.trans h5)

/-- The edge `b` is present along the path `l` from `o` to `o'`. -/
def Seg (S : RelSys V D) (b : S.NDart) (o : S.P) (l : List D) (o' : S.P) : Prop :=
  S.Run o l o' ∧ ∃ p h h', b = ed o p h h' ∧ S.Reads p l

/-- The edge `b` goes through the position `o`. -/
def At (S : RelSys V D) (b : S.NDart) (o : S.P) : Prop := ∃ p h h', b = ed (S := S) o p h h'

lemma Seg.at_left {b : S.NDart} {o o' : S.P} {l : List D} (h : S.Seg b o l o') : S.At b o :=
  let ⟨p, h, h', e, _⟩ := h.2; ⟨p, h, h', e⟩

lemma Seg.inv {b : S.NDart} {o o' : S.P} {l : List D} (h : S.Seg b o l o') :
    S.Seg b o' (inv S.rev l) o := by
  obtain ⟨h1, p, h2, h3, rfl, q, h4⟩ := h
  refine ⟨h1.inv, q, ?_, run_pt h1 h4 h3, ed_eq.2 ⟨l, h1, h4⟩, p, h4.inv⟩
  rintro rfl; exact h2 (h1.inj h4)

lemma Seg.at_right {b : S.NDart} {o o' : S.P} {l : List D} (h : S.Seg b o l o') : S.At b o' :=
  h.inv.at_left

lemma Seg.red {b : S.NDart} {o o' : S.P} {l : List D} (h : S.Seg b o l o') :
    S.Seg b o (PropA.red S.rev l) o' :=
  let ⟨h1, p, h2, h3, e, q, h4⟩ := h; ⟨h1.red, p, h2, h3, e, q, h4.red⟩

lemma Seg.split {b : S.NDart} {o o' : S.P} {l m : List D} (h : S.Seg b o (l ++ m) o') :
    ∃ w, S.Seg b o l w ∧ S.Seg b w m o' := by
  obtain ⟨h1, p, h2, h3, rfl, q, h4⟩ := h
  obtain ⟨w, k1, k2⟩ := run_append.1 h1
  obtain ⟨z, k3, k4⟩ := run_append.1 h4
  refine ⟨w, ⟨k1, p, h2, h3, rfl, z, k3⟩, k2, z, ?_, run_pt k1 k3 h3, ed_eq.2 ⟨l, k1, k3⟩, q, k4⟩
  rintro rfl; exact h2 (k1.inj k3)

/-- Two edges through one position are equal or span a triangle. -/
lemma At.chord {a c : S.NDart} {o : S.P} (ha : S.At a o) (hc : S.At c o) :
    a = c ∨ ∃ e, S.Tri a e c := by
  obtain ⟨p, h1, h2, rfl⟩ := ha
  obtain ⟨q, h3, h4, rfl⟩ := hc
  by_cases e : p = q
  · subst e; exact Or.inl rfl
  · exact Or.inr ⟨ed p q e (h2.symm.trans h4), o, p, q, h1, e, h3, h2, h2.symm.trans h4, rfl, rfl,
      rfl⟩

/-- Two adjacent edges in a link go through one position. -/
lemma Tri.link {a e c : S.NDart} (h : S.Tri a e c) : ∃ o, S.At a o ∧ S.At c o := by
  obtain ⟨x, y, z, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩ := h
  exact ⟨x, ⟨y, h1, h4, rfl⟩, z, h3, h4.trans h5, rfl⟩

lemma At.seg {b : S.NDart} {o o' : S.P} (h : S.At b o) (h' : S.At b o') : ∃ l, S.Seg b o l o' := by
  obtain ⟨p, h1, h2, rfl⟩ := h
  obtain ⟨q, h3, h4, e⟩ := h'
  obtain ⟨l, h5, h6⟩ := ed_eq.1 e
  exact ⟨l, h5, p, h1, h2, rfl, q, h6⟩

/-- A point on the product of two segments is on one of them. -/
lemma Seg.point {b c : S.NDart} {o w o' : S.P} {l m x s : List D} (h1 : S.Seg b o l w)
    (h2 : S.Seg c w m o') (e : l ++ m = x ++ s) : ∃ u, S.Run o x u ∧ (S.At b u ∨ S.At c u) := by
  rcases append_eq_append_iff.1 e with ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
  · obtain ⟨u, h3, -⟩ := h2.split
    exact ⟨u, h1.1.append h3.1, Or.inr h3.at_right⟩
  · obtain ⟨u, h3, -⟩ := h1.split
    exact ⟨u, h3.1, Or.inl h3.at_right⟩

/-- The reduced product of two segments. -/
lemma Seg.join {b c : S.NDart} {o w o' : S.P} {l m : List D} (h1 : S.Seg b o l w)
    (h2 : S.Seg c w m o') : ∃ l' m' w', S.Seg b o l' w' ∧ S.Seg c w' m' o' ∧
      IsRed S.rev (l' ++ m') ∧ PropA.red S.rev (l ++ m) = l' ++ m' := by
  obtain ⟨l', s, m', e1, e2, h3⟩ := exists_split (r := S.rev) (isRed_red l) (isRed_red m)
  have k1 := h1.red; have k2 := h2.red
  rw [e1] at k1; rw [e2] at k2
  obtain ⟨u, k3, k4⟩ := k1.split
  obtain ⟨u', k5, k6⟩ := k2.split
  obtain rfl := (run_inv.1 k5.1).inj k4.1
  refine ⟨l', m', _, k3, k6, h3, ?_⟩
  rw [red_append S.rev_rev, e1, e2, red_cancel S.rev_rev, red_of_isRed h3]

section Nerve

variable (h : S.C6)
include h

/-- The segments of a closed path of five pieces have a trivial product. -/
lemma C6.seg {a b c d e : S.NDart} {o₀ o₁ o₂ o₃ o₄ : S.P} {k l m n q : List D}
    (h0 : S.Seg a o₀ k o₁) (h1 : S.Seg b o₁ l o₂) (h2 : S.Seg c o₂ m o₃) (h3 : S.Seg d o₃ n o₄)
    (h4 : S.Seg e o₄ q o₀) : red S.rev (k ++ (l ++ (m ++ (n ++ q)))) = [] := by
  obtain ⟨r0, p0, n0, -, -, s0⟩ := h0
  obtain ⟨r1, p1, n1, -, -, s1⟩ := h1
  obtain ⟨r2, p2, n2, -, -, s2⟩ := h2
  obtain ⟨r3, p3, n3, -, -, s3⟩ := h3
  obtain ⟨r4, p4, n4, -, -, s4⟩ := h4
  exact h r0 r1 r2 r3 r4 n0.symm n1.symm n2.symm n3.symm n4.symm s0 s1 s2 s3 s4

omit h in
lemma Seg.nil {b : S.NDart} {o : S.P} (h : S.At b o) : S.Seg b o [] o :=
  let ⟨p, h1, h2, e⟩ := h; ⟨.nil o, p, h1, h2, e, p, .nil p⟩

lemma C6.three {a b c : S.NDart} {o₀ o₁ o₂ : S.P} {k l m : List D} (h0 : S.Seg a o₀ k o₁)
    (h1 : S.Seg b o₁ l o₂) (h2 : S.Seg c o₂ m o₀) : red S.rev (k ++ (l ++ m)) = [] := by
  have := h.seg h0 h1 h2 (.nil h0.at_left) (.nil h0.at_left)
  simpa using this

lemma C6.four {a b c d : S.NDart} {o₀ o₁ o₂ o₃ : S.P} {k l m n : List D} (h0 : S.Seg a o₀ k o₁)
    (h1 : S.Seg b o₁ l o₂) (h2 : S.Seg c o₂ m o₃) (h3 : S.Seg d o₃ n o₀) :
    red S.rev (k ++ (l ++ (m ++ n))) = [] := by
  have := h.seg h0 h1 h2 h3 (.nil h0.at_left)
  simpa using this

lemma C6.uniq {x y z x' y' z' : S.P} {l m : List D} (n1 : x ≠ y) (n2 : y ≠ z)
    (h1 : S.pt x = S.pt y) (h2 : S.pt y = S.pt z) (k1 : S.Run x l x') (k2 : S.Run y l y')
    (k3 : S.Run y m y') (k4 : S.Run z m z') : ∃ q, S.Run x q x' ∧ S.Run z q z' := by
  have s1 : S.Seg (ed y x n1.symm h1.symm) y l y' := ⟨k2, x, _, _, rfl, _, k1⟩
  have s2 : S.Seg (ed y z n2 h2) y m y' := ⟨k3, z, _, _, rfl, _, k4⟩
  have e := h.three s1 s2.inv (.nil s1.at_left)
  rw [append_nil] at e
  have e := red_eq_of_red_append_inv S.rev_rev e
  refine ⟨_, k1.red, ?_⟩
  rw [e]; exact k4.red

/-- The nerve of a `C(6)` relator system. -/
def C6.triCx : TriCx S.R S.NDart where
  src := Quotient.lift (fun p => S.rel p.1.1) fun _ _ ⟨_, h1, _⟩ => h1.rel
  tgt := Quotient.lift (fun p => S.rel p.1.2) fun _ _ ⟨_, _, h1⟩ => h1.rel
  rev := Quotient.map (fun p => ⟨(p.1.2, p.1.1), p.2.1.symm, p.2.2.symm⟩)
    fun _ _ ⟨_, h1, h2⟩ => ⟨_, h2, h1⟩
  T := S.Tri
  rev_rev d := by induction d using Quotient.ind; rfl
  src_rev d := by induction d using Quotient.ind; rfl
  T_src := by rintro _ _ _ ⟨x, y, z, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩; rfl
  T_mid := by rintro _ _ _ ⟨x, y, z, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩; rfl
  T_tgt := by rintro _ _ _ ⟨x, y, z, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩; rfl
  T_left := by
    rintro _ _ _ ⟨x, y, z, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩
    exact ⟨y, x, z, h1.symm, h3, h2, h4.symm, h4.trans h5, rfl, rfl, rfl⟩
  T_right := by
    rintro _ _ _ ⟨x, y, z, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩
    exact ⟨x, z, y, h3, h2.symm, h1, h4.trans h5, h5.symm, rfl, rfl, rfl⟩
  T_uniq := by
    rintro _ _ _ _ ⟨x, y, z, h1, h2, h3, h4, h5, rfl, rfl, rfl⟩
      ⟨x', y', z', h1', h2', h3', h4', h5', e1, e2, rfl⟩
    obtain ⟨l, k1, k2⟩ := ed_eq.1 e1
    obtain ⟨m, k3, k4⟩ := ed_eq.1 e2
    exact ed_eq.2 (h.uniq h1 h2 h4 h5 k1 k2 k3 k4)
  T_irrefl := by
    rintro _ _ ⟨x, y, z, h1, h2, h3, h4, h5, rfl, rfl, e⟩
    obtain ⟨l, k1, k2⟩ := ed_eq.1 e
    have s : S.Seg (ed x y h1 h4) x l x := ⟨k1, y, _, _, rfl, _, k2⟩
    have e := h.three s (.nil s.at_left) (.nil s.at_left)
    rw [append_nil, append_nil] at e
    have := k2.red
    rw [e, run_nil] at this
    exact h2 this
  tetra := by
    rintro _ _ _ _ _ _ ⟨o₁, p₁, q₁, a1, a2, a3, a4, a5, rfl, rfl, rfl⟩
      ⟨o₂, q₂, r₂, b1, b2, b3, b4, b5, e1, rfl, rfl⟩ ⟨o₃, p₃, r₃, c1, c2, c3, c4, c5, e2, rfl, e3⟩
    obtain ⟨l, l1, l2⟩ := ed_eq.1 e1
    obtain ⟨m, m1, m2⟩ := ed_eq.1 e3
    obtain ⟨n, n1, n2⟩ := ed_eq.1 e2.symm
    have s1 : S.Seg (ed o₁ q₁ a3 (a4.trans a5)) o₁ l o₂ := ⟨l1, _, _, _, rfl, _, l2⟩
    have s2 : S.Seg (ed o₂ r₂ b3 (b4.trans b5)) o₂ m o₃ := ⟨m1, _, _, _, rfl, _, m2⟩
    have s3 : S.Seg (ed o₃ p₃ c1 c4) o₃ n o₁ := ⟨n1, _, _, _, rfl, _, n2⟩
    have e := h.three s1.red s2.red s3.red
    obtain ⟨l', s, b', f1, f2, f3⟩ := exists_tripod S.rev_rev (isRed_red _) (isRed_red _)
      (isRed_red _) e
    have l1 := l1.red; have l2 := l2.red; have m2 := m2.red; have n2 := n2.red
    rw [f1] at l1 l2; rw [f2] at m2; rw [f3] at n2
    obtain ⟨u, -, -⟩ := run_append.1 l1
    obtain ⟨Q, k1, k2⟩ := run_append.1 l2
    obtain ⟨R, k3, k4⟩ := run_append.1 m2
    obtain ⟨P, k5, k6⟩ := run_append.1 n2
    have k6 := run_inv.1 k6
    have hPQ := run_pt k6 k1 a5
    have hQR := run_pt k2.inv k3 b5
    refine ⟨P, Q, R, ?_, ?_, ?_, hPQ, hQR, ed_eq.2 ⟨_, k6, k1⟩, ed_eq.2 ⟨_, k2.inv, k3⟩,
      ed_eq.2 ⟨_, k5, k4.inv⟩⟩
    · rintro rfl; exact a2 (k6.inj k1)
    · rintro rfl; exact b2 (k2.inv.inj k3)
    · rintro rfl; exact c2 (k5.inj k4.inv)
  four := by
    rintro a b c d ⟨_, t1⟩ ⟨_, t2⟩ ⟨_, t3⟩ ⟨_, t4⟩
    obtain ⟨o₁, a1, b1⟩ := t1.link
    obtain ⟨o₂, b2, c2⟩ := t2.link
    obtain ⟨o₃, c3, d3⟩ := t3.link
    obtain ⟨o₄, d4, a4⟩ := t4.link
    obtain ⟨_, sb⟩ := b1.seg b2
    obtain ⟨_, sc⟩ := c2.seg c3
    obtain ⟨_, sd⟩ := d3.seg d4
    obtain ⟨_, sa⟩ := a4.seg a1
    obtain ⟨b', c', w, sb, sc, r1, -⟩ := sb.join sc
    obtain ⟨d', a', z, sd, sa, r2, -⟩ := sd.join sa
    have e := h.four sb sc sd sa
    rw [← append_assoc] at e
    have e := eq_inv_of_red_eq_nil S.rev_rev r1 r2 e
    have key : ∃ u, S.At d u ∧ (S.At b u ∨ S.At c u) ∧ (S.At a u ∨ S.At b u) := by
      rw [inv_append] at e
      rcases append_eq_append_iff.1 e with ⟨t, e1, e2⟩ | ⟨t, e1, e2⟩
      · have h1 := sc.inv
        rw [e1] at h1
        obtain ⟨u, h1, -⟩ := h1.split
        obtain rfl := h1.1.func sd.1
        exact ⟨_, sd.at_right, Or.inr h1.at_right, Or.inl sa.at_left⟩
      · rw [e1] at sd
        obtain ⟨u, h1, -⟩ := sd.split
        obtain rfl := h1.1.func sc.inv.1
        exact ⟨_, h1.at_right, Or.inl sb.at_right, Or.inr sb.at_right⟩
    obtain ⟨u, k1, k2, k3⟩ := key
    by_cases kb : S.At b u
    · rcases kb.chord k1 with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr e))
    · rcases (k3.resolve_right kb).chord (k2.resolve_left kb) with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr (Or.inl e))
  five := by
    rintro a b c d e ⟨_, t1⟩ ⟨_, t2⟩ ⟨_, t3⟩ ⟨_, t4⟩ ⟨_, t5⟩
    obtain ⟨o₁, a1, b1⟩ := t1.link
    obtain ⟨o₂, b2, c2⟩ := t2.link
    obtain ⟨o₃, c3, d3⟩ := t3.link
    obtain ⟨o₄, d4, e4⟩ := t4.link
    obtain ⟨o₅, e5, a5⟩ := t5.link
    obtain ⟨_, sb⟩ := b1.seg b2
    obtain ⟨_, sc⟩ := c2.seg c3
    obtain ⟨_, sd⟩ := d3.seg d4
    obtain ⟨_, se⟩ := e4.seg e5
    obtain ⟨q, sa⟩ := a5.seg a1
    obtain ⟨b', c', w, sb, sc, r1, -⟩ := sb.join sc
    obtain ⟨d', e', z, sd, se, r2, -⟩ := sd.join se
    have sa := sa.red
    have f := h.seg sb sc sd se sa
    have f : red S.rev ((b' ++ c') ++ ((d' ++ e') ++ red S.rev q)) = [] := by
      simpa only [append_assoc] using f
    obtain ⟨x, s, y, f1, f2, f3⟩ := exists_tripod S.rev_rev r1 r2 (isRed_red _) f
    obtain ⟨u, u1, u2⟩ := sb.point sc f1
    obtain ⟨u', u3, u4⟩ := sd.point se f2
    rw [f3] at sa
    obtain ⟨u'', s1, s2⟩ := sa.split
    obtain rfl := (run_inv.1 s2.1).func u1
    have : u' = u'' := by
      have k := sd.1.append se.1
      rw [f2] at k
      obtain ⟨v, k1, k2⟩ := run_append.1 k
      obtain rfl := k1.func u3
      exact k2.inv.func s1.1
    subst this
    have ha := s1.at_right
    rcases u2 with hb | hc
    · rcases u4 with hd | he
      · exact Or.inr (Or.inl (hb.chord hd))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (he.chord hb))))
    · exact Or.inl (ha.chord hc)

end Nerve

/-! ### Simple connectivity -/

section Hty

variable {W E : Type u} {X : TriCx W E}

lemma _root_.PropA.IsPath.append {v w z : W} {l m : List E} (h : IsPath X v l w)
    (h' : IsPath X w m z) : IsPath X v (l ++ m) z := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

lemma _root_.PropA.IsPath.hty_append {v w : W} {l m m' : List E} (h : IsPath X v l w)
    (h' : Hty X w m m') : Hty X v (l ++ m) (l ++ m') := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

lemma _root_.PropA.Hty.append_right {v : W} {l l' : List E} (h : Hty X v l l') (m : List E) :
    Hty X v (l ++ m) (l' ++ m) := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons _ ih => exact .cons ih
  | back => exact .back
  | tri h => exact .tri h

end Hty

open scoped Classical in
/-- The step from the relator of `x` to the relator of `y` through a common vertex. -/
noncomputable def hop (x y : S.P) : List S.NDart :=
  if h : x ≠ y ∧ S.pt x = S.pt y then [ed x y h.1 h.2] else []

lemma hop_self (x : S.P) : hop x x = [] := by simp [hop]

lemma hop_eq {x y x' y' : S.P} {l : List D} (h1 : S.Run x l x') (h2 : S.Run y l y')
    (e : S.pt x = S.pt y) : hop x y = hop x' y' := by
  have e' := run_pt h1 h2 e
  by_cases hx : x = y
  · subst hx; rw [h1.func h2, hop_self, hop_self]
  · have hx' : x' ≠ y' := by rintro rfl; exact hx (h1.inj h2)
    rw [hop, hop, dite_eq_left ⟨hx, e⟩, dite_eq_left ⟨hx', e'⟩, ed_eq.2 ⟨l, h1, h2⟩]

section Simply

variable (h : S.C6) (hS : S.Good)
include h

lemma isPath_hop {x y : S.P} (e : S.pt x = S.pt y) :
    IsPath h.triCx (S.rel x) (hop x y) (S.rel y) := by
  by_cases hx : x = y
  · subst hx; rw [hop_self]; exact .nil _
  · rw [hop, dite_eq_left ⟨hx, e⟩]
    exact IsPath.cons (X := h.triCx) (d := ed x y hx e) (.nil _)

lemma hop_trans {x y z : S.P} (e : S.pt x = S.pt y) (e' : S.pt y = S.pt z) (l : List S.NDart) :
    Hty h.triCx (S.rel x) (hop x y ++ (hop y z ++ l)) (hop x z ++ l) := by
  by_cases h1 : x = y
  · subst h1; rw [hop_self]; exact .refl _ _
  by_cases h2 : y = z
  · subst h2; rw [hop_self]; exact .refl _ _
  by_cases h3 : x = z
  · subst h3
    rw [hop_self, hop, hop, dite_eq_left ⟨h1, e⟩, dite_eq_left ⟨h2, e'⟩]
    exact Hty.back (X := h.triCx) (d := ed x y h1 e)
  · rw [hop, hop, hop, dite_eq_left ⟨h1, e⟩, dite_eq_left ⟨h2, e'⟩, dite_eq_left ⟨h3, e.trans e'⟩]
    exact Hty.tri (X := h.triCx) (d := ed x y h1 e) ⟨x, y, z, h1, h2, h3, e, e', rfl, rfl, rfl⟩

omit h in
/-- A chosen position at each vertex. -/
noncomputable def bas (v : V) : S.P := (hS.vertex v).choose
omit h in
@[simp] lemma pt_bas (v : V) : S.pt (bas hS v) = v := (hS.vertex v).choose_spec

/-- The image of an edge path of the base in the nerve. -/
noncomputable def nimg (l : List D) : List S.NDart :=
  l.flatMap fun d => hop (bas hS (S.src d)) (lft hS d) ++ hop (lft' hS d) (bas hS (S.tgt d))

omit h in
lemma nimg_cons (d : D) (l : List D) : nimg hS (d :: l) = hop (bas hS (S.src d)) (lft hS d) ++
    (hop (lft' hS d) (bas hS (S.tgt d)) ++ nimg hS l) := by
  rw [← append_assoc]; rfl

omit h in
lemma nimg_append (l m : List D) : nimg hS (l ++ m) = nimg hS l ++ nimg hS m := flatMap_append

lemma isPath_edge (d : D) : IsPath h.triCx (S.rel (bas hS (S.src d)))
    (hop (bas hS (S.src d)) (lft hS d) ++ hop (lft' hS d) (bas hS (S.tgt d)))
    (S.rel (bas hS (S.tgt d))) := by
  have k := lft_spec hS d
  refine (isPath_hop h (by rw [pt_bas, S.E_src k])).append ?_
  rw [S.E_rel k]
  exact isPath_hop h (by rw [pt_bas, E_tgt k])

lemma isPath_nimg {v w : V} {l : List D} (hl : S.Path v l w) :
    IsPath h.triCx (S.rel (bas hS v)) (nimg hS l) (S.rel (bas hS w)) := by
  induction hl with
  | nil => exact .nil _
  | @cons w d l _ ih => exact (isPath_edge h hS d).append ih

/-- The image of a path that a relator reads. -/
lemma nimg_run {x y : S.P} {l : List D} (hl : S.Run x l y) (m : List S.NDart) :
    Hty h.triCx (S.rel (bas hS (S.pt x))) (nimg hS l ++ m)
      (hop (bas hS (S.pt x)) x ++ (hop y (bas hS (S.pt y)) ++ m)) := by
  induction hl with
  | nil x =>
    have := hop_trans h (x := bas hS (S.pt x)) (y := x) (z := bas hS (S.pt x)) (by simp) (by simp) m
    rw [hop_self] at this
    exact this.symm
  | @cons x y z d l hd hl ih =>
    have k := lft_spec hS d
    have e1 := S.E_src hd
    have e2 := E_tgt hd
    have e3 := S.E_src k
    have e4 := E_tgt k
    rw [nimg_cons, append_assoc, append_assoc, e1, e2]
    -- the two readings of the edge give the same step
    have e : hop (lft hS d) x = hop (lft' hS d) y :=
      hop_eq (run_single.2 k) (run_single.2 hd) (e3.symm.trans e1)
    have p1 := isPath_hop h (x := bas hS (S.pt x)) (y := lft hS d) (by rw [pt_bas, ← e1, e3])
    have p2 := isPath_hop h (x := lft' hS d) (y := bas hS (S.pt y)) (by rw [pt_bas, ← e2, e4])
    rw [← S.E_rel k] at p2
    have h1 := p1.hty_append (p2.hty_append ih)
    have h2 := hop_trans h (x := lft' hS d) (y := bas hS (S.pt y)) (z := y)
      (by rw [pt_bas, ← e2, e4]) (by simp) (hop z (bas hS (S.pt z)) ++ m)
    rw [← S.E_rel k, ← e] at h2
    have h3 := hop_trans h (x := bas hS (S.pt x)) (y := lft hS d) (z := x)
      (by rw [pt_bas, ← e1, e3]) (e3.symm.trans e1) (hop z (bas hS (S.pt z)) ++ m)
    exact h1.trans ((p1.hty_append h2).trans h3)

/-- The image of a closed path that a relator reads. -/
lemma nimg_loop {x : S.P} {l : List D} (hl : S.Run x l x) (m : List S.NDart) :
    Hty h.triCx (S.rel (bas hS (S.pt x))) (nimg hS l ++ m) m := by
  refine (nimg_run h hS hl m).trans ?_
  have := hop_trans h (x := bas hS (S.pt x)) (y := x) (z := bas hS (S.pt x)) (by simp) (by simp) m
  rwa [hop_self] at this

lemma nimg_hom {v : V} {l l' : List D} (hl : S.Hom v l l') :
    Hty h.triCx (S.rel (bas hS v)) (nimg hS l) (nimg hS l') := by
  induction hl with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @cons d l l' _ ih =>
    have := (isPath_edge h hS d).hty_append ih
    rw [nimg_cons, nimg_cons, ← append_assoc, ← append_assoc]
    exact this
  | back d l =>
    have k := lft_spec hS d
    have := nimg_loop h hS (.cons k (.cons (S.E_rev k) (.nil _))) (nimg hS l)
    rw [← S.E_src k, ← nimg_append] at this
    exact this
  | loop m hl => rw [nimg_append]; exact nimg_loop h hS hl _

/-- Each edge path of the nerve is homotopic to an image. -/
lemma exists_nimg {r r' : S.R} {p : List S.NDart} (hp : IsPath h.triCx r p r') :
    ∀ x z, S.rel x = r → S.rel z = r' → ∃ l, S.Path (S.pt x) l (S.pt z) ∧
      Hty h.triCx r p (hop x (bas hS (S.pt x)) ++ (nimg hS l ++ hop (bas hS (S.pt z)) z)) := by
  induction hp with
  | nil r =>
    rintro x z rfl hz
    obtain ⟨l, hl⟩ := S.conn hz.symm
    refine ⟨l, RelSys.Run.path hl, ?_⟩
    have p1 := isPath_hop h (x := x) (y := bas hS (S.pt x)) (by simp)
    have h1 := p1.hty_append (nimg_run h hS hl (hop (bas hS (S.pt z)) z))
    have h2 := hop_trans h (x := x) (y := bas hS (S.pt x)) (z := x) (by simp) (by simp)
      (hop z (bas hS (S.pt z)) ++ hop (bas hS (S.pt z)) z)
    have h3 := hop_trans h (x := z) (y := bas hS (S.pt z)) (z := z) (by simp) (by simp) []
    rw [hop_self] at h2 h3
    rw [append_nil, append_nil, hz] at h3
    exact (h1.trans (h2.trans h3)).symm
  | @cons w d p hp ih =>
    intro x z hx hz
    obtain ⟨x1, y1, n, e, rfl⟩ := exists_ed d
    have hx : S.rel x = S.rel x1 := hx
    obtain ⟨l2, k1, k2⟩ := ih y1 z rfl hz
    obtain ⟨l1, hl⟩ := S.conn hx
    refine ⟨l1 ++ l2, (RelSys.Run.path hl).append (by rw [e]; exact k1), ?_⟩
    set m := nimg hS l2 ++ hop (bas hS (S.pt z)) z with hm
    have p1 := isPath_hop h (x := x) (y := bas hS (S.pt x)) (by simp)
    have h1 := p1.hty_append (nimg_run h hS hl m)
    have h2 := hop_trans h (x := x) (y := bas hS (S.pt x)) (z := x) (by simp) (by simp)
      (hop x1 (bas hS (S.pt x1)) ++ m)
    rw [hop_self, nil_append] at h2
    have h3 := hop_trans h (x := x1) (y := y1) (z := bas hS (S.pt x1)) e (by simp [e]) m
    have h4 : hop x1 y1 = [ed x1 y1 n e] := by rw [hop, dite_eq_left ⟨n, e⟩]
    have h5 := Hty.cons (X := h.triCx) (d := ed x1 y1 n e) k2
    rw [nimg_append, append_assoc, ← hm]
    rw [h4, ← hx, e] at h3
    have h6 := h1.trans h2
    rw [e] at h6
    have h7 := h3.trans h6.symm
    rw [hx] at h7
    exact h5.trans h7

include hS in
theorem C6.simplyConnected : h.triCx.SimplyConnected := by
  constructor
  · intro r r'
    obtain ⟨x, rfl⟩ := hS.relator r
    obtain ⟨z, rfl⟩ := hS.relator r'
    obtain ⟨l, hl⟩ := hS.connected (S.pt x) (S.pt z)
    exact ⟨_, (isPath_hop h (x := x) (y := bas hS (S.pt x)) (by simp)).append
      ((isPath_nimg h hS hl).append (isPath_hop h (x := bas hS (S.pt z)) (y := z) (by simp)))⟩
  · intro r p hp
    obtain ⟨x, rfl⟩ := hS.relator r
    obtain ⟨l, h1, h2⟩ := exists_nimg h hS hp x x rfl rfl
    have p1 := isPath_hop h (x := x) (y := bas hS (S.pt x)) (by simp)
    have h3 : Hty h.triCx (S.rel (bas hS (S.pt x))) (nimg hS l ++ hop (bas hS (S.pt x)) x)
        (hop (bas hS (S.pt x)) x) := (nimg_hom h hS (hS.simply _ _ h1)).append_right _
    have h4 := hop_trans h (x := x) (y := bas hS (S.pt x)) (z := x) (by simp) (by simp) []
    rw [hop_self, append_nil] at h4
    exact h2.trans ((p1.hty_append h3).trans h4)

include hS in
/-- Property A for the vertex set of the base of a `C(6)` relator system. -/
theorem C6.conclusion {M : ℕ} (hM : S.Bounded M) {G : SimpleGraph V}
    (hG : G.Connected) (hD : BoundedDegree G)
    (hadj : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ∃ d, S.src d = v ∧ S.tgt d = w) :
    CancellationConclusion G hG := by
  classical
  have hX := h.simplyConnected hS
  have hne : Nonempty V := hG.nonempty
  let W : SimpleGraph S.R := SimpleGraph.fromRel fun a b =>
    ∃ e, h.triCx.src e = a ∧ h.triCx.tgt e = b
  have hW : ∀ a b, W.Adj a b ↔ a ≠ b ∧ ∃ e, h.triCx.src e = a ∧ h.triCx.tgt e = b := fun a b => by
    rw [SimpleGraph.fromRel_adj]
    refine and_congr_right fun _ => ⟨?_, Or.inl⟩
    rintro (h1 | ⟨e, rfl, rfl⟩)
    · exact h1
    · exact ⟨h.triCx.rev e, h.triCx.src_rev e, h.triCx.tgt_rev e⟩
  have hW' : ∀ a b, W.Adj a b ↔ a ≠ b ∧ ∃ x y, S.rel x = a ∧ S.rel y = b ∧ S.pt x = S.pt y := by
    intro a b
    rw [hW]
    refine and_congr_right fun hab => ⟨?_, ?_⟩
    · rintro ⟨e, rfl, rfl⟩
      obtain ⟨x, y, n, e, rfl⟩ := exists_ed e
      exact ⟨x, y, rfl, rfl, e⟩
    · rintro ⟨x, y, rfl, rfl, e⟩
      exact ⟨ed x y (fun e => hab (by rw [e])) e, rfl, rfl⟩
  have hWc : W.Connected := by
    have : ∀ {a b l}, IsPath h.triCx a l b → W.Reachable a b := fun hl => by
      induction hl with
      | nil => exact .refl _
      | @cons w d l _ ih =>
        by_cases e : h.triCx.src d = h.triCx.tgt d
        · rw [e]; exact ih
        · exact (SimpleGraph.Adj.reachable ((hW _ _).2 ⟨e, d, rfl, rfl⟩)).trans ih
    have : W.Preconnected := fun a b => by
      obtain ⟨l, hl⟩ := hX.1 a b
      exact this hl
    have hn : Nonempty S.R := ⟨S.rel (bas hS hne.some)⟩
    exact ⟨this⟩
  have hWQ : IsBridgedLike W := h.triCx.isBridgedLike hX hWc hW
  have hWD : BoundedDegree W := by
    refine ⟨M * M, fun r => ?_⟩
    have f1 := Set.finite_of_encard_le_coe (hM.2 r)
    have f2 := fun v => Set.finite_of_encard_le_coe (hM.1 v)
    have hsub : W.neighborSet r ⊆ ((f1.toFinset.biUnion fun x => (f2 (S.pt x)).toFinset.image
        S.rel : Finset S.R) : Set S.R) := by
      intro b hb
      obtain ⟨-, x, y, h1, rfl, h3⟩ := (hW' _ _).1 hb
      simp only [Finset.coe_biUnion, Set.mem_iUnion]
      exact ⟨x, by simpa using h1, by simpa using ⟨y, h3.symm, rfl⟩⟩
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    have c1 : f1.toFinset.card ≤ M := by
      have := hM.2 r
      rw [f1.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this
    have c2 : ∀ v, (f2 v).toFinset.card ≤ M := fun v => by
      have := hM.1 v
      rw [(f2 v).encard_eq_coe_toFinset_card] at this
      exact_mod_cast this
    have := (Finset.card_biUnion_le_card_mul f1.toFinset
      (fun x => (f2 (S.pt x)).toFinset.image S.rel) M
      fun x _ => Finset.card_image_le.trans (c2 _)).trans (Nat.mul_le_mul_right _ c1)
    exact_mod_cast this
  have h1 : ∀ x y, S.pt x = S.pt y → W.dist (S.rel x) (S.rel y) ≤ 1 := fun x y e => by
    by_cases hr : S.rel x = S.rel y
    · rw [hr, SimpleGraph.dist_self]; exact zero_le_one
    · exact (SimpleGraph.dist_eq_one_iff_adj.2 ((hW' _ _).2 ⟨hr, x, y, rfl, rfl, e⟩)).le
  refine (hWQ.hasLabels hWc fun a => ?_).cancellationConclusion hG hWc hD hWD
    (fun v => S.rel (bas hS v)) (b := M) (fun v w hvw => ?_) fun v w => ?_
  · obtain ⟨n, hn⟩ := hWD
    exact Set.finite_of_encard_le_coe (hn a)
  · obtain ⟨-, d, rfl, rfl⟩ := (hadj v w).1 hvw
    have k := lft_spec hS d
    have e1 := h1 (bas hS (S.src d)) (lft hS d) (by rw [pt_bas, S.E_src k])
    have e2 := h1 (lft' hS d) (bas hS (S.tgt d)) (by rw [pt_bas, E_tgt k])
    rw [← S.E_rel k] at e2
    exact hWc.dist_triangle.trans (add_le_add e1 e2)
  · have h2 : ∀ {x y}, S.rel x = S.rel y → G.dist (S.pt x) (S.pt y) ≤ M := fun e =>
      dist_le hM hG (fun d hd => (hadj _ _).2 ⟨hd, d, rfl, rfl⟩) e
    have key : ∀ {a c} (p : W.Walk a c), ∀ x z, S.rel x = a → S.rel z = c →
        G.dist (S.pt x) (S.pt z) ≤ M * (p.length + 1) := by
      intro a c p
      induction p with
      | nil => rintro x z e1 e2; simpa using h2 (e1.trans e2.symm)
      | cons hab p ih =>
        rintro x z e1 e2
        obtain ⟨-, x1, y1, e3, e4, e5⟩ := (hW' _ _).1 hab
        have t1 := h2 (e1.trans e3.symm)
        have t2 := ih y1 z e4 e2
        have t3 := hG.dist_triangle (u := S.pt x) (v := S.pt x1) (w := S.pt z)
        rw [← e5] at t2
        rw [SimpleGraph.Walk.length_cons, Nat.mul_succ]
        omega
    obtain ⟨p, hp⟩ := hWc.exists_walk_length_eq_dist (S.rel (bas hS v)) (S.rel (bas hS w))
    have := key p _ _ rfl rfl
    rwa [pt_bas, pt_bas, hp] at this

end Simply

end RelSys

end PropA
