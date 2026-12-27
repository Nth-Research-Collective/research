import Reduce

/-!
# Relator systems

A relator system over a graph with oriented edges `D` is a disjoint union of graphs `P` ("positions")
with an immersion to the base. So a position reads an oriented edge in at most one way.
-/

open List

universe u

namespace PropA

/-- `x` reads the path `l` and arrives at `y`, for the reading relation `E` of single edges. -/
inductive RunE {P D : Type u} (E : P → D → P → Prop) : P → List D → P → Prop
  | nil (x) : RunE E x [] x
  | cons {x y z d l} : E x d y → RunE E y l z → RunE E x (d :: l) z

/-- A relator system. -/
structure RelSys (V D : Type u) where
  src : D → V
  tgt : D → V
  rev : D → D
  rev_rev : ∀ d, rev (rev d) = d
  src_rev : ∀ d, src (rev d) = tgt d
  /-- the positions -/
  P : Type u
  /-- the relators -/
  R : Type u
  pt : P → V
  rel : P → R
  /-- the position `x` reads the edge `d` and arrives at the position `y` -/
  E : P → D → P → Prop
  E_src : ∀ {x d y}, E x d y → src d = pt x
  E_rev : ∀ {x d y}, E x d y → E y (rev d) x
  E_fun : ∀ {x d y z}, E x d y → E x d z → y = z
  E_rel : ∀ {x d y}, E x d y → rel x = rel y
  conn : ∀ {x y}, rel x = rel y → ∃ l, RunE E x l y

namespace RelSys

variable {V D : Type u} (S : RelSys V D)

/-- `S.Run x l y`: the position `x` reads the path `l` and arrives at `y`. -/
abbrev Run : S.P → List D → S.P → Prop := RunE S.E

/-- The position `x` reads the path `l`. -/
def Reads (x : S.P) (l : List D) : Prop := ∃ y, S.Run x l y

/-- The pointed relators at `x` and at `y` are isomorphic over the base. -/
def Fold (x y : S.P) : Prop := ∀ m, S.Run x m x ↔ S.Run y m y

/-- Edge paths of the base. -/
inductive Path : V → List D → V → Prop
  | nil (v) : Path v [] v
  | cons {w d l} : Path (S.tgt d) l w → Path (S.src d) (d :: l) w

variable {S}

lemma tgt_rev (d : D) : S.tgt (S.rev d) = S.src d := by rw [← S.src_rev, S.rev_rev]

lemma E_tgt {x y : S.P} {d : D} (h : S.E x d y) : S.tgt d = S.pt y := by
  rw [← S.src_rev]; exact S.E_src (S.E_rev h)

@[simp] lemma run_nil {x y : S.P} : S.Run x [] y ↔ x = y :=
  ⟨by rintro (_ | _); rfl, by rintro rfl; exact .nil _⟩

lemma run_cons {x z : S.P} {d : D} {l : List D} :
    S.Run x (d :: l) z ↔ ∃ y, S.E x d y ∧ S.Run y l z :=
  ⟨by rintro (_ | ⟨h, h'⟩); exact ⟨_, h, h'⟩, fun ⟨_, h, h'⟩ => .cons h h'⟩

lemma run_append {x z : S.P} {l m : List D} :
    S.Run x (l ++ m) z ↔ ∃ y, S.Run x l y ∧ S.Run y m z := by
  induction l generalizing x with
  | nil => simp
  | cons d l ih =>
    rw [cons_append, run_cons]
    constructor
    · rintro ⟨y, h, h'⟩
      obtain ⟨w, h1, h2⟩ := ih.1 h'
      exact ⟨w, .cons h h1, h2⟩
    · rintro ⟨w, h1, h2⟩
      obtain ⟨y, h, h'⟩ := run_cons.1 h1
      exact ⟨y, h, ih.2 ⟨w, h', h2⟩⟩

lemma Run.append {x y z : S.P} {l m : List D} (h : S.Run x l y) (h' : S.Run y m z) :
    S.Run x (l ++ m) z := run_append.2 ⟨y, h, h'⟩

lemma run_single {x y : S.P} {d : D} : S.Run x [d] y ↔ S.E x d y := by simp [run_cons]

lemma Run.inv {x y : S.P} {l : List D} (h : S.Run x l y) : S.Run y (inv S.rev l) x := by
  induction h with
  | nil x => exact .nil x
  | cons h _ ih =>
    rw [inv_cons]
    exact ih.append (run_single.2 (S.E_rev h))

lemma run_inv {x y : S.P} {l : List D} : S.Run x (PropA.inv S.rev l) y ↔ S.Run y l x :=
  ⟨fun h => by have := h.inv; rwa [inv_inv S.rev_rev] at this, fun h => h.inv⟩

lemma Run.func {x y z : S.P} {l : List D} (h : S.Run x l y) (h' : S.Run x l z) : y = z := by
  induction h with
  | nil x => exact run_nil.1 h'
  | cons h _ ih =>
    obtain ⟨y, h1, h2⟩ := run_cons.1 h'
    obtain rfl := S.E_fun h h1
    exact ih h2

lemma Run.inj {x y z : S.P} {l : List D} (h : S.Run x l z) (h' : S.Run y l z) : x = y :=
  h.inv.func h'.inv

lemma Run.rel {x y : S.P} {l : List D} (h : S.Run x l y) : S.rel x = S.rel y := by
  induction h with
  | nil x => rfl
  | cons h _ ih => exact (S.E_rel h).trans ih

lemma Run.red {x y : S.P} {l : List D} (h : S.Run x l y) : S.Run x (red S.rev l) y := by
  induction h with
  | nil x => exact .nil x
  | cons h _ ih =>
    rename_i x y z d l _
    rw [red_cons]
    rcases push_eq_or (r := S.rev) d (PropA.red S.rev l) with h1 | ⟨h1, -⟩
    · rw [h1] at ih
      obtain ⟨w, h2, h3⟩ := run_cons.1 ih
      obtain rfl := S.E_fun (S.E_rev h) h2
      exact h3
    · rw [h1]; exact .cons h ih

lemma Run.path {x y : S.P} {l : List D} (h : S.Run x l y) : S.Path (S.pt x) l (S.pt y) := by
  induction h with
  | nil x => exact .nil _
  | cons h _ ih =>
    rw [← S.E_src h]
    rw [← S.E_tgt h] at ih
    exact .cons ih

lemma Path.append {v w z : V} {l m : List D} (h : S.Path v l w) (h' : S.Path w m z) :
    S.Path v (l ++ m) z := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

lemma Fold.symm {x y : S.P} (h : S.Fold x y) : S.Fold y x := fun m => (h m).symm

lemma Fold.reads {x y : S.P} (h : S.Fold x y) {l : List D} (hl : S.Reads x l) : S.Reads y l := by
  obtain ⟨z, hz⟩ := hl
  obtain ⟨w, h1, -⟩ := run_append.1 ((h _).1 (hz.append hz.inv))
  exact ⟨w, h1⟩

/-- If two paths have the same end from `x`, then they have the same end from `y`. -/
lemma Fold.run {x y z w : S.P} (h : S.Fold x y) {l m : List D} (h1 : S.Run x l z)
    (h2 : S.Run x m z) (h3 : S.Run y l w) : S.Run y m w := by
  obtain ⟨w', h4, h5⟩ := run_append.1 ((h _).1 (h1.append h2.inv))
  obtain rfl := h4.func h3
  exact run_inv.1 h5

variable (S)

/-- The local small cancellation conditions `C(4)` and `T(4)` for relator systems. -/
structure C4T4 : Prop where
  /-- a closed path in a relator that is a product of three pieces is trivial, or one of the
  pieces belongs to a copy of the same relator -/
  three : ∀ {x₀ x₁ x₂ z₀ z₁ z₂ a b c}, S.Run x₀ a x₁ → S.Run x₁ b x₂ → S.Run x₂ c x₀ →
    z₀ ≠ x₀ → z₁ ≠ x₁ → z₂ ≠ x₂ → S.Reads z₀ a → S.Reads z₁ b → S.Reads z₂ c →
    red S.rev (a ++ (b ++ c)) = [] ∨ S.Fold x₀ z₀ ∨ S.Fold x₁ z₁ ∨ S.Fold x₂ z₂
  /-- three relators do not fit around a vertex, except if two of them are copies -/
  vertex : ∀ {x₀ x₁ x₂ g₀ g₁ g₂}, x₀ ≠ x₁ → x₁ ≠ x₂ → x₂ ≠ x₀ → g₀ ≠ g₁ → g₁ ≠ g₂ → g₂ ≠ g₀ →
    S.Reads x₀ [g₀] → S.Reads x₁ [g₀] → S.Reads x₁ [g₁] → S.Reads x₂ [g₁] → S.Reads x₂ [g₂] →
    S.Reads x₀ [g₂] → S.Fold x₀ x₁ ∨ S.Fold x₁ x₂ ∨ S.Fold x₂ x₀

/-- The condition that the nerve of a `C(6)` complex needs: a closed path in a relator that is a
product of five pieces is trivial. -/
def C6 : Prop := ∀ {x₀ x₁ x₂ x₃ x₄ z₀ z₁ z₂ z₃ z₄ a b c d e}, S.Run x₀ a x₁ → S.Run x₁ b x₂ →
  S.Run x₂ c x₃ → S.Run x₃ d x₄ → S.Run x₄ e x₀ → z₀ ≠ x₀ → z₁ ≠ x₁ → z₂ ≠ x₂ → z₃ ≠ x₃ →
  z₄ ≠ x₄ → S.Reads z₀ a → S.Reads z₁ b → S.Reads z₂ c → S.Reads z₃ d → S.Reads z₄ e →
  red S.rev (a ++ (b ++ (c ++ (d ++ e)))) = []

/-- Homotopy of edge paths in the complex that has a cone on each relator. -/
inductive Hom : V → List D → List D → Prop
  | refl (v l) : Hom v l l
  | symm {v l l'} : Hom v l l' → Hom v l' l
  | trans {v l l' l''} : Hom v l l' → Hom v l' l'' → Hom v l l''
  | cons {d l l'} : Hom (S.tgt d) l l' → Hom (S.src d) (d :: l) (d :: l')
  | back (d l) : Hom (S.src d) (d :: S.rev d :: l) l
  | loop {x l} (m) : S.Run x l x → Hom (S.pt x) (l ++ m) m

/-- Each edge and each vertex is in a relator, no relator is empty, and the cone complex is simply
connected. -/
structure Good : Prop where
  edge : ∀ d, ∃ x y, S.E x d y
  vertex : ∀ v, ∃ x, S.pt x = v
  relator : ∀ r, ∃ x, S.rel x = r
  connected : ∀ v w, ∃ l, S.Path v l w
  simply : ∀ v l, S.Path v l v → S.Hom v l []

variable {S}

lemma Path.hom_append {v w : V} {l m m' : List D} (h : S.Path v l w) (h' : S.Hom w m m') :
    S.Hom v (l ++ m) (l ++ m') := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

lemma Hom.append_right {v : V} {l l' : List D} (h : S.Hom v l l') (m : List D) :
    S.Hom v (l ++ m) (l' ++ m) := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons _ ih => exact .cons ih
  | back d l => exact .back d _
  | loop m' h => rw [append_assoc]; exact .loop _ h

lemma Path.hom_red {v w : V} {l : List D} (h : S.Path v l w) : S.Hom v l (red S.rev l) := by
  induction h with
  | nil => exact .refl _ _
  | @cons w d l _ ih =>
    refine (Hom.cons ih).trans ?_
    rw [red_cons]
    rcases push_eq_or (r := S.rev) d (red S.rev l) with h1 | ⟨h1, -⟩
    · have := Hom.back (S := S) d (push S.rev d (red S.rev l))
      rwa [← h1] at this
    · rw [h1]; exact .refl _ _

/-- Two paths with the same ends in one relator are homotopic. -/
lemma Run.hom {x y : S.P} {l l' : List D} (h : S.Run x l y) (h' : S.Run x l' y) (m : List D) :
    S.Hom (S.pt x) (l ++ m) (l' ++ m) := by
  have h1 : S.Hom (S.pt x) ((l ++ PropA.inv S.rev l') ++ (l' ++ m)) (l' ++ m) :=
    .loop _ (h.append h'.inv)
  have h2 : S.Hom (S.pt y) ((PropA.inv S.rev l' ++ l') ++ m) m := .loop _ (h'.inv.append h')
  rw [append_assoc] at h2
  rw [append_assoc] at h1
  exact (h.path.hom_append h2).symm.trans h1

end RelSys

end PropA
