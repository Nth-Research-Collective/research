import Mathlib.Data.List.Chain
import Mathlib.Tactic.Tauto

/-!
# Free reduction of edge paths

`D` is a type of oriented edges with the reversal `r`. `red r l` removes all backtracks of `l`.
-/

open List

namespace PropA

variable {D : Type*} (r : D → D)

/-- There is no backtrack. -/
def IsRed (l : List D) : Prop := l.IsChain fun d e => e ≠ r d

/-- The reversed path. -/
def inv (l : List D) : List D := (l.map r).reverse

open scoped Classical in
/-- Put an edge before a path and cancel. -/
noncomputable def push (d : D) : List D → List D
  | [] => [d]
  | e :: l => if e = r d then l else d :: e :: l

/-- Free reduction. -/
noncomputable def red (l : List D) : List D := l.foldr (push r) []

variable {r}

@[simp] lemma inv_nil : inv r [] = [] := rfl
@[simp] lemma inv_cons (d : D) (l : List D) : inv r (d :: l) = inv r l ++ [r d] := by simp [inv]
@[simp] lemma inv_append (l m : List D) : inv r (l ++ m) = inv r m ++ inv r l := by simp [inv]
lemma inv_eq_nil {l : List D} : inv r l = [] ↔ l = [] := by simp [inv]

lemma red_cons (d : D) (l : List D) : red r (d :: l) = push r d (red r l) := rfl

lemma isRed_append {l m : List D} : IsRed r (l ++ m) ↔
    IsRed r l ∧ IsRed r m ∧ ∀ x ∈ l.getLast?, ∀ y ∈ m.head?, y ≠ r x := isChain_append

lemma push_eq_or (d : D) (l : List D) :
    (l = r d :: push r d l) ∨ (push r d l = d :: l ∧ ∀ e ∈ l.head?, e ≠ r d) := by
  cases l with
  | nil => exact Or.inr ⟨rfl, by simp⟩
  | cons e l =>
    by_cases h : e = r d
    · left; simp [push, h]
    · right; simp [push, h]

lemma IsRed.push {l : List D} (h : IsRed r l) (d : D) : IsRed r (push r d l) := by
  rcases push_eq_or (r := r) d l with h1 | ⟨h1, h2⟩
  · rw [h1] at h; exact h.tail
  · rw [h1]
    exact isChain_cons.2 ⟨h2, h⟩

lemma isRed_red (l : List D) : IsRed r (red r l) := by
  induction l with
  | nil => exact .nil
  | cons d l ih => exact ih.push d

lemma red_of_isRed {l : List D} (h : IsRed r l) : red r l = l := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [red_cons, ih h.tail]
    rcases push_eq_or (r := r) d l with h1 | ⟨h1, -⟩
    · rw [h1] at h
      exact absurd rfl (isChain_cons_cons.1 h).1
    · exact h1

lemma red_red (l : List D) : red r (red r l) = red r l := red_of_isRed (isRed_red l)

lemma red_sublist (l : List D) : red r l <+ l := by
  induction l with
  | nil => exact .slnil
  | cons d l ih =>
    rw [red_cons]
    rcases push_eq_or (r := r) d (red r l) with h1 | ⟨h1, -⟩
    · have h2 : push r d (red r l) <+ red r l := by
        conv_rhs => rw [h1]
        exact sublist_cons_self _ _
      exact (h2.trans ih).trans (sublist_cons_self _ _)
    · rw [h1]; exact ih.cons_cons d

section Inv

variable (hr : ∀ d, r (r d) = d)
include hr

lemma push_push {l : List D} (h : IsRed r l) (d : D) : push r (r d) (push r d l) = l := by
  rcases push_eq_or (r := r) d l with h1 | ⟨h1, -⟩
  · rcases push_eq_or (r := r) (r d) (push r d l) with h2 | ⟨h2, -⟩
    · rw [h1, h2, hr] at h
      exact absurd (hr d).symm (isChain_cons_cons.1 h).1
    · rw [h2]; exact h1.symm
  · rw [h1]
    simp [push, hr]

lemma push_push' {l : List D} (h : IsRed r l) (d : D) : push r d (push r (r d) l) = l := by
  have := push_push hr h (r d)
  rwa [hr] at this

/-- Reduction of a product through the reduction of the first factor. -/
lemma foldr_red (l : List D) {s : List D} (hs : IsRed r s) :
    l.foldr (push r) s = (red r l).foldr (push r) s := by
  have hf : ∀ l : List D, IsRed r (l.foldr (push r) s) := fun l => by
    induction l with
    | nil => exact hs
    | cons d l ih => exact ih.push d
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [red_cons, foldr_cons, ih]
    rcases push_eq_or (r := r) d (red r l) with h1 | ⟨h1, -⟩
    · conv_lhs => rw [h1]
      rw [foldr_cons]
      exact push_push' hr (hf _) d
    · rw [h1]; rfl

lemma red_append (l m : List D) : red r (l ++ m) = red r (red r l ++ red r m) := by
  have h : ∀ l m : List D, red r (l ++ m) = l.foldr (push r) (red r m) := fun l m => foldr_append
  rw [h, h, red_red, foldr_red hr l (isRed_red m)]

lemma red_append_congr {l l' m m' : List D} (h : red r l = red r l') (h' : red r m = red r m') :
    red r (l ++ m) = red r (l' ++ m') := by rw [red_append hr, h, h', ← red_append hr]

lemma red_append_inv (l : List D) : red r (l ++ inv r l) = [] := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    rw [inv_cons, cons_append, ← append_assoc]
    have h1 : red r ((l ++ inv r l) ++ [r d]) = [r d] := by
      rw [red_append hr, ih]; rfl
    rw [red_cons, h1]
    simp [push]

lemma inv_inv (l : List D) : inv r (inv r l) = l := by
  induction l with
  | nil => rfl
  | cons d l ih => simp [ih, hr]

lemma red_inv_append (l : List D) : red r (inv r l ++ l) = [] := by
  have := red_append_inv hr (inv r l)
  rwa [inv_inv hr] at this

lemma IsRed.inv {l : List D} (h : IsRed r l) : IsRed r (inv r l) := by
  rw [IsRed, PropA.inv, isChain_reverse, isChain_map]
  exact h.imp fun a b hab e => hab (by rw [e, hr])

omit hr in
/-- The cancellation in the product of two reduced paths. -/
lemma exists_split {a b : List D} (ha : IsRed r a) (hb : IsRed r b) :
    ∃ a' s b', a = a' ++ s ∧ b = PropA.inv r s ++ b' ∧ IsRed r (a' ++ b') := by
  induction a using List.reverseRecOn generalizing b with
  | nil => exact ⟨[], [], b, rfl, rfl, hb⟩
  | append_singleton a d ih =>
    cases b with
    | nil => exact ⟨a ++ [d], [], [], by simp, rfl, by simpa using ha⟩
    | cons e b =>
      by_cases he : e = r d
      · obtain ⟨a', s, b', h1, h2, h3⟩ := ih (isRed_append.1 ha).1 hb.tail
        exact ⟨a', s ++ [d], b', by rw [h1]; simp, by
          rw [show b = _ from h2, he]; simp, h3⟩
      · exact ⟨a ++ [d], [], e :: b, by simp, rfl, isRed_append.2 ⟨ha, hb, by simpa using he⟩⟩

lemma red_cancel (a s b : List D) : red r ((a ++ s) ++ (PropA.inv r s ++ b)) = red r (a ++ b) := by
  have h : (a ++ s) ++ (PropA.inv r s ++ b) = a ++ ((s ++ PropA.inv r s) ++ b) := by simp
  rw [h]
  refine red_append_congr hr rfl ?_
  rw [red_append hr, red_append_inv hr, nil_append, red_red]

lemma eq_inv_of_red_eq_nil {a b : List D} (ha : IsRed r a) (hb : IsRed r b)
    (h : red r (a ++ b) = []) : b = PropA.inv r a := by
  obtain ⟨a', s, b', rfl, rfl, h3⟩ := exists_split ha hb
  rw [red_cancel hr, red_of_isRed h3, append_eq_nil_iff] at h
  simp [h.1, h.2]

lemma red_eq_of_red_append_inv {a b : List D} (h : red r (a ++ PropA.inv r b) = []) :
    red r a = red r b := by
  have h1 : red r ((a ++ PropA.inv r b) ++ b) = red r b := by
    rw [red_append hr, h, nil_append, red_red]
  rw [append_assoc, red_append hr, red_inv_append hr, append_nil, red_red] at h1
  exact h1

lemma red_inv (l : List D) : red r (PropA.inv r l) = PropA.inv r (red r l) := by
  refine eq_inv_of_red_eq_nil hr (isRed_red l) (isRed_red _) ?_
  rw [← red_append hr, red_append_inv hr]

/-- The cancellation scheme of a closed triangle of reduced paths: a tripod. -/
lemma exists_tripod {a b c : List D} (ha : IsRed r a) (hb : IsRed r b) (hc : IsRed r c)
    (h : red r (a ++ (b ++ c)) = []) : ∃ a' s b', a = a' ++ s ∧ b = PropA.inv r s ++ b' ∧
      c = PropA.inv r b' ++ PropA.inv r a' := by
  obtain ⟨a', s, b', rfl, rfl, h3⟩ := exists_split ha hb
  refine ⟨a', s, b', rfl, rfl, ?_⟩
  rw [← append_assoc, red_append hr, red_cancel hr, ← red_append hr] at h
  rw [eq_inv_of_red_eq_nil hr h3 hc h, inv_append]

end Inv

/-- A reduced path that is not cyclically reduced ends with the reverse of its first edge. -/
lemma exists_strip (hr : ∀ d, r (r d) = d) (hn : ∀ d, r d ≠ d) {d : D} {l : List D}
    (h : IsRed r (d :: l)) (hc : ¬ IsRed r ((d :: l) ++ [d])) : ∃ m, l = m ++ [r d] := by
  rcases eq_nil_or_concat' l with rfl | ⟨m, e, rfl⟩
  · exact absurd (isRed_append.2 ⟨h, isChain_singleton _, fun a ha b hb => by
      simp only [getLast?_singleton, Option.mem_def, Option.some.injEq, head?_cons] at ha hb
      subst ha hb; exact (hn d).symm⟩) hc
  · refine ⟨m, ?_⟩
    by_contra hne
    refine hc (isRed_append.2 ⟨h, isChain_singleton _, fun a ha b hb => ?_⟩)
    rw [← cons_append, getLast?_append] at ha
    simp only [getLast?_singleton, Option.some_or, Option.mem_def, Option.some.injEq,
      head?_cons] at ha hb
    subst ha hb
    intro h1
    exact hne (by rw [h1, hr])

/-- The common beginning of two lists. -/
lemma exists_common_prefix (a b : List D) : ∃ m a' b', a = m ++ a' ∧ b = m ++ b' ∧
    (a' = [] ∨ b' = [] ∨ ∃ d e a'' b'', a' = d :: a'' ∧ b' = e :: b'' ∧ d ≠ e) := by
  classical
  induction a generalizing b with
  | nil => exact ⟨[], [], b, rfl, rfl, Or.inl rfl⟩
  | cons d a ih =>
    cases b with
    | nil => exact ⟨[], d :: a, [], rfl, rfl, Or.inr (Or.inl rfl)⟩
    | cons e b =>
      by_cases h : d = e
      · subst h
        obtain ⟨m, a', b', rfl, rfl, h⟩ := ih b
        exact ⟨d :: m, a', b', rfl, rfl, h⟩
      · exact ⟨[], d :: a, e :: b, rfl, rfl, Or.inr (Or.inr ⟨d, e, a, b, rfl, rfl, h⟩)⟩

end PropA
