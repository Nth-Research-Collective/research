import RelSys
import DevSq

/-!
# The square complex of a `C(4)`-`T(4)` relator system

Its vertices are the vertices of the base and the relators. Its edges are the positions. Two
relators and two vertices bound a square if the relators have a common path between the vertices.
-/

open List

universe u

namespace PropA

namespace RelSys

variable {V D : Type u} {S : RelSys V D}

/-- The positions `x`, `x'` in one relator and `y`, `y'` in another one have a common path. -/
def Sq (S : RelSys V D) (x x' y y' : S.P) : Prop :=
  x ≠ y ∧ x ≠ x' ∧ y ≠ y' ∧ ∃ l, S.Run x l x' ∧ S.Run y l y'

lemma Sq.swap {x x' y y' : S.P} (h : S.Sq x x' y y') : S.Sq y y' x x' :=
  let ⟨h1, h2, h3, l, h4, h5⟩ := h; ⟨h1.symm, h3, h2, l, h5, h4⟩

lemma Sq.ne' {x x' y y' : S.P} (h : S.Sq x x' y y') : x' ≠ y' := by
  obtain ⟨h1, -, -, l, h4, h5⟩ := h
  rintro rfl
  exact h1 (h4.inj h5)

lemma Sq.flip {x x' y y' : S.P} (h : S.Sq x x' y y') : S.Sq x' x y' y :=
  ⟨h.ne', h.2.1.symm, h.2.2.1.symm, let ⟨_, h4, h5⟩ := h.2.2.2; ⟨_, h4.inv, h5.inv⟩⟩

lemma Sq.pt_eq {x x' y y' : S.P} (h : S.Sq x x' y y') : S.pt x = S.pt y := by
  obtain ⟨-, h2, -, l, h4, h5⟩ := h
  cases l with
  | nil => exact absurd (run_nil.1 h4) h2
  | cons d l =>
    obtain ⟨_, k, -⟩ := run_cons.1 h4
    obtain ⟨_, k', -⟩ := run_cons.1 h5
    exact (S.E_src k).symm.trans (S.E_src k')

lemma reads_nil (x : S.P) : S.Reads x [] := ⟨x, .nil x⟩

section C

variable (h : S.C4T4)
include h

/-- Two paths `l`, `m` in one relator with the same ends, such that `l` is a piece through `y`
and `m` is a piece through `z'`: one of the two paths is a piece through `y` and `z'`. -/
lemma C4T4.common {x x' y y' z z' : S.P} {l m : List D} (h1 : S.Run x l x') (h2 : S.Run y l y')
    (h3 : S.Run x m x') (h4 : S.Run z m z') (hy : y ≠ x) (hz : z' ≠ x') :
    ∃ q, S.Run y q y' ∧ S.Run z q z' := by
  rcases h.three h1 h3.inv (.nil x) hy hz hy ⟨_, h2⟩ ⟨_, h4.inv⟩ (reads_nil y) with e | e | e | e
  · rw [append_nil] at e
    have := red_eq_of_red_append_inv S.rev_rev e
    refine ⟨_, h2.red, ?_⟩
    rw [this]; exact h4.red
  · exact ⟨m, e.run h1 h3 h2, h4⟩
  · exact ⟨l, h2, run_inv.1 (e.run h3.inv h1.inv h4.inv)⟩
  · exact ⟨m, e.run h1 h3 h2, h4⟩

/-- Two paths with the same end from `x` have the same end from each other position. -/
lemma C4T4.uniq {x x' y y' y'' : S.P} {l m : List D} (hy : y ≠ x) (h1 : S.Run x l x')
    (h2 : S.Run x m x') (h3 : S.Run y l y') (h4 : S.Run y m y'') : y' = y'' := by
  have hz : y'' ≠ x' := by rintro rfl; exact hy (h4.inj h2)
  rcases h.three h1 h2.inv (.nil x) hy hz hy ⟨_, h3⟩ ⟨_, h4.inv⟩ (reads_nil y) with e | e | e | e
  · rw [append_nil] at e
    have h5 := h4.red
    rw [← red_eq_of_red_append_inv S.rev_rev e] at h5
    exact h3.red.func h5
  · exact (e.run h1 h2 h3).func h4
  · exact h3.func (run_inv.1 (e.run h2.inv h1.inv h4.inv))
  · exact (e.run h1 h2 h3).func h4

/-- Two pieces at a corner that begin with the same edge. -/
lemma C4T4.pivot {x₀ x₁ x₂ : S.P} {g : D} {a b : List D} (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h20 : x₂ ≠ x₀)
    (ha : IsRed S.rev (g :: a)) (hb : IsRed S.rev (g :: b)) (a0 : S.Reads x₀ (g :: a))
    (a1 : S.Reads x₁ (g :: a)) (b1 : S.Reads x₁ (g :: b)) (b2 : S.Reads x₂ (g :: b)) :
    S.Reads x₀ (g :: b) ∨ S.Reads x₂ (g :: a) := by
  obtain ⟨m, a', b', rfl, rfl, hd⟩ := exists_common_prefix a b
  obtain ⟨y0, a0⟩ := a0; obtain ⟨y1, a1⟩ := a1
  obtain ⟨z1, b1⟩ := b1; obtain ⟨z2, b2⟩ := b2
  rw [← cons_append] at *
  obtain ⟨s0, k0, a0⟩ := run_append.1 a0
  obtain ⟨s1, k1, a1⟩ := run_append.1 a1
  obtain ⟨s1', k1', b1⟩ := run_append.1 b1
  obtain ⟨s2, k2, b2⟩ := run_append.1 b2
  obtain rfl := k1.func k1'
  rcases hd with rfl | rfl | ⟨d, e, a'', b'', rfl, rfl, hde⟩
  · exact Or.inr ⟨s2, by simpa using k2⟩
  · exact Or.inl ⟨s0, by simpa using k0⟩
  · obtain ⟨n, c, hc⟩ : ∃ n c, g :: m = n ++ [c] := ⟨_, _, (dropLast_append_getLast (by simp)).symm⟩
    have hr : ∀ {x s : S.P}, S.Run x (g :: m) s → S.Reads s [S.rev c] := fun h => by
      rw [hc] at h
      obtain ⟨w, -, h⟩ := run_append.1 h
      exact ⟨w, run_single.2 (S.E_rev (run_single.1 h))⟩
    have hf : ∀ {s y : S.P} {i l}, S.Run s (i :: l) y → S.Reads s [i] := fun h => by
      obtain ⟨w, h, -⟩ := run_cons.1 h
      exact ⟨w, run_single.2 h⟩
    rw [hc] at ha hb
    have e1 : d ≠ S.rev c := (isRed_append.1 ha).2.2 c (by simp) d (by simp)
    have e2 : e ≠ S.rev c := (isRed_append.1 hb).2.2 c (by simp) e (by simp)
    have n01 : s0 ≠ s1 := by rintro rfl; exact h01 (k0.inj k1)
    have n12 : s1 ≠ s2 := by rintro rfl; exact h12 (k1.inj k2)
    have n20 : s2 ≠ s0 := by rintro rfl; exact h20 (k2.inj k0)
    rcases h.vertex n01 n12 n20 hde e2 e1.symm (hf a0) (hf a1) (hf b1) (hf b2) (hr k2) (hr k0)
      with f | f | f
    · obtain ⟨w, hw⟩ := f.symm.reads ⟨_, b1⟩
      exact Or.inl ⟨w, k0.append hw⟩
    · obtain ⟨w, hw⟩ := f.reads ⟨_, a1⟩
      exact Or.inr ⟨w, k2.append hw⟩
    · obtain ⟨w, hw⟩ := f.reads ⟨_, b2⟩
      exact Or.inl ⟨w, k0.append hw⟩

/-- Three relators around a vertex: one of them contains the opposite piece. -/
lemma C4T4.around {x₀ x₁ x₂ : S.P} {a b c : List D} (h01 : x₀ ≠ x₁) (h12 : x₁ ≠ x₂) (h20 : x₂ ≠ x₀)
    (ha : IsRed S.rev a) (hb : IsRed S.rev b) (hc : IsRed S.rev c)
    (a0 : S.Reads x₀ a) (a1 : S.Reads x₁ a) (b1 : S.Reads x₁ b) (b2 : S.Reads x₂ b)
    (c2 : S.Reads x₂ c) (c0 : S.Reads x₀ c) : S.Reads x₀ b ∨ S.Reads x₁ c ∨ S.Reads x₂ a := by
  rcases a with - | ⟨g₀, a⟩
  · exact Or.inr (Or.inr (reads_nil _))
  rcases b with - | ⟨g₁, b⟩
  · exact Or.inl (reads_nil _)
  rcases c with - | ⟨g₂, c⟩
  · exact Or.inr (Or.inl (reads_nil _))
  by_cases e1 : g₀ = g₁
  · subst e1
    have := h.pivot h01 h12 h20 ha hb a0 a1 b1 b2
    tauto
  by_cases e2 : g₁ = g₂
  · subst e2
    have := h.pivot h12 h20 h01 hb hc b1 b2 c2 c0
    tauto
  by_cases e3 : g₂ = g₀
  · subst e3
    have := h.pivot h20 h01 h12 hc ha c2 c0 a0 a1
    tauto
  have hf : ∀ {s : S.P} {i l}, S.Reads s (i :: l) → S.Reads s [i] := fun ⟨_, h⟩ => by
    obtain ⟨w, h, -⟩ := run_cons.1 h
    exact ⟨w, run_single.2 h⟩
  rcases h.vertex h01 h12 h20 e1 e2 e3 (hf a0) (hf a1) (hf b1) (hf b2) (hf c2) (hf c0) with f | f | f
  · exact Or.inl (f.symm.reads b1)
  · exact Or.inr (Or.inr (f.reads a1))
  · exact Or.inl (f.reads b2)

/-- Three relators around a relator: one of them contains the opposite vertex. The position `w` is
at this vertex. -/
lemma C4T4.inside {x₀ x₁ x₂ ya ya' yb yb' yc yc' : S.P} {a b c : List D}
    (ha : IsRed S.rev a) (hb : IsRed S.rev b) (hc : IsRed S.rev c)
    (a0 : S.Run x₀ a x₁) (b0 : S.Run x₁ b x₂) (c0 : S.Run x₂ c x₀) (a1 : S.Run ya a ya')
    (b1 : S.Run yb b yb') (c1 : S.Run yc c yc') (na : ya ≠ x₀) (nb : yb ≠ x₁) (nc : yc ≠ x₂)
    (h0 : ya ≠ yc') (h1 : yb ≠ ya') (h2 : yc ≠ yb') :
    (∃ w, S.Run yb (inv S.rev a) w ∧ S.Run yb' c w) ∨
    (∃ w, S.Run yc (inv S.rev b) w ∧ S.Run yc' a w) ∨
    ∃ w, S.Run ya (inv S.rev c) w ∧ S.Run ya' b w := by
  rcases h.three a0 b0 c0 na nb nc ⟨_, a1⟩ ⟨_, b1⟩ ⟨_, c1⟩ with e | f | f | f
  · obtain ⟨a', s, b', rfl, rfl, rfl⟩ := exists_tripod S.rev_rev ha hb hc e
    obtain ⟨A, a3, a4⟩ := run_append.1 a1
    obtain ⟨B, b3, b4⟩ := run_append.1 b1
    obtain ⟨C, c3, c4⟩ := run_append.1 c1
    clear a1 b1 c1
    -- each of the three claims follows from one reading at the centre of the tripod
    have r1 : S.Reads B (inv S.rev a') → ∃ w, S.Run yb (inv S.rev (a' ++ s)) w ∧
        S.Run yb' (inv S.rev b' ++ inv S.rev a') w := fun ⟨w, hw⟩ =>
      ⟨w, by rw [inv_append]; exact b3.append hw, b4.inv.append hw⟩
    have r2 : S.Reads C s → ∃ w, S.Run yc (inv S.rev (inv S.rev s ++ b')) w ∧
        S.Run yc' (a' ++ s) w := fun ⟨w, hw⟩ =>
      ⟨w, by rw [inv_append, inv_inv S.rev_rev]; exact c3.append hw, (run_inv.1 c4).append hw⟩
    have r3 : S.Reads A b' → ∃ w, S.Run ya (inv S.rev (inv S.rev b' ++ inv S.rev a')) w ∧
        S.Run ya' (inv S.rev s ++ b') w := fun ⟨w, hw⟩ =>
      ⟨w, by rw [inv_append, inv_inv S.rev_rev, inv_inv S.rev_rev]; exact a3.append hw,
        a4.inv.append hw⟩
    rcases eq_nil_or_concat' a' with rfl | ⟨a'', d, rfl⟩
    · exact Or.inl (r1 (reads_nil _))
    rcases s with - | ⟨s₀, s⟩
    · exact Or.inr (Or.inl (r2 (reads_nil _)))
    rcases b' with - | ⟨b₀, b'⟩
    · exact Or.inr (Or.inr (r3 (reads_nil _)))
    have hf : ∀ {s y : S.P} {i l}, S.Run s (i :: l) y → S.Reads s [i] := fun h => by
      obtain ⟨w, h, -⟩ := run_cons.1 h
      exact ⟨w, run_single.2 h⟩
    have e1 : s₀ ≠ b₀ := by
      have := (isRed_append.1 hb).2.2 (S.rev s₀) (by simp) b₀ (by simp)
      rw [S.rev_rev] at this; exact this.symm
    have e2 : b₀ ≠ S.rev d := by
      have := (isRed_append.1 hc).2.2 (S.rev b₀) (by simp) (S.rev d) (by simp)
      rw [S.rev_rev] at this; exact this.symm
    have e3 : S.rev d ≠ s₀ := ((isRed_append.1 ha).2.2 d (by simp) s₀ (by simp)).symm
    have nAB : A ≠ B := by rintro rfl; exact h1 ((run_inv.1 b3).func a4)
    have nBC : B ≠ C := by rintro rfl; exact h2 ((run_inv.1 c3).func b4)
    have nCA : C ≠ A := by rintro rfl; exact h0 (a3.inv.func c4)
    have hB := b3.inv; have hC := c3.inv; have hA := a3.inv
    rw [inv_inv S.rev_rev] at hB hC
    rw [inv_append, inv_cons, inv_nil, nil_append, singleton_append] at hA c4
    rcases h.vertex nAB nBC nCA e1 e2 e3 (hf a4) (hf hB) (hf b4) (hf hC) (hf c4) (hf hA)
      with f | f | f
    · refine Or.inl (r1 (f.reads ?_))
      rw [inv_append, inv_cons, inv_nil, nil_append, singleton_append]; exact ⟨_, hA⟩
    · exact Or.inr (Or.inl (r2 (f.reads ⟨_, hB⟩)))
    · exact Or.inr (Or.inr (r3 (f.reads ⟨_, hC⟩)))
  · have := (f _).1 (a0.append (b0.append c0))
    obtain ⟨w, k1, k2⟩ := run_append.1 this
    obtain rfl := k1.func a1
    obtain ⟨z, k3, k4⟩ := run_append.1 k2
    exact Or.inr (Or.inr ⟨z, k4.inv, k3⟩)
  · have := (f _).1 (b0.append (c0.append a0))
    obtain ⟨w, k1, k2⟩ := run_append.1 this
    obtain rfl := k1.func b1
    obtain ⟨z, k3, k4⟩ := run_append.1 k2
    exact Or.inl ⟨z, k4.inv, k3⟩
  · have := (f _).1 (c0.append (a0.append b0))
    obtain ⟨w, k1, k2⟩ := run_append.1 this
    obtain rfl := k1.func c1
    obtain ⟨z, k3, k4⟩ := run_append.1 k2
    exact Or.inr (Or.inl ⟨z, k4.inv, k3⟩)

end C

/-! ### The square complex -/

/-- The squares. A position with `true` is the edge from the vertex to the relator. -/
inductive Quad (S : RelSys V D) : S.P × Bool → S.P × Bool → S.P × Bool → S.P × Bool → Prop
  | v {x x' y y'} : S.Sq x x' y y' → Quad S (x, true) (x', false) (y, true) (y', false)
  | r {x x' y y'} : S.Sq x x' y y' → Quad S (x, false) (y, true) (x', false) (y', true)

lemma quad_v {x x' y y' : S.P} :
    S.Quad (x, true) (x', false) (y, true) (y', false) ↔ S.Sq x x' y y' :=
  ⟨by rintro ⟨h⟩; exact h, .v⟩

lemma quad_r {x x' y y' : S.P} :
    S.Quad (x, false) (y, true) (x', false) (y', true) ↔ S.Sq x x' y y' :=
  ⟨by rintro (_ | ⟨h⟩); exact h, .r⟩

section C

variable (h : S.C4T4)
include h

lemma C4T4.sq_uniq {x x' y y' y'' : S.P} (h1 : S.Sq x x' y y') (h2 : S.Sq x x' y y'') :
    y' = y'' := by
  obtain ⟨n1, -, -, l, k1, k2⟩ := h1
  obtain ⟨-, -, -, m, k3, k4⟩ := h2
  exact h.uniq n1.symm k1 k3 k2 k4

lemma C4T4.rep2_v {x x' y y' z z' : S.P} (h1 : S.Sq x x' y y') (h2 : S.Sq x x' z z') :
    (y = z ∧ y' = z') ∨ S.Sq y y' z z' := by
  have hz := h2.ne'
  obtain ⟨n1, -, n2, l, k1, k2⟩ := h1
  obtain ⟨-, -, n3, m, k3, k4⟩ := h2
  obtain ⟨q, q1, q2⟩ := h.common k1 k2 k3 k4 n1.symm hz.symm
  by_cases e : y = z
  · subst e; exact Or.inl ⟨rfl, q1.func q2⟩
  · exact Or.inr ⟨e, n2, n3, q, q1, q2⟩

lemma C4T4.rep2_r {x y a b c d : S.P} (h1 : S.Sq x a y b) (h2 : S.Sq x c y d) :
    (a = c ∧ b = d) ∨ S.Sq a c b d := by
  have hn := h1.ne'
  by_cases e : a = c
  · subst e; exact Or.inl ⟨rfl, h.sq_uniq h1 h2⟩
  · refine Or.inr ⟨hn, e, ?_, ?_⟩
    · rintro rfl
      exact e (h.sq_uniq h1.swap h2.swap)
    · obtain ⟨-, -, -, l, k1, k2⟩ := h1
      obtain ⟨-, -, -, m, k3, k4⟩ := h2
      exact ⟨_, k1.inv.append k3, k2.inv.append k4⟩

omit h in
/-- A square with a reduced path. -/
lemma Sq.reduced {x x' y y' : S.P} (h1 : S.Sq x x' y y') :
    ∃ l, IsRed S.rev l ∧ S.Run x l x' ∧ S.Run y l y' :=
  let ⟨_, _, _, _, k1, k2⟩ := h1; ⟨_, isRed_red _, k1.red, k2.red⟩

lemma C4T4.rep3_v {x₀ x₁ x₂ a₀ a₁ b₁ b₂ c₂ c₀ : S.P} (h0 : S.Sq x₀ a₀ x₁ a₁)
    (h1 : S.Sq x₁ b₁ x₂ b₂) (h2 : S.Sq x₂ c₂ x₀ c₀) (n0 : a₀ ≠ c₀) (n1 : b₁ ≠ a₁) (n2 : c₂ ≠ b₂) :
    (∃ w, S.Sq a₀ w a₁ b₁ ∧ S.Sq c₀ w c₂ b₂) ∨ (∃ w, S.Sq b₁ w b₂ c₂ ∧ S.Sq a₁ w a₀ c₀) ∨
      ∃ w, S.Sq c₂ w c₀ a₀ ∧ S.Sq b₂ w b₁ a₁ := by
  -- the squares from a relator that contains the opposite piece
  have key : ∀ {x₀ x₁ x₂ a₀ a₁ b₁ b₂ c₂ c₀ w : S.P} {a b c : List D}, S.Run x₀ a a₀ →
      S.Run x₁ a a₁ → S.Run x₁ b b₁ → S.Run x₂ b b₂ → S.Run x₂ c c₂ → S.Run x₀ c c₀ →
      x₀ ≠ x₁ → x₂ ≠ x₀ → b₁ ≠ a₁ → c₂ ≠ b₂ → S.Run x₀ b w →
      S.Sq a₀ w a₁ b₁ ∧ S.Sq c₀ w c₂ b₂ := by
    intro x₀ x₁ x₂ a₀ a₁ b₁ b₂ c₂ c₀ w a b c a0 a1 b1 b2 c2 c0 n01 n20 n1 n2 hw
    refine ⟨⟨?_, ?_, n1.symm, _, a0.inv.append hw, a1.inv.append b1⟩,
      ⟨?_, ?_, n2, _, c0.inv.append hw, c2.inv.append b2⟩⟩
    · rintro rfl; exact n01 (a0.inj a1)
    · rintro rfl; exact n1 (h.uniq n01.symm a0 hw a1 b1).symm
    · rintro rfl; exact n20 (c2.inj c0)
    · rintro rfl; exact n2 (h.uniq n20 c0 hw c2 b2)
  obtain ⟨a, ra, a0, a1⟩ := h0.reduced
  obtain ⟨b, rb, b1, b2⟩ := h1.reduced
  obtain ⟨c, rc, c2, c0⟩ := h2.reduced
  rcases h.around h0.1 h1.1 h2.1 ra rb rc ⟨_, a0⟩ ⟨_, a1⟩ ⟨_, b1⟩ ⟨_, b2⟩ ⟨_, c2⟩ ⟨_, c0⟩ with
    ⟨w, hw⟩ | ⟨w, hw⟩ | ⟨w, hw⟩
  · exact Or.inl ⟨w, key a0 a1 b1 b2 c2 c0 h0.1 h2.1 n1 n2 hw⟩
  · exact Or.inr (Or.inl ⟨w, key b1 b2 c2 c0 a0 a1 h1.1 h0.1 n2 n0 hw⟩)
  · exact Or.inr (Or.inr ⟨w, key c2 c0 a0 a1 b1 b2 h2.1 h1.1 n0 n1 hw⟩)

lemma C4T4.rep3_r {x₀ x₁ x₂ ya ya' yb yb' yc yc' : S.P} (h0 : S.Sq x₀ x₁ ya ya')
    (h1 : S.Sq x₁ x₂ yb yb') (h2 : S.Sq x₂ x₀ yc yc') (n0 : ya ≠ yc') (n1 : yb ≠ ya')
    (n2 : yc ≠ yb') :
    (∃ w, S.Sq ya ya' w yb ∧ S.Sq yc' yc w yb') ∨ (∃ w, S.Sq yb yb' w yc ∧ S.Sq ya' ya w yc') ∨
      ∃ w, S.Sq yc yc' w ya ∧ S.Sq yb' yb w ya' := by
  have key : ∀ {x₀ x₁ x₂ ya ya' yb yb' yc yc' w : S.P} {a c : List D}, S.Run x₀ a x₁ →
      S.Run x₂ c x₀ → S.Run ya a ya' → S.Run yc c yc' → x₀ ≠ x₁ → x₂ ≠ x₀ → ya ≠ ya' → yc ≠ yc' →
      yb ≠ x₁ → yb ≠ ya' → yc ≠ yb' → S.Run yb (inv S.rev a) w → S.Run yb' c w →
      S.Sq ya ya' w yb ∧ S.Sq yc' yc w yb' := by
    intro x₀ x₁ x₂ ya ya' yb yb' yc yc' w a c a0 c0 a1 c1 e0 e2 m0 m2 nb n1 n2 hw hw'
    have hw := run_inv.1 hw
    refine ⟨⟨?_, m0, ?_, _, a1, hw⟩, ⟨?_, m2.symm, ?_, _, c1.inv, hw'.inv⟩⟩
    · rintro rfl; exact n1 (hw.func a1)
    · rintro rfl
      exact e0 (h.uniq nb.symm hw.inv (.nil _) a0.inv (.nil _))
    · rintro rfl; exact n2 (c1.inj hw')
    · rintro rfl
      have : w ≠ x₀ := by rintro rfl; exact nb (hw.func a0)
      exact e2 (h.uniq this.symm hw'.inv (.nil _) c0.inv (.nil _))
  obtain ⟨a, ra, a0, a1⟩ := h0.reduced
  obtain ⟨b, rb, b0, b1⟩ := h1.reduced
  obtain ⟨c, rc, c0, c1⟩ := h2.reduced
  have ea := h0.2.1; have eb := h1.2.1; have ec := h2.2.1
  have ma := h0.2.2.1; have mb := h1.2.2.1; have mc := h2.2.2.1
  rcases h.inside ra rb rc a0 b0 c0 a1 b1 c1 h0.1.symm h1.1.symm h2.1.symm n0 n1 n2 with
    ⟨w, hw, hw'⟩ | ⟨w, hw, hw'⟩ | ⟨w, hw, hw'⟩
  · exact Or.inl ⟨w, key a0 c0 a1 c1 ea ec ma mc h1.1.symm n1 n2 hw hw'⟩
  · exact Or.inr (Or.inl ⟨w, key b0 a0 b1 a1 eb ea mb ma h2.1.symm n2 n0 hw hw'⟩)
  · exact Or.inr (Or.inr ⟨w, key c0 b0 c1 b1 ec eb mc mb h0.1.symm n0 n1 hw hw'⟩)

/-- The square complex of a relator system with the conditions `C(4)` and `T(4)`. -/
def C4T4.sqCx : SqCx (V ⊕ S.R) (S.P × Bool) where
  src e := if e.2 then .inl (S.pt e.1) else .inr (S.rel e.1)
  tgt e := if e.2 then .inr (S.rel e.1) else .inl (S.pt e.1)
  rev e := (e.1, !e.2)
  Q := S.Quad
  rev_rev := by rintro ⟨x, _ | _⟩ <;> rfl
  src_rev := by rintro ⟨x, _ | _⟩ <;> rfl
  Q_src := by
    rintro _ _ _ _ (h | ⟨-, -, -, l, h1, h2⟩)
    · exact congrArg Sum.inl h.pt_eq.symm
    · exact congrArg Sum.inr h1.rel.symm
  Q_mid := by
    rintro _ _ _ _ (⟨-, -, -, l, h1, h2⟩ | h)
    · exact congrArg Sum.inr h1.rel.symm
    · exact congrArg Sum.inl h.pt_eq.symm
  Q_swap := by
    rintro _ _ _ _ (h | h)
    · exact .v h.swap
    · exact .r h.flip
  Q_rot := by
    rintro _ _ _ _ (h | h)
    · exact .r h
    · exact .v h
  Q_ne := by
    rintro _ _ _ _ (h | h) e
    · exact h.1 (congrArg Prod.fst e)
    · exact h.2.1 (congrArg Prod.fst e)
  Q_uniq := by
    rintro _ _ _ _ _ (h1 | h1) (h2 | h2)
    · rw [h.sq_uniq h1 h2]
    · rw [h.sq_uniq h1 h2]
  rep2 := by
    rintro _ _ _ _ _ _ (h1 | h1) (h2 | h2)
    · rcases h.rep2_v h1 h2 with ⟨rfl, rfl⟩ | h3
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (.v h3)
    · rcases h.rep2_r h1 h2 with ⟨rfl, rfl⟩ | h3
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (.r h3)
  rep3 := by
    have ne : ∀ {x y : S.P} {b : Bool}, (x, b) ≠ (y, b) → x ≠ y := fun h e => h (by rw [e])
    rintro _ _ _ _ _ _ _ _ _ (h1 | h1) (h2 | h2) (h3 | h3) n0 n1 n2
    · rcases h.rep3_v h1 h2 h3 (ne n0) (ne n1) (ne n2) with ⟨w, k1, k2⟩ | ⟨w, k1, k2⟩ | ⟨w, k1, k2⟩
      · exact Or.inl ⟨(w, false), .r k1, .r k2⟩
      · exact Or.inr (Or.inl ⟨(w, false), .r k1, .r k2⟩)
      · exact Or.inr (Or.inr ⟨(w, false), .r k1, .r k2⟩)
    · rcases h.rep3_r h1 h2 h3 (ne n0) (ne n1) (ne n2) with ⟨w, k1, k2⟩ | ⟨w, k1, k2⟩ | ⟨w, k1, k2⟩
      · exact Or.inl ⟨(w, true), .v k1, .v k2⟩
      · exact Or.inr (Or.inl ⟨(w, true), .v k1, .v k2⟩)
      · exact Or.inr (Or.inr ⟨(w, true), .v k1, .v k2⟩)

end C

end RelSys

end PropA
