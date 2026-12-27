import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Tauto

/-!
# Development of a locally quadric square complex

`SqCx` is a complex of vertices, oriented edges ("darts") and squares with the local conditions of
a locally quadric complex. `Lay` is three consecutive spheres `A`, `B`, `C` of its universal cover
with the darts that go down. `Lay.step` builds the next sphere.
-/

universe u

namespace PropA

/-- Vertices, oriented edges and squares. `Q a b c d` says that the paths `a b` and `c d` have the
same ends and together bound a square. -/
structure SqCx (V D : Type u) where
  src : D → V
  tgt : D → V
  rev : D → D
  Q : D → D → D → D → Prop
  rev_rev : ∀ d, rev (rev d) = d
  src_rev : ∀ d, src (rev d) = tgt d
  Q_src : ∀ {a b c d}, Q a b c d → src c = src a
  Q_mid : ∀ {a b c d}, Q a b c d → src b = tgt a
  Q_swap : ∀ {a b c d}, Q a b c d → Q c d a b
  Q_rot : ∀ {a b c d}, Q a b c d → Q (rev a) c b (rev d)
  /-- attaching maps are immersions -/
  Q_ne : ∀ {a b c d}, Q a b c d → a ≠ c
  /-- three consecutive sides determine the fourth side -/
  Q_uniq : ∀ {a b c d d'}, Q a b c d → Q a b c d' → d = d'
  /-- two squares with two common consecutive sides -/
  rep2 : ∀ {a b c d e f}, Q a b c d → Q a b e f → (c = e ∧ d = f) ∨ Q c d e f
  /-- three squares around a vertex -/
  rep3 : ∀ {e₀ e₁ e₂ p₀ p₁ p₂ q₀ q₁ q₂}, Q e₀ p₀ e₁ q₁ → Q e₁ p₁ e₂ q₂ → Q e₂ p₂ e₀ q₀ →
    p₀ ≠ q₀ → p₁ ≠ q₁ → p₂ ≠ q₂ →
    (∃ δ, Q p₀ (rev q₁) δ (rev p₁) ∧ Q q₀ (rev p₂) δ (rev q₂)) ∨
    (∃ δ, Q p₁ (rev q₂) δ (rev p₂) ∧ Q q₁ (rev p₀) δ (rev q₀)) ∨
    (∃ δ, Q p₂ (rev q₀) δ (rev p₀) ∧ Q q₂ (rev p₁) δ (rev q₁))

namespace SqCx

variable {V D : Type u} {X : SqCx V D}

lemma tgt_rev (d : D) : X.tgt (X.rev d) = X.src d := by rw [← X.src_rev, X.rev_rev]

lemma rev_inj {d e : D} (h : X.rev d = X.rev e) : d = e := by
  rw [← X.rev_rev d, h, X.rev_rev]

lemma q4 {a b c d : D} (h : X.Q a b c d) : X.Q b (X.rev d) (X.rev a) c := X.Q_swap (X.Q_rot h)
lemma q5 {a b c d : D} (h : X.Q a b c d) : X.Q (X.rev b) (X.rev a) (X.rev d) (X.rev c) :=
  X.Q_rot (q4 h)
lemma q6 {a b c d : D} (h : X.Q a b c d) : X.Q (X.rev d) (X.rev c) (X.rev b) (X.rev a) :=
  X.Q_swap (q5 h)
lemma q7 {a b c d : D} (h : X.Q a b c d) : X.Q (X.rev c) a d (X.rev b) := X.Q_rot (X.Q_swap h)
lemma q8 {a b c d : D} (h : X.Q a b c d) : X.Q d (X.rev b) (X.rev c) a := X.Q_swap (q7 h)

end SqCx

open SqCx

/-- Closes a goal that is one of the eight forms of the square `h`. -/
macro "sq" h:term : tactic => `(tactic| first
  | exact $h | exact SqCx.Q_swap _ $h | exact SqCx.Q_rot _ $h | exact q4 $h | exact q5 $h
  | exact q6 $h | exact q7 $h | exact q8 $h
  | simpa only [SqCx.rev_rev] using $h
  | simpa only [SqCx.rev_rev] using SqCx.Q_swap _ $h
  | simpa only [SqCx.rev_rev] using SqCx.Q_rot _ $h
  | simpa only [SqCx.rev_rev] using q4 $h
  | simpa only [SqCx.rev_rev] using q5 $h
  | simpa only [SqCx.rev_rev] using q6 $h
  | simpa only [SqCx.rev_rev] using q7 $h
  | simpa only [SqCx.rev_rev] using q8 $h)

namespace SqCx

variable {V D : Type u} {X : SqCx V D}

/-- The two sides at the last corner differ. -/
lemma Q_ne' {a b c d : D} (h : X.Q a b c d) : b ≠ d := fun e =>
  X.Q_ne (q5 h) (by rw [e])

/-- The two sides at the second corner do not backtrack. -/
lemma Q_ne'' {a b c d : D} (h : X.Q a b c d) : X.rev a ≠ b := X.Q_ne (X.Q_rot h)

lemma Q_tgt {a b c d : D} (h : X.Q a b c d) : X.tgt b = X.tgt d := by
  have := X.Q_src (q5 h)
  rw [X.src_rev, X.src_rev] at this
  exact this.symm

end SqCx

/-- Three consecutive spheres of the development. `DC x g w`: the dart `g` leads from `x` in `C`
down to `w` in `B`. -/
structure Lay {V D : Type u} (X : SqCx V D) where
  A : Type u
  B : Type u
  C : Type u
  fB : B → V
  fC : C → V
  DB : B → D → A → Prop
  DC : C → D → B → Prop
  src : ∀ {x g w}, DC x g w → X.src g = fC x
  tgt : ∀ {x g w}, DC x g w → X.tgt g = fB w
  injB : ∀ {x y g w}, DB x g w → DB y g w → x = y
  inj : ∀ {x y g w}, DC x g w → DC y g w → x = y
  func : ∀ {x g w w'}, DC x g w → DC x g w' → w = w'
  sep : ∀ {x g w k t}, DC x g w → DB w k t → k ≠ X.rev g
  square : ∀ {y g h w w'}, DC y g w → DC y h w' → g ≠ h →
    ∃ t k l, DB w k t ∧ DB w' l t ∧ X.Q g k h l
  closed : ∀ {x g w k t h l}, DC x g w → DB w k t → X.Q g k h l → ∃ w', DC x h w' ∧ DB w' l t
  complete : ∀ (w : B) (d : D), X.src d = fB w → (∃ t, DB w d t) ∨ ∃ x, DC x (X.rev d) w

namespace Lay

variable {V D : Type u} {X : SqCx V D} (L : Lay X)

/-- The dart `d` leaves the ball at `x`. -/
def IsOut (x : L.C) (d : D) : Prop := X.src d = L.fC x ∧ ∀ w, ¬ L.DC x d w

/-- Pairs (vertex of the sphere, dart that leaves the ball there). -/
def Out : Type u := {q : L.C × D // L.IsOut q.1 q.2}

/-- Two outgoing darts have the same end: a square joins them to a common lower vertex. -/
def Same (p q : L.Out) : Prop := p = q ∨ ∃ w g h, L.DC p.1.1 g w ∧ L.DC q.1.1 h w ∧
  X.Q (X.rev g) p.1.2 (X.rev h) q.1.2

variable {L}

lemma Same.symm {p q : L.Out} (h : L.Same p q) : L.Same q p := by
  rcases h with rfl | ⟨w, g, h, h1, h2, h3⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, h, g, h2, h1, X.Q_swap h3⟩

lemma Same.trans {p q r : L.Out} (h : L.Same p q) (h' : L.Same q r) : L.Same p r := by
  rcases h with rfl | ⟨w₁, g₁, h₁, a1, a2, a3⟩
  · exact h'
  rcases h' with rfl | ⟨w₂, g₂, h₂, b1, b2, b3⟩
  · exact Or.inr ⟨w₁, g₁, h₁, a1, a2, a3⟩
  obtain ⟨⟨x, d⟩, hd⟩ := p
  obtain ⟨⟨y, e⟩, he⟩ := q
  obtain ⟨⟨z, i⟩, hi⟩ := r
  dsimp only at *
  -- it is enough to have `x = z` and `d = i`
  have fin : x = z → d = i → L.Same ⟨(x, d), hd⟩ ⟨(z, i), hi⟩ := by
    rintro rfl rfl; exact Or.inl rfl
  by_cases hh : h₁ = g₂
  · subst hh
    obtain rfl := L.func a2 b1
    rcases X.rep2 (X.Q_swap a3) b3 with ⟨c1, c2⟩ | c
    · obtain rfl := rev_inj c1
      exact fin (L.inj a1 b2) c2
    · exact Or.inr ⟨w₁, g₁, h₂, a1, b2, c⟩
  obtain ⟨t, k₁, k₂, c1, c2, c3⟩ := L.square a2 b1 hh
  by_cases hdi : d = i
  · subst hdi
    -- squares at `y`: `h₁ g₁' = e d'` and `g₂ h₂' = e d'`
    have e1 : X.Q e (X.rev d) h₁ (X.rev g₁) := by sq a3
    have e2 : X.Q e (X.rev d) g₂ (X.rev h₂) := by sq b3
    rcases X.rep2 e1 e2 with ⟨c, -⟩ | c
    · exact absurd c hh
    have e3 : X.Q (X.rev h₁) g₂ k₁ (X.rev k₂) := by sq c3
    have e4 : X.Q (X.rev h₁) g₂ (X.rev g₁) (X.rev (X.rev h₂)) := by sq c
    rcases X.rep2 e3 e4 with ⟨c', -⟩ | c'
    · exact absurd c' (L.sep a1 c1)
    have e5 : X.Q g₁ k₁ h₂ k₂ := by sq c'
    obtain ⟨w', f1, f2⟩ := L.closed a1 c1 e5
    obtain rfl := L.injB f2 c2
    exact fin (L.inj f1 b2) rfl
  have e1 : X.Q e (X.rev d) h₁ (X.rev g₁) := by sq a3
  have e2 : X.Q g₂ (X.rev h₂) e (X.rev i) := by sq b3
  rcases X.rep3 e1 c3 e2 (fun h => hdi (rev_inj h)) (L.sep a1 c1) (fun h => L.sep b2 c2 h.symm) with
    ⟨δ, f1, -⟩ | ⟨δ, f1, f2⟩ | ⟨δ, f1, f2⟩
  · have e5 : X.Q g₁ k₁ d δ := by sq f1
    obtain ⟨w', f3, -⟩ := L.closed a1 c1 e5
    exact absurd f3 (hd.2 _)
  · have e5 : X.Q h₂ k₂ (X.rev δ) k₁ := by sq f1
    obtain ⟨w', f3, f4⟩ := L.closed b2 c2 e5
    obtain rfl := L.injB f4 c1
    exact Or.inr ⟨w', g₁, X.rev δ, a1, f3, by sq f2⟩
  · have e5 : X.Q g₁ k₁ (X.rev δ) k₂ := by sq f2
    obtain ⟨w', f3, f4⟩ := L.closed a1 c1 e5
    obtain rfl := L.injB f4 c2
    exact Or.inr ⟨w', X.rev δ, h₂, f3, b2, by sq f1⟩

variable (L)

/-- Outgoing darts up to equality of their ends. -/
def outSetoid : Setoid L.Out where
  r := L.Same
  iseqv := ⟨fun _ => Or.inl rfl, Same.symm, Same.trans⟩

/-- The next sphere. -/
def Next : Type u := Quotient L.outSetoid

variable {L}

/-- The end of the dart `d` that leaves the ball at `x`. -/
def cls (x : L.C) (d : D) (h : L.IsOut x d) : L.Next := Quotient.mk L.outSetoid ⟨(x, d), h⟩

lemma exists_cls (u : L.Next) : ∃ x d h, u = cls (L := L) x d h := by
  induction u using Quotient.ind with
  | _ q => exact ⟨q.1.1, q.1.2, q.2, rfl⟩

lemma cls_eq {x y : L.C} {d e : D} {h h'} (H : cls (L := L) x d h = cls y e h') :
    (x = y ∧ d = e) ∨ ∃ w g k, L.DC x g w ∧ L.DC y k w ∧ X.Q (X.rev g) d (X.rev k) e := by
  rcases Quotient.exact H with h | h
  · exact Or.inl ⟨congrArg (·.1.1) h, congrArg (·.1.2) h⟩
  · exact Or.inr h

lemma cls_eq_of {x y : L.C} {d e g k : D} {w : L.B} {h h'} (h1 : L.DC x g w) (h2 : L.DC y k w)
    (h3 : X.Q (X.rev g) d (X.rev k) e) : cls (L := L) x d h = cls y e h' :=
  Quotient.sound (Or.inr ⟨w, g, k, h1, h2, h3⟩)

variable (L)

/-- The vertex of the base under a new vertex. -/
def nf : L.Next → V := Quotient.lift (fun q : L.Out => X.tgt q.1.2) (by
  rintro p q (rfl | ⟨w, g, h, -, -, h⟩)
  · rfl
  · exact Q_tgt h)

/-- Down darts of the next sphere. -/
def nD (u : L.Next) (g : D) (x : L.C) : Prop := ∃ d h, u = cls x d h ∧ g = X.rev d

variable {L}

/-- If the square over `w` has the outgoing side `(x,d)`, then the opposite side is outgoing. -/
lemma out_move {x y : L.C} {w : L.B} {g h d e : D} (hd : L.IsOut x d) (h1 : L.DC x g w)
    (h2 : L.DC y h w) (h3 : X.Q (X.rev g) d (X.rev h) e) : L.IsOut y e := by
  refine ⟨?_, fun w' h4 => ?_⟩
  · have := X.Q_mid (X.Q_swap h3)
    rw [this, tgt_rev, L.src h2]
  · have hne : h ≠ e := by
      have := Q_ne'' (X.Q_swap h3); rwa [X.rev_rev] at this
    obtain ⟨t, k, l, a1, a2, a3⟩ := L.square h2 h4 hne
    have e1 : X.Q (X.rev h) e k (X.rev l) := by sq a3
    rcases X.rep2 (X.Q_swap h3) e1 with ⟨c, -⟩ | c
    · exact L.sep h1 a1 c.symm
    · have e2 : X.Q g k d l := by sq c
      obtain ⟨w'', a4, -⟩ := L.closed h1 a1 e2
      exact hd.2 _ a4

lemma n_closed {u : L.Next} {x : L.C} {w : L.B} {g k h l : D} (h1 : L.nD u g x) (h2 : L.DC x k w)
    (h3 : X.Q g k h l) : ∃ y, L.nD u h y ∧ L.DC y l w := by
  obtain ⟨d, hd, rfl, rfl⟩ := h1
  have hs : X.src (X.rev l) = L.fB w := by rw [X.src_rev, ← Q_tgt h3, L.tgt h2]
  rcases L.complete w _ hs with ⟨t, ht⟩ | ⟨y, hy⟩
  · have e1 : X.Q k (X.rev l) d h := by sq h3
    obtain ⟨w', h4, -⟩ := L.closed h2 ht e1
    exact absurd h4 (hd.2 _)
  · rw [X.rev_rev] at hy
    have e1 : X.Q (X.rev k) d (X.rev l) (X.rev h) := by sq h3
    exact ⟨y, ⟨X.rev h, out_move hd h2 hy e1, cls_eq_of h2 hy e1, (X.rev_rev _).symm⟩, hy⟩

variable (L)

/-- The next three spheres. -/
def step : Lay X where
  A := L.B
  B := L.C
  C := L.Next
  fB := L.fC
  fC := L.nf
  DB := L.DC
  DC := L.nD
  src := by
    rintro _ _ x ⟨d, h, rfl, rfl⟩
    exact X.src_rev d
  tgt := by
    rintro _ _ x ⟨d, h, rfl, rfl⟩
    rw [tgt_rev]; exact h.1
  injB := L.inj
  inj := by
    rintro _ _ _ x ⟨d, h, rfl, rfl⟩ ⟨d', h', rfl, e⟩
    obtain rfl := rev_inj e
    rfl
  func := by
    rintro _ _ x y ⟨d, h, rfl, rfl⟩ ⟨d', h', H, e⟩
    obtain rfl := rev_inj e
    rcases cls_eq H with ⟨rfl, -⟩ | ⟨w, g, k, -, -, h3⟩
    · rfl
    · exact absurd rfl (Q_ne' h3)
  sep := by
    rintro _ _ x k w ⟨d, h, rfl, rfl⟩ hk e
    rw [X.rev_rev] at e
    exact h.2 w (e ▸ hk)
  square := by
    rintro _ _ _ x y ⟨d, h, rfl, rfl⟩ ⟨d', h', H, rfl⟩ hne
    rcases cls_eq H with ⟨rfl, rfl⟩ | ⟨w, g, k, h1, h2, h3⟩
    · exact absurd rfl hne
    · exact ⟨w, g, k, h1, h2, by sq h3⟩
  closed := n_closed
  complete := by
    intro x d hd
    by_cases h : ∃ w, L.DC x d w
    · exact Or.inl h
    · exact Or.inr ⟨cls x d ⟨hd, fun w hw => h ⟨w, hw⟩⟩, d, _, rfl, rfl⟩

/-- The sphere of radius `0`. -/
def base (X : SqCx V D) (p : V) : Lay X where
  A := PEmpty
  B := PEmpty
  C := PUnit
  fB := PEmpty.elim
  fC _ := p
  DB _ _ _ := False
  DC _ _ _ := False
  src h := h.elim
  tgt h := h.elim
  injB h := h.elim
  inj h := h.elim
  func h := h.elim
  sep h := h.elim
  square h := h.elim
  closed h := h.elim
  complete w := w.elim

/-- The spheres around `p` in the development. -/
def sphere (X : SqCx V D) (p : V) : ℕ → Lay X
  | 0 => base X p
  | n + 1 => (sphere X p n).step

end Lay

/-! ### The whole development -/

section Dev

variable {V D : Type u} (X : SqCx V D) (p : V)

/-- The vertices of the development. -/
def DevS : Type u := Σ n, (Lay.sphere X p n).C

variable {X p}

/-- The map to the base. -/
def DevS.f (w : DevS X p) : V := (Lay.sphere X p w.1).fC w.2

/-- `ActS w d w'`: the dart `d` leads from `w` to `w'`. -/
inductive ActS : DevS X p → D → DevS X p → Prop
  | up {n x d y} : (Lay.sphere X p (n + 1)).DC y (X.rev d) x → ActS ⟨n, x⟩ d ⟨n + 1, y⟩
  | down {n x d y} : (Lay.sphere X p (n + 1)).DC y d x → ActS ⟨n + 1, y⟩ d ⟨n, x⟩

lemma ActS.src {w w' : DevS X p} {d : D} (h : ActS w d w') : X.src d = w.f := by
  cases h with
  | up h => rw [← tgt_rev]; exact Lay.tgt _ h
  | down h => exact Lay.src _ h

lemma ActS.symm {w w' : DevS X p} {d : D} (h : ActS w d w') : ActS w' (X.rev d) w := by
  cases h with
  | up h => exact ActS.down h
  | down h => exact ActS.up (by rwa [X.rev_rev])

lemma ActS.tgt {w w' : DevS X p} {d : D} (h : ActS w d w') : X.tgt d = w'.f := by
  rw [← h.symm.src, X.src_rev]

lemma ActS.exists (w : DevS X p) {d : D} (h : X.src d = w.f) : ∃ w', ActS w d w' := by
  obtain ⟨n, x⟩ := w
  rcases (Lay.sphere X p (n + 1)).complete x d h with ⟨t, ht⟩ | ⟨y, hy⟩
  · cases n with
    | zero => exact ht.elim
    | succ n => exact ⟨_, ActS.down ht⟩
  · exact ⟨_, ActS.up hy⟩

/-- A dart cannot go up and down at the same vertex. -/
lemma not_up_down {n : ℕ} {x : (Lay.sphere X p (n + 1)).C} {d : D} {y : (Lay.sphere X p n).C}
    {z : (Lay.sphere X p (n + 2)).C} (h1 : (Lay.sphere X p (n + 1)).DC x d y)
    (h2 : (Lay.sphere X p (n + 2)).DC z (X.rev d) x) : False :=
  (Lay.sphere X p (n + 2)).sep h2 h1 (X.rev_rev d).symm

lemma ActS.unique {w w' w'' : DevS X p} {d : D} (h : ActS w d w') (h' : ActS w d w'') :
    w' = w'' := by
  cases h with
  | up h =>
    cases h' with
    | up h' => rw [Lay.inj _ h h']
    | down h' => exact (not_up_down h' h).elim
  | down h =>
    cases h' with
    | up h' => exact (not_up_down h h').elim
    | down h' => rw [Lay.func _ h h']

/-- Squares of the base lift to squares. -/
lemma ActS.square : ∀ (n : ℕ) {w x y z : DevS X p} {a b c d : D}, w.1 = n → ActS w a x →
    ActS x b z → ActS w c y → X.Q a b c d → ActS y d z := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w x y z a b c d hn h1 h2 h3 hq
    have h1' := h1
    have h3' := h3
    cases h1 with
    | down h1 =>
      -- `x` is lower: move the corner to `x`
      have := ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl h1'.symm h3 h2 (X.Q_rot hq)
      simpa only [X.rev_rev] using this.symm
    | up h1 =>
      cases h3 with
      | down h3 =>
        -- `y` is lower: move the corner to `y`
        obtain ⟨z', h4⟩ := ActS.exists _ (d := d) ((X.Q_mid (X.Q_swap hq)).trans h3'.tgt)
        have := ih _ (by rw [← hn]; exact Nat.lt_succ_self _) rfl h3'.symm h1' h4 (q7 hq)
        have h5 := this.symm
        rw [X.rev_rev] at h5
        rwa [ActS.unique h2 h5]
      | up h3 =>
        rename_i n x y
        obtain ⟨z', h4⟩ := ActS.exists _ (d := d) ((X.Q_mid (X.Q_swap hq)).trans h3'.tgt)
        suffices h : z' = z by rwa [← h]
        cases h2 with
        | up h2 =>
          rename_i z
          cases h4 with
          | up h4 =>
            rename_i z'
            obtain ⟨b', hb, rfl, hb'⟩ := h2
            obtain ⟨d', hd, rfl, hd'⟩ := h4
            obtain rfl := rev_inj hb'
            obtain rfl := rev_inj hd'
            have e : X.Q (X.rev (X.rev c)) d (X.rev (X.rev a)) b := by sq hq
            rw [Lay.cls_eq_of h3 h1 e]
          | down h4 =>
            exfalso
            rename_i z'
            obtain ⟨t, k, l, a1, a2, a3⟩ := Lay.square _ h3 h4 (Q_ne'' (X.Q_swap hq))
            have e1 : X.Q c d k (X.rev l) := by sq a3
            rcases X.rep2 (X.Q_swap hq) e1 with ⟨e, -⟩ | e2
            · exact Lay.sep _ h1 a1 (by rw [X.rev_rev]; exact e.symm)
            · have e3 : X.Q (X.rev a) k b l := by sq e2
              obtain ⟨w', a4, -⟩ := Lay.closed _ h1 a1 e3
              exact not_up_down a4 h2
        | down h2 =>
          rename_i z
          obtain ⟨t, k, l, a1, a2, a3⟩ := Lay.square _ h1 h2 (Q_ne'' hq)
          have e1 : X.Q a b k (X.rev l) := by sq a3
          rcases X.rep2 hq e1 with ⟨e, -⟩ | e2
          · exact (Lay.sep _ h3 a1 (by rw [X.rev_rev]; exact e.symm)).elim
          · have e3 : X.Q (X.rev c) k d l := by sq e2
            obtain ⟨w', a4, a5⟩ := Lay.closed _ h3 a1 e3
            obtain rfl := Lay.inj _ a5 a2
            exact ActS.unique h4 (ActS.down a4)

lemma ActS.level {w w' : DevS X p} {d : D} (h : ActS w d w') : w'.1 = w.1 + 1 ∨ w.1 = w'.1 + 1 := by
  cases h
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Each vertex off the root has a neighbor one level lower. -/
lemma DevS.exists_lower {n : ℕ} (w : DevS X p) (h : w.1 = n + 1) :
    ∃ d w', ActS w d w' ∧ w'.1 = n := by
  obtain ⟨m, w⟩ := w
  obtain rfl : m = n + 1 := h
  obtain ⟨x, d, hd, e⟩ := Lay.exists_cls (L := Lay.sphere X p n) w
  exact ⟨_, ⟨n, x⟩, ActS.down ⟨d, hd, e, rfl⟩, rfl⟩

/-- Two lower neighbors of one vertex have a common lower neighbor, with a square. -/
lemma ActS.exists_common {w a b : DevS X p} {d e : D} (h1 : ActS w d a) (h2 : ActS w e b)
    (ha : a.1 < w.1) (hb : b.1 < w.1) (hne : d ≠ e) :
    ∃ t k l, ActS a k t ∧ ActS b l t ∧ X.Q d k e l ∧ t.1 + 1 = a.1 := by
  cases h1 with
  | up h => exact absurd ha (Nat.not_lt.2 (Nat.le_succ _))
  | down h =>
    cases h2 with
    | up h => exact absurd hb (Nat.not_lt.2 (Nat.le_succ _))
    | down h' =>
      rename_i n w a b
      obtain ⟨t, k, l, a1, a2, a3⟩ := Lay.square _ h h' hne
      cases n with
      | zero => exact a1.elim
      | succ n => exact ⟨⟨n, t⟩, k, l, ActS.down a1, ActS.down a2, a3, rfl⟩

/-- The root. -/
def DevS.root (X : SqCx V D) (p : V) : DevS X p := ⟨0, PUnit.unit⟩

/-- `RunS w l w'`: the edge path `l` leads from `w` to `w'`. -/
inductive RunS : DevS X p → List D → DevS X p → Prop
  | nil (w) : RunS w [] w
  | cons {w m w' d l} : ActS w d m → RunS m l w' → RunS w (d :: l) w'

lemma RunS.append {w m w' : DevS X p} {l l' : List D} (h : RunS w l m) (h' : RunS m l' w') :
    RunS w (l ++ l') w' := by
  induction h with
  | nil => exact h'
  | cons h1 _ ih => exact RunS.cons h1 (ih h')

lemma RunS.symm {w w' : DevS X p} {l : List D} (h : RunS w l w') : ∃ l', RunS w' l' w := by
  induction h with
  | nil w => exact ⟨[], RunS.nil w⟩
  | cons h1 _ ih =>
    obtain ⟨l', h'⟩ := ih
    exact ⟨_, h'.append (RunS.cons h1.symm (RunS.nil _))⟩

lemma DevS.exists_run (w : DevS X p) : ∃ l, RunS w l (DevS.root X p) := by
  obtain ⟨n, h⟩ : ∃ n, w.1 = n := ⟨_, rfl⟩
  induction n generalizing w with
  | zero =>
    obtain ⟨m, x⟩ := w
    obtain rfl : m = 0 := h
    exact ⟨[], RunS.nil _⟩
  | succ n ih =>
    obtain ⟨d, w', h1, h2⟩ := w.exists_lower h
    obtain ⟨l, hl⟩ := ih w' h2
    exact ⟨_, RunS.cons h1 hl⟩

end Dev

/-! ### Edge paths in the base -/

section Base

variable {V D : Type u} (X : SqCx V D)

/-- `l` is an edge path from `v` to `w`. -/
inductive IsPathS : V → List D → V → Prop
  | nil (v) : IsPathS v [] v
  | cons {w d l} : IsPathS (X.tgt d) l w → IsPathS (X.src d) (d :: l) w

/-- Homotopy of edge paths that start at `v`: generated by backtracks and squares. -/
inductive HtyS : V → List D → List D → Prop
  | refl (v l) : HtyS v l l
  | symm {v l l'} : HtyS v l l' → HtyS v l' l
  | trans {v l l' l''} : HtyS v l l' → HtyS v l' l'' → HtyS v l l''
  | cons {d l l'} : HtyS (X.tgt d) l l' → HtyS (X.src d) (d :: l) (d :: l')
  | back {d l} : HtyS (X.src d) (d :: X.rev d :: l) l
  | square {a b c d l} : X.Q a b c d → HtyS (X.src a) (a :: b :: l) (c :: d :: l)

/-- Connected, and each closed edge path is homotopic to the constant path. -/
def SqCx.SimplyConnected : Prop :=
  (∀ v w, ∃ l, IsPathS X v l w) ∧ ∀ v l, IsPathS X v l v → HtyS X v l []

variable {X} {p : V}

lemma RunS.isPath {w w' : DevS X p} {l : List D} (h : RunS w l w') : IsPathS X w.f l w'.f := by
  induction h with
  | nil w => exact IsPathS.nil _
  | cons h1 _ ih =>
    rw [← h1.src]
    rw [← h1.tgt] at ih
    exact IsPathS.cons ih

lemma RunS.exists {v v' : V} {l : List D} (h : IsPathS X v l v') :
    ∀ w : DevS X p, w.f = v → ∃ w', RunS w l w' ∧ w'.f = v' := by
  induction h with
  | nil v => exact fun w hw => ⟨w, RunS.nil w, hw⟩
  | cons _ ih =>
    intro w hw
    obtain ⟨m, hm⟩ := ActS.exists w hw.symm
    obtain ⟨w', h1, h2⟩ := ih m hm.tgt.symm
    exact ⟨w', RunS.cons hm h1, h2⟩

lemma HtyS.run_iff {v : V} {l l' : List D} (h : HtyS X v l l') :
    ∀ w w' : DevS X p, w.f = v → (RunS w l w' ↔ RunS w l' w') := by
  induction h with
  | refl => exact fun _ _ _ => Iff.rfl
  | symm _ ih => exact fun w w' hw => (ih w w' hw).symm
  | trans _ _ ih1 ih2 => exact fun w w' hw => (ih1 w w' hw).trans (ih2 w w' hw)
  | cons _ ih =>
    intro w w' hw
    constructor
    · rintro (_ | ⟨h1, h2⟩)
      exact RunS.cons h1 ((ih _ _ h1.tgt.symm).1 h2)
    · rintro (_ | ⟨h1, h2⟩)
      exact RunS.cons h1 ((ih _ _ h1.tgt.symm).2 h2)
  | back =>
    intro w w' hw
    constructor
    · rintro (_ | ⟨h1, _ | ⟨h2, h3⟩⟩)
      rwa [ActS.unique h1.symm h2]
    · intro h
      obtain ⟨m, hm⟩ := ActS.exists w hw.symm
      exact RunS.cons hm (RunS.cons hm.symm h)
  | square hq =>
    intro w w' hw
    constructor
    · rintro (_ | ⟨h1, _ | ⟨h2, h3⟩⟩)
      obtain ⟨y, h4⟩ := ActS.exists w ((X.Q_src hq).trans hw.symm)
      exact RunS.cons h4 (RunS.cons (ActS.square _ rfl h1 h2 h4 hq) h3)
    · rintro (_ | ⟨h1, _ | ⟨h2, h3⟩⟩)
      obtain ⟨y, h4⟩ := ActS.exists w hw.symm
      exact RunS.cons h4 (RunS.cons (ActS.square _ rfl h1 h2 h4 (X.Q_swap hq)) h3)

/-- Over a simply connected base the development is injective. -/
lemma DevS.f_injective (hX : X.SimplyConnected) :
    Function.Injective (DevS.f (X := X) (p := p)) := by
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

lemma DevS.f_surjective (hX : X.SimplyConnected) :
    Function.Surjective (DevS.f (X := X) (p := p)) := by
  intro v
  obtain ⟨l, hl⟩ := hX.1 p v
  obtain ⟨w, -, h⟩ := RunS.exists hl (DevS.root X p) rfl
  exact ⟨w, h⟩

/-- The local-to-global theorem: in a simply connected locally quadric complex, each vertex `p`
has a level function with the quadrangle property of modular graphs. -/
theorem SqCx.exists_level (hX : X.SimplyConnected) (p : V) : ∃ lev : V → ℕ,
    (∀ v, lev v = 0 ↔ v = p) ∧
    (∀ d, lev (X.tgt d) = lev (X.src d) + 1 ∨ lev (X.src d) = lev (X.tgt d) + 1) ∧
    (∀ v n, lev v = n + 1 → ∃ d, X.src d = v ∧ lev (X.tgt d) = n) ∧
    (∀ d e, X.src d = X.src e → lev (X.tgt d) < lev (X.src d) → lev (X.tgt e) < lev (X.src e) →
      d ≠ e → ∃ k l, X.Q d k e l ∧ lev (X.tgt k) + 1 = lev (X.tgt d)) := by
  let F : DevS X p ≃ V := Equiv.ofBijective _ ⟨DevS.f_injective hX, DevS.f_surjective hX⟩
  have key : ∀ {w w' : DevS X p} {d : D}, ActS w d w' → X.src d = F w ∧ X.tgt d = F w' :=
    fun h => ⟨h.src, h.tgt⟩
  have lift : ∀ d : D, ActS (F.symm (X.src d)) d (F.symm (X.tgt d)) := fun d => by
    obtain ⟨w', h⟩ := ActS.exists (F.symm (X.src d)) (d := d) (F.apply_symm_apply _).symm
    have := (key h).2
    rwa [this, F.symm_apply_apply]
  refine ⟨fun v => (F.symm v).1, ?_, fun d => (lift d).level, ?_, ?_⟩
  · intro v
    constructor
    · intro h
      have h0 : ∀ w : DevS X p, w.1 = 0 → F w = p := by
        rintro ⟨m, x⟩ h
        obtain rfl : m = 0 := h
        rfl
      rw [← F.apply_symm_apply v]
      exact h0 _ h
    · rintro rfl
      have : F.symm v = DevS.root X v := F.symm_apply_eq.2 rfl
      show (F.symm v).1 = 0
      rw [this]; rfl
  · intro v n h
    obtain ⟨d, w', h1, h2⟩ := (F.symm v).exists_lower h
    refine ⟨d, (key h1).1.trans (F.apply_symm_apply v), ?_⟩
    show (F.symm (X.tgt d)).1 = n
    rw [(key h1).2, F.symm_apply_apply, h2]
  · intro d e hde h1 h2 hne
    have a1 := lift d
    have a2 := lift e
    rw [← hde] at a2 h2
    obtain ⟨t, k, l, h3, h4, h5, h6⟩ := a1.exists_common a2 h1 h2 hne
    refine ⟨k, l, h5, ?_⟩
    show (F.symm (X.tgt k)).1 + 1 = _
    rw [(key h3).2, F.symm_apply_apply, h6]

end Base

end PropA
