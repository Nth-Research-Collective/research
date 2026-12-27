import Hoda
import Circles

/-!
# Examples: a hexagon

The hexagon with one relator, or with one 2-cell, satisfies the hypotheses of Theorem 4.1, of
Lemma 4.2 and of Proposition 4.3.
-/

open Set Metric

universe u

namespace PropA.Examples

/-! ### No pieces -/

/-- If there are no pieces, then `C(p)` holds for each `p`. -/
lemma satisfiesC_of_no_piece {V : Type u} {X : TwoComplex V} {piece : List X.Dart → Prop}
    (h : ∀ l, ¬ piece l) (p : ℕ) : X.SatisfiesC piece p := by
  rintro c ⟨L, -, h1, h2⟩
  rcases L with _ | ⟨l, L⟩
  · have := congrArg List.length h2
    rw [TwoComplex.boundary_length] at this
    exact absurd this (X.len_pos _).ne
  · exact h l (h1 l (List.mem_cons_self ..))

/-- If there are no pieces, then `T(4)` holds: an interior vertex of a reduced diagram has at most
two edges. -/
lemma satisfiesT4_of_no_piece {V : Type u} {X : TwoComplex V} {piece : List X.Dart → Prop}
    (h : ∀ l, ¬ piece l) : X.SatisfiesT4 piece := by
  intro Δ Φ hΦ v hv hcard
  have hside : ∀ d, Δ.cx.src d = v → ∃ f k, Δ.cx.bd f k = d := fun d hd => by
    by_contra h1
    exact hv d hd ((Δ.outer_iff d).1 fun f k e => h1 ⟨f, k, e⟩)
  -- the next edge of the next edge is the first edge
  have key : ∀ d, Δ.cx.src d = v →
      Δ.next (Δ.cx.rev (Δ.next (Δ.cx.rev d))) = d := by
    intro d hd
    obtain ⟨f, k, hf⟩ := hside d hd
    have hs : Δ.cx.src (Δ.next (Δ.cx.rev d)) = v := by
      rw [Δ.src_next, ← Δ.cx.src_rev, Δ.cx.rev_rev, hd]
    obtain ⟨g, l, hg⟩ := hside _ hs
    have hg' : Δ.cx.bd g (l - 1) = Δ.cx.rev d := by
      apply Δ.next.injective
      rw [← Δ.bd_next, sub_add_cancel, hg]
    -- the two readings that start with `d`
    by_contra hne
    refine h _ (hΦ [d] (by simp) (List.isChain_singleton _)
      ⟨⟨f, k, true⟩, ⟨g, l - 1, false⟩, ?_, ?_, ?_⟩)
    · rintro j hj
      obtain rfl : j = 0 := by simpa using hj
      show d = Δ.cx.bd f (k + ((0 : ℕ) : ZMod (Δ.cx.len f)))
      rw [Nat.cast_zero, add_zero, hf]
    · rintro j hj
      obtain rfl : j = 0 := by simpa using hj
      show d = Δ.cx.rev (Δ.cx.bd g (l - 1 - ((0 : ℕ) : ZMod (Δ.cx.len g))))
      rw [Nat.cast_zero, sub_zero, hg', Δ.cx.rev_rev]
    · rintro ⟨h1, h2⟩
      apply hne
      have h1 : Δ.cx.len f = Δ.cx.len g := h1
      have hpos := Δ.cx.len_pos f
      have h3 : Δ.cx.bd f (k + ((Δ.cx.len f - 1 : ℕ) : ZMod (Δ.cx.len f))) =
        Δ.cx.rev (Δ.cx.bd g (l - 1 - ((Δ.cx.len f - 1 : ℕ) : ZMod (Δ.cx.len g)))) := h2 _
      have e1 : k + ((Δ.cx.len f - 1 : ℕ) : ZMod (Δ.cx.len f)) = k - 1 := by
        rw [Nat.cast_sub hpos]; simp; ring
      have e2 : l - 1 - ((Δ.cx.len f - 1 : ℕ) : ZMod (Δ.cx.len g)) = l := by
        rw [h1, Nat.cast_sub (h1 ▸ hpos)]; simp
      rw [e1, e2, hg] at h3
      rw [← h3, ← Δ.bd_next, sub_add_cancel, hf]
  -- so the orbit of an edge has at most two elements
  have : 1 < Nat.card {d // Δ.cx.src d = v} := by rw [hcard]; norm_num
  have hf : Finite {d // Δ.cx.src d = v} := Nat.finite_of_card_ne_zero (by omega)
  obtain ⟨⟨d, hd⟩⟩ : Nonempty {d // Δ.cx.src d = v} := (Nat.card_pos_iff.1 (by omega)).1
  have h2 : ∀ n : ℕ, (fun x => Δ.next (Δ.cx.rev x))^[n] d = d ∨
      (fun x => Δ.next (Δ.cx.rev x))^[n] d = Δ.next (Δ.cx.rev d) := by
    intro n
    induction n with
    | zero => exact Or.inl rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      rcases ih with ih | ih <;> rw [ih]
      · exact Or.inr rfl
      · exact Or.inl (key d hd)
  have h3 : {e | Δ.cx.src e = v} ⊆ {d, Δ.next (Δ.cx.rev d)} := fun e he => by
    obtain ⟨n, rfl⟩ := Δ.rotation d e (hd.trans (Eq.symm he))
    exact h2 n
  have h4 := Set.encard_le_encard h3
  have h5 : {e | Δ.cx.src e = v}.encard = 3 := by
    have : {e | Δ.cx.src e = v}.ncard = 3 := hcard
    have hf' : {e | Δ.cx.src e = v}.Finite := hf
    rw [← hf'.cast_ncard_eq, this]; rfl
  rw [h5] at h4
  have h6 := h4.trans (Set.encard_insert_le _ _)
  rw [Set.encard_singleton] at h6
  exact absurd h6 (by norm_num)

/-! ### The cone on a graph -/

/-- The family with one relator, the whole graph. -/
def oneRelator {V : Type u} (Θ : SimpleGraph V) (hΘ : Θ.Connected) : RelatorFamily Θ where
  ι := PUnit
  R _ := V
  graph _ := Θ
  map _ := SimpleGraph.Hom.id
  connected _ := hΘ
  injective _ := fun _ _ h => h

variable {V : Type u} {Θ : SimpleGraph V} {hΘ : Θ.Connected}

lemma oneRelator_no_piece (l : List Θ.Dart) : ¬ (oneRelator Θ hΘ).IsPiece l := by
  rintro ⟨-, -, ⟨⟨i, a⟩, h1', h1⟩, ⟨⟨j, b⟩, h2', h2⟩, hne⟩
  obtain rfl : i = j := rfl
  obtain rfl : a = b := List.map_injective_iff.2 RelatorFamily.mapDart_inj (h1.trans h2.symm)
  exact hne rfl

lemma mem2 {α : Type*} {inst : DecidableEq α} {z a b : α} :
    z ∈ ({a, b} : Finset α) ↔ z = a ∨ z = b := by simp

lemma mem3 {α : Type*} {inst : DecidableEq α} {z a b c : α} :
    z ∈ ({a, b, c} : Finset α) ↔ z = a ∨ z = b ∨ z = c := by simp

/-- The cone on a connected graph is simply connected. -/
theorem oneRelator_cone_isSimplyConnected :
    IsSimplyConnected (oneRelator Θ hΘ).coneModel := by
  let W : Type u := V ⊕ (oneRelator Θ hΘ).ι
  let K : AbstractSimplicialComplex W := (oneRelator Θ hΘ).coneModel
  show IsSimplyConnected K
  let t : W := .inr PUnit.unit
  -- the cone tip is adjacent to each vertex
  have ht : ∀ v : V, (oneSkeleton K).Adj (.inl v) t := fun v =>
    ⟨Sum.inl_ne_inr, ⟨_, mem2.2 (Or.inl rfl)⟩, Or.inr ⟨PUnit.unit, v, v, Or.inl rfl, fun z hz => by
      rcases mem2.1 hz with rfl | rfl
      · exact mem3.2 (Or.inr (Or.inl rfl))
      · exact mem3.2 (Or.inl rfl)⟩⟩
  -- each path is homotopic to the path through the tip
  let c : ∀ a b : W, (oneSkeleton K).Walk a b := fun a b => match a, b with
    | .inl v, .inl w => .cons (ht v) (.cons (ht w).symm .nil)
    | .inl v, .inr _ => .cons (ht v) .nil
    | .inr _, .inl w => .cons (ht w).symm .nil
    | .inr _, .inr _ => .nil
  have hf : ∀ v w : V, (oneSkeleton K).Adj (.inl v) (.inl w) → Θ.Adj v w := by
    have fin : ∀ {v w a b : V}, v ≠ w → a = b ∨ Θ.Adj a b → v = a ∨ v = b → w = a ∨ w = b →
        Θ.Adj v w := by
      intro v w a b hne h h1 h2
      rcases h with rfl | h
      · exact absurd ((or_self_iff.1 h1).trans (or_self_iff.1 h2).symm) hne
      · rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        exacts [absurd rfl hne, h, h.symm, absurd rfl hne]
    rintro v w ⟨hne, -, ⟨a, b, h, h'⟩ | ⟨i, a, b, h, h'⟩⟩
    · have h1 := mem2.1 (h' (mem2.2 (Or.inl rfl)))
      have h2 := mem2.1 (h' (mem2.2 (Or.inr rfl)))
      exact fin (fun e => hne (congrArg Sum.inl e)) h (h1.imp Sum.inl.inj Sum.inl.inj)
        (h2.imp Sum.inl.inj Sum.inl.inj)
    · have h1 := (mem3.1 (h' (mem2.2 (Or.inl rfl)))).resolve_left Sum.inl_ne_inr
      have h2 := (mem3.1 (h' (mem2.2 (Or.inr rfl)))).resolve_left Sum.inl_ne_inr
      exact fin (fun e => hne (congrArg Sum.inl e)) h (h1.imp Sum.inl.inj Sum.inl.inj)
        (h2.imp Sum.inl.inj Sum.inl.inj)
  have hface : ∀ (v w : V) (s : Finset W), Θ.Adj v w → s.Nonempty →
      (∀ z ∈ s, z = .inl v ∨ z = .inl w ∨ z = t) → s ∈ K.faces := fun v w s h hs h' =>
    ⟨hs, Or.inr ⟨PUnit.unit, v, w, Or.inr h, fun z hz => by
      rcases h' z hz with rfl | rfl | rfl
      · exact mem3.2 (Or.inr (Or.inl rfl))
      · exact mem3.2 (Or.inr (Or.inr rfl))
      · exact mem3.2 (Or.inl rfl)⟩⟩
  have key : ∀ {a b : W} (p : (oneSkeleton K).Walk a b), EdgeHomotopic K p (c a b) := by
    intro a b p
    induction p with
    | @nil a =>
      rcases a with v | ⟨⟩
      · exact (EdgeHomotopic.backtrack (ht v) .nil).symm
      · exact .refl _
    | @cons a m b h p ih =>
      refine (EdgeHomotopic.cons h ih).trans ?_
      rcases a with v | ⟨⟩ <;> rcases m with m | ⟨⟩ <;> rcases b with w | ⟨⟩
      · exact .triangle h (ht m) (ht v) (.cons (ht w).symm .nil) (hface v m _ (hf v m h)
          ⟨_, mem3.2 (Or.inl rfl)⟩ fun z hz => mem3.1 hz)
      · exact .triangle h (ht m) (ht v) .nil (hface v m _ (hf v m h)
          ⟨_, mem3.2 (Or.inl rfl)⟩ fun z hz => mem3.1 hz)
      · exact .refl _
      · exact .refl _
      · exact .backtrack (ht m).symm (.cons (ht w).symm .nil)
      · exact .backtrack (ht m).symm .nil
      · exact absurd rfl h.1
      · exact absurd rfl h.1
  have : Nonempty W := ⟨t⟩
  exact ⟨⟨fun a b => ⟨c a b⟩⟩, fun v p => (key p).trans (key .nil).symm⟩

lemma oneRelator_boundedDegree [Finite V] :
    BoundedDegree (oneSkeleton (oneRelator Θ hΘ).coneModel) := by
  have : Finite (V ⊕ PUnit.{u + 1}) := inferInstance
  have hf : (Set.univ : Set (V ⊕ PUnit.{u + 1})).Finite := Set.finite_univ
  exact ⟨hf.toFinset.card, fun v => by
    rw [← Set.encard_coe_eq_coe_finsetCard, hf.coe_toFinset]
    exact Set.encard_le_encard (Set.subset_univ _)⟩

/-! ### The hexagon -/

/-- The cycle with six vertices. -/
def hexagon : SimpleGraph (ZMod 6) where
  Adj a b := b = a + 1 ∨ a = b + 1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

lemma hexagon_connected : hexagon.Connected := by
  have h : ∀ (n : ℕ) (a : ZMod 6), hexagon.Reachable a (a + n) := fun n a => by
    induction n with
    | zero => rw [Nat.cast_zero, add_zero]
    | succ n ih => exact ih.trans (SimpleGraph.Adj.reachable (Or.inl (by push_cast; ring)))
  refine ⟨fun a b => ?_⟩
  have := h (b - a).val a
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

/-- The hexagon as a family of one circle. -/
abbrev hexFamily : RelatorFamily hexagon := oneRelator hexagon hexagon_connected

/-- The relator is a circle. -/
def hexCircles : hexFamily.Circles where
  len _ := 6
  three_le _ := by norm_num
  e _ := Equiv.refl _
  adj _ _ _ := Iff.rfl

/-- The hypotheses of the three clauses of Theorem 4.1, and of Lemma 4.2, hold for the
hexagon. -/
theorem theorem_4_1_example : BoundedDegree (oneSkeleton hexFamily.coneModel) ∧
    IsSimplyConnected hexFamily.coneModel ∧ hexFamily.diskComplex.SatisfiesC hexFamily.IsPiece 6 ∧
    hexFamily.diskComplex.SatisfiesC hexFamily.IsPiece 4 ∧
    hexFamily.diskComplex.SatisfiesT4 hexFamily.IsPiece ∧
    hexCircles.polygonModel.SatisfiesC hexFamily.IsPiece 4 ∧
    hexCircles.polygonModel.SatisfiesT4 hexFamily.IsPiece :=
  ⟨oneRelator_boundedDegree, oneRelator_cone_isSimplyConnected,
    satisfiesC_of_no_piece (X := hexFamily.diskComplex) oneRelator_no_piece 6,
    satisfiesC_of_no_piece (X := hexFamily.diskComplex) oneRelator_no_piece 4,
    satisfiesT4_of_no_piece (X := hexFamily.diskComplex) oneRelator_no_piece,
    satisfiesC_of_no_piece (X := hexCircles.polygonModel) oneRelator_no_piece 4,
    satisfiesT4_of_no_piece (X := hexCircles.polygonModel) oneRelator_no_piece⟩

/-! ### The hexagon as a 2-complex, in Hoda's convention -/

/-- The reading that starts `n` steps later. -/
def shift {X : TwoComplex V} (c : X.Reading) (n : ℕ) : X.Reading :=
  ⟨c.1, if c.2.2 then c.2.1 + n else c.2.1 - n, c.2.2⟩

lemma shift_path {X : TwoComplex V} (c : X.Reading) (n j : ℕ) :
    X.path (shift c n) j = X.path c (n + j) := by
  obtain ⟨f, k, b⟩ := c
  cases b
  · show X.rev (X.bd f (k - (n : ZMod (X.len f)) - (j : ZMod (X.len f)))) =
      X.rev (X.bd f (k - ((n + j : ℕ) : ZMod (X.len f))))
    congr 2; push_cast; ring
  · show X.bd f (k + (n : ZMod (X.len f)) + (j : ZMod (X.len f))) =
      X.bd f (k + ((n + j : ℕ) : ZMod (X.len f)))
    congr 1; push_cast; ring

/-- If the first side determines the reading, then the conditions `C(p)` and `T(q)` hold. -/
lemma hoda_of_injective {X : TwoComplex V} (hI : X.Immersed)
    (h : ∀ c c' : X.Reading, X.path c 0 = X.path c' 0 → c = c') (p q : ℕ) :
    X.HodaC p ∧ X.HodaT q := by
  refine ⟨⟨hI, fun r _ D => ?_⟩, hI, fun r _ _ J => ⟨0, ?_⟩⟩
  · have hr : 0 < r := by
      by_contra h0
      obtain rfl : r = 0 := by omega
      exact absurd (D.node_zero.symm.trans D.node_last) (X.len_pos _).ne
    have h1 := D.arc 0 hr 0 (by have := D.node_lt 0 hr; omega)
    have h2 : shift D.centre (D.node 0) = D.petal 0 := h _ _ (by rw [shift_path]; exact h1)
    refine ⟨0, hr, congrArg (fun c => X.len c.1) h2, fun j => ?_⟩
    rw [← shift_path, h2]
  · have h1 : X.path (J.petal (0 + 1)).flip 0 = J.spoke (0 + 1) := by
      rw [TwoComplex.flip_path, J.enter, X.rev_rev]
    have h2 : shift (J.petal 0) 1 = (J.petal (0 + 1)).flip :=
      h _ _ (by rw [shift_path, h1]; exact J.leave 0)
    refine ⟨congrArg (fun c => X.len c.1) h2, fun j => ?_⟩
    rw [← shift_path, h2]

/-- The hexagon with one 2-cell. -/
abbrev hexDisk : TwoComplex (ZMod 6) := hexCircles.polygonModel

/-- The edge from `a` to `a + 1`. -/
def hexUp (a : ZMod 6) : hexagon.Dart := ⟨(a, a + 1), Or.inl rfl⟩

/-- The path of `n` steps upwards. -/
def ups : ℕ → ZMod 6 → List hexagon.Dart
  | 0, _ => []
  | n + 1, a => hexUp a :: ups n (a + 1)

lemma ups_append (m n : ℕ) (a : ZMod 6) : ups (m + n) a = ups m a ++ ups n (a + m) := by
  induction m generalizing a with
  | zero => simp [ups]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by ring, ups, ups, ih, List.cons_append]
    congr 3; push_cast; ring

lemma ups_homotopic {n : ℕ} (a : ZMod 6) {l l' : List hexagon.Dart}
    (h : hexDisk.Homotopic (a + n) l l') : hexDisk.Homotopic a (ups n a ++ l) (ups n a ++ l') := by
  induction n generalizing a with
  | zero => simpa [ups] using h
  | succ n ih =>
    exact TwoComplex.Homotopic.cons (X := hexDisk) (d := hexUp a)
      (ih (a + 1) (by convert h using 1; push_cast; ring))

lemma add_five (b : ZMod 6) : b + 1 + ((5 : ℕ) : ZMod 6) = b := by revert b; decide

lemma add_six (b : ZMod 6) : b + ((6 : ℕ) : ZMod 6) = b := by revert b; decide

lemma boundary_hexDisk (a : ZMod 6) :
    (hexDisk.boundary ⟨PUnit.unit, a, true⟩ : List hexagon.Dart) = ups 6 a := by
  have h : ∀ a : ZMod 6, ((List.range 6).map fun j : ℕ => hexUp (a + (j : ZMod 6))) = ups 6 a := by
    decide
  exact h a

lemma src_hexDisk (a : ZMod 6) : hexDisk.src (hexDisk.path ⟨PUnit.unit, a, true⟩ 0) = a := by
  revert a; decide

lemma hexUp_ne (a : ZMod 6) : hexUp (a + 1) ≠ (hexUp a).symm := by revert a; decide

lemma hexUp_inj (k k' : ZMod 6) (b b' : Bool)
    (h : (if b then hexUp (k + ((0 : ℕ) : ZMod 6)) else (hexUp (k - ((0 : ℕ) : ZMod 6))).symm) =
      if b' then hexUp (k' + ((0 : ℕ) : ZMod 6)) else (hexUp (k' - ((0 : ℕ) : ZMod 6))).symm) :
    k = k' ∧ b = b' := by
  revert k k' b b'; decide

/-- The way around the hexagon is trivial. -/
lemma ups_six (a : ZMod 6) (l : List hexagon.Dart) : hexDisk.Homotopic a (ups 6 a ++ l) l := by
  have h := TwoComplex.Homotopic.face (X := hexDisk) ⟨PUnit.unit, a, true⟩ l
  rwa [boundary_hexDisk, src_hexDisk] at h

theorem hexDisk_isSimplyConnected : hexDisk.IsSimplyConnected := by
  have hg : hexDisk.graph = hexagon := by
    ext a b
    constructor
    · rintro ⟨-, d, rfl, rfl⟩; exact d.adj
    · intro h; exact ⟨h.ne, ⟨(a, b), h⟩, rfl, rfl⟩
  refine ⟨by rw [hg]; exact hexagon_connected, ?_⟩
  -- each path is homotopic to a path upwards
  have key : ∀ {v w l}, hexDisk.IsPath v l w → ∃ n : ℕ, w = v + n ∧ hexDisk.Homotopic v l (ups n v) := by
    intro v w l h
    induction h with
    | nil v => exact ⟨0, by simp, .refl _ _⟩
    | @cons w d l _ ih =>
      obtain ⟨n, h1, h2⟩ := ih
      obtain ⟨⟨a, b⟩, h⟩ := d
      have h3 := TwoComplex.Homotopic.cons (X := hexDisk) (d := ⟨(a, b), h⟩) h2
      rcases h with h | h
      · obtain rfl : b = a + 1 := h
        exact ⟨n + 1, h1.trans (by show a + 1 + n = a + ((n + 1 : ℕ) : ZMod 6); push_cast; ring), h3⟩
      · obtain rfl : a = b + 1 := h
        refine ⟨5 + n, h1.trans ?_, h3.trans ?_⟩
        · show b + n = b + 1 + ((5 + n : ℕ) : ZMod 6)
          have : (1 + 5 : ZMod 6) = 0 := by decide
          push_cast
          linear_combination (-1 : ZMod 6) * this
        · -- go once around
          have h4 := (ups_six (b + 1) (⟨(b + 1, b), Or.inr rfl⟩ :: ups n b)).symm
          refine h4.trans ?_
          have e : ups 6 (b + 1) ++ (⟨(b + 1, b), Or.inr rfl⟩ :: ups n b) =
              ups 5 (b + 1) ++ (hexUp b :: (hexDisk.rev (hexUp b)) :: ups n b) := by
            have e1 : ups 6 (b + 1) = ups 5 (b + 1) ++ [hexUp b] := by
              refine (ups_append 5 1 (b + 1)).trans ?_
              rw [add_five]; rfl
            rw [e1, List.append_assoc]; rfl
          have e5 := add_five b
          rw [e]
          have h5 := ups_homotopic (n := 5) (b + 1) (l := hexUp b :: hexDisk.rev (hexUp b) :: ups n b)
            (l' := ups n b) (by
              rw [e5]; exact TwoComplex.Homotopic.backtrack (X := hexDisk) (hexUp b) (ups n b))
          have e6 : ups (5 + n) (b + 1) = ups 5 (b + 1) ++ ups n b := by rw [ups_append, e5]
          show hexDisk.Homotopic (b + 1) _ (ups (5 + n) (b + 1))
          rw [e6]
          exact h5
  intro v l hl
  obtain ⟨n, h1, h2⟩ := key hl
  have h3 : (n : ZMod 6) = 0 := by simpa using h1
  obtain ⟨m, rfl⟩ := (ZMod.natCast_eq_zero_iff _ _).1 h3
  refine h2.trans ?_
  clear h1 h2 h3 hl
  induction m with
  | zero => exact .refl _ _
  | succ m ih =>
    rw [show 6 * (m + 1) = 6 + 6 * m by ring, ups_append]
    refine (ups_six v _).trans ?_
    rw [add_six]; exact ih

/-- The hypotheses of Proposition 4.3 hold for the hexagon with one 2-cell. -/
theorem proposition_4_3_example : hexDisk.IsSimplyConnected ∧ hexDisk.HodaC 4 ∧ hexDisk.HodaT 4 ∧
    ∃ N : ℕ, (∀ v, {d | hexDisk.src d = v}.encard ≤ N) ∧
      (∀ v, {f | ∃ k, hexDisk.src (hexDisk.bd f k) = v}.encard ≤ N) ∧ ∀ f, hexDisk.len f ≤ N := by
  have h := hoda_of_injective (X := hexDisk) (fun _ k => hexUp_ne k) (by
    rintro ⟨⟨⟩, k, b⟩ ⟨⟨⟩, k', b'⟩ h
    obtain ⟨rfl, rfl⟩ := hexUp_inj k k' b b' h
    rfl) 4 4
  refine ⟨hexDisk_isSimplyConnected, h.1, h.2, 36, fun v => ?_, fun v => ?_, fun _ => by
    show 6 ≤ 36; norm_num⟩
  · refine (Set.encard_le_encard_of_injOn (f := fun d : hexagon.Dart => d.toProd)
      (t := (Finset.univ : Finset (ZMod 6 × ZMod 6))) (fun _ _ => by simp) fun a _ b _ h =>
      SimpleGraph.Dart.ext _ _ h).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]; decide
  · refine (Set.encard_le_encard (t := {PUnit.unit}) fun _ _ => rfl).trans ?_
    rw [Set.encard_singleton]; norm_num

end PropA.Examples
