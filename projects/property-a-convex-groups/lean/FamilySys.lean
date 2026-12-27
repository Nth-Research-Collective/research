import RelNerve

/-!
# The relator system of a family of relators

`F.sys C hC` has the positions of the subsets `C i` of the relators. Each oriented edge of the base
that is not in one of these subsets is a relator of its own.
-/

open List

universe u

namespace PropA

namespace RelatorFamily

variable {V : Type u} {Θ : SimpleGraph V} (F : RelatorFamily Θ)

/-- The edge is in one of the sets `C i`. -/
def Cov (C : ∀ i, Set (F.R i)) (d : Θ.Dart) : Prop :=
  ∃ i x y, x ∈ C i ∧ y ∈ C i ∧ ∃ h : (F.graph i).Adj x y, d = (F.map i).mapDart ⟨(x, y), h⟩

variable {F} in
lemma Cov.symm {C : ∀ i, Set (F.R i)} {d : Θ.Dart} (h : F.Cov C d) : F.Cov C d.symm := by
  obtain ⟨i, x, y, hx, hy, h, rfl⟩ := h
  exact ⟨i, y, x, hy, hx, h.symm, rfl⟩

/-- The positions. -/
abbrev Pos (C : ∀ i, Set (F.R i)) : Type u := (Σ i, C i) ⊕ {d : Θ.Dart // ¬ F.Cov C d}

/-- The reading of an edge. -/
inductive SE (C : ∀ i, Set (F.R i)) : F.Pos C → Θ.Dart → F.Pos C → Prop
  | rel {i} {x y : F.R i} (hx : x ∈ C i) (hy : y ∈ C i) (h : (F.graph i).Adj x y) {d : Θ.Dart}
      (hd : d = (F.map i).mapDart ⟨(x, y), h⟩) : SE C (.inl ⟨i, x, hx⟩) d (.inl ⟨i, y, hy⟩)
  | edge {d e : Θ.Dart} (hd : ¬ F.Cov C d) (he : ¬ F.Cov C e) (h : e = d.symm) :
      SE C (.inr ⟨d, hd⟩) d (.inr ⟨e, he⟩)

variable {F}

lemma SE.symm {C : ∀ i, Set (F.R i)} {p q : F.Pos C} {d : Θ.Dart} (h : F.SE C p d q) :
    F.SE C q d.symm p := by
  cases h with
  | rel hx hy h hd => exact .rel hy hx h.symm (by rw [hd]; rfl)
  | edge hd he h => subst h; exact .edge he hd (SimpleGraph.Dart.symm_symm _).symm

lemma map_inj {i : F.ι} {x y : F.R i} (h : F.map i x = F.map i y) : x = y := F.injective i h

variable (F)

/-- The graph on the subset `C i` is preconnected. -/
def Conn (C : ∀ i, Set (F.R i)) : Prop := ∀ i, ((F.graph i).induce (C i)).Preconnected

variable {F}

/-- The relator system of the subsets `C i`. -/
def sys (C : ∀ i, Set (F.R i)) (hC : F.Conn C) : RelSys V Θ.Dart where
  src d := d.fst
  tgt d := d.snd
  rev d := d.symm
  rev_rev d := d.symm_symm
  src_rev _ := rfl
  P := F.Pos C
  R := {i // (C i).Nonempty} ⊕ {e : Sym2 V // ∃ d, ¬ F.Cov C d ∧ d.edge = e}
  pt := Sum.elim (fun p => F.map p.1 p.2.1) fun d => d.1.fst
  rel := Sum.map (fun p => ⟨p.1, _, p.2.2⟩) fun d => ⟨d.1.edge, d.1, d.2, rfl⟩
  E := F.SE C
  E_src h := by cases h with
    | rel hx hy h hd => rw [hd]; rfl
    | edge => rfl
  E_rev h := h.symm
  E_fun h h' := by
    cases h with
    | rel hx hy h hd =>
      cases h' with
      | rel hx hy h hd' =>
        rw [hd] at hd'
        have := congrArg (fun d => d.snd) hd'
        obtain rfl := map_inj this
        rfl
    | edge hd he h => cases h' with
      | edge hd he h' => subst h h'; rfl
  E_rel h := by
    cases h with
    | rel hx hy h hd => rfl
    | edge hd he h =>
      subst h
      exact congrArg Sum.inr (Subtype.ext (SimpleGraph.Dart.edge_symm _).symm)
  conn := by
    rintro (⟨i, x, hx⟩ | ⟨d, hd⟩) (⟨j, y, hy⟩ | ⟨e, he⟩) h
    · obtain rfl : i = j := congrArg Subtype.val (Sum.inl.inj h)
      obtain ⟨p⟩ := hC i ⟨x, hx⟩ ⟨y, hy⟩
      have key : ∀ {a b : C i} (p : ((F.graph i).induce (C i)).Walk a b),
          ∃ l, RunE (F.SE C) (.inl ⟨i, a⟩) l (.inl ⟨i, b⟩) := fun p => by
        induction p with
        | nil => exact ⟨[], .nil _⟩
        | @cons a b c hab p ih =>
          obtain ⟨l, hl⟩ := ih
          exact ⟨_, .cons (.rel a.2 b.2 hab rfl) hl⟩
      exact key p
    · cases h
    · cases h
    · have h1 : d.edge = e.edge := congrArg Subtype.val (Sum.inr.inj h)
      rcases (SimpleGraph.dart_edge_eq_iff d e).1 h1 with rfl | h2
      · exact ⟨[], .nil _⟩
      · exact ⟨[d], .cons (.edge hd he (by rw [h2, SimpleGraph.Dart.symm_symm])) (.nil _)⟩

variable {C : ∀ i, Set (F.R i)} {hC : F.Conn C}

/-- Two positions over one vertex in one relator are equal. -/
lemma pos_ext {i : F.ι} {x y : C i} (h : (sys C hC).pt (.inl ⟨i, x⟩) = (sys C hC).pt (.inl ⟨i, y⟩)) :
    x = y := Subtype.ext (map_inj h)

/-- An edge that a relator position reads. -/
lemma reads_cov {p q : (sys C hC).P} {d : Θ.Dart} (h : (sys C hC).E p d q) :
    (∃ i x y, p = .inl ⟨i, x⟩ ∧ q = .inl ⟨i, y⟩ ∧ F.Cov C d) ∨
    ∃ hd, p = .inr ⟨d, hd⟩ := by
  cases h with
  | rel hx hy h hd => exact Or.inl ⟨_, _, _, rfl, rfl, _, _, _, hx, hy, h, hd⟩
  | edge hd he h => exact Or.inr ⟨hd, rfl⟩

/-- Two different positions that read the same edge are in different relators of the family. -/
lemma two_reads {p q : (sys C hC).P} (hpq : p ≠ q) {d : Θ.Dart} (h : (sys C hC).Reads p [d])
    (h' : (sys C hC).Reads q [d]) : ∃ i j x y, p = .inl ⟨i, x⟩ ∧ q = .inl ⟨j, y⟩ ∧ i ≠ j := by
  obtain ⟨p', h⟩ := h
  obtain ⟨q', h'⟩ := h'
  have h := RelSys.run_single.1 h
  have h' := RelSys.run_single.1 h'
  have e : (sys C hC).pt p = (sys C hC).pt q := ((sys C hC).E_src h).symm.trans ((sys C hC).E_src h')
  rcases reads_cov h with ⟨i, x, -, rfl, -, c⟩ | ⟨c, rfl⟩ <;>
    rcases reads_cov h' with ⟨j, y, -, rfl, -, c'⟩ | ⟨c', rfl⟩
  · refine ⟨i, j, x, y, rfl, rfl, ?_⟩
    rintro rfl
    exact hpq (by rw [pos_ext e])
  · exact absurd c c'
  · exact absurd c' c
  · exact absurd rfl hpq

/-- A position that is not a relator position reads no other edge. -/
lemma red_edge {d : Θ.Dart} {hd : ¬ F.Cov C d} {l : List Θ.Dart}
    (hl : (sys C hC).Run (.inr ⟨d, hd⟩) l (.inr ⟨d, hd⟩)) (hr : IsRed (sys C hC).rev l) :
    l = [] := by
  rcases l with - | ⟨e, l⟩
  · rfl
  obtain ⟨q, h1, h2⟩ := RelSys.run_cons.1 hl
  cases h1 with
  | edge _ he h =>
    subst h
    rcases l with - | ⟨f, l⟩
    · have := RelSys.run_nil.1 h2
      exact absurd (congrArg Subtype.val (Sum.inr.inj this)) (SimpleGraph.Dart.symm_ne d)
    · obtain ⟨q, h1, h2⟩ := RelSys.run_cons.1 h2
      cases h1 with
      | edge _ he h => exact absurd rfl (isChain_cons_cons.1 hr).1

/-! ### Bounds -/

/-- The number of positions is bounded if the cone model has bounded degree. -/
lemma sys_bounded (h : BoundedDegree (oneSkeleton F.coneModel)) :
    BoundedDegree Θ ∧ ∃ M, (sys C hC).Bounded M := by
  classical
  obtain ⟨D, hD⟩ := h
  have a1 : ∀ d : Θ.Dart, (oneSkeleton F.coneModel).Adj (.inl d.fst) (.inl d.snd) := fun d =>
    ⟨fun e => d.adj.ne (Sum.inl.inj e), by simp, Or.inl ⟨d.fst, d.snd, Or.inr d.adj, fun z hz => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; exact hz⟩⟩
  have a2 : ∀ i (x : F.R i), (oneSkeleton F.coneModel).Adj (.inl (F.map i x)) (.inr i) := fun i x =>
    ⟨by simp, by simp, Or.inr ⟨i, x, x, Or.inl rfl, by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; tauto⟩⟩
  have b1 : ∀ v, {d : Θ.Dart | d.fst = v}.encard ≤ D := fun v => by
    refine le_trans ?_ (hD (.inl v))
    refine Set.encard_le_encard_of_injOn (f := fun d => .inl d.snd) ?_ ?_
    · rintro d rfl; exact a1 d
    · rintro d rfl e he h
      exact SimpleGraph.Dart.ext _ _ (Prod.ext he.symm (Sum.inl.inj h))
  have b2 : ∀ i, (Set.univ : Set (F.R i)).encard ≤ D := fun i => by
    refine le_trans ?_ (hD (.inr i))
    refine Set.encard_le_encard_of_injOn (f := fun x => .inl (F.map i x)) ?_ ?_
    · intro x _; exact (a2 i x).symm
    · intro x _ y _ h; exact map_inj (Sum.inl.inj h)
  have b3 : ∀ v, {p : Σ i, C i | F.map p.1 p.2.1 = v}.encard ≤ D := fun v => by
    refine le_trans ?_ (hD (.inl v))
    refine Set.encard_le_encard_of_injOn (f := fun p => .inr p.1) ?_ ?_
    · rintro ⟨i, x⟩ rfl; exact a2 i x
    · rintro ⟨i, x⟩ hx ⟨j, y⟩ hy h
      obtain rfl : i = j := Sum.inr.inj h
      rw [show x = y from Subtype.ext (map_inj (hx.trans hy.symm))]
  refine ⟨⟨D, fun v => ?_⟩, D + D + 2, fun v => ?_, ?_⟩
  · refine le_trans ?_ (hD (.inl v))
    refine Set.encard_le_encard_of_injOn (f := .inl) ?_ (Sum.inl_injective.injOn)
    intro w hw; exact a1 ⟨(v, w), hw⟩
  · have : {x | (sys C hC).pt x = v} ⊆ Sum.inl '' {p : Σ i, C i | F.map p.1 p.2.1 = v} ∪
        Sum.inr '' {d : {d : Θ.Dart // ¬ F.Cov C d} | d.1.fst = v} := by
      rintro (p | d) h
      · exact Or.inl ⟨p, h, rfl⟩
      · exact Or.inr ⟨d, h, rfl⟩
    refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans ?_)
    have c1 := (Set.encard_image_le (Sum.inl : _ → F.Pos C) _).trans (b3 v)
    have c2 : {d : {d : Θ.Dart // ¬ F.Cov C d} | d.1.fst = v}.encard ≤ D := by
      refine le_trans ?_ (b1 v)
      exact Set.encard_le_encard_of_injOn (f := Subtype.val) (fun d hd => hd)
        Subtype.val_injective.injOn
    refine (add_le_add c1 ((Set.encard_image_le (Sum.inr : _ → F.Pos C) _).trans c2)).trans ?_
    norm_cast; omega
  · rintro (⟨i, hi⟩ | ⟨e, d, hd, rfl⟩)
    · have : {x | (sys C hC).rel x = .inl ⟨i, hi⟩} ⊆ (fun x : C i => .inl ⟨i, x⟩) '' Set.univ := by
        rintro (⟨j, x⟩ | d) h
        · obtain rfl : j = i := congrArg Subtype.val (Sum.inl.inj h)
          exact ⟨x, trivial, rfl⟩
        · cases h
      refine (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ?_)
      have c1 : (Set.univ : Set (C i)).encard ≤ D := le_trans
        (Set.encard_le_encard_of_injOn (f := Subtype.val) (fun _ _ => Set.mem_univ _)
          Subtype.val_injective.injOn) (b2 i)
      refine c1.trans ?_
      norm_cast; omega
    · have : {x | (sys C hC).rel x = .inr ⟨d.edge, d, hd, rfl⟩} ⊆
          {.inr ⟨d, hd⟩, .inr ⟨d.symm, fun h => hd h.symm⟩} := by
        rintro (p | e) h
        · cases h
        · have h1 : e.1.edge = d.edge := congrArg Subtype.val (Sum.inr.inj h)
          rcases (SimpleGraph.dart_edge_eq_iff _ _).1 h1 with h2 | h2
          · exact Or.inl (congrArg Sum.inr (Subtype.ext h2))
          · exact Or.inr (congrArg Sum.inr (Subtype.ext h2))
      refine (Set.encard_le_encard this).trans ((Set.encard_insert_le _ _).trans ?_)
      refine (add_le_add (Set.encard_singleton _).le le_rfl).trans ?_
      norm_cast; omega

end RelatorFamily

end PropA
