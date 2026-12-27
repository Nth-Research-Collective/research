import FamilyShort

/-!
# Simple connectivity for relator systems of families

If the cone model is simply connected, then the relator system of the full relators has the
property `Good`. This property passes to smaller subsets of the relators that contain all immersed
cycles.
-/

open List

universe u

namespace PropA

namespace RelatorFamily

variable {V : Type u} {Θ : SimpleGraph V} {F : RelatorFamily Θ}

lemma conn_univ (F : RelatorFamily Θ) : F.Conn fun _ => Set.univ := by
  rintro i ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨p⟩ := (F.connected i).preconnected x y
  induction p with
  | nil => exact .refl _
  | cons h p ih =>
    exact (SimpleGraph.Adj.reachable (G := (F.graph i).induce Set.univ) (u := ⟨_, hx⟩)
      (v := ⟨_, trivial⟩) h).trans (ih trivial hy)

/-- The relator system of the full relators. -/
abbrev full (F : RelatorFamily Θ) : RelSys V Θ.Dart := sys (fun _ => Set.univ) (conn_univ F)

section Pass

variable {C : ∀ i, Set (F.R i)} {hC : F.Conn C}

lemma path_iff {v w : V} {l : List Θ.Dart} : (sys C hC).Path v l w ↔ (full F).Path v l w := by
  constructor <;>
  · intro h
    induction h with
    | nil => exact .nil _
    | cons _ ih => exact .cons ih

lemma exists_walk_path {v w : V} (p : Θ.Walk v w) : (sys C hC).Path v p.darts w := by
  induction p with
  | nil => exact .nil _
  | cons h p ih => exact RelSys.Path.cons (S := sys C hC) (d := ⟨(_, _), h⟩) ih

/-- A closed path in a full relator is trivial for the smaller system. -/
lemma loop_hom (H : ∀ {i} {x : F.R i} {d l},
      (full F).Run (.inl ⟨i, x, trivial⟩) (d :: l) (.inl ⟨i, x, trivial⟩) →
      IsRed (full F).rev ((d :: l) ++ [d]) →
      ∃ hx : x ∈ C i, (sys C hC).Run (.inl ⟨i, x, hx⟩) (d :: l) (.inl ⟨i, x, hx⟩)) (n : ℕ) :
    ∀ {i} {x : F.R i} {l}, l.length ≤ n → IsRed (full F).rev l →
      (full F).Run (.inl ⟨i, x, trivial⟩) l (.inl ⟨i, x, trivial⟩) → ∀ m,
      (sys C hC).Hom (F.map i x) (l ++ m) m := by
  induction n with
  | zero => intro i x l hl _ _ m; rw [length_eq_zero_iff.1 (Nat.le_zero.1 hl)]; exact .refl _ _
  | succ n ih =>
    intro i x l hl hred hr m
    rcases l with - | ⟨d, l⟩
    · exact .refl _ _
    by_cases hc : IsRed (full F).rev ((d :: l) ++ [d])
    · obtain ⟨hx, h⟩ := H hr hc
      exact RelSys.Hom.loop m h
    · obtain ⟨k, rfl⟩ := exists_strip (full F).rev_rev SimpleGraph.Dart.symm_ne hred hc
      obtain ⟨y, k1, k2⟩ := RelSys.run_cons.1 hr
      obtain ⟨z, h2, h3⟩ := RelSys.run_append.1 k2
      have h3 := (full F).E_rev (RelSys.run_single.1 h3)
      rw [(full F).rev_rev] at h3
      obtain rfl := (full F).E_fun k1 h3
      obtain ⟨-, ⟨y', hy'⟩, e⟩ := inside_of_run (RelSys.run_single.2 k1)
      have h1 : (full F).E (.inl ⟨i, x, trivial⟩) d (.inl ⟨i, y', trivial⟩) := by
        have := k1; rwa [e] at this
      have h2' : (full F).Run (.inl ⟨i, y', trivial⟩) k (.inl ⟨i, y', trivial⟩) := by
        have := h2; rwa [e] at this
      have h4 := ih (x := y') (by simp at hl; omega) (isRed_append.1 hred.tail).1 h2'
        ((full F).rev d :: m)
      rw [show F.map i y' = d.snd from (RelSys.E_tgt h1).symm] at h4
      have h5 := RelSys.Hom.cons (S := sys C hC) (d := d) h4
      have h6 : (sys C hC).Hom d.fst _ m := h5.trans (RelSys.Hom.back (S := sys C hC) d m)
      rw [show F.map i x = d.fst from ((full F).E_src h1).symm]
      simpa using h6

lemma hom_pass (H : ∀ {i} {x : F.R i} {d l},
      (full F).Run (.inl ⟨i, x, trivial⟩) (d :: l) (.inl ⟨i, x, trivial⟩) →
      IsRed (full F).rev ((d :: l) ++ [d]) →
      ∃ hx : x ∈ C i, (sys C hC).Run (.inl ⟨i, x, hx⟩) (d :: l) (.inl ⟨i, x, hx⟩)) {v : V}
    {l l' : List Θ.Dart} (h : (full F).Hom v l l') : (sys C hC).Hom v l l' := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons _ ih => exact .cons ih
  | back d l => exact .back d l
  | @loop x l m h =>
    have hrun : (full F).Run x l x := h
    have h1 := ((path_iff (hC := hC)).2 hrun.path).hom_red.append_right m
    refine h1.trans ?_
    rcases x with ⟨i, x, hx⟩ | ⟨d, hd⟩
    · exact loop_hom H _ le_rfl (isRed_red _) (RelSys.Run.red hrun) m
    · rw [show red (sys C hC).rev l = [] from
        red_edge (hC := conn_univ F) (RelSys.Run.red hrun) (isRed_red _)]
      exact .refl _ _

/-- The property `Good` of the system, from simple connectivity. -/
lemma good_mk (hΘ : Θ.Connected) (hv : ∀ v, ∃ w, Θ.Adj v w)
    (h : ∀ v l, (sys C hC).Path v l v → (sys C hC).Hom v l []) : (sys C hC).Good := by
  have hedge : ∀ d, ∃ x y, (sys C hC).E x d y := fun d => by
    by_cases hd : F.Cov C d
    · obtain ⟨i, x, y, hx, hy, h, rfl⟩ := hd
      exact ⟨_, _, .rel hx hy h rfl⟩
    · exact ⟨_, _, .edge hd (fun h => hd (by simpa using h.symm)) rfl⟩
  refine ⟨hedge, fun v => ?_, ?_, fun v w => ?_, h⟩
  · obtain ⟨w, hw⟩ := hv v
    obtain ⟨x, y, h⟩ := hedge ⟨(v, w), hw⟩
    exact ⟨x, ((sys C hC).E_src h).symm⟩
  · rintro (⟨i, x, hx⟩ | ⟨e, d, hd, rfl⟩)
    · exact ⟨.inl ⟨i, x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨d, hd⟩, rfl⟩
  · obtain ⟨p⟩ := hΘ.preconnected v w
    exact ⟨_, exists_walk_path p⟩

/-- The property `Good` passes to a smaller system that contains all immersed cycles. -/
theorem good_pass (hΘ : Θ.Connected) (hv : ∀ v, ∃ w, Θ.Adj v w)
    (h : ∀ v l, (full F).Path v l v → (full F).Hom v l []) (H : ∀ {i} {x : F.R i} {d l},
      (full F).Run (.inl ⟨i, x, trivial⟩) (d :: l) (.inl ⟨i, x, trivial⟩) →
      IsRed (full F).rev ((d :: l) ++ [d]) →
      ∃ hx : x ∈ C i, (sys C hC).Run (.inl ⟨i, x, hx⟩) (d :: l) (.inl ⟨i, x, hx⟩)) :
    (sys C hC).Good :=
  good_mk hΘ hv fun v l hl => hom_pass H (h v l (path_iff.1 hl))

end Pass

/-! ### The cone model -/

section Cone

lemma pair_sub {α : Type*} {inst : DecidableEq α} {a b : α} {t : Finset α}
    (h : ({a, b} : Finset α) ⊆ t) : a ∈ t ∧ b ∈ t :=
  ⟨h (Finset.mem_insert_self _ _), h (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩

lemma triple_sub {α : Type*} {inst : DecidableEq α} {a b c : α} {t : Finset α}
    (h : ({a, b, c} : Finset α) ⊆ t) : a ∈ t ∧ b ∈ t ∧ c ∈ t :=
  ⟨h (Finset.mem_insert_self _ _), pair_sub ((Finset.subset_insert _ _).trans h)⟩

variable (F)

/-- The base point of a relator. -/
noncomputable def bp (i : F.ι) : F.R i := (F.connected i).nonempty.some

/-- The position of a vertex of a relator. -/
abbrev ps {F : RelatorFamily Θ} {i : F.ι} (x : F.R i) : (full F).P := .inl ⟨i, x, trivial⟩

lemma exists_gam (i : F.ι) (x : F.R i) : ∃ l, (full F).Run (ps (F.bp i)) l (ps x) :=
  (full F).conn (x := ps (F.bp i)) (y := ps x) rfl

noncomputable def gam {i : F.ι} (x : F.R i) : List Θ.Dart := (F.exists_gam i x).choose
lemma gam_run {i : F.ι} (x : F.R i) : (full F).Run (ps (F.bp i)) (F.gam x) (ps x) :=
  (F.exists_gam i x).choose_spec

variable {F}

lemma adj_ll {v w : V} (h : (oneSkeleton F.coneModel).Adj (.inl v) (.inl w)) : Θ.Adj v w := by
  have hne : v ≠ w := fun e => h.1 (by rw [e])
  rcases h.2.2 with ⟨a, b, h1, h2⟩ | ⟨i, x, y, h1, h2⟩
  · obtain ⟨e1, e2⟩ := pair_sub h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq] at e1 e2
    rcases h1 with rfl | h1
    · rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> exact absurd rfl hne
    · rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
      exacts [absurd rfl hne, h1, h1.symm, absurd rfl hne]
  · obtain ⟨e1, e2⟩ := pair_sub h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      false_or] at e1 e2
    rcases h1 with rfl | h1
    · rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> exact absurd rfl hne
    · have h1 := (F.map i).map_adj h1
      rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl
      exacts [absurd rfl hne, h1, h1.symm, absurd rfl hne]

lemma adj_rl {i : F.ι} {w : V} (h : (oneSkeleton F.coneModel).Adj (.inr i) (.inl w)) :
    ∃ x, F.map i x = w := by
  rcases h.2.2 with ⟨a, b, h1, h2⟩ | ⟨j, x, y, h1, h2⟩
  · have e1 := (pair_sub h2).1
    simp at e1
  · obtain ⟨e1, e2⟩ := pair_sub h2
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      false_or, or_false, Sum.inr.injEq] at e1 e2
    subst e1
    rcases e2 with rfl | rfl
    exacts [⟨x, rfl⟩, ⟨y, rfl⟩]

/-- The edge path in the base for an edge of the cone model. -/
noncomputable def stp : ∀ {a c : V ⊕ F.ι}, (oneSkeleton F.coneModel).Adj a c → List Θ.Dart
  | .inl v, .inl w, h => [⟨(v, w), adj_ll h⟩]
  | .inr _, .inl _, h => F.gam (adj_rl h).choose
  | .inl _, .inr _, h => inv (full F).rev (F.gam (adj_rl h.symm).choose)
  | .inr _, .inr _, _ => []

/-- The vertex of the base for a vertex of the cone model. -/
noncomputable def cbase : V ⊕ F.ι → V := Sum.elim id fun i => F.map i (F.bp i)

lemma stp_rl {i : F.ι} {x : F.R i} (h : (oneSkeleton F.coneModel).Adj (.inr i) (.inl (F.map i x))) :
    (full F).Run (ps (F.bp i)) (stp h) (ps x) := by
  have := (adj_rl h).choose_spec
  have h1 := F.gam_run (adj_rl h).choose
  rw [map_inj this] at h1
  show (full F).Run _ (F.gam (adj_rl h).choose) _
  convert h1 using 2
  exact map_inj this

lemma stp_symm {a c : V ⊕ F.ι} (h : (oneSkeleton F.coneModel).Adj a c) :
    stp h.symm = inv (full F).rev (stp h) := by
  rcases a with v | i <;> rcases c with w | j
  · rfl
  · exact (inv_inv (full F).rev_rev _).symm
  · rfl
  · rfl

lemma not_adj_rr {i j : F.ι} : ¬ (oneSkeleton F.coneModel).Adj (.inr i) (.inr j) := by
  intro h
  have hne : i ≠ j := fun e => h.1 (by rw [e])
  rcases h.2.2 with ⟨a, b, h1, h2⟩ | ⟨k, x, y, h1, h2⟩
  · have e1 := (pair_sub h2).1
    simp at e1
  · obtain ⟨e1, e2⟩ := pair_sub h2
    simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false,
      Sum.inr.injEq] at e1 e2
    exact hne (e1.trans e2.symm)

lemma stp_path {a c : V ⊕ F.ι} (h : (oneSkeleton F.coneModel).Adj a c) :
    (full F).Path (cbase a) (stp h) (cbase c) := by
  rcases a with v | i <;> rcases c with w | j
  · exact RelSys.Path.cons (S := full F) (d := ⟨(v, w), adj_ll h⟩) (.nil _)
  · obtain ⟨x, rfl⟩ := adj_rl h.symm
    have := (stp_rl h.symm).inv.path
    rwa [← stp_symm] at this
  · obtain ⟨x, rfl⟩ := adj_rl h
    exact (stp_rl h).path
  · exact absurd h not_adj_rr

/-- The edges of a cone are paths in the relator. -/
lemma stp_run {i : F.ι} {x y : F.R i} (hxy : x = y ∨ (F.graph i).Adj x y) {a c : V ⊕ F.ι}
    {p q : F.R i} (ha : (a = .inr i ∧ p = F.bp i) ∨ (a = .inl (F.map i p) ∧ (p = x ∨ p = y)))
    (hc : (c = .inr i ∧ q = F.bp i) ∨ (c = .inl (F.map i q) ∧ (q = x ∨ q = y)))
    (h : (oneSkeleton F.coneModel).Adj a c) : (full F).Run (ps p) (stp h) (ps q) := by
  rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, hp⟩ <;> rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hq⟩
  · exact absurd h not_adj_rr
  · exact stp_rl h
  · have := (stp_rl h.symm).inv
    rwa [← stp_symm] at this
  · have hpq : (F.graph i).Adj p q := by
      have hne : p ≠ q := by rintro rfl; exact h.1 rfl
      rcases hxy with rfl | hxy
      · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> exact absurd rfl hne
      · rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        exacts [absurd rfl hne, hxy, hxy.symm, absurd rfl hne]
    exact RelSys.run_single.2 (SE.rel (C := fun _ => Set.univ) trivial trivial hpq rfl)

/-- The edge path in the base for a walk in the cone model. -/
noncomputable def wimg : ∀ {a c : V ⊕ F.ι}, (oneSkeleton F.coneModel).Walk a c → List Θ.Dart
  | _, _, .nil => []
  | _, _, .cons h p => stp h ++ wimg p

lemma wimg_hom {a c : V ⊕ F.ι} {p q : (oneSkeleton F.coneModel).Walk a c}
    (h : EdgeHomotopic F.coneModel p q) : (full F).Hom (cbase a) (wimg p) (wimg q) := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons h _ ih => exact (stp_path h).hom_append ih
  | backtrack h p =>
    show (full F).Hom _ (stp h ++ (stp h.symm ++ wimg p)) _
    have h1 := ((stp_path h).append (stp_path h.symm)).hom_red
    rw [stp_symm h, red_append_inv (full F).rev_rev] at h1
    have := h1.append_right (wimg p)
    rwa [append_assoc, ← stp_symm h] at this
  | @triangle a b c d h₁ h₂ h₃ p hf =>
    show (full F).Hom _ (stp h₁ ++ (stp h₂ ++ wimg p)) (stp h₃ ++ wimg p)
    rcases hf.2 with ⟨v, w, h1, h2⟩ | ⟨i, x, y, h1, h2⟩
    · -- three different vertices are not in a set with two elements
      exfalso
      obtain ⟨e1, e2, e3⟩ := triple_sub h2
      simp only [Finset.mem_insert, Finset.mem_singleton] at e1 e2 e3
      have n1 := h₁.1; have n2 := h₂.1; have n3 := h₃.1
      rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> rcases e3 with rfl | rfl <;>
        first | exact n1 rfl | exact n2 rfl | exact n3 rfl
    · obtain ⟨e1, e2, e3⟩ := triple_sub h2
      have key : ∀ {z : V ⊕ F.ι}, (z = .inr i ∨ z = .inl (F.map i x) ∨ z = .inl (F.map i y)) →
          ∃ p : F.R i, (z = .inr i ∧ p = F.bp i) ∨ (z = .inl (F.map i p) ∧ (p = x ∨ p = y)) := by
        intro z hz
        rcases hz with rfl | rfl | rfl
        exacts [⟨_, Or.inl ⟨rfl, rfl⟩⟩, ⟨x, Or.inr ⟨rfl, Or.inl rfl⟩⟩,
          ⟨y, Or.inr ⟨rfl, Or.inr rfl⟩⟩]
      obtain ⟨pa, ha⟩ := key (by simpa using e1)
      obtain ⟨pb, hb⟩ := key (by simpa using e2)
      obtain ⟨pc, hc⟩ := key (by simpa using e3)
      have r1 := (stp_run h1 ha hb h₁).append (stp_run h1 hb hc h₂)
      have := RelSys.Run.hom r1 (stp_run h1 ha hc h₃) (wimg p)
      rw [append_assoc] at this
      have e : (full F).pt (ps pa) = cbase a := by
        rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, -⟩ <;> rfl
      rwa [e] at this

/-- Edge paths of the base are walks in the cone model. -/
lemma exists_cone_walk {v w : V} {l : List Θ.Dart} (h : (full F).Path v l w) :
    ∃ p : (oneSkeleton F.coneModel).Walk (.inl v) (.inl w), wimg p = l := by
  induction h with
  | nil => exact ⟨.nil, rfl⟩
  | @cons w d l _ ih =>
    obtain ⟨p, rfl⟩ := ih
    have h : (oneSkeleton F.coneModel).Adj (.inl d.fst) (.inl d.snd) :=
      ⟨fun e => d.adj.ne (Sum.inl.inj e), by simp, Or.inl ⟨d.fst, d.snd, Or.inr d.adj, fun z hz =>
        by simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢; exact hz⟩⟩
    exact ⟨.cons h p, rfl⟩

/-- The full relator system over a simply connected cone model. -/
theorem hom_of_cone (h : IsSimplyConnected F.coneModel) (v : V) (l : List Θ.Dart)
    (hl : (full F).Path v l v) : (full F).Hom v l [] := by
  obtain ⟨p, rfl⟩ := exists_cone_walk hl
  exact wimg_hom (h.2 _ p)

end Cone

end RelatorFamily

end PropA
