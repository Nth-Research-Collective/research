import FamilyCore
import Geometry

/-!
# Theorem 4.1

The relator systems of the three cases satisfy the conditions of `RelNerve.lean` and
`RelSquareSC.lean`.
-/

open List

universe u

namespace PropA

/-- A graph with one vertex. -/
lemma cancellation_of_subsingleton {V : Type u} [Subsingleton V] {G : SimpleGraph V}
    (hG : G.Connected) : CancellationConclusion G hG := by
  have hD : BoundedDegree G := ⟨0, fun v => by
    have : G.neighborSet v = ∅ := Set.eq_empty_of_forall_notMem fun w hw =>
      G.ne_of_adj hw (Subsingleton.elim _ _)
    rw [this, Set.encard_empty]; exact le_rfl⟩
  have h : IsHellyGraph G := ⟨hG, fun S _ => ⟨hG.nonempty.some, fun a _ => by
    rw [Subsingleton.elim hG.nonempty.some a.1, SimpleGraph.dist_self]; exact Nat.zero_le _⟩⟩
  have := IsHellyGraph.graphConclusion h hD
  exact ⟨this.2.1, this.2.2.2⟩

/-- A connected graph has one vertex, or each vertex has a neighbour. -/
lemma subsingleton_or {V : Type u} {G : SimpleGraph V} (hG : G.Connected) :
    Subsingleton V ∨ ∀ v, ∃ w, G.Adj v w := by
  by_cases h : Subsingleton V
  · exact Or.inl h
  · have := not_subsingleton_iff_nontrivial.1 h
    refine Or.inr fun v => ?_
    obtain ⟨w, hw⟩ := exists_ne v
    obtain ⟨p⟩ := hG.preconnected v w
    cases p with
    | nil => exact absurd rfl hw
    | cons h _ => exact ⟨_, h⟩

namespace RelatorFamily

variable {V : Type u} {Θ : SimpleGraph V} {F : RelatorFamily Θ}
variable {C : ∀ i, Set (F.R i)} {hC : F.Conn C}

lemma adj_iff_dart (v w : V) : Θ.Adj v w ↔ v ≠ w ∧ ∃ d : Θ.Dart, d.fst = v ∧ d.snd = w :=
  ⟨fun h => ⟨h.ne, ⟨(v, w), h⟩, rfl, rfl⟩, by rintro ⟨-, d, rfl, rfl⟩; exact d.adj⟩

/-- A closed path that is cyclically reduced is an immersed path, also across the base point. -/
lemma closed_chain {i : F.ι} {x : C i} {d : Θ.Dart} {l : List Θ.Dart}
    (h : (sys C hC).Run (.inl ⟨i, x⟩) (d :: l) (.inl ⟨i, x⟩))
    (hr : IsRed (sys C hC).rev ((d :: l) ++ [d])) :
    ((d :: l) ++ [d]).IsChain fun d e => d.snd = e.fst ∧ e ≠ d.symm := by
  obtain ⟨y, h1, -⟩ := RelSys.run_cons.1 h
  exact chain_of_run (h.append (RelSys.run_single.2 h1)) hr

/-- The graphical condition `C(p)`. -/
lemma short_of_disk {p : ℕ} (h : F.diskComplex.SatisfiesC F.IsPiece p) :
    F.Short C hC p fun l => ∃ c, F.diskComplex.boundary c = l where
  start hr hc := by
    obtain ⟨c, h1, -⟩ := exists_cycle (inside_of_run hr).1 (closed_chain hr hc)
    exact ⟨_, [], (append_nil _).symm, cons_ne_nil _ _, _, h1⟩
  short := by rintro _ ⟨c, rfl⟩; exact h c

/-- An immersed cycle of a full relator is in the core. -/
lemma core_run {i : F.ι} {x : F.R i} {d : Θ.Dart} {l : List Θ.Dart}
    (hr : (full F).Run (.inl ⟨i, x, trivial⟩) (d :: l) (.inl ⟨i, x, trivial⟩))
    (hc : IsRed (full F).rev ((d :: l) ++ [d])) :
    ∃ hx : x ∈ F.core i, (sys F.core (conn_core F)).Run (.inl ⟨i, x, hx⟩) (d :: l)
      (.inl ⟨i, x, hx⟩) := by
  have h := exists_cycle_core (inside_of_run hr).1 (closed_chain hr hc)
  have key : ∀ {l : List Θ.Dart} {x y : F.R i} (hx : x ∈ F.core i),
      (full F).Run (.inl ⟨i, x, trivial⟩) l (.inl ⟨i, y, trivial⟩) →
      (∀ e ∈ l, ∃ x ∈ F.core i, ∃ y ∈ F.core i,
        ∃ h : (F.graph i).Adj x y, e = (F.map i).mapDart ⟨(x, y), h⟩) →
      ∃ hy : y ∈ F.core i, (sys F.core (conn_core F)).Run (.inl ⟨i, x, hx⟩) l
        (.inl ⟨i, y, hy⟩) := by
    intro l
    induction l with
    | nil =>
      intro x y hx hr _
      obtain rfl : x = y := by
        have := RelSys.run_nil.1 hr
        exact map_inj (congrArg (full F).pt this)
      exact ⟨hx, .nil _⟩
    | cons e l ih =>
      intro x y hx hr hl
      obtain ⟨z, h1, h2⟩ := RelSys.run_cons.1 hr
      obtain ⟨a, ha, b, hb, hab, rfl⟩ := hl e (mem_cons_self ..)
      have e1 : F.map i a = F.map i x := (full F).E_src h1
      obtain rfl := map_inj e1
      have h3 : (full F).E (.inl ⟨i, a, trivial⟩) ((F.map i).mapDart ⟨(a, b), hab⟩)
          (.inl ⟨i, b, trivial⟩) := SE.rel (C := fun _ => Set.univ) trivial trivial hab rfl
      obtain rfl := (full F).E_fun h1 h3
      obtain ⟨hy, h4⟩ := ih hb h2 fun e he => hl e (mem_cons_of_mem _ he)
      exact ⟨hy, .cons (SE.rel ha hb hab rfl) h4⟩
  have hx : x ∈ F.core i := by
    obtain ⟨a, ha, b, hb, hab, e⟩ := (h d (mem_cons_self ..)).2
    obtain ⟨z, h1, -⟩ := RelSys.run_cons.1 hr
    have e1 : d.fst = F.map i x := (full F).E_src h1
    rw [e] at e1
    obtain rfl := map_inj (show F.map i a = F.map i x from e1)
    exact ha
  exact ⟨hx, (key hx hr fun e he => (h e he).2).2⟩

/-- An edge that a position reads. -/
lemma reads_rel {i : F.ι} {x : C i} {g : Θ.Dart} (h : (sys C hC).Reads (.inl ⟨i, x⟩) [g]) :
    ∃ y ∈ C i, ∃ h : (F.graph i).Adj x.1 y, g = (F.map i).mapDart ⟨(x.1, y), h⟩ := by
  obtain ⟨q, h⟩ := h
  have h := RelSys.run_single.1 h
  generalize hp : (Sum.inl ⟨i, x⟩ : F.Pos C) = p at h
  cases h with
  | rel hx hy h' hd => cases hp; exact ⟨_, hy, h', hd⟩
  | edge => cases hp

/-- The local conditions, if no three pieces are around a vertex. -/
lemma c4t4 {P : List Θ.Dart → Prop} (hS : F.Short C hC 4 P)
    (K : Θ.Dart → Θ.Dart → Prop)
    (hK : ∀ {i} {x : C i} {g g' : Θ.Dart}, g ≠ g' → (sys C hC).Reads (.inl ⟨i, x⟩) [g] →
      (sys C hC).Reads (.inl ⟨i, x⟩) [g'] → K g g')
    (hfan : ¬ ∃ g : ZMod 3 → Θ.Dart, (∀ i j, (g i).fst = (g j).fst) ∧ (∀ i, F.IsPiece [g i]) ∧
      ∀ i, K (g i) (g (i + 1))) : (sys C hC).C4T4 where
  three h0 h1 h2 n0 n1 n2 r0 r1 r2 := Or.inl (hS.three h0 h1 h2 n0 n1 n2 r0 r1 r2)
  vertex := by
    intro x₀ x₁ x₂ g₀ g₁ g₂ n01 n12 n20 m01 m12 m20 a0 a1 b1 b2 c2 c0
    exfalso
    obtain ⟨i, j, p, q, rfl, rfl, hij⟩ := two_reads n01 a0 a1
    obtain ⟨j', k, q', r, e, rfl, hjk⟩ := two_reads n12 b1 b2
    obtain ⟨-, -, -, -, -, -, -⟩ := two_reads n20 c2 c0
    have hp : ∀ {i j : F.ι} {x : C i} {y : C j} {g : Θ.Dart}, (Sum.inl ⟨i, x⟩ : F.Pos C) ≠
        .inl ⟨j, y⟩ → (sys C hC).Reads (.inl ⟨i, x⟩) [g] → (sys C hC).Reads (.inl ⟨j, y⟩) [g] →
        F.IsPiece [g] := by
      intro i j x y g hne h h'
      obtain ⟨i', j', x', y', e1, e2, h1⟩ := two_reads hne h h'
      cases e1; cases e2
      obtain ⟨_, h⟩ := h
      obtain ⟨_, h'⟩ := h'
      exact isPiece h1 (by simp) (isChain_singleton _) (inside_of_run h).1 (inside_of_run h').1
    have hs : ∀ {x : (sys C hC).P} {g}, (sys C hC).Reads x [g] → g.fst = (sys C hC).pt x :=
      fun ⟨_, h⟩ => (sys C hC).E_src (RelSys.run_single.1 h)
    have e0 := hs a0; have e1 := hs a1; have e2 := hs b1; have e3 := hs b2; have e4 := hs c2
    refine hfan ⟨![g₀, g₁, g₂], ?_, ?_, ?_⟩
    · have k1 : g₀.fst = g₁.fst := e1.trans e2.symm
      have k2 : g₁.fst = g₂.fst := e3.trans e4.symm
      intro a b
      fin_cases a <;> fin_cases b
      exacts [rfl, k1, k1.trans k2, k1.symm, rfl, k2, (k1.trans k2).symm, k2.symm, rfl]
    · intro a
      fin_cases a
      exacts [hp n01 a0 a1, hp n12 b1 b2, hp n20 c2 c0]
    · intro a
      fin_cases a
      exacts [hK m01 a1 b1, hK m12 b2 c2, hK m20 c0 a0]

theorem cancellation_c6 (hΘ : Θ.Connected) (hb : BoundedDegree (oneSkeleton F.coneModel))
    (hs : IsSimplyConnected F.coneModel) (h : F.diskComplex.SatisfiesC F.IsPiece 6) :
    CancellationConclusion Θ hΘ := by
  rcases subsingleton_or hΘ with h0 | hv
  · exact cancellation_of_subsingleton hΘ
  obtain ⟨hD, M, hM⟩ := sys_bounded (hC := conn_univ F) hb
  exact RelSys.C6.conclusion (short_of_disk h).c6 (good_mk hΘ hv (hom_of_cone hs)) hM hΘ hD
    adj_iff_dart

lemma relator_finite (hb : BoundedDegree (oneSkeleton F.coneModel)) (i : F.ι) :
    Finite (F.R i) := by
  obtain ⟨-, M, hM⟩ := sys_bounded (hC := conn_univ F) hb
  obtain ⟨x⟩ := (F.connected i).nonempty
  have h1 := Set.finite_of_encard_le_coe (hM.2 (.inl ⟨i, x, trivial⟩))
  have := h1.to_subtype
  exact Finite.of_injective (β := {p : (full F).P | (full F).rel p = .inl ⟨i, x, trivial⟩})
    (fun y => ⟨ps y, rfl⟩) fun y z h => map_inj (congrArg (full F).pt (congrArg Subtype.val h))

theorem cancellation_c4t4 (hΘ : Θ.Connected) (hb : BoundedDegree (oneSkeleton F.coneModel))
    (hs : IsSimplyConnected F.coneModel) (h : F.diskComplex.SatisfiesC F.IsPiece 4)
    (hf : ¬ F.diskComplex.HasFan F.IsPiece) : CancellationConclusion Θ hΘ := by
  rcases subsingleton_or hΘ with h0 | hv
  · exact cancellation_of_subsingleton hΘ
  obtain ⟨hD, M, hM⟩ := sys_bounded (hC := conn_core F) hb
  have h1 : (sys F.core (conn_core F)).C4T4 := by
    refine c4t4 (short_of_disk h) F.diskComplex.IsCorner ?_ hf
    intro i x g g' hne h1 h2
    obtain ⟨y, hy, h3, rfl⟩ := reads_rel h1
    obtain ⟨z, hz, h4, rfl⟩ := reads_rel h2
    exact exists_corner (relator_finite hb i) x.2 hy hz (by rintro rfl; exact hne rfl) h3 h4
  exact RelSys.conclusion h1 (good_pass hΘ hv (hom_of_cone hs) core_run) hM hΘ hD adj_iff_dart

end RelatorFamily

end PropA
