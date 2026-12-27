import Cancellation

/-!
# Theorem 4.1 for families of circles

The relators are circles, and the single-polygon model has one polygon for each circle.
-/

open List

universe u

namespace PropA

namespace RelatorFamily

variable {V : Type u} {Θ : SimpleGraph V} {F : RelatorFamily Θ} (K : F.Circles)

namespace Circles

/-- The edge from the vertex `k` of the circle to the next vertex, and the reversed edge. -/
def up (i : F.ι) (k : ZMod (K.len i)) : (F.graph i).Dart :=
  ⟨(K.e i k, K.e i (k + 1)), (K.adj i _ _).2 (Or.inl rfl)⟩

/-- The boundary path of the polygon `i`, read from the side `k` in the direction `b`. -/
def pth (i : F.ι) (k : ZMod (K.len i)) (b : Bool) (j : ℕ) : Θ.Dart :=
  K.polygonModel.path ⟨i, k, b⟩ j

lemma boundary_eq (i : F.ι) (k : ZMod (K.len i)) (b : Bool) :
    K.polygonModel.boundary ⟨i, k, b⟩ = (range (K.len i)).map (K.pth i k b) := rfl

lemma path_true (i : F.ι) (k : ZMod (K.len i)) (j : ℕ) :
    K.pth i k true j = (F.map i).mapDart (K.up i (k + j)) := rfl

lemma path_false (i : F.ι) (k : ZMod (K.len i)) (j : ℕ) :
    K.pth i k false j = (F.map i).mapDart (K.up i (k - j)).symm := rfl

/-- An edge of a circle. -/
lemma dart_cases {i : F.ι} (e : (F.graph i).Dart) :
    (∃ k, e = K.up i k) ∨ ∃ k, e = (K.up i k).symm := by
  obtain ⟨⟨a, b⟩, h⟩ := e
  obtain ⟨k, rfl⟩ := (K.e i).surjective a
  obtain ⟨l, rfl⟩ := (K.e i).surjective b
  rcases (K.adj i k l).1 h with rfl | rfl
  · exact Or.inl ⟨k, rfl⟩
  · exact Or.inr ⟨l, rfl⟩

/-- The next edge after `up k` is `up (k + 1)`. -/
lemma next_up {i : F.ι} {e : (F.graph i).Dart} {k : ZMod (K.len i)}
    (h : (K.up i k).snd = e.fst) (h' : e ≠ (K.up i k).symm) : e = K.up i (k + 1) := by
  rcases K.dart_cases e with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have : k + 1 = l := (K.e i).injective h
    rw [this]
  · have : k + 1 = l + 1 := (K.e i).injective h
    exact absurd (by rw [add_right_cancel this]) h'

lemma next_down {i : F.ι} {e : (F.graph i).Dart} {k : ZMod (K.len i)}
    (h : (K.up i k).symm.snd = e.fst) (h' : e ≠ K.up i k) : e = (K.up i (k - 1)).symm := by
  rcases K.dart_cases e with ⟨l, rfl⟩ | ⟨l, rfl⟩
  · have : k = l := (K.e i).injective h
    exact absurd (by rw [this]) h'
  · have : k = l + 1 := (K.e i).injective h
    rw [this, add_sub_cancel_right]

/-- An immersed path in a circle goes around the circle. -/
lemma path_eq {i : F.ι} {l : List Θ.Dart} (hin : F.Inside i l) (h0 : l ≠ [])
    (hch : l.IsChain fun d e => d.snd = e.fst ∧ e ≠ d.symm) :
    ∃ k b, ∀ j (h : j < l.length), l[j] = K.pth i k b j := by
  have hn := length_pos_iff.2 h0
  have hstep : ∀ j (h : j + 1 < l.length) (e e' : (F.graph i).Dart), (F.map i).mapDart e = l[j] →
      (F.map i).mapDart e' = l[j + 1] → e.snd = e'.fst ∧ e' ≠ e.symm := by
    intro j h e e' h1 h2
    have h3 := isChain_iff_getElem.1 hch j h
    rw [← h1, ← h2] at h3
    exact ⟨map_inj h3.1, fun h4 => h3.2 (by rw [h4]; rfl)⟩
  obtain ⟨e, he⟩ := hin l[0] (getElem_mem _)
  rcases K.dart_cases e with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine ⟨k, true, fun j => ?_⟩
    rw [path_true]
    induction j with
    | zero => intro _; rw [Nat.cast_zero, add_zero]; exact he.symm
    | succ j ih =>
      intro h
      obtain ⟨e', he'⟩ := hin l[j + 1] (getElem_mem _)
      obtain ⟨h1, h2⟩ := hstep j h _ e' (ih (by omega)).symm he'
      rw [← he', K.next_up h1 h2, Nat.cast_succ, add_assoc]
  · refine ⟨k, false, fun j => ?_⟩
    rw [path_false]
    induction j with
    | zero => intro _; rw [Nat.cast_zero, sub_zero]; exact he.symm
    | succ j ih =>
      intro h
      obtain ⟨e', he'⟩ := hin l[j + 1] (getElem_mem _)
      obtain ⟨h1, h2⟩ := hstep j h _ e' (ih (by omega)).symm he'
      rw [SimpleGraph.Dart.symm_symm] at h2
      rw [← he', K.next_down h1 h2, Nat.cast_succ, sub_sub]

/-- The vertex of the circle at the step `j` of a reading. -/
def at' (i : F.ι) (k : ZMod (K.len i)) (b : Bool) (j : ℕ) : F.R i :=
  if b then K.e i (k + j) else K.e i (k + 1 - j)

/-- The step `j` of a reading in the relator system. -/
lemma step (i : F.ι) (k : ZMod (K.len i)) (b : Bool) (j : ℕ) :
    (full F).E (ps (K.at' i k b j)) (K.pth i k b j) (ps (K.at' i k b (j + 1))) := by
  cases b
  · have e1 : K.at' i k false j = (K.up i (k - j)).snd := by
      show K.e i (k + 1 - j) = K.e i (k - j + 1); congr 1; ring
    have e2 : K.at' i k false (j + 1) = (K.up i (k - j)).fst := by
      show K.e i (k + 1 - ((j + 1 : ℕ) : ZMod _)) = K.e i (k - j)
      congr 1; push_cast; ring
    rw [e1, e2, path_false]
    exact SE.rel (C := fun _ => Set.univ) trivial trivial (K.up i (k - j)).symm.adj rfl
  · have e1 : K.at' i k true j = (K.up i (k + j)).fst := rfl
    have e2 : K.at' i k true (j + 1) = (K.up i (k + j)).snd := by
      show K.e i (k + ((j + 1 : ℕ) : ZMod _)) = K.e i (k + j + 1)
      congr 1; push_cast; ring
    rw [e1, e2, path_true]
    exact SE.rel (C := fun _ => Set.univ) trivial trivial (K.up i (k + j)).adj rfl

lemma run_path (i : F.ι) (k : ZMod (K.len i)) (b : Bool) (n : ℕ) :
    (full F).Run (ps (K.at' i k b 0)) ((range n).map (K.pth i k b)) (ps (K.at' i k b n)) := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [range_succ, map_append]
    exact ih.append (RelSys.run_single.2 (K.step i k b n))

lemma at_eq_iff (i : F.ι) (k : ZMod (K.len i)) (b : Bool) (n : ℕ) :
    K.at' i k b n = K.at' i k b 0 ↔ K.len i ∣ n := by
  rw [← ZMod.natCast_eq_zero_iff]
  cases b
  · show K.e i (k + 1 - n) = K.e i (k + 1 - ((0 : ℕ) : ZMod _)) ↔ _
    rw [(K.e i).injective.eq_iff]
    simp
  · show K.e i (k + n) = K.e i (k + ((0 : ℕ) : ZMod _)) ↔ _
    rw [(K.e i).injective.eq_iff]
    simp

/-- The boundary of a polygon is a closed path in the relator. -/
lemma run_boundary (i : F.ι) (k : ZMod (K.len i)) (b : Bool) :
    (full F).Run (ps (K.at' i k b 0)) ((range (K.len i)).map (K.pth i k b))
      (ps (K.at' i k b 0)) := by
  have := K.run_path i k b (K.len i)
  rwa [(K.at_eq_iff i k b _).2 dvd_rfl] at this

/-- The condition `C(p)` for the polygons. -/
lemma short {p : ℕ} (h : K.polygonModel.SatisfiesC F.IsPiece p) :
    F.Short (fun _ => Set.univ) (conn_univ F) p fun l => ∃ c, K.polygonModel.boundary c = l where
  start := by
    intro i x d l hr hc
    obtain ⟨k, b, hp⟩ := K.path_eq (inside_of_run hr).1 (cons_ne_nil _ _)
      (chain_of_run hr (isRed_append.1 hc).1)
    -- the path is a power of the boundary
    have e : d :: l = (range (d :: l).length).map (K.pth i k b) :=
      ext_getElem (by simp) fun j h1 h2 => by rw [hp j h1]; simp
    have h1 := K.run_path i k b (d :: l).length
    rw [← e] at h1
    have h2 : (full F).pt (ps (K.at' i k b 0)) = (full F).pt (.inl ⟨i, x⟩) := by
      obtain ⟨y, h3, -⟩ := RelSys.run_cons.1 hr
      obtain ⟨z, h4, -⟩ := RelSys.run_cons.1 h1
      exact ((full F).E_src h4).symm.trans ((full F).E_src h3)
    obtain ⟨x, hx⟩ := x
    obtain rfl : K.at' i k b 0 = x := map_inj h2
    have h4 := RelSys.Run.func h1 hr
    have h5 : K.at' i k b (d :: l).length = K.at' i k b 0 := map_inj (congrArg (full F).pt h4)
    have h6 := Nat.le_of_dvd (by simp) ((K.at_eq_iff i k b _).1 h5)
    refine ⟨(d :: l).take (K.len i), (d :: l).drop (K.len i), (take_append_drop _ _).symm, ?_,
      ⟨i, k, b⟩, ?_⟩
    · intro h7
      have := congrArg length h7
      rw [length_take, length_nil] at this
      have := K.three_le i
      omega
    · rw [K.boundary_eq]
      refine ext_getElem ?_ fun j h7 h8 => ?_
      · rw [length_map, length_range, length_take]
        exact (min_eq_left h6).symm
      · rw [getElem_map, getElem_range, getElem_take, hp]
  short := by rintro _ ⟨c, rfl⟩; exact h c

lemma hom_of_polygon {v : V} {l l' : List K.polygonModel.Dart} (h : K.polygonModel.Homotopic v l l') :
    (full F).Hom v l l' := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons _ ih => exact RelSys.Hom.cons (S := full F) ih
  | backtrack d l => exact RelSys.Hom.back (S := full F) d l
  | face c l =>
    obtain ⟨i, k, b⟩ := c
    have := RelSys.Hom.loop l (K.run_boundary i k b)
    rwa [← (full F).E_src (K.step i k b 0)] at this

lemma path_polygon {v w : V} {l : List Θ.Dart} (h : (full F).Path v l w) :
    K.polygonModel.IsPath v l w := by
  induction h with
  | nil => exact .nil _
  | cons _ ih => exact TwoComplex.IsPath.cons (X := K.polygonModel) ih

/-- Two different edges at a vertex of a circle are a corner of the polygon. -/
lemma corner {i : F.ι} {x : (Set.univ : Set (F.R i))} {g g' : Θ.Dart} (hne : g ≠ g')
    (h : (full F).Reads (.inl ⟨i, x⟩) [g]) (h' : (full F).Reads (.inl ⟨i, x⟩) [g']) :
    K.polygonModel.IsCorner g g' := by
  obtain ⟨y, -, h1, rfl⟩ := reads_rel h
  obtain ⟨z, -, h2, rfl⟩ := reads_rel h'
  have hyz : y ≠ z := by rintro rfl; exact hne rfl
  obtain ⟨x, -⟩ := x
  obtain ⟨m, rfl⟩ := (K.e i).surjective x
  obtain ⟨a, rfl⟩ := (K.e i).surjective y
  obtain ⟨b, rfl⟩ := (K.e i).surjective z
  rcases (K.adj i _ _).1 h1 with rfl | h1' <;> rcases (K.adj i _ _).1 h2 with rfl | h2'
  · exact absurd rfl hyz
  · subst h2'
    refine ⟨⟨i, (b + 1 : ZMod (K.len i)), false⟩, ?_, ?_⟩
    · refine (K.path_false i (b + 1) 0).trans ?_
      rw [Nat.cast_zero, sub_zero]; rfl
    · refine (K.path_false i (b + 1) 1).trans ?_
      rw [Nat.cast_one, add_sub_cancel_right]; rfl
  · subst h1'
    refine ⟨⟨i, a, true⟩, ?_, ?_⟩
    · refine (K.path_true i a 0).trans ?_
      rw [Nat.cast_zero, add_zero]; rfl
    · refine (K.path_true i a 1).trans ?_
      rw [Nat.cast_one]; rfl
  · exact absurd (by rw [add_right_cancel (h1'.symm.trans h2')]) hyz

theorem cancellation (hΘ : Θ.Connected) (hb : BoundedDegree (oneSkeleton F.coneModel))
    (hs : IsSimplyConnected F.coneModel ∨ K.polygonModel.IsSimplyConnected)
    (h : K.polygonModel.SatisfiesC F.IsPiece 4) (hf : ¬ K.polygonModel.HasFan F.IsPiece) :
    CancellationConclusion Θ hΘ := by
  rcases subsingleton_or hΘ with h0 | hv
  · exact cancellation_of_subsingleton hΘ
  obtain ⟨hD, M, hM⟩ := sys_bounded (hC := conn_univ F) hb
  have h1 : (full F).C4T4 := c4t4 (K.short h) K.polygonModel.IsCorner K.corner hf
  refine RelSys.conclusion h1 (good_mk hΘ hv fun v l hl => ?_) hM hΘ hD adj_iff_dart
  rcases hs with hs | hs
  · exact hom_of_cone hs v l hl
  · exact K.hom_of_polygon (hs.2 v l (K.path_polygon hl))

end Circles

end RelatorFamily

end PropA
