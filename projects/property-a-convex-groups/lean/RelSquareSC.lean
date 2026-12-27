import RelSquare
import QuadricGraph
import GraphTransfer

/-!
# Property A for `C(4)`-`T(4)` relator systems

The square complex of the relator system is simply connected. So its graph has Property A. The
vertex set of the base embeds with bounded distortion.
-/

open List Set

universe u

namespace PropA

section Hty

variable {V D : Type u} {X : SqCx V D}

lemma IsPathS.append {v w z : V} {l m : List D} (h : IsPathS X v l w) (h' : IsPathS X w m z) :
    IsPathS X v (l ++ m) z := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

lemma IsPathS.htyS_append {v w : V} {l m m' : List D} (h : IsPathS X v l w) (h' : HtyS X w m m') :
    HtyS X v (l ++ m) (l ++ m') := by
  induction h with
  | nil => exact h'
  | cons _ ih => exact .cons (ih h')

lemma HtyS.append_right {v : V} {l l' : List D} (h : HtyS X v l l') (m : List D) :
    HtyS X v (l ++ m) (l' ++ m) := by
  induction h with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons _ ih => exact .cons ih
  | back => exact .back
  | square h => exact .square h

end Hty

namespace RelSys

variable {V D : Type u} {S : RelSys V D} (h : S.C4T4)
include h

/-- The path from `x` through the relator to `y`. -/
def thru (x y : S.P) : List (S.P × Bool) := [(x, true), (y, false)]

omit h in
/-- A chosen lift of each edge. -/
noncomputable def lft (hS : S.Good) (d : D) : S.P := (hS.edge d).choose
omit h in
noncomputable def lft' (hS : S.Good) (d : D) : S.P := (hS.edge d).choose_spec.choose
omit h in
lemma lft_spec (hS : S.Good) (d : D) : S.E (lft hS d) d (lft' hS d) :=
  (hS.edge d).choose_spec.choose_spec

/-- The image of an edge path of the base in the square complex. -/
noncomputable def img (hS : S.Good) (l : List D) : List (S.P × Bool) :=
  l.flatMap fun d => thru (lft hS d) (lft' hS d)

omit h in
lemma img_append (hS : S.Good) (l m : List D) : img hS (l ++ m) = img hS l ++ img hS m :=
  flatMap_append

lemma isPath_thru {x y : S.P} (hxy : S.rel x = S.rel y) :
    IsPathS h.sqCx (.inl (S.pt x)) (thru x y) (.inl (S.pt y)) := by
  refine IsPathS.cons (X := h.sqCx) (d := (x, true)) ?_
  have e : h.sqCx.tgt (x, true) = h.sqCx.src (y, false) := congrArg Sum.inr hxy
  rw [e]
  exact IsPathS.cons (X := h.sqCx) (d := (y, false)) (.nil _)

lemma isPath_img (hS : S.Good) {v w : V} {l : List D} (hl : S.Path v l w) :
    IsPathS h.sqCx (.inl v) (img hS l) (.inl w) := by
  induction hl with
  | nil => exact .nil _
  | @cons w d l _ ih =>
    have k := lft_spec hS d
    have := isPath_thru h (S.E_rel k)
    rw [← S.E_src k, ← S.E_tgt k] at this
    exact this.append ih

lemma thru_self (x : S.P) (l : List (S.P × Bool)) :
    HtyS h.sqCx (.inl (S.pt x)) (thru x x ++ l) l := HtyS.back (X := h.sqCx) (d := (x, true))

lemma thru_trans {x y z : S.P} (hxy : S.rel x = S.rel y) (l : List (S.P × Bool)) :
    HtyS h.sqCx (.inl (S.pt x)) (thru x y ++ (thru y z ++ l)) (thru x z ++ l) := by
  refine HtyS.cons (X := h.sqCx) (d := (x, true)) ?_
  have e : h.sqCx.tgt (x, true) = h.sqCx.src (y, false) := congrArg Sum.inr hxy
  rw [e]
  exact HtyS.back (X := h.sqCx) (d := (y, false))

/-- Two lifts of an edge give homotopic paths. -/
lemma thru_edge {x y x' y' : S.P} {d : D} (h1 : S.E x d y) (h2 : S.E x' d y')
    (l : List (S.P × Bool)) :
    HtyS h.sqCx (.inl (S.pt x)) (thru x y ++ l) (thru x' y' ++ l) := by
  have e : S.pt x = S.pt x' := (S.E_src h1).symm.trans (S.E_src h2)
  by_cases hx : x = x'
  · subst hx
    rw [S.E_fun h1 h2]
    exact .refl _ _
  by_cases hy : x = y
  · subst hy
    have : x' = y' := (h.uniq (Ne.symm hx) (run_single.2 h1) (.nil x) (run_single.2 h2)
      (.nil x')).symm
    subst this
    refine (thru_self h x l).trans ?_
    rw [e]
    exact (thru_self h x' l).symm
  by_cases hy' : x' = y'
  · subst hy'
    exact absurd (h.uniq hx (run_single.2 h2) (.nil x') (run_single.2 h1) (.nil x)).symm hy
  · exact HtyS.square (X := h.sqCx) (.v ⟨hx, hy, hy', _, run_single.2 h1, run_single.2 h2⟩)

/-- The image of a path that a relator reads. -/
lemma img_run (hS : S.Good) {x y : S.P} {l : List D} (hl : S.Run x l y) (m : List (S.P × Bool)) :
    HtyS h.sqCx (.inl (S.pt x)) (img hS l ++ m) (thru x y ++ m) := by
  induction hl with
  | nil x => exact (thru_self h x m).symm
  | @cons x y z d l hd hl ih =>
    have k := lft_spec hS d
    have e : S.pt x = S.pt (lft hS d) := (S.E_src hd).symm.trans (S.E_src k)
    have h1 : HtyS h.sqCx (.inl (S.pt x)) (thru (lft hS d) (lft' hS d) ++ (img hS l ++ m))
        (thru x y ++ (img hS l ++ m)) := by
      rw [e]; exact thru_edge h k hd _
    have h2 := (isPath_thru h (S.E_rel hd)).htyS_append ih
    refine HtyS.trans ?_ (h1.trans (h2.trans (thru_trans h (S.E_rel hd) m)))
    rw [show img hS (d :: l) = thru (lft hS d) (lft' hS d) ++ img hS l from rfl, append_assoc]
    exact .refl _ _

lemma img_hom (hS : S.Good) {v : V} {l l' : List D} (hl : S.Hom v l l') :
    HtyS h.sqCx (.inl v) (img hS l) (img hS l') := by
  induction hl with
  | refl => exact .refl _ _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | @cons d l l' _ ih =>
    have k := lft_spec hS d
    have := isPath_thru h (S.E_rel k)
    rw [← S.E_src k, ← S.E_tgt k] at this
    exact this.htyS_append ih
  | back d l =>
    have k := lft_spec hS d
    have h1 := img_run h hS (.cons k (.cons (S.E_rev k) (.nil _))) (img hS l)
    rw [← S.E_src k] at h1
    refine HtyS.trans (.refl _ _) (h1.trans ?_)
    rw [S.E_src k]
    exact thru_self h _ _
  | loop m hl =>
    rw [img_append]
    exact (img_run h hS hl _).trans (thru_self h _ _)

/-- Each path between vertices of the base is homotopic to an image. -/
lemma exists_img (hS : S.Good) (n : ℕ) : ∀ {v w : V} {l : List (S.P × Bool)}, l.length ≤ n →
    IsPathS h.sqCx (.inl v) l (.inl w) →
    ∃ m, S.Path v m w ∧ HtyS h.sqCx (.inl v) l (img hS m) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v w l hn hl
  generalize hv : (Sum.inl v : V ⊕ S.R) = v' at hl
  generalize hw : (Sum.inl w : V ⊕ S.R) = w' at hl
  cases hl with
  | nil =>
    obtain rfl := Sum.inl.inj (hv.trans hw.symm)
    exact ⟨[], .nil _, .refl _ _⟩
  | @cons _ d l hl =>
    obtain ⟨x, _ | _⟩ := d
    · cases hv
    obtain rfl := Sum.inl.inj hv
    generalize hr : h.sqCx.tgt (x, true) = r at hl
    cases hl with
    | nil => cases hr.trans hw.symm
    | @cons _ e l hl =>
      obtain ⟨y, _ | _⟩ := e
      swap
      · cases hr
      have hxy : S.rel x = S.rel y := Sum.inr.inj hr
      subst hw
      simp only [length_cons] at hn
      obtain ⟨m, h1, h2⟩ := ih (n - 2) (by omega) (v := S.pt y) (by omega) hl
      obtain ⟨k, hk⟩ := S.conn hxy
      refine ⟨k ++ m, (RelSys.Run.path hk).append h1, ?_⟩
      rw [img_append]
      have h3 := (isPath_thru h hxy).htyS_append h2
      exact h3.trans (img_run h hS hk _).symm

theorem simplyConnected (hS : S.Good) : h.sqCx.SimplyConnected := by
  have h0 : ∀ {v : V} {l}, IsPathS h.sqCx (.inl v) l (.inl v) → HtyS h.sqCx (.inl v) l [] :=
    fun hl => by
    obtain ⟨m, h1, h2⟩ := exists_img h hS _ le_rfl hl
    exact h2.trans (img_hom h hS (hS.simply _ _ h1))
  -- a path from a vertex of the base to each vertex
  have hc : ∀ v r, ∃ l, IsPathS h.sqCx (.inl v) l r := by
    rintro v (w | r)
    · obtain ⟨l, hl⟩ := hS.connected v w
      exact ⟨_, isPath_img h hS hl⟩
    · obtain ⟨x, rfl⟩ := hS.relator r
      obtain ⟨l, hl⟩ := hS.connected v (S.pt x)
      exact ⟨_, (isPath_img h hS hl).append
        (IsPathS.cons (X := h.sqCx) (d := (x, true)) (.nil _))⟩
  constructor
  · rintro (v | r) w
    · exact hc v w
    · obtain ⟨x, rfl⟩ := hS.relator r
      obtain ⟨l, hl⟩ := hc (S.pt x) w
      exact ⟨_, IsPathS.cons (X := h.sqCx) (d := (x, false)) hl⟩
  · rintro (v | r) l hl
    · exact h0 hl
    · generalize hr : (Sum.inr r : V ⊕ S.R) = r' at hl
      cases hl with
      | nil => exact .refl _ _
      | @cons _ d l hl =>
        obtain ⟨x, _ | _⟩ := d
        swap
        · cases hr
        have h1 : IsPathS h.sqCx (.inl (S.pt x)) (l ++ [(x, false)]) (.inl (S.pt x)) :=
          IsPathS.append hl (IsPathS.cons (X := h.sqCx) (d := (x, false)) (.nil _))
        have h2 := HtyS.cons (X := h.sqCx) (d := (x, false)) ((h0 h1).append_right [(x, true)])
        have h3 : HtyS h.sqCx (.inl (S.pt x)) (l ++ ([(x, false)] ++ [(x, true)])) (l ++ []) :=
          hl.htyS_append (HtyS.back (X := h.sqCx) (d := (x, false)))
        rw [append_nil, ← append_assoc] at h3
        exact (HtyS.cons (X := h.sqCx) (d := (x, false)) h3.symm).trans
          (h2.trans (HtyS.back (X := h.sqCx) (d := (x, false))))

/-! ### The metric conclusion -/

omit h in
/-- The numbers of positions over a vertex and in a relator have a common bound. -/
def Bounded (S : RelSys V D) (M : ℕ) : Prop :=
  (∀ v, {x | S.pt x = v}.encard ≤ M) ∧ ∀ r, {x | S.rel x = r}.encard ≤ M

omit h in
/-- Two positions of one relator are at bounded distance in the base. -/
lemma dist_le {M : ℕ} (hM : S.Bounded M) {G : SimpleGraph V} (hG : G.Connected)
    (hadj : ∀ d, S.src d ≠ S.tgt d → G.Adj (S.src d) (S.tgt d)) {x y : S.P}
    (hxy : S.rel x = S.rel y) : G.dist (S.pt x) (S.pt y) ≤ M := by
  classical
  -- the relator as a graph on the positions
  let H : SimpleGraph S.P := SimpleGraph.fromRel fun x y => ∃ d, S.E x d y
  have hH : ∀ {a b}, H.Adj a b → S.rel a = S.rel b ∧ G.dist (S.pt a) (S.pt b) ≤ 1 := by
    have key : ∀ {a b d}, S.E a d b → S.rel a = S.rel b ∧ G.dist (S.pt a) (S.pt b) ≤ 1 :=
      fun {a b d} hd => by
      refine ⟨S.E_rel hd, ?_⟩
      rw [← S.E_src hd, ← S.E_tgt hd]
      by_cases e : S.src d = S.tgt d
      · rw [e, SimpleGraph.dist_self]; exact zero_le_one
      · exact (SimpleGraph.dist_eq_one_iff_adj.2 (hadj d e)).le
    intro a b hab
    rcases (SimpleGraph.fromRel_adj _ _ _).1 hab with ⟨-, ⟨d, hd⟩ | ⟨d, hd⟩⟩
    · exact key hd
    · have := key hd; rw [G.dist_comm]; exact ⟨this.1.symm, this.2⟩
  have hr : ∀ {x y l}, S.Run x l y → H.Reachable x y := fun h => by
    induction h with
    | nil x => exact .refl x
    | @cons x y z d l hd _ ih =>
      by_cases e : x = y
      · subst e; exact ih
      · exact (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
          ⟨e, Or.inl ⟨d, hd⟩⟩)).trans ih
  have hw : ∀ {a b} (p : H.Walk a b), G.dist (S.pt a) (S.pt b) ≤ p.length ∧
      ∀ c ∈ p.support, S.rel c = S.rel a := by
    intro a b p
    induction p with
    | nil => simp
    | cons hab p ih =>
      refine ⟨?_, ?_⟩
      · have := hG.dist_triangle (u := S.pt _) (v := S.pt _) (w := S.pt _) |>.trans
          (add_le_add (hH hab).2 ih.1)
        rw [SimpleGraph.Walk.length_cons, add_comm]; exact this
      · intro c hc
        rw [SimpleGraph.Walk.support_cons, mem_cons] at hc
        rcases hc with rfl | hc
        · rfl
        · rw [ih.2 c hc, (hH hab).1]
  obtain ⟨l, hl⟩ := S.conn hxy
  obtain ⟨p, hp⟩ := (hr hl).exists_isPath
  refine (hw p).1.trans ?_
  have h1 : (p.support.toFinset : Set S.P).encard ≤ M :=
    (Set.encard_le_encard fun c hc => (hw p).2 c (by simpa using hc)).trans (hM.2 (S.rel x))
  rw [Set.encard_coe_eq_coe_finsetCard, toFinset_card_of_nodup hp.support_nodup,
    SimpleGraph.Walk.length_support] at h1
  have := Nat.cast_le.1 h1
  omega

/-- Property A for the vertex set of the base of a `C(4)`-`T(4)` relator system. -/
theorem conclusion (hS : S.Good) {M : ℕ} (hM : S.Bounded M) {G : SimpleGraph V}
    (hG : G.Connected) (hD : BoundedDegree G)
    (hadj : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ∃ d, S.src d = v ∧ S.tgt d = w) :
    CancellationConclusion G hG := by
  classical
  have hX := simplyConnected h hS
  -- the graph of the square complex
  let W : SimpleGraph (V ⊕ S.R) := SimpleGraph.fromRel fun a b =>
    ∃ e, h.sqCx.src e = a ∧ h.sqCx.tgt e = b
  have hW : ∀ a b, W.Adj a b ↔ a ≠ b ∧ ∃ e, h.sqCx.src e = a ∧ h.sqCx.tgt e = b := fun a b => by
    rw [SimpleGraph.fromRel_adj]
    refine and_congr_right fun _ => ⟨?_, Or.inl⟩
    rintro (h1 | ⟨e, rfl, rfl⟩)
    · exact h1
    · exact ⟨h.sqCx.rev e, h.sqCx.src_rev e, h.sqCx.tgt_rev e⟩
  have hne : Nonempty V := hG.nonempty
  have hWc : W.Connected := by
    have : ∀ {a b l}, IsPathS h.sqCx a l b → W.Reachable a b := fun hl => by
      induction hl with
      | nil => exact .refl _
      | @cons w d l _ ih =>
        by_cases e : h.sqCx.src d = h.sqCx.tgt d
        · rw [e]; exact ih
        · exact (SimpleGraph.Adj.reachable ((hW _ _).2 ⟨e, d, rfl, rfl⟩)).trans ih
    refine ⟨fun a b => ?_⟩
    obtain ⟨l, hl⟩ := hX.1 a b
    exact this hl
  have hWQ : IsQuadricLike W := h.sqCx.isQuadricLike hX hWc hW
  -- degrees
  have hWD : BoundedDegree W := by
    refine ⟨M, ?_⟩
    rintro (v | r)
    · refine le_trans ?_ ((Set.encard_image_le (fun x => (Sum.inr (S.rel x) : V ⊕ S.R)) _).trans (hM.1 v))
      refine Set.encard_le_encard ?_
      rintro b hb
      obtain ⟨-, ⟨x, _ | _⟩, h1, rfl⟩ := (hW _ _).1 hb
      · cases h1
      · exact ⟨x, Sum.inl.inj h1, rfl⟩
    · refine le_trans ?_ ((Set.encard_image_le (fun x => (Sum.inl (S.pt x) : V ⊕ S.R)) _).trans (hM.2 r))
      refine Set.encard_le_encard ?_
      rintro b hb
      obtain ⟨-, ⟨x, _ | _⟩, h1, rfl⟩ := (hW _ _).1 hb
      · exact ⟨x, Sum.inr.inj h1, rfl⟩
      · cases h1
  refine (hWQ.hasLabels hWc fun a => ?_).cancellationConclusion hG hWc hD hWD Sum.inl (b := M)
    (fun v w hvw => ?_) fun v w => ?_
  · obtain ⟨n, hn⟩ := hWD
    exact Set.finite_of_encard_le_coe (hn a)
  · obtain ⟨-, d, rfl, rfl⟩ := (hadj v w).1 hvw
    obtain ⟨x, y, hd⟩ := hS.edge d
    have h1 : W.Adj (.inl (S.src d)) (.inr (S.rel x)) :=
      (hW _ _).2 ⟨by simp, (x, true), congrArg Sum.inl (S.E_src hd).symm, rfl⟩
    have h2 : W.Adj (.inr (S.rel x)) (.inl (S.tgt d)) :=
      (hW _ _).2 ⟨by simp, (y, false), congrArg Sum.inr (S.E_rel hd).symm,
        congrArg Sum.inl (E_tgt hd).symm⟩
    exact SimpleGraph.dist_le (.cons h1 (.cons h2 .nil))
  · have key : ∀ {a c} (p : W.Walk a c), c = .inl w →
        (∀ v, a = .inl v → G.dist v w ≤ M * p.length) ∧
        ∀ x, a = .inr (S.rel x) → G.dist (S.pt x) w ≤ M * p.length := by
      intro a c p
      induction p with
      | nil =>
        rintro rfl
        refine ⟨fun v e => ?_, fun x e => (by cases e)⟩
        cases e; simp
      | cons hab p ih =>
        intro hc
        obtain ⟨-, ⟨x, _ | _⟩, rfl, rfl⟩ := (hW _ _).1 hab
        · refine ⟨fun v e => (by cases e), fun y e => ?_⟩
          have h1 : G.dist (S.pt y) (S.pt x) ≤ M :=
            dist_le hM hG (fun d hd => (hadj _ _).2 ⟨hd, d, rfl, rfl⟩) (Sum.inr.inj e).symm
          have h2 : G.dist (S.pt x) w ≤ M * p.length := (ih hc).1 _ rfl
          have h3 := hG.dist_triangle (u := S.pt y) (v := S.pt x) (w := w)
          rw [SimpleGraph.Walk.length_cons, Nat.mul_succ]; omega
        · refine ⟨fun v e => ?_, fun y e => (by cases e)⟩
          obtain rfl := Sum.inl.inj e
          exact ((ih hc).2 x rfl).trans (Nat.mul_le_mul_left _ (by simp))
    obtain ⟨p, hp⟩ := hWc.exists_walk_length_eq_dist (.inl v) (.inl w)
    have := (key p rfl).1 v rfl
    rw [hp] at this
    exact this.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

end RelSys

end PropA
