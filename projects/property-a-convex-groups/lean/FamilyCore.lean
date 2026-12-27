import FamilyHom
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Dynamics.PeriodicPts.Lemmas

/-!
# Immersed cycles and the core of a relator

The core of a relator is its largest subset in which each vertex has two neighbours. It contains
all immersed cycles, and each corner of the core is on an immersed cycle.
-/

open List

universe u

namespace PropA

lemma TwoComplex.boundary_length {V : Type u} {X : TwoComplex V} (c : X.Reading) :
    (X.boundary c).length = X.len c.1 := by simp [TwoComplex.boundary]

lemma TwoComplex.boundary_getElem {V : Type u} {X : TwoComplex V} (c : X.Reading) (j : ℕ)
    (h : j < (X.boundary c).length) : (X.boundary c)[j] = X.path c j := by
  simp [TwoComplex.boundary]

namespace RelatorFamily

variable {V : Type u} {Θ : SimpleGraph V} {F : RelatorFamily Θ}

/-- The boundary path of the disk along an immersed cycle. -/
def Cycle.path (c : F.Cycle) : List Θ.Dart :=
  F.diskComplex.boundary ⟨c, (0 : ZMod c.n), true⟩

lemma zmod_val_succ {n : ℕ} (hn : 0 < n) (k : ZMod n) :
    (k + 1).val = if k.val + 1 < n then k.val + 1 else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hk := k.val_lt
  have e : k + 1 = ((k.val + 1 : ℕ) : ZMod n) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show k.val + 1 = n by omega, Nat.mod_self]

/-- A cyclically reduced closed path in a relator is an immersed cycle. -/
lemma exists_cycle {i : F.ι} {d : Θ.Dart} {l : List Θ.Dart} (hin : F.Inside i (d :: l))
    (hch : ((d :: l) ++ [d]).IsChain fun d e => d.snd = e.fst ∧ e ≠ d.symm) :
    ∃ c : F.Cycle, c.path = d :: l ∧ ∃ x : ZMod c.n → F.R i, (∀ k, HEq (x k) (c.x k)) ∧ c.i = i ∧
      ∀ e ∈ d :: l, ∃ k, ∃ h : (F.graph i).Adj (x k) (x (k + 1)),
        e = (F.map i).mapDart ⟨(x k, x (k + 1)), h⟩ := by
  set L := d :: l with hL
  have hn : 0 < L.length := by simp [hL]
  have : Nonempty (F.graph i).Dart := ⟨(hin d (mem_cons_self ..)).choose⟩
  choose! e he using hin
  -- the cyclic sequence of edges
  have hne : NeZero L.length := ⟨hn.ne'⟩
  let f : ZMod L.length → Θ.Dart := fun k => L[k.val]'(k.val_lt)
  have hf : ∀ k, F.map i (e (f k)).fst = (f k).fst ∧ F.map i (e (f k)).snd = (f k).snd := fun k => by
    have := he (f k) (getElem_mem _)
    exact ⟨congrArg (fun d => d.fst) this, congrArg (fun d => d.snd) this⟩
  have hturn : ∀ k, (f k).snd = (f (k + 1)).fst ∧ f (k + 1) ≠ (f k).symm := by
    intro k
    have hk := k.val_lt
    have h1 := isChain_iff_getElem.1 hch k.val (by simp; omega)
    have e1 : (L ++ [d])[k.val]'(by simp; omega) = f k := getElem_append_left hk
    have e2 : (L ++ [d])[k.val + 1]'(by simp; omega) = f (k + 1) := by
      show _ = L[(k + 1).val]'_
      by_cases h : k.val + 1 < L.length
      · rw [getElem_append_left h]
        congr 1
        rw [zmod_val_succ hn, ite_eq_left h]
      · rw [getElem_append_right (by omega)]
        have : (k + 1).val = 0 := by rw [zmod_val_succ hn, ite_eq_right h]
        simp only [this, hL, getElem_cons_zero, getElem_singleton]
    rw [e1, e2] at h1
    exact h1
  have hstep : ∀ k, (e (f k)).snd = (e (f (k + 1))).fst := fun k =>
    map_inj (by rw [(hf k).2, (hf (k + 1)).1, (hturn k).1])
  let c : F.Cycle :=
    { i := i
      n := L.length
      pos := hn
      x := fun k => (e (f k)).fst
      adj := fun k => by rw [← hstep]; exact (e (f k)).adj
      immersed := fun k h => by
        have h1 : k + 2 = (k + 1) + 1 := by ring
        rw [h1, ← hstep] at h
        refine (hturn k).2 (SimpleGraph.Dart.ext _ _ (Prod.ext (hturn k).1.symm ?_))
        show (f (k + 1)).snd = (f k).fst
        rw [← (hf (k + 1)).2, ← (hf k).1, h] }
  have hbd : ∀ k : ZMod L.length, F.diskComplex.bd c k = f k := fun k =>
    SimpleGraph.Dart.ext _ _ (Prod.ext (hf k).1 ((hf (k + 1)).1.trans (hturn k).1.symm))
  refine ⟨c, ?_, c.x, fun _ => HEq.rfl, rfl, fun a ha => ?_⟩
  · have hlen : c.path.length = L.length := TwoComplex.boundary_length _
    refine ext_getElem hlen fun j h1 h2 => ?_
    refine (TwoComplex.boundary_getElem _ j h1).trans ?_
    refine (hbd ((0 : ZMod L.length) + (j : ZMod L.length))).trans ?_
    have e0 : ((0 : ZMod L.length) + (j : ZMod L.length)).val = j := by
      rw [zero_add, ZMod.val_natCast, Nat.mod_eq_of_lt h2]
    show L[_]'_ = _
    congr 1
  · obtain ⟨j, hj, rfl⟩ := getElem_of_mem ha
    refine ⟨(j : ZMod L.length), c.adj _, ?_⟩
    refine Eq.trans ?_ (hbd _).symm
    show _ = L[_]'_
    congr 1
    exact (ZMod.val_cast_of_lt hj).symm

section Core

/-- Each vertex of the set has two neighbours in the set. -/
def TwoNbr (i : F.ι) (S : Set (F.R i)) : Prop :=
  ∀ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, y ≠ z ∧ (F.graph i).Adj x y ∧ (F.graph i).Adj x z

/-- The core of a relator. -/
def core (F : RelatorFamily Θ) (i : F.ι) : Set (F.R i) := {x | ∃ S, x ∈ S ∧ F.TwoNbr i S}

lemma TwoNbr.subset {i : F.ι} {S : Set (F.R i)} (h : F.TwoNbr i S) : S ⊆ F.core i :=
  fun _ hx => ⟨S, hx, h⟩

lemma core_twoNbr (i : F.ι) : F.TwoNbr i (F.core i) := by
  rintro x ⟨S, hx, hS⟩
  obtain ⟨y, hy, z, hz, h⟩ := hS x hx
  exact ⟨y, hS.subset hy, z, hS.subset hz, h⟩

/-- An inner vertex of a path has two neighbours on the path. -/
lemma path_nbr {W : Type*} {G : SimpleGraph W} {x y : W} {p : G.Walk x y} (hp : p.IsPath) :
    ∀ v ∈ p.support, v = x ∨ v = y ∨ ∃ a ∈ p.support, ∃ b ∈ p.support, a ≠ b ∧ G.Adj v a ∧
      G.Adj v b := by
  induction p with
  | nil => intro v hv; exact Or.inl (by simpa using hv)
  | @cons x u y h p ih =>
    rw [SimpleGraph.Walk.cons_isPath_iff] at hp
    intro v hv
    rw [SimpleGraph.Walk.support_cons, mem_cons] at hv
    rcases hv with rfl | hv
    · exact Or.inl rfl
    rcases ih hp.1 v hv with rfl | rfl | ⟨a, ha, b, hb, h1⟩
    · cases p with
      | nil => exact Or.inr (Or.inl rfl)
      | @cons _ w _ h' p =>
        refine Or.inr (Or.inr ⟨x, by simp, w, by simp, ?_, h.symm, h'⟩)
        rintro rfl
        exact hp.2 (by simp)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr ⟨a, by simp [ha], b, by simp [hb], h1⟩)

lemma conn_core (F : RelatorFamily Θ) : F.Conn F.core := by
  classical
  rintro i ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨p, hp⟩ := ((F.connected i).preconnected x y).exists_isPath
  have h1 : F.TwoNbr i (F.core i ∪ {v | v ∈ p.support}) := by
    have hc : ∀ v ∈ F.core i, ∃ y ∈ F.core i ∪ {v | v ∈ p.support},
        ∃ z ∈ F.core i ∪ {v | v ∈ p.support}, y ≠ z ∧ (F.graph i).Adj v y ∧ (F.graph i).Adj v z := by
      intro v hv
      obtain ⟨a, ha, b, hb, h⟩ := core_twoNbr i v hv
      exact ⟨a, Or.inl ha, b, Or.inl hb, h⟩
    rintro v (hv | hv)
    · exact hc v hv
    · rcases path_nbr hp v hv with rfl | rfl | ⟨a, ha, b, hb, h⟩
      · exact hc _ hx
      · exact hc _ hy
      · exact ⟨a, Or.inr ha, b, Or.inr hb, h⟩
  exact ⟨p.induce (F.core i) fun v hv => h1.subset (Or.inr hv)⟩

lemma cycle_core (c : F.Cycle) (k : ZMod c.n) : c.x k ∈ F.core c.i := by
  refine TwoNbr.subset (S := Set.range c.x) ?_ ⟨k, rfl⟩
  rintro _ ⟨k, rfl⟩
  have h := c.adj (k - 1)
  have h' := c.immersed (k - 1)
  rw [sub_add_cancel] at h
  rw [show k - 1 + 2 = k + 1 by ring] at h'
  exact ⟨_, ⟨k + 1, rfl⟩, _, ⟨k - 1, rfl⟩, h', c.adj k, h.symm⟩

/-- All vertices of an immersed cycle are in the core. -/
lemma exists_cycle_core {i : F.ι} {d : Θ.Dart} {l : List Θ.Dart} (hin : F.Inside i (d :: l))
    (hch : ((d :: l) ++ [d]).IsChain fun d e => d.snd = e.fst ∧ e ≠ d.symm) :
    ∀ e ∈ d :: l, F.Cov F.core e ∧ ∃ x ∈ F.core i, ∃ y ∈ F.core i,
      ∃ h : (F.graph i).Adj x y, e = (F.map i).mapDart ⟨(x, y), h⟩ := by
  obtain ⟨c, -, x, h1, rfl, h2⟩ := exists_cycle hin hch
  have h3 : ∀ k, x k ∈ F.core c.i := fun k => by rw [eq_of_heq (h1 k)]; exact cycle_core c k
  intro e he
  obtain ⟨k, h, h4⟩ := h2 e he
  exact ⟨⟨_, _, _, h3 _, h3 _, h, h4⟩, _, h3 _, _, h3 _, h, h4⟩

/-- A permutation without fixed points and with one given value. -/
lemma exists_perm {α : Type*} [Finite α] {a b : α} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm α, σ a = b ∧ ∀ x, σ x ≠ x := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨τ, hτ, -⟩ := (Finset.univ : Finset α).exists_cycleOn
  have hn : ∀ x, τ x ≠ x := fun x =>
    hτ.apply_ne ⟨a, by simp, b, by simp, hab⟩ (by simp)
  refine ⟨Equiv.swap (τ a) b * τ * (Equiv.swap (τ a) b)⁻¹, ?_, fun x h => ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, Equiv.swap_inv,
      Equiv.swap_apply_of_ne_of_ne (hn a).symm hab, Equiv.swap_apply_left]
  · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at h
    exact hn _ ((Equiv.eq_symm_apply _).2 h)

/-- Each corner of the core is on an immersed cycle. -/
lemma exists_corner {i : F.ι} (hfin : Finite (F.R i)) {x y z : F.R i} (hx : x ∈ F.core i)
    (hy : y ∈ F.core i) (hz : z ∈ F.core i) (hyz : y ≠ z) (h1 : (F.graph i).Adj x y)
    (h2 : (F.graph i).Adj x z) :
    F.diskComplex.IsCorner ((F.map i).mapDart ⟨(x, y), h1⟩) ((F.map i).mapDart ⟨(x, z), h2⟩) := by
  classical
  -- the neighbours in the core, and a fixed point free permutation of them
  let N : F.core i → Type u := fun u => {v : F.core i // (F.graph i).Adj u v}
  have hσ : ∀ u : F.core i, ∃ σ : Equiv.Perm (N u), (∀ v, σ v ≠ v) ∧
      ∀ e : (⟨x, hx⟩ : F.core i) = u, σ (e ▸ ⟨⟨y, hy⟩, h1⟩) = e ▸ ⟨⟨z, hz⟩, h2⟩ := by
    intro u
    by_cases e : (⟨x, hx⟩ : F.core i) = u
    · subst e
      obtain ⟨σ, h3, h4⟩ := exists_perm (α := N ⟨x, hx⟩) (a := ⟨⟨y, hy⟩, h1⟩) (b := ⟨⟨z, hz⟩, h2⟩)
        (fun e => hyz (congrArg (fun v => v.1.1) e))
      exact ⟨σ, h4, fun _ => h3⟩
    · obtain ⟨a, ha, b, hb, hab, h3, h4⟩ := core_twoNbr i u.1 u.2
      obtain ⟨σ, -, h5⟩ := exists_perm (α := N u) (a := ⟨⟨a, ha⟩, h3⟩) (b := ⟨⟨b, hb⟩, h4⟩)
        (fun e => hab (congrArg (fun v => v.1.1) e))
      exact ⟨σ, h5, fun e' => absurd e' e⟩
  choose σ hσ1 hσ2 using hσ
  -- the walk without backtracks
  let E : Type u := Σ v : F.core i, N v
  let T : E → E := fun e => ⟨(σ e.1 e.2).1, e.1, (σ e.1 e.2).2.symm⟩
  have hT : Function.Injective T := by
    rintro ⟨u, a⟩ ⟨u', a'⟩ h
    obtain rfl : u = u' := congrArg (fun e : E => e.2.1) h
    have h3 : (σ u a).1 = (σ u a').1 := congrArg (fun e : E => e.1) h
    rw [(σ u).injective (Subtype.ext h3)]
  let e₀ : E := ⟨⟨x, hx⟩, ⟨y, hy⟩, h1⟩
  have h3 : (T e₀).1 = ⟨z, hz⟩ := congrArg Subtype.val (hσ2 ⟨x, hx⟩ rfl)
  obtain ⟨n, hn, hper⟩ := Function.mem_periodicPts.1 (hT.mem_periodicPts e₀)
  have hne : NeZero n := ⟨hn.ne'⟩
  let g : ℕ → E := fun k => T^[k] e₀
  have hg : ∀ k, g (k + 1) = T (g k) := fun k => Function.iterate_succ_apply' _ _ _
  have hs : ∀ k : ZMod n, g (k + 1).val = g (k.val + 1) := fun k => by
    rw [zmod_val_succ hn]
    split_ifs with h
    · rfl
    · have := k.val_lt
      rw [show k.val + 1 = n by omega]
      exact hper.symm
  have hx1 : ∀ k : ZMod n, (g (k + 1).val).2.1 = (g k.val).1 := fun k => by rw [hs, hg]
  let c : F.Cycle :=
    { i := i
      n := n
      pos := hn
      x := fun k => (g k.val).2.1.1
      adj := fun k => by rw [hx1]; exact (g k.val).2.2.symm
      immersed := fun k h => by
        rw [show k + 2 = (k + 1) + 1 by ring, hx1, hs, hg] at h
        exact hσ1 _ _ (Subtype.ext (Subtype.ext h)) }
  have c0 : c.x 0 = y := by show (g (0 : ZMod n).val).2.1.1 = y; rw [ZMod.val_zero]; rfl
  have c1 : c.x (0 + 1) = x := by
    show (g (0 + 1 : ZMod n).val).2.1.1 = x
    rw [hx1, ZMod.val_zero]; rfl
  have c2 : c.x (0 + 1 + 1) = z := by
    show (g (0 + 1 + 1 : ZMod n).val).2.1.1 = z
    rw [hx1, hs, ZMod.val_zero, hg]
    show (T e₀).1.1 = z
    rw [h3]
  have hd : ∀ {k : ZMod n} {a b : F.R i} (h : (F.graph i).Adj a b), c.x k = a → c.x (k + 1) = b →
      F.diskComplex.bd c k = (F.map i).mapDart ⟨(a, b), h⟩ := by
    rintro k _ _ h rfl rfl; rfl
  refine ⟨⟨c, (0 : ZMod n), true⟩, ?_, ?_⟩
  · show F.diskComplex.bd c ((0 : ZMod n) + ((0 : ℕ) : ZMod n)) = _
    rw [Nat.cast_zero, add_zero]
    exact hd h1.symm c0 c1
  · show F.diskComplex.bd c ((0 : ZMod n) + ((1 : ℕ) : ZMod n)) = _
    rw [Nat.cast_one]
    exact hd h2 c1 c2

end Core

end RelatorFamily

end PropA
