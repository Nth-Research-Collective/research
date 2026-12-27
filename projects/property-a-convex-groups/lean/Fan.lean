import Quadric
import Challenge
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Tactic.FinCases

/-!
# Lemma 4.2: the disk of three polygons

Three polygons with `m i + 2` sides are glued around the vertex `none`. The other vertices and the
exterior edges are the pairs `(i, j)` with `j < m i`. The edge `(i, j)` of the polygon `i` ends at
the vertex `(i, j)`. The vertex `(i, m i - 1)` is the end of the radial edge `i`.
-/

open List

universe u

namespace PropA

namespace Fan

variable (m : ZMod 3 → ℕ)

/-- The exterior edges. -/
abbrev Ext : Type := {p : ZMod 3 × ℕ // p.2 < m p.1}

/-- The oriented edges: `(i, true)` goes out along the radial edge `i`, and `(e, true)` goes along
the boundary of the polygon. -/
abbrev Dt : Type := (ZMod 3 × Bool) ⊕ (Ext m × Bool)

variable {m} (hm : ∀ i, 0 < m i)

/-- The end of the radial edge. -/
def tip (i : ZMod 3) : Ext m := ⟨(i, m i - 1), by have := hm i; simp; omega⟩

/-- The first exterior edge of a polygon. -/
def fst (i : ZMod 3) : Ext m := ⟨(i, 0), hm i⟩

def rv : Dt m → Dt m := Sum.map (fun p => (p.1, !p.2)) fun p => (p.1, !p.2)

def sr : Dt m → Option (Ext m)
  | .inl (_, true) => none
  | .inl (i, false) => some (tip hm i)
  | .inr (e, false) => some e
  | .inr (e, true) => if e.1.2 = 0 then some (tip hm (e.1.1 + 1)) else
      some ⟨(e.1.1, e.1.2 - 1), lt_of_le_of_lt (Nat.sub_le _ _) e.2⟩

/-- The next side of a polygon, or of the outer polygon. -/
def nx : Dt m → Dt m
  | .inl (i, false) => .inl (i + 1, true)
  | .inl (i, true) => .inr (fst hm (i - 1), true)
  | .inr (e, true) => if h : e.1.2 + 1 < m e.1.1 then .inr (⟨(e.1.1, e.1.2 + 1), h⟩, true) else
      .inl (e.1.1, false)
  | .inr (e, false) => if e.1.2 = 0 then .inr (tip hm (e.1.1 + 1), false) else
      .inr (⟨(e.1.1, e.1.2 - 1), lt_of_le_of_lt (Nat.sub_le _ _) e.2⟩, false)

/-- The previous side. -/
def pv : Dt m → Dt m
  | .inl (i, true) => .inl (i - 1, false)
  | .inl (i, false) => .inr (tip hm i, true)
  | .inr (e, true) => if e.1.2 = 0 then .inl (e.1.1 + 1, true) else
      .inr (⟨(e.1.1, e.1.2 - 1), lt_of_le_of_lt (Nat.sub_le _ _) e.2⟩, true)
  | .inr (e, false) => if h : e.1.2 + 1 < m e.1.1 then .inr (⟨(e.1.1, e.1.2 + 1), h⟩, false) else
      .inr (fst hm (e.1.1 - 1), false)

lemma pv_nx (d : Dt m) : pv hm (nx hm d) = d := by
  rcases d with ⟨i, _ | _⟩ | ⟨⟨⟨i, j⟩, hj⟩, _ | _⟩
  · simp [nx, pv]
  · simp [nx, pv, fst]
  · by_cases h : j = 0
    · subst h
      have h1 := hm (i + 1)
      have : ¬ m (i + 1) - 1 + 1 < m (i + 1) := by omega
      simp [nx, pv, tip, fst, this]
    · have h2 : j - 1 + 1 = j := by omega
      simp only at hj
      simp [nx, pv, h, h2, hj]
  · simp only at hj
    by_cases h : j + 1 < m i
    · simp [nx, pv, h]
    · have : m i - 1 = j := by omega
      simp [nx, pv, tip, h, this]

lemma nx_pv (d : Dt m) : nx hm (pv hm d) = d := by
  rcases d with ⟨i, _ | _⟩ | ⟨⟨⟨i, j⟩, hj⟩, _ | _⟩
  · have h1 := hm i
    have : ¬ m i - 1 + 1 < m i := by omega
    simp [nx, pv, tip, this]
  · simp [nx, pv]
  · simp only at hj
    by_cases h : j + 1 < m i
    · simp [nx, pv, h]
    · have : m i - 1 = j := by omega
      simp [nx, pv, tip, fst, h, this]
  · by_cases h : j = 0
    · subst h
      simp [nx, pv, fst]
    · have h2 : j - 1 + 1 = j := by omega
      simp only at hj
      simp [nx, pv, h, h2, hj]

/-- The permutation of the sides. -/
def nxt : Equiv.Perm (Dt m) := ⟨nx hm, pv hm, pv_nx hm, nx_pv hm⟩

lemma nxt_apply (d : Dt m) : nxt hm d = nx hm d := rfl

/-- The boundary of the polygon `i`. -/
def bdy (i : ZMod 3) (k : ZMod (m i + 2)) : Dt m :=
  if h0 : k.val = 0 then .inl (i, false) else if h1 : k.val = 1 then .inl (i + 1, true) else
    .inr (⟨(i, k.val - 2), by have : k.val < m i + 2 := k.val_lt; simp; omega⟩, true)

lemma val_succ {n : ℕ} (k : ZMod (n + 2)) :
    (k + 1).val = if k.val + 1 < n + 2 then k.val + 1 else 0 := by
  have hk : k.val < n + 2 := k.val_lt
  have e : k + 1 = ((k.val + 1 : ℕ) : ZMod (n + 2)) := by push_cast; rw [ZMod.natCast_zmod_val]
  rw [e, ZMod.val_natCast]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show k.val + 1 = n + 2 by omega, Nat.mod_self]

lemma bdy_next (i : ZMod 3) (k : ZMod (m i + 2)) : bdy i (k + 1) = nx hm (bdy i k) := by
  have hk : k.val < m i + 2 := k.val_lt
  have h1 := hm i
  have e := val_succ k
  unfold bdy
  by_cases a : k.val = 0
  · simp [e, a, nx]
  by_cases b : k.val = 1
  · have : 1 + 1 < m i + 2 := by omega
    simp [e, b, nx, fst, h1]
  by_cases c : k.val + 1 < m i + 2
  · have e1 : k.val - 2 + 1 < m i := by omega
    have e2 : k.val + 1 - 2 = k.val - 2 + 1 := by omega
    simp [e, a, b, c, nx, e1, e2]
  · have e1 : ¬ k.val - 2 + 1 < m i := by omega
    simp [e, a, b, c, nx, e1]

lemma bdy_injective : Function.Injective fun s : Σ i, ZMod (m i + 2) => bdy s.1 s.2 := by
  rintro ⟨i, k⟩ ⟨i', k'⟩ h
  have hv : ∀ {i} {k k' : ZMod (m i + 2)}, k.val = k'.val → k = k' := fun h => ZMod.val_injective _ h
  dsimp only [bdy] at h
  split_ifs at h
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, and_true, and_false,
    Subtype.mk.injEq, add_left_inj, reduceCtorEq] at h
  · subst h; exact congrArg (Sigma.mk i) (hv (by omega))
  · subst h; exact congrArg (Sigma.mk i) (hv (by omega))
  · obtain ⟨rfl, h⟩ := h
    exact congrArg (Sigma.mk i) (hv (by omega))

/-- The sides of the polygons are all oriented edges except the reversed exterior edges. -/
lemma not_side_iff (d : Dt m) : (∀ i k, bdy i k ≠ d) ↔ ∃ e, d = .inr (e, false) := by
  constructor
  · intro h
    rcases d with ⟨i, _ | _⟩ | ⟨⟨⟨i, j⟩, hj⟩, _ | _⟩
    · exact absurd (by simp [bdy]) (h i 0)
    · refine absurd ?_ (h (i - 1) 1)
      have : (1 : ZMod (m (i - 1) + 2)).val = 1 := ZMod.val_one'' (by omega)
      simp [bdy, this]
    · exact ⟨_, rfl⟩
    · simp only at hj
      refine absurd ?_ (h i ((j + 2 : ℕ) : ZMod (m i + 2)))
      have : ((j + 2 : ℕ) : ZMod (m i + 2)).val = j + 2 := ZMod.val_cast_of_lt (by omega)
      simp only [bdy, this]
      simp
  · rintro ⟨e, rfl⟩ i k h
    unfold bdy at h
    split_ifs at h
    all_goals simp at h

/-- The outer polygon. -/
lemma outer_iff (d : Dt m) : (∀ i k, bdy i k ≠ d) ↔
    (nxt hm).SameCycle (.inr (fst hm 0, false)) d := by
  rw [not_side_iff]
  constructor
  · rintro ⟨⟨⟨i, j⟩, hj⟩, rfl⟩
    -- each edge of a polygon is in the cycle of its first edge
    have h1 : ∀ i j (hj : j < m i), (nxt hm).SameCycle (.inr (⟨(i, j), hj⟩, false))
        (.inr (fst hm i, false)) := by
      intro i j
      induction j with
      | zero => intro hj; exact .refl _ _
      | succ j ih =>
        intro hj
        refine Equiv.Perm.SameCycle.trans ?_ (ih (Nat.lt_of_succ_lt hj))
        have : nxt hm (.inr (⟨(i, j + 1), hj⟩, false)) = .inr (⟨(i, j), Nat.lt_of_succ_lt hj⟩, false) := by
          rw [nxt_apply]
          simp [nx]
        rw [← this]
        exact Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)
    have h2 : ∀ i, (nxt hm).SameCycle (.inr (fst hm i, false)) (.inr (fst hm (i + 1), false)) := by
      intro i
      refine Equiv.Perm.SameCycle.trans ?_ (h1 (i + 1) (m (i + 1) - 1) (tip hm (i + 1)).2)
      have : nxt hm (.inr (fst hm i, false)) = .inr (tip hm (i + 1), false) := by
        rw [nxt_apply]
        simp [nx, fst]
      exact (Equiv.Perm.sameCycle_apply_right.2 (.refl _ _)).trans (by rw [this]; exact .refl _ _)
    refine Equiv.Perm.SameCycle.trans ?_ (h1 i j hj).symm
    fin_cases i
    · exact .refl _ _
    · exact h2 0
    · exact (h2 0).trans (h2 1)
  · intro h
    have h3 : Finite (Dt m) := by
      have : Finite (Ext m) := Finite.of_injective
        (fun e : Ext m => (⟨e.1.1, e.1.2, e.2⟩ : Σ i, Fin (m i))) (by
          rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ e
          simp only [Sigma.mk.injEq] at e
          obtain ⟨rfl, e⟩ := e
          simpa using e)
      infer_instance
    obtain ⟨n, hn⟩ := h.exists_nat_pow_eq
    rw [← hn]
    clear hn h
    induction n with
    | zero => exact ⟨_, rfl⟩
    | succ n ih =>
      obtain ⟨e, he⟩ := ih
      rw [pow_succ', Equiv.Perm.mul_apply, he, nxt_apply]
      simp only [nx]
      split_ifs
      exacts [⟨_, rfl⟩, ⟨_, rfl⟩]

lemma sr_nx (d : Dt m) : sr hm (nx hm d) = sr hm (rv d) := by
  rcases d with ⟨i, _ | _⟩ | ⟨⟨⟨i, j⟩, hj⟩, _ | _⟩
  · rfl
  · simp [nx, rv, sr, fst]
  · by_cases h : j = 0
    · simp [nx, rv, sr, h]
    · simp [nx, rv, sr, h]
  · simp only at hj
    by_cases h : j + 1 < m i
    · simp [nx, rv, sr, h]
    · have : m i - 1 = j := by omega
      simp [nx, rv, sr, tip, h, this]

/-- The 2-complex of the disk. -/
def cx : TwoComplex.{0} (Option (Ext m)) where
  Dart := Dt m
  src := sr hm
  tgt d := sr hm (rv d)
  rev := rv
  rev_rev := by rintro (⟨i, _ | _⟩ | ⟨e, _ | _⟩) <;> rfl
  rev_ne := by rintro (⟨i, _ | _⟩ | ⟨e, _ | _⟩) h <;> simp [rv] at h
  src_rev _ := rfl
  Face := ZMod 3
  len i := m i + 2
  len_pos i := by omega
  bd := bdy
  closed i k := by rw [bdy_next hm]; exact sr_nx hm _

/-- One oriented edge at each vertex. -/
def kap : Option (Ext m) → Dt m
  | none => .inl (0, true)
  | some e => .inr (e, false)

lemma rot_cases (d : Dt m) : (∃ n : ℕ, (fun x => nx hm (rv x))^[n] d = kap (sr hm d)) ∧
    ∃ n : ℕ, (fun x => nx hm (rv x))^[n] (kap (sr hm d)) = d := by
  have rl : ∀ i : ZMod 3, nx hm (rv (.inl (i, true))) = .inl (i + 1, true) := fun i => rfl
  -- the three edges at the end of a radial edge
  have r1 : ∀ i, nx hm (rv (.inr (tip hm i, false))) = .inl (i, false) := fun i => by
    have := hm i
    have : ¬ m i - 1 + 1 < m i := by omega
    simp [rv, nx, tip, this]
  have r2 : ∀ i, nx hm (rv (.inl (i, false))) = .inr (fst hm (i - 1), true) := fun i => rfl
  have r3 : ∀ i, nx hm (rv (.inr (fst hm i, true))) = .inr (tip hm (i + 1), false) := fun i => by
    simp [rv, nx, fst]
  rcases d with ⟨i, _ | _⟩ | ⟨⟨⟨i, j⟩, hj⟩, _ | _⟩
  · refine ⟨⟨2, ?_⟩, ⟨1, r1 i⟩⟩
    show nx hm (rv (nx hm (rv (.inl (i, false))))) = .inr (tip hm i, false)
    rw [r2, r3, sub_add_cancel]
  · fin_cases i
    · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
    · exact ⟨⟨2, rfl⟩, ⟨1, rfl⟩⟩
    · exact ⟨⟨1, rfl⟩, ⟨2, rfl⟩⟩
  · exact ⟨⟨0, rfl⟩, ⟨0, rfl⟩⟩
  · by_cases h : j = 0
    · subst h
      have e : sr hm (.inr (⟨(i, 0), hj⟩, true)) = some (tip hm (i + 1)) := by simp [sr]
      rw [e]
      refine ⟨⟨1, r3 i⟩, ⟨2, ?_⟩⟩
      show nx hm (rv (nx hm (rv (.inr (tip hm (i + 1), false))))) = _
      rw [r1, r2, add_sub_cancel_right]; rfl
    · simp only at hj
      have e : sr hm (.inr (⟨(i, j), hj⟩, true)) = some ⟨(i, j - 1), by simp; omega⟩ := by
        simp [sr, h]
      rw [e]
      have h2 : j - 1 + 1 = j := by omega
      exact ⟨⟨1, by simp [rv, nx, h, kap]⟩, ⟨1, by simp [rv, nx, h2, hj, kap]⟩⟩

lemma rotation (d e : Dt m) (h : sr hm d = sr hm e) :
    ∃ n : ℕ, (fun x => nx hm (rv x))^[n] d = e := by
  obtain ⟨⟨n, h2⟩, -⟩ := rot_cases hm d
  obtain ⟨-, ⟨k, h3⟩⟩ := rot_cases hm e
  exact ⟨k + n, by rw [Function.iterate_add_apply, h2, h, h3]⟩

lemma connected : (cx hm).graph.Connected := by
  have h0 : ∀ v, (cx hm).graph.Reachable v none := by
    rintro (- | ⟨⟨i, j⟩, hj⟩)
    · exact .refl _
    simp only at hj
    obtain ⟨n, hn⟩ : ∃ n, n = m i - 1 - j := ⟨_, rfl⟩
    induction n generalizing j with
    | zero =>
      refine SimpleGraph.Adj.reachable ⟨by simp, .inl (i, false), ?_, rfl⟩
      show some (tip hm i) = _
      have : m i - 1 = j := by omega
      simp [tip, this]
    | succ n ih =>
      have h1 : j + 1 < m i := by omega
      refine SimpleGraph.Reachable.trans (SimpleGraph.Adj.reachable ?_) (ih (j + 1) h1 (by omega))
      refine ⟨by simp, .inr (⟨(i, j + 1), h1⟩, true), ?_, rfl⟩
      show sr hm (.inr (⟨(i, j + 1), h1⟩, true)) = _
      simp [sr]
  exact ⟨fun v w => (h0 v).trans (h0 w).symm⟩

lemma card_ext : Nat.card (Ext m) = m 0 + m 1 + m 2 := by
  have e : Ext m ≃ Σ i, Fin (m i) :=
    { toFun := fun e => ⟨e.1.1, e.1.2, e.2⟩
      invFun := fun e => ⟨(e.1, e.2.1), e.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact Fin.sum_univ_three m

instance : Finite (Ext m) := Finite.of_injective
  (fun e : Ext m => (⟨e.1.1, e.1.2, e.2⟩ : Σ i, Fin (m i))) (by
    rintro ⟨⟨i, j⟩, h⟩ ⟨⟨i', j'⟩, h'⟩ e
    simp only [Sigma.mk.injEq] at e
    obtain ⟨rfl, e⟩ := e
    simpa using e)

/-- The disk of three polygons. -/
def disk : DiskDiagram where
  Vert := Option (Ext m)
  cx := cx hm
  finV := inferInstance
  finD := inferInstanceAs (Finite (Dt m))
  finF := inferInstanceAs (Finite (ZMod 3))
  next := nxt hm
  src_next := sr_nx hm
  bd_next := bdy_next hm
  bd_injective := bdy_injective
  outer := .inr (fst hm 0, false)
  outer_iff := outer_iff hm
  rotation := rotation hm
  connected := connected hm
  euler := by
    show 2 * Nat.card (Option (Ext m)) + 2 * Nat.card (ZMod 3) = Nat.card (Dt m) + 2
    have := Fintype.ofFinite (Ext m)
    rw [Finite.card_option, Nat.card_sum, Nat.card_prod, Nat.card_prod]
    simp only [Nat.card_eq_fintype_card, ZMod.card, Fintype.card_bool]
    ring

end Fan

end PropA
