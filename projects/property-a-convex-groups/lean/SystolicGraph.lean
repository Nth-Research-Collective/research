import GraphDescent

/-!
# Property A for graphs with the projection property of bridged graphs

`IsBridgedLike`: for each base vertex `p`, two lower neighbors of a vertex are equal or adjacent,
and two adjacent vertices of one sphere have a common lower neighbor.
-/

open Set Metric

universe u

namespace PropA

variable {V : Type u} {G : SimpleGraph V}

/-- The projection property for all base vertices. -/
structure IsBridgedLike (G : SimpleGraph V) : Prop where
  lower_adj : ∀ p v a b, G.Adj v a → G.Adj v b → G.dist p a + 1 = G.dist p v →
    G.dist p b + 1 = G.dist p v → a = b ∨ G.Adj a b
  common : ∀ p v w, G.Adj v w → G.dist p v = G.dist p w →
    ∃ a, G.Adj a v ∧ G.Adj a w ∧ G.dist p a + 1 = G.dist p v

namespace IsBridgedLike

variable (hB : IsBridgedLike G) (hG : G.Connected)
include hB hG

lemma four {a b c d : V} (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) :
    a = c ∨ b = d ∨ G.Adj a c ∨ G.Adj b d := by
  by_cases hac : a = c
  · exact Or.inl hac
  by_cases hac' : G.Adj a c
  · exact Or.inr (Or.inr (Or.inl hac'))
  have e1 : G.dist a b = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h1
  have e2 : G.dist a d = 1 := SimpleGraph.dist_eq_one_iff_adj.2 h4.symm
  have e3 : G.dist a c = 2 := by
    have t := hG.dist_triangle (u := a) (v := b) (w := c)
    rw [e1, SimpleGraph.dist_eq_one_iff_adj.2 h2] at t
    have n0 : G.dist a c ≠ 0 := fun h => hac (hG.dist_eq_zero_iff.1 h)
    have n1 : G.dist a c ≠ 1 := fun h => hac' (SimpleGraph.dist_eq_one_iff_adj.1 h)
    omega
  rcases hB.lower_adj a c b d h2.symm h3 (by omega) (by omega) with h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr h))

/-- A finite clique in a sphere has a common lower neighbor. -/
lemma exists_common_lower (p : V) {n : ℕ} : ∀ (k : ℕ) (s : Finset V), s.card = k + 1 →
    (∀ v ∈ s, G.dist p v = n + 1) → (∀ v ∈ s, ∀ w ∈ s, v ≠ w → G.Adj v w) →
    ∃ a, G.dist p a = n ∧ ∀ v ∈ s, G.Adj a v := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hs hn _
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    have hv := hn v (Finset.mem_singleton_self v)
    obtain ⟨q, hq⟩ := hG.exists_walk_length_eq_dist v p
    rw [G.dist_comm, hv] at hq
    cases q with
    | nil => simp at hq
    | cons h q =>
      rename_i a
      rw [SimpleGraph.Walk.length_cons] at hq
      have h1 : G.dist p a ≤ n := by rw [G.dist_comm]; exact (SimpleGraph.dist_le q).trans (by omega)
      have h2 := hG.dist_triangle (u := p) (v := a) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at h2
      refine ⟨a, by omega, fun w hw => ?_⟩
      rw [Finset.mem_singleton.1 hw]; exact h.symm
  | succ k ih =>
    intro s hs hn hc
    obtain ⟨v₁, h1⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v₂, h2⟩ : (s.erase v₁).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem h1]; omega)
    have h2' := Finset.mem_of_mem_erase h2
    have h12 : v₁ ≠ v₂ := (Finset.ne_of_mem_erase h2).symm
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · -- an edge
      obtain ⟨a, ha1, ha2, ha3⟩ := hB.common p v₁ v₂ (hc _ h1 _ h2' h12)
        ((hn _ h1).trans (hn _ h2').symm)
      refine ⟨a, by have := hn _ h1; omega, fun v hv => ?_⟩
      have h3 : s = {v₁, v₂} := (Finset.eq_of_subset_of_card_le
        (Finset.insert_subset h1 (Finset.singleton_subset_iff.2 h2'))
        (by rw [Finset.card_pair h12]; omega)).symm
      rw [h3] at hv
      rcases Finset.mem_insert.1 hv with rfl | hv
      · exact ha1
      · rw [Finset.mem_singleton.1 hv]; exact ha2
    have er : ∀ v ∈ s, ∃ a, G.dist p a = n ∧ ∀ w ∈ s, w ≠ v → G.Adj a w := fun v hv => by
      obtain ⟨a, h3, h4⟩ := ih (s.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
        (fun w hw => hn w (Finset.mem_of_mem_erase hw))
        (fun w hw w' hw' => hc w (Finset.mem_of_mem_erase hw) w' (Finset.mem_of_mem_erase hw'))
      exact ⟨a, h3, fun w hw hne => h4 w (Finset.mem_erase.2 ⟨hne, hw⟩)⟩
    obtain ⟨a₁, ha₁, hb₁⟩ := er v₁ h1
    obtain ⟨a₂, ha₂, hb₂⟩ := er v₂ h2'
    -- a third vertex shows that `a₁` and `a₂` are equal or adjacent
    obtain ⟨v₃, h3⟩ : ((s.erase v₁).erase v₂).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem h1]; omega)
    have h32 := Finset.ne_of_mem_erase h3
    have h31 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h3)
    have h3' := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase h3)
    have fin1 : G.Adj a₁ v₁ → ∃ a, G.dist p a = n ∧ ∀ v ∈ s, G.Adj a v := fun h =>
      ⟨a₁, ha₁, fun v hv => if e : v = v₁ then e ▸ h else hb₁ v hv e⟩
    have fin2 : G.Adj a₂ v₂ → ∃ a, G.dist p a = n ∧ ∀ v ∈ s, G.Adj a v := fun h =>
      ⟨a₂, ha₂, fun v hv => if e : v = v₂ then e ▸ h else hb₂ v hv e⟩
    have hv3 := hn v₃ h3'
    rcases hB.lower_adj p v₃ a₁ a₂ (hb₁ v₃ h3' h31).symm (hb₂ v₃ h3' h32).symm (by omega) (by omega)
      with h | h
    · exact fin1 (h ▸ hb₂ v₁ h1 h12)
    · rcases hB.four hG (hc _ h1 _ h2' h12) (hb₁ v₂ h2' h12.symm).symm h (hb₂ v₁ h1 h12)
        with e | e | e | e
      · have := hn _ h1; rw [e, ha₁] at this; omega
      · have := hn _ h2'; rw [e, ha₂] at this; omega
      · exact fin1 e.symm
      · exact fin2 e.symm

/-- The chain of iterated projections from `y` towards `p`. -/
def chain (G : SimpleGraph V) (p y : V) (m : ℕ) : ℕ → Set V
  | 0 => {y}
  | k + 1 => {w | G.dist p w + (k + 1) = m ∧ ∀ u ∈ chain G p y m k, G.Adj w u}

omit hB hG in
lemma chain_level {p y : V} {m : ℕ} (hm : G.dist p y = m) {k : ℕ} {u : V}
    (h : u ∈ chain G p y m k) : G.dist p u + k = m := by
  cases k with
  | zero => rw [show u = y from h, hm]; rfl
  | succ k => exact h.1

theorem hasLabels (hf : ∀ v, (G.neighborSet v).Finite) : HasLabels G := by
  classical
  intro p y hpy
  obtain ⟨m, hm⟩ : ∃ m, G.dist p y = m := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd (hG.dist_eq_zero_iff.1 hm) hpy
    · exact h
  set s := chain G p y m with hs
  have lev : ∀ {k u}, u ∈ s k → G.dist p u + k = m := fun h => chain_level hm h
  -- each set of the chain is a nonempty finite clique
  have main : ∀ k ≤ m, (s k).Nonempty ∧ (s k).Finite ∧ ∀ v ∈ s k, ∀ w ∈ s k, v ≠ w → G.Adj v w := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨⟨y, rfl⟩, finite_singleton y, ?_⟩
      intro v hv w hw h
      exact absurd ((show v = y from hv).trans (show w = y from hw).symm) h
    | succ k ih =>
      intro hk
      obtain ⟨⟨u, hu⟩, h2, h3⟩ := ih (by omega)
      refine ⟨?_, (hf u).subset fun w hw => (hw.2 u hu).symm, fun v hv w hw hne => ?_⟩
      · obtain ⟨n, hn⟩ : ∃ n, n + (k + 1) = m := ⟨m - (k + 1), by omega⟩
        have hcard : 0 < h2.toFinset.card := Finset.card_pos.2 ⟨u, h2.mem_toFinset.2 hu⟩
        obtain ⟨a, ha, ha'⟩ := hB.exists_common_lower hG p (n := n) (h2.toFinset.card - 1)
          h2.toFinset (by omega)
          (fun v hv => by have := lev (h2.mem_toFinset.1 hv); omega)
          (fun v hv w hw => h3 v (h2.mem_toFinset.1 hv) w (h2.mem_toFinset.1 hw))
        exact ⟨a, by omega, fun v hv => ha' v (h2.mem_toFinset.2 hv)⟩
      · have a1 := lev hu
        have a2 := hv.1
        have a3 := hw.1
        exact (hB.lower_adj p u v w (hv.2 u hu).symm (hw.2 u hu).symm (by omega) (by omega)).resolve_left
          hne
  have hend : s m = {p} := by
    obtain ⟨u, hu⟩ := (main m le_rfl).1
    ext v
    constructor
    · intro hv
      have := lev hv
      exact (hG.dist_eq_zero_iff.1 (by omega : G.dist p v = 0)).symm
    · rintro rfl
      have := lev hu
      rwa [← hG.dist_eq_zero_iff.1 (by omega : G.dist v u = 0)] at hu
  obtain ⟨n, hn⟩ : ∃ n, n + 1 = m := ⟨m - 1, by omega⟩
  obtain ⟨z, hz⟩ := (main n (by omega)).1
  have hpm : p ∈ s (n + 1) := by rw [hn, hend]; rfl
  refine ⟨z, hpm.2 z hz, fun x => ?_⟩
  have := labels_of_chain hG hm s rfl hend (fun k hk => (main k hk).1)
    (fun k _ u hu v hv => (hv.2 u hu).symm) x ?_
  · rcases this with ⟨k, hk, h⟩ | h
    · obtain rfl : k = n := by omega
      exact Or.inl (h z hz)
    · exact Or.inr h
  -- the step: a full decrease of the distance to `x` propagates towards `p`
  intro k hk l h1 h2 v hv
  obtain ⟨u, hu⟩ := (main (k + 1) (by omega)).1
  obtain ⟨b, hb⟩ := (main k (by omega)).1
  have hvu : ∀ u ∈ s (k + 1), G.Adj v u := hv.2
  have e1 : ∀ {a b : V}, G.Adj a b → G.dist x a ≤ G.dist x b + 1 := fun {a b} h => by
    have := hG.dist_triangle (u := x) (v := b) (w := a)
    rwa [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at this
  have p1 : ∀ {a b : V}, G.Adj a b → G.dist p a ≤ G.dist p b + 1 := fun {a b} h => by
    have := hG.dist_triangle (u := p) (v := b) (w := a)
    rwa [SimpleGraph.dist_eq_one_iff_adj.2 h.symm] at this
  have l1 := e1 (hvu u hu)
  have l2 := e1 (hvu u hu).symm
  have l3 := h2 u hu
  have lb := h1 b hb
  have pv := lev hv
  have pb := lev hb
  have pu := lev hu
  have hub : G.Adj u b := hu.2 b hb
  by_contra hne
  rcases (by omega : G.dist x v = l ∨ G.dist x v = l + 1) with h | h
  · rcases hB.lower_adj x u v b (hvu u hu).symm hub (by omega) (by omega) with e | e
    · subst e; omega
    · have := p1 e.symm; omega
  · obtain ⟨-, hfin, hcl⟩ := main (k + 1) (by omega)
    obtain ⟨w, hw1, hw2⟩ := hB.exists_common_lower hG x (n := l) ((insert v hfin.toFinset).card - 1)
      (insert v hfin.toFinset)
      (by have := Finset.card_pos.2 (Finset.insert_nonempty v hfin.toFinset); omega)
      (fun a ha => by
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact h
        · exact h2 a (hfin.mem_toFinset.1 ha))
      (fun a ha c hc hac => by
        rcases Finset.mem_insert.1 ha with e | ha <;> rcases Finset.mem_insert.1 hc with e' | hc
        · exact absurd (e.trans e'.symm) hac
        · exact e ▸ hvu c (hfin.mem_toFinset.1 hc)
        · exact e' ▸ (hvu a (hfin.mem_toFinset.1 ha)).symm
        · exact hcl a (hfin.mem_toFinset.1 ha) c (hfin.mem_toFinset.1 hc) hac)
    have hwv := hw2 v (Finset.mem_insert_self _ _)
    have hwu := hw2 u (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hu))
    have p2 := p1 hwv
    have hwb : ∀ c ∈ s k, G.Adj w c := fun c hc => by
      have pc := lev hc
      have lc := h1 c hc
      rcases hB.lower_adj x u w c hwu.symm (hu.2 c hc) (by omega) (by omega) with e | e
      · subst e; omega
      · exact e
    have p3 := p1 (hwb b hb).symm
    have hws : w ∈ s (k + 1) := ⟨by omega, hwb⟩
    have := h2 w hws
    omega

end IsBridgedLike

end PropA
