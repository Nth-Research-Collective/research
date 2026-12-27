import DevSq
import Systolic

/-!
# Property A for graphs with the properties of hereditary modular graphs

`IsQuadricLike` is what the descent needs: distances to a base vertex change by one along each
edge, the quadrangle condition, and a diagonal for each hexagon around a vertex.
-/

open Set Metric

universe u

namespace PropA

variable {V : Type u} {G : SimpleGraph V}

/-- The properties of the 1-skeleton of a quadric complex that the descent needs. -/
structure IsQuadricLike (G : SimpleGraph V) : Prop where
  parity : ∀ p v w, G.Adj v w → G.dist p w = G.dist p v + 1 ∨ G.dist p v = G.dist p w + 1
  quad : ∀ p u a b, G.Adj u a → G.Adj u b → a ≠ b → G.dist p a + 1 = G.dist p u →
    G.dist p b + 1 = G.dist p u → ∃ t, G.Adj t a ∧ G.Adj t b ∧ G.dist p t + 2 = G.dist p u
  hex : ∀ u a₀ a₁ a₂ b₀ b₁ b₂, G.Adj u a₀ → G.Adj u a₁ → G.Adj u a₂ → a₀ ≠ a₁ → a₁ ≠ a₂ →
    a₂ ≠ a₀ → G.Adj a₀ b₀ → G.Adj a₁ b₀ → G.Adj a₁ b₁ → G.Adj a₂ b₁ → G.Adj a₂ b₂ → G.Adj a₀ b₂ →
    b₀ ≠ u → b₁ ≠ u → b₂ ≠ u → G.Adj a₀ b₁ ∨ G.Adj a₁ b₂ ∨ G.Adj a₂ b₀

/-- The graph of a simply connected locally quadric complex. -/
theorem SqCx.isQuadricLike {V D : Type u} (X : SqCx V D) (hX : X.SimplyConnected)
    {G : SimpleGraph V} (hG : G.Connected)
    (hadj : ∀ v w, G.Adj v w ↔ v ≠ w ∧ ∃ d, X.src d = v ∧ X.tgt d = w) : IsQuadricLike G := by
  have hne : ∀ d, X.src d ≠ X.tgt d := fun d e => by
    obtain ⟨lev, -, h1, -⟩ := X.exists_level hX (X.src d)
    have := h1 d
    rw [← e] at this; omega
  have adj : ∀ d, G.Adj (X.src d) (X.tgt d) := fun d => (hadj _ _).2 ⟨hne d, d, rfl, rfl⟩
  have lev : ∀ p : V, ∃ lev : V → ℕ, (∀ v, G.dist p v = lev v) ∧ (∀ v, lev v = 0 ↔ v = p) ∧
      (∀ d, lev (X.tgt d) = lev (X.src d) + 1 ∨ lev (X.src d) = lev (X.tgt d) + 1) ∧
      (∀ d e, X.src d = X.src e → lev (X.tgt d) < lev (X.src d) → lev (X.tgt e) < lev (X.src e) →
        d ≠ e → ∃ k l, X.Q d k e l ∧ lev (X.tgt k) + 1 = lev (X.tgt d)) := fun p => by
    obtain ⟨lev, h0, h1, h2, h3⟩ := X.exists_level hX p
    refine ⟨lev, dist_eq_level hG h0 ?_ ?_, h0, h1, h3⟩
    · intro v w h
      obtain ⟨-, d, rfl, rfl⟩ := (hadj v w).1 h
      have := h1 d; omega
    · intro v n hv
      obtain ⟨d, rfl, hd⟩ := h2 v n hv
      exact ⟨X.tgt d, adj d, hd⟩
  -- each 4-cycle bounds a square
  have four : ∀ d e w, X.src d = X.src e → d ≠ e → G.Adj (X.tgt d) w → G.Adj (X.tgt e) w →
      w ≠ X.src d → ∃ k l, X.Q d k e l ∧ X.tgt k = w := by
    intro d e w h1 h2 h3 h4 h5
    obtain ⟨lev, hl, h0, hp, hs⟩ := lev w
    have a0 : lev w = 0 := (h0 w).2 rfl
    have a1 : lev (X.tgt d) = 1 := by
      rw [← hl, SimpleGraph.dist_eq_one_iff_adj.2 h3.symm]
    have a2 : lev (X.tgt e) = 1 := by
      rw [← hl, SimpleGraph.dist_eq_one_iff_adj.2 h4.symm]
    have a3 : lev (X.src d) = 2 := by
      have := hp d
      have h6 : lev (X.src d) ≠ 0 := fun h => h5 ((h0 _).1 h).symm
      omega
    obtain ⟨k, l, h6, h7⟩ := hs d e h1 (by omega) (by rw [← h1]; omega) h2
    exact ⟨k, l, h6, (h0 _).1 (by omega)⟩
  constructor
  · intro p v w h
    obtain ⟨lev, hl, -, hp, -⟩ := lev p
    obtain ⟨-, d, rfl, rfl⟩ := (hadj _ _).1 h
    simp only [hl]
    exact hp d
  · intro p u a b ha hb hab h1 h2
    obtain ⟨lev, hl, h0, hp, hs⟩ := lev p
    obtain ⟨-, d, rfl, rfl⟩ := (hadj _ _).1 ha
    obtain ⟨-, e, he, rfl⟩ := (hadj _ _).1 hb
    simp only [hl] at h1 h2 ⊢
    obtain ⟨k, l, h3, h4⟩ := hs d e he.symm (by omega) (by rw [he]; omega) (fun h => hab (by rw [h]))
    refine ⟨X.tgt k, ?_, ?_, by omega⟩
    · rw [← X.Q_mid h3]; exact (adj k).symm
    · rw [Q_tgt h3, ← X.Q_mid (X.Q_swap h3)]; exact (adj l).symm
  · intro u a₀ a₁ a₂ b₀ b₁ b₂ h0 h1 h2 n01 n12 n20 c1 c2 c3 c4 c5 c6 m0 m1 m2
    by_cases e1 : b₀ = b₁
    · exact Or.inl (e1 ▸ c1)
    by_cases e2 : b₁ = b₂
    · exact Or.inr (Or.inl (e2 ▸ c3))
    by_cases e3 : b₂ = b₀
    · exact Or.inr (Or.inr (e3 ▸ c5))
    obtain ⟨-, d₀, rfl, rfl⟩ := (hadj _ _).1 h0
    obtain ⟨-, d₁, hd₁, rfl⟩ := (hadj _ _).1 h1
    obtain ⟨-, d₂, hd₂, rfl⟩ := (hadj _ _).1 h2
    obtain ⟨p₀, q₁, s1, rfl⟩ := four d₀ d₁ b₀ hd₁.symm (fun h => n01 (by rw [h])) c1 c2 m0
    obtain ⟨p₁, q₂, s2, rfl⟩ := four d₁ d₂ b₁ (hd₁.trans hd₂.symm) (fun h => n12 (by rw [h])) c3 c4
      (by rw [hd₁]; exact m1)
    obtain ⟨p₂, q₀, s3, rfl⟩ := four d₂ d₀ b₂ hd₂ (fun h => n20 (by rw [h])) c5 c6
      (by rw [hd₂]; exact m2)
    have t1 := Q_tgt s1
    have t2 := Q_tgt s2
    have t3 := Q_tgt s3
    rcases X.rep3 s1 s2 s3 (fun h => e3 (by rw [t3, h])) (fun h => e1 (by rw [t1, h]))
      (fun h => e2 (by rw [t2, h])) with ⟨δ, f, -⟩ | ⟨δ, f, -⟩ | ⟨δ, f, -⟩
    · left
      have a := adj δ
      rw [X.Q_src f, X.Q_mid s1, ← X.Q_mid (X.Q_swap f), X.src_rev] at a
      exact a
    · right; left
      have a := adj δ
      rw [X.Q_src f, X.Q_mid s2, ← X.Q_mid (X.Q_swap f), X.src_rev] at a
      exact a
    · right; right
      have a := adj δ
      rw [X.Q_src f, X.Q_mid s3, ← X.Q_mid (X.Q_swap f), X.src_rev] at a
      exact a

namespace IsQuadricLike

variable (hB : IsQuadricLike G) (hG : G.Connected)
include hB hG

omit hB in
lemma exists_lower (p : V) {n : ℕ} {v : V} (hv : G.dist p v = n + 1) :
    ∃ a, G.Adj a v ∧ G.dist p a = n := by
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
    exact ⟨a, h.symm, by omega⟩

/-- Finitely many lower neighbors of one vertex have a common lower neighbor. -/
lemma exists_common_lower (p : V) {n : ℕ} {u : V} (hu : G.dist p u = n + 2) :
    ∀ (k : ℕ) (s : Finset V), s.card = k + 1 → (∀ v ∈ s, G.Adj u v ∧ G.dist p v = n + 1) →
      ∃ a, G.dist p a = n ∧ ∀ v ∈ s, G.Adj a v := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hs hn
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
    obtain ⟨a, h1, h2⟩ := exists_lower hG p (hn v (Finset.mem_singleton_self v)).2
    exact ⟨a, h2, fun w hw => by rw [Finset.mem_singleton.1 hw]; exact h1⟩
  | succ k ih =>
    intro s hs hn
    obtain ⟨v₁, h1⟩ : s.Nonempty := Finset.card_pos.1 (by omega)
    obtain ⟨v₂, h2⟩ : (s.erase v₁).Nonempty := Finset.card_pos.1 (by
      rw [Finset.card_erase_of_mem h1]; omega)
    have h2' := Finset.mem_of_mem_erase h2
    have h12 : v₁ ≠ v₂ := (Finset.ne_of_mem_erase h2).symm
    have er : ∀ v ∈ s, ∃ a, G.dist p a = n ∧ ∀ w ∈ s, w ≠ v → G.Adj a w := fun v hv => by
      obtain ⟨a, h3, h4⟩ := ih (s.erase v) (by rw [Finset.card_erase_of_mem hv]; omega)
        (fun w hw => hn w (Finset.mem_of_mem_erase hw))
      exact ⟨a, h3, fun w hw hne => h4 w (Finset.mem_erase.2 ⟨hne, hw⟩)⟩
    obtain ⟨a₁, ha₁, hb₁⟩ := er v₁ h1
    obtain ⟨a₂, ha₂, hb₂⟩ := er v₂ h2'
    obtain ⟨a₃, hc₁, hc₂, ha₃⟩ := hB.quad p u v₁ v₂ (hn _ h1).1 (hn _ h2').1 h12
      (by have := (hn _ h1).2; omega) (by have := (hn _ h2').2; omega)
    by_cases f1 : G.Adj a₁ v₁
    · exact ⟨a₁, ha₁, fun v hv => if e : v = v₁ then e ▸ f1 else hb₁ v hv e⟩
    by_cases f2 : G.Adj a₂ v₂
    · exact ⟨a₂, ha₂, fun v hv => if e : v = v₂ then e ▸ f2 else hb₂ v hv e⟩
    refine ⟨a₃, by omega, fun v hv => ?_⟩
    by_cases e1 : v = v₁
    · exact e1 ▸ hc₁
    by_cases e2 : v = v₂
    · exact e2 ▸ hc₂
    have ne : ∀ {a}, G.dist p a = n → a ≠ u := fun h e => by rw [e] at h; omega
    rcases hB.hex u v₁ v v₂ a₂ a₁ a₃ (hn _ h1).1 (hn _ hv).1 (hn _ h2').1 (Ne.symm e1) e2 h12.symm
      (hb₂ _ h1 h12).symm (hb₂ _ hv e2).symm (hb₁ _ hv e1).symm (hb₁ _ h2' h12.symm).symm hc₂.symm
      hc₁.symm (ne ha₂) (ne ha₁) (ne (by omega)) with h | h | h
    · exact absurd h.symm f1
    · exact h.symm
    · exact absurd h.symm f2

theorem hasLabels (hf : ∀ v, (G.neighborSet v).Finite) : HasLabels G := by
  classical
  intro p y hpy
  obtain ⟨m, hm⟩ : ∃ m, G.dist p y = m := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | h
    · exact absurd (hG.dist_eq_zero_iff.1 hm) hpy
    · exact h
  set s := IsBridgedLike.chain G p y m with hs
  have lev : ∀ {k u}, u ∈ s k → G.dist p u + k = m := fun h => IsBridgedLike.chain_level hm h
  -- each set of the chain is nonempty and finite, and lies below one vertex
  have main : ∀ k ≤ m, (s k).Nonempty ∧ (s k).Finite ∧
      (k = 0 ∨ ∃ u, G.dist p u + k = m + 1 ∧ ∀ v ∈ s k, G.Adj u v) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨⟨y, rfl⟩, finite_singleton y, Or.inl rfl⟩
    | succ k ih =>
      intro hk
      obtain ⟨⟨u, hu⟩, h2, h3⟩ := ih (by omega)
      have hlu := lev hu
      obtain ⟨n, hn⟩ : ∃ n, n + (k + 1) = m := ⟨m - (k + 1), by omega⟩
      refine ⟨?_, (hf u).subset fun w hw => (hw.2 u hu).symm, Or.inr ⟨u, by omega,
        fun v hv => (hv.2 u hu).symm⟩⟩
      rcases h3 with rfl | ⟨t, ht, ht'⟩
      · obtain ⟨a, h3, h4⟩ := exists_lower hG p (n := n) (v := u) (by omega)
        have h5 : G.dist p a + (0 + 1) = m := by omega
        refine ⟨a, h5, fun v hv => ?_⟩
        rw [show v = u from (show v = y from hv).trans (show u = y from hu).symm]
        exact h3
      · have hcard : 0 < h2.toFinset.card := Finset.card_pos.2 ⟨u, h2.mem_toFinset.2 hu⟩
        obtain ⟨a, ha, ha'⟩ := hB.exists_common_lower hG p (n := n) (u := t) (by omega)
          (h2.toFinset.card - 1) h2.toFinset (by omega) (fun v hv => by
            have hv := h2.mem_toFinset.1 hv
            have := lev hv
            exact ⟨ht' v hv, by omega⟩)
        exact ⟨a, by omega, fun v hv => ha' v (h2.mem_toFinset.2 hv)⟩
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
  -- the step: a decrease of the distance to `x` propagates towards `p`
  intro k hk l h1 h2 v hv
  obtain ⟨u, hu⟩ := (main (k + 1) (by omega)).1
  obtain ⟨⟨b, hb⟩, hfin, -⟩ := main k (by omega)
  have hvu : G.Adj v u := hv.2 u hu
  have hub : ∀ c ∈ s k, G.Adj u c := hu.2
  have l1 := hB.parity x v u hvu
  have l3 := h2 u hu
  have lb := h1 b hb
  have pv := lev hv
  have pb := lev hb
  by_contra hne
  have h : G.dist x v = l := by omega
  cases l with
  | zero =>
    rw [hG.dist_eq_zero_iff] at h lb
    rw [← h] at pv
    rw [← lb] at pb
    omega
  | succ l =>
    obtain ⟨w, hw1, hw2⟩ := hB.exists_common_lower hG x (n := l) (u := u) (by omega)
      ((insert v hfin.toFinset).card - 1) (insert v hfin.toFinset)
      (by have := Finset.card_pos.2 (Finset.insert_nonempty v hfin.toFinset); omega)
      (fun a ha => by
        rcases Finset.mem_insert.1 ha with e | ha
        · rw [e]; exact ⟨hvu.symm, h⟩
        · exact ⟨hub a (hfin.mem_toFinset.1 ha), h1 a (hfin.mem_toFinset.1 ha)⟩)
    have hwv := hw2 v (Finset.mem_insert_self _ _)
    have hwb : ∀ c ∈ s k, G.Adj w c := fun c hc =>
      hw2 c (Finset.mem_insert_of_mem (hfin.mem_toFinset.2 hc))
    have p2 := hB.parity p w v hwv
    have p3 := hB.parity p w b (hwb b hb)
    have hws : w ∈ s (k + 1) := ⟨by omega, hwb⟩
    have := h2 w hws
    omega

/-- The conclusions of Corollary 3.2 for bounded degree graphs with the quadric properties. -/
theorem graphConclusion (hD : BoundedDegree G) : GraphConclusion G hG := by
  have := hG.nonempty
  obtain ⟨D, hD'⟩ := id hD
  exact (hB.hasLabels hG fun v => finite_of_encard_le_coe (hD' v)).graphConclusion hG hD

end IsQuadricLike

end PropA
