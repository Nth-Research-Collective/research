import Challenge
import Transfer

/-!
# One-step descent in graphs

`HasLabels G`: for all `p ≠ y` there is a neighbor `z` of `p` such that each vertex `x` near `y`,
relative to `d(p,y)`, is closer to `z` than to `p`. Such a graph satisfies the conclusions of
Theorem 1.1. `labels_of_chain` gets the labels from iterated projections towards `p`.
-/

open Set Metric

universe u

namespace PropA

variable {V : Type u} {G : SimpleGraph V}

/-- Labels at distance one from the center. -/
def HasLabels (G : SimpleGraph V) : Prop :=
  ∀ p y : V, p ≠ y → ∃ z, G.Adj p z ∧
    ∀ x, G.dist x z + 1 = G.dist x p ∨ 2 * G.dist x p ≤ 2 * G.dist x y + G.dist p y

lemma BoundedDegree.finite_ball (hG : G.Connected) (hD : BoundedDegree G) (n : ℕ) :
    ∃ M : ℕ, ∀ x, {y | G.dist x y ≤ n}.encard ≤ M := by
  obtain ⟨D, hD⟩ := hD
  induction n with
  | zero =>
    refine ⟨1, fun x => ?_⟩
    have : {y | G.dist x y ≤ 0} = {x} := by
      ext y; simp [hG.dist_eq_zero_iff, eq_comm]
    rw [this, encard_singleton]; rfl
  | succ n ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨M + M * D, fun x => ?_⟩
    have hsub : {y | G.dist x y ≤ n + 1} ⊆
        {y | G.dist x y ≤ n} ∪ ⋃ z ∈ {y | G.dist x y ≤ n}, G.neighborSet z := by
      intro y hy
      by_cases h : G.dist x y ≤ n
      · exact Or.inl h
      · right
        have hy' : G.dist y x = n + 1 := by
          have h1 : G.dist x y ≤ n + 1 := hy
          rw [G.dist_comm]; omega
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist y x
        cases p with
        | nil => rw [SimpleGraph.dist_self] at hy'; omega
        | cons h q =>
          rename_i z
          rw [SimpleGraph.Walk.length_cons, hy'] at hp
          have : G.dist x z ≤ n := by
            rw [G.dist_comm]; exact (SimpleGraph.dist_le q).trans (by omega)
          exact mem_biUnion this h.symm
    have hfin : {y | G.dist x y ≤ n}.Finite := finite_of_encard_le_coe (hM x)
    refine (encard_le_encard hsub).trans ((encard_union_le _ _).trans ?_)
    push_cast
    gcongr
    · exact hM x
    · have h1 : (⋃ z ∈ {y | G.dist x y ≤ n}, G.neighborSet z).encard ≤
          ∑ z ∈ hfin.toFinset, (G.neighborSet z).encard := by
        have : (⋃ z ∈ {y | G.dist x y ≤ n}, G.neighborSet z) =
            ⋃ z ∈ hfin.toFinset, G.neighborSet z := by simp
        rw [this]
        clear this
        generalize hfin.toFinset = s
        classical
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
          exact (encard_union_le _ _).trans (by gcongr)
      refine h1.trans ((Finset.sum_le_card_nsmul _ _ _ fun z _ => hD z).trans ?_)
      rw [nsmul_eq_mul]
      gcongr
      have := hM x
      rw [hfin.encard_eq_coe_toFinset_card] at this
      exact_mod_cast this

lemma graph_ulf (hG : G.Connected) (hD : BoundedDegree G) :
    @UniformlyLocallyFinite V (graphMetric G hG) := by
  let _ := graphMetric G hG
  intro r
  obtain ⟨M, hM⟩ := hD.finite_ball hG ⌊r⌋₊
  refine ⟨M, fun x => (encard_le_encard ?_).trans (hM x)⟩
  intro y hy
  have h1 : (G.dist y x : ℝ) ≤ r := hy
  rw [G.dist_comm] at h1
  exact Nat.le_floor h1

lemma boundedDegree_of_ulf (hG : G.Connected) (h : @UniformlyLocallyFinite V (graphMetric G hG)) :
    BoundedDegree G := by
  let _ := graphMetric G hG
  obtain ⟨M, hM⟩ := h 1
  refine ⟨M, fun x => (encard_le_encard ?_).trans (hM x)⟩
  intro y hy
  show ((G.dist y x : ℕ) : ℝ) ≤ 1
  rw [SimpleGraph.dist_eq_one_iff_adj.2 (SimpleGraph.Adj.symm hy)]
  simp

/-- The descent system of a graph with labels. -/
theorem HasLabels.descentSystem [Nonempty V] (hG : G.Connected) (hD : BoundedDegree G)
    (h : HasLabels G) : letI := graphMetric G hG; Nonempty (DescentSystem V) := by
  classical
  let _ := graphMetric G hG
  have hZ := graph_ulf hG hD
  have hdist : ∀ x y : V, dist x y = G.dist x y := fun _ _ => rfl
  choose z hz1 hz2 using h
  obtain ⟨M, hM⟩ := hZ 1
  let lab : ℕ → V → V → V := fun j p y =>
    if hh : dist y p ≤ 2 * j / 6 then p else
      if e : p = y then p else z p y e
  refine ⟨{
    a := fun x p => dist x p
    B := 1
    H := 6
    R := 1
    M := M
    n₀ := 6
    lab := lab
    one_le_B := le_rfl
    one_le_H := by norm_num
    one_le_n₀ := by norm_num
    one_le_M := ?_
    ball_finite := fun p => hZ.finite p 1
    ball_card := fun p => ?_
    dist_le := fun j _ x p hx => by rwa [one_mul]
    lab_mem := fun j hj p y hy => ?_
    lab_near := fun j _ p y _ hd => dite_eq_left hd
    descend := fun j hj p x y hx hy hxy => ?_ }⟩
  · have p : V := Classical.arbitrary V
    have h1 : (1 : ℕ∞) ≤ (closedBall p 1).encard :=
      Set.one_le_encard_iff_nonempty.2 ⟨p, mem_closedBall_self zero_le_one⟩
    exact_mod_cast h1.trans (hM p)
  · have := hM p
    rw [(hZ.finite p 1).encard_eq_coe_toFinset_card] at this
    exact_mod_cast this
  · simp only [lab]
    split_ifs with h1 h2
    · simp
    · simp
    · rw [hdist, SimpleGraph.dist_eq_one_iff_adj.2 (hz1 p y h2).symm]; simp
  · have hj' : (7 : ℝ) ≤ j := by exact_mod_cast hj
    simp only [lab]
    split_ifs with h1 h2
    · have := dist_triangle x y p
      linarith
    · subst h2
      rw [dist_self] at h1
      exact absurd (by positivity) h1
    · have h3 : dist x (z p y h2) ≤ dist x p + 1 := by
        have := dist_triangle x p (z p y h2)
        rwa [hdist p, SimpleGraph.dist_eq_one_iff_adj.2 (hz1 p y h2), Nat.cast_one] at this
      rcases hz2 p y h2 x with h4 | h4
      · have h4' : dist x (z p y h2) + 1 = dist x p := by
          rw [hdist, hdist]; exact_mod_cast h4
        linarith
      · have h4' : 2 * dist x p ≤ 2 * dist x y + dist p y := by
          rw [hdist, hdist, hdist]; exact_mod_cast h4
        rw [dist_comm p y] at h4'
        linarith

/-- A graph of bounded degree with labels satisfies the conclusions of Corollary 3.2. -/
theorem HasLabels.graphConclusion [Nonempty V] (hG : G.Connected) (hD : BoundedDegree G)
    (h : HasLabels G) : GraphConclusion G hG := by
  let _ := graphMetric G hG
  have hZ := graph_ulf hG hD
  have hm : MainConclusion V := (h.descentSystem hG hD).some.mainConclusion hZ
  have hnet : IsNet 0 (univ : Set V) := fun x => ⟨x, mem_closedBall_self le_rfl, mem_univ x⟩
  refine ⟨hZ, hm.2.1, ?_, hm.2.2.2.2⟩
  obtain ⟨H, i1, i2, i3, F, ⟨K, hK⟩, a, ha, r₀, hF⟩ := hm.2.2.2.1
  -- the net `univ` is a copy of `V`
  have hu : HasLogCompressionMap (univ : Set V) :=
    ⟨H, i1, i2, i3, fun x => F x, ⟨K, fun x y => hK x y⟩, a, ha, r₀, fun x y => hF x y⟩
  exact (large_scale_of_net hnet hu).1

/-- The core of the descent. `s k` is a chain of vertex sets from `{y}` to `{p}`. If the distance to
`x` grows by one along the step `k`, then it grows by one along the step `k + 1`. -/
theorem labels_of_chain (hG : G.Connected) {p y : V} {m : ℕ} (hm : G.dist p y = m) (s : ℕ → Set V)
    (h0 : s 0 = {y}) (hend : s m = {p}) (hne : ∀ k ≤ m, (s k).Nonempty)
    (hadj : ∀ k < m, ∀ u ∈ s k, ∀ v ∈ s (k + 1), G.Adj u v) (x : V)
    (hstep : ∀ k, k + 1 < m → ∀ l, (∀ u ∈ s k, G.dist x u = l) →
      (∀ u ∈ s (k + 1), G.dist x u = l + 1) → ∀ v ∈ s (k + 2), G.dist x v = l + 2) :
    (∃ k, k + 1 = m ∧ ∀ u ∈ s k, G.dist x u + 1 = G.dist x p) ∨
      2 * G.dist x p ≤ 2 * G.dist x y + G.dist p y := by
  have key : ∀ k ≤ m, (∃ j l, j + 1 = k ∧ (∀ u ∈ s j, G.dist x u = l) ∧
        ∀ u ∈ s (j + 1), G.dist x u = l + 1) ∨
      ∃ u₀ ∈ s k, ∀ u ∈ s k, G.dist x u₀ + G.dist x u ≤ 2 * G.dist x y + k := by
    intro k
    induction k with
    | zero =>
      intro _
      right
      rw [h0]
      refine ⟨y, rfl, ?_⟩
      rintro _ rfl
      omega
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨j, l, rfl, h1, h2⟩ | ⟨u₀, hu₀, hu⟩
      · exact Or.inl ⟨j + 1, l + 1, rfl, h2, hstep j (by omega) l h1 h2⟩
      · -- a vertex of `s (k+1)` nearest to `x`
        obtain ⟨v₀, hv₀, hmin⟩ : ∃ v₀ ∈ s (k + 1), ∀ v ∈ s (k + 1), G.dist x v₀ ≤ G.dist x v := by
          obtain ⟨v₀, h1, h2⟩ := (measure (G.dist x)).wf.has_min (s (k + 1)) (hne _ hk)
          exact ⟨v₀, h1, fun v hv => not_lt.1 (h2 v hv)⟩
        have hle : ∀ u ∈ s k, ∀ v ∈ s (k + 1), G.dist x v ≤ G.dist x u + 1 := fun u hu v hv => by
          have := hG.dist_triangle (u := x) (v := u) (w := v)
          rwa [SimpleGraph.dist_eq_one_iff_adj.2 (hadj k hk u hu v hv)] at this
        by_cases hc : ∀ v ∈ s (k + 1), G.dist x v₀ + G.dist x v ≤ 2 * G.dist x y + ↑(k + 1)
        · exact Or.inr ⟨v₀, hv₀, hc⟩
        · push Not at hc
          obtain ⟨v, hv, hc⟩ := hc
          left
          refine ⟨k, G.dist x u₀, rfl, fun u hu' => ?_, fun w hw => ?_⟩
          · have a1 := hle u hu' v₀ hv₀
            have a2 := hle u₀ hu₀ v hv
            have a3 := hu u hu'
            have a4 := hu u₀ hu₀
            have a5 := hle u₀ hu₀ v₀ hv₀
            omega
          · have a1 := hle u₀ hu₀ v₀ hv₀
            have a2 := hle u₀ hu₀ v hv
            have a3 := hu u₀ hu₀
            have a4 := hmin w hw
            have a5 := hle u₀ hu₀ w hw
            omega
  rcases key m le_rfl with ⟨j, l, rfl, h1, h2⟩ | ⟨u₀, hu₀, hu⟩
  · left
    refine ⟨j, rfl, fun u hu => ?_⟩
    rw [h1 u hu, h2 p (by rw [hend]; rfl)]
  · right
    rw [hend] at hu₀ hu
    obtain rfl := hu₀
    have := hu _ rfl
    rw [hm]; omega

end PropA
