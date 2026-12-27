import Challenge
import Quadric
import GroupA

/-!
# Corollary 3.4, and Corollary 3.5 for geometric actions
-/

open Set Metric

universe u v w

namespace PropA

/-! ### Corollary 3.4 -/

lemma SpaceConclusion.properAction {X : Type v} [MetricSpace X] [Nonempty X]
    (h : SpaceConclusion X) : ProperActionConclusion.{u, v, w} X := by
  obtain ⟨⟨b, Z, hb, hZ⟩, h2, -⟩ := h
  intro G _ _ _ _ hG
  exact group_conclusion hG hb (h2 b Z hb hZ).1

lemma GraphConclusion.properAction {V : Type v} {Γ : SimpleGraph V} {hΓ : Γ.Connected}
    (h : GraphConclusion Γ hΓ) : @ProperActionConclusion.{u, v, w} V (graphMetric Γ hΓ) := by
  let _ := graphMetric Γ hΓ
  have := hΓ.nonempty
  intro G _ _ _ _ hG
  have hnet : IsNet 0 (univ : Set V) := fun x => ⟨x, mem_closedBall_self le_rfl, mem_univ x⟩
  have hA : PropertyA (univ : Set V) := by
    have : Nonempty (univ : Set V) := ⟨⟨Classical.arbitrary V, mem_univ _⟩⟩
    exact h.2.1.pullback (fun x : (univ : Set V) => (x : V)) (fun R => ⟨R, fun _ _ h => h⟩)
      (fun S => ⟨S, fun _ _ h => h⟩)
  exact group_conclusion hG hnet hA

theorem corollary_3_4 : Corollary_3_4.{u, v, w} := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := corollary_3_2.{v}
  refine ⟨fun X _ _ hB hX G _ _ _ _ hG => coarselyConvex_action G X hG hB hX,
    fun X _ _ hB h => (c1 X hB h).properAction, fun X _ _ hB h => (c2 X hB h).properAction,
    fun X _ _ hB h => (c3 X hB h).properAction, fun V K h hZ => (c4 V K h hZ).properAction,
    fun V Γ h hD => (c5 V Γ h hD).properAction, fun V Γ h hD => (c6 V Γ h hD).properAction,
    fun V X h hD => (c7 V X h hD).properAction⟩

/-! ### Geometric actions -/

section Groups

variable {G : Type u} [Group G]

lemma MetricallyProper.countable {X : Type v} [MetricSpace X] [Nonempty X] [MulAction G X]
    (h : MetricallyProper G X) : Countable G := by
  have o : X := Classical.arbitrary X
  have : (univ : Set G) = ⋃ n : ℕ, {g : G | dist o (g • o) ≤ n} := by
    ext g
    simp only [mem_univ, mem_iUnion, true_iff]
    exact ⟨⌈dist o (g • o)⌉₊, (Nat.le_ceil (dist o (g • o)) : _)⟩
  rw [← countable_univ_iff, this]
  exact countable_iUnion fun n => (h o n).countable

/-- A geometric action on a proper space is metrically proper, and the orbits are uniformly
locally finite nets. -/
theorem IsCoarselyConvexGroup.exactGroup (h : IsCoarselyConvexGroup.{u, v} G) :
    ExactGroup.{u, w} G := by
  obtain ⟨X, _, _, _, _, hX, hiso, hprop, K, hK, hcov⟩ := h
  have o : X := Classical.arbitrary X
  have hG : MetricallyProper G X := fun x r => by
    refine (hprop (closedBall x (max r 0)) (isCompact_closedBall _ _)).subset fun g hg => ?_
    refine ⟨g • x, ⟨x, mem_closedBall_self (le_max_right _ _), rfl⟩, ?_⟩
    rw [mem_closedBall, dist_comm]
    exact le_trans hg (le_max_left _ _)
  have := hG.countable
  obtain ⟨b, hb⟩ := hK.isBounded.subset_closedBall o
  have hnet : IsNet b (range fun g : G => g • o) := fun x => by
    have : x ∈ ⋃ g : G, (g • ·) '' K := by rw [hcov]; trivial
    obtain ⟨g, k, hk, rfl⟩ := mem_iUnion.1 this
    refine ⟨g • o, ?_, g, rfl⟩
    show dist (g • o) (g • k) ≤ b
    rw [dist_smul, dist_comm]
    exact hb hk
  have hB : BoundedGeometry X := by
    refine ⟨b, _, hnet, fun r => ?_⟩
    have hf := hG o r
    refine ⟨hf.toFinset.card, ?_⟩
    rintro ⟨_, g, rfl⟩
    have hsub : Subtype.val '' closedBall (⟨g • o, g, rfl⟩ : range fun g : G => g • o) r ⊆
        (fun a : G => (g * a) • o) '' {a : G | dist o (a • o) ≤ r} := by
      rintro _ ⟨⟨_, a, rfl⟩, ha, rfl⟩
      refine ⟨g⁻¹ * a, ?_, by simp⟩
      have h1 : dist (a • o) (g • o) ≤ r := ha
      show dist o ((g⁻¹ * a) • o) ≤ r
      rw [← dist_smul g, smul_smul, mul_inv_cancel_left, dist_comm]
      exact h1
    rw [← Subtype.val_injective.encard_image]
    refine (encard_le_encard hsub).trans ((encard_image_le _ _).trans ?_)
    rw [hf.encard_eq_coe_toFinset_card]
  exact (coarselyConvex_action G X hG hB hX).2

/-- A proper action on a graph with finitely many orbits of vertices and edges. -/
theorem exact_of_graph_action {V : Type v} [MulAction G V] {Γ : SimpleGraph V} (hΓ : Γ.Connected)
    (hadj : ∀ (g : G) (v w : V), Γ.Adj v w → Γ.Adj (g • v) (g • w)) (hp : IsProperOnVertices G V)
    (hV : ∃ F : Set V, F.Finite ∧ ∀ v, ∃ w ∈ F, ∃ g : G, v = g • w)
    (hE : ∃ F : Set (V × V), F.Finite ∧
      ∀ v w, Γ.Adj v w → ∃ e ∈ F, ∃ g : G, (v, w) = (g • e.1, g • e.2))
    (hc : BoundedDegree Γ → GraphConclusion Γ hΓ) : ExactGroup.{u, w} G := by
  classical
  obtain ⟨F, hF, hF'⟩ := hV
  obtain ⟨E, hE, hE'⟩ := hE
  -- each vertex has finite degree
  have hfin : ∀ v, (Γ.neighborSet v).Finite := fun v => by
    have hsub : Γ.neighborSet v ⊆ ⋃ e ∈ E, (fun g : G => g • e.2) '' {g : G | g • e.1 = v} := by
      intro w hw
      obtain ⟨e, he, g, hg⟩ := hE' v w hw
      obtain ⟨h1, h2⟩ := Prod.mk.inj hg
      exact mem_biUnion he ⟨g, h1.symm, h2.symm⟩
    exact (hE.biUnion fun e _ => (hp e.1 v).image _).subset hsub
  have hiso : ∀ (g : G) (v w : V), Γ.Adj (g • v) (g • w) ↔ Γ.Adj v w := fun g v w =>
    ⟨fun h => by simpa using hadj g⁻¹ _ _ h, hadj g v w⟩
  have hD : BoundedDegree Γ := by
    refine ⟨∑ v ∈ hF.toFinset, (hfin v).toFinset.card, fun v => ?_⟩
    obtain ⟨w, hw, g, rfl⟩ := hF' v
    have : Γ.neighborSet (g • w) = (g • ·) '' Γ.neighborSet w := by
      ext x
      constructor
      · intro hx
        exact ⟨g⁻¹ • x, (hiso g _ _).1 (by simpa using hx), by simp⟩
      · rintro ⟨y, hy, rfl⟩
        exact (hiso g _ _).2 hy
    rw [this]
    refine (encard_image_le _ _).trans ?_
    rw [(hfin w).encard_eq_coe_toFinset_card]
    exact_mod_cast Finset.single_le_sum (f := fun v => (hfin v).toFinset.card)
      (fun _ _ => Nat.zero_le _) (hF.mem_toFinset.2 hw)
  have hle : ∀ (g : G) (v w : V), Γ.dist (g • v) (g • w) ≤ Γ.dist v w := fun g v w => by
    obtain ⟨p, hp⟩ := hΓ.exists_walk_length_eq_dist v w
    rw [← hp]
    let f : Γ →g Γ := ⟨(g • ·), fun h => hadj g _ _ h⟩
    have := SimpleGraph.dist_le (p.map f)
    rwa [SimpleGraph.Walk.length_map] at this
  let _ := graphMetric Γ hΓ
  have := hΓ.nonempty
  have hs : IsIsometricSMul G V := ⟨fun g => Isometry.of_dist_eq fun v w => by
    show (Γ.dist (g • v) (g • w) : ℝ) = Γ.dist v w
    have h1 := hle g v w
    have h2 := hle g⁻¹ (g • v) (g • w)
    rw [inv_smul_smul, inv_smul_smul] at h2
    exact_mod_cast le_antisymm h1 h2⟩
  have hG : MetricallyProper G V := fun v r => by
    have hZ := graph_ulf hΓ hD
    have hsub : {g : G | dist v (g • v) ≤ r} ⊆ ⋃ w ∈ closedBall v r, {g : G | g • v = w} :=
      fun g hg => mem_biUnion (by rw [mem_closedBall, dist_comm]; exact hg) rfl
    exact ((hZ.finite v r).biUnion fun w _ => hp v w).subset hsub
  have := hG.countable
  exact ((hc hD).properAction G hG).2

theorem IsSystolicGroup.exactGroup (h : IsSystolicGroup.{u, v} G) : ExactGroup.{u, w} G := by
  classical
  obtain ⟨V, K, _, hK, ha, hp, F, hF, -, hF'⟩ := h
  refine exact_of_graph_action hK.1.1 ?_ hp ?_ ?_ hK.graphConclusion
  · rintro g v w ⟨hne, h⟩
    refine ⟨fun e => hne (MulAction.injective g e), ?_⟩
    have := ha g _ h
    rw [Finset.image_insert, Finset.image_singleton] at this
    convert this
  · refine ⟨⋃ s ∈ F, (s : Set V), hF.biUnion fun s _ => s.finite_toSet, fun v => ?_⟩
    obtain ⟨t, ht, g, hg⟩ := hF' {v} (K.singleton_mem v)
    have : v ∈ t.image (g • ·) := by
      have := Finset.mem_singleton_self v
      rw [hg] at this; convert this
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 this
    exact ⟨w, mem_biUnion ht hw, g, rfl⟩
  · refine ⟨⋃ s ∈ F, (s : Set V) ×ˢ (s : Set V),
      hF.biUnion fun s _ => s.finite_toSet.prod s.finite_toSet, ?_⟩
    rintro v w ⟨-, h⟩
    obtain ⟨t, ht, g, hg⟩ := hF' _ h
    have hv : v ∈ t.image (g • ·) := by
      have := Finset.mem_insert_self v ({w} : Finset V)
      rw [hg] at this; convert this
    have hw : w ∈ t.image (g • ·) := by
      have : w ∈ ({v, w} : Finset V) := by simp
      rw [hg] at this; convert this
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hw
    exact ⟨(a, b), mem_biUnion ht ⟨ha, hb⟩, g, rfl⟩

theorem IsHellyGroup.exactGroup (h : IsHellyGroup.{u, v} G) : ExactGroup.{u, w} G := by
  obtain ⟨V, Γ, _, hΓ, ha, hp, hV, hE⟩ := h
  exact exact_of_graph_action hΓ.1 ha hp hV hE hΓ.graphConclusion

theorem IsQuadricGroup.exactGroup (h : IsQuadricGroup.{u, v} G) : ExactGroup.{u, w} G := by
  obtain ⟨V, X, _, a, hX, hp, hV, ⟨F, hF, hF'⟩, -⟩ := h
  let _ := a.dart
  have htgt : ∀ (g : G) d, X.tgt (g • d) = g • X.tgt d := fun g d => by
    rw [← X.src_rev, a.rev_smul, a.src_smul, X.src_rev]
  refine exact_of_graph_action hX.1.1 ?_ hp hV ?_ fun hD => hX.isQuadricLike.graphConclusion _ hD
  · rintro g _ _ ⟨hne, d, rfl, rfl⟩
    exact ⟨fun e => hne (MulAction.injective g e), g • d, a.src_smul g d, htgt g d⟩
  · refine ⟨(fun d => (X.src d, X.tgt d)) '' F, hF.image _, ?_⟩
    rintro _ _ ⟨-, d, rfl, rfl⟩
    obtain ⟨e, he, g, rfl⟩ := hF' d
    exact ⟨_, ⟨e, he, rfl⟩, g, by rw [a.src_smul, htgt]⟩

end Groups

end PropA
