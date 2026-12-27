import GraphDescent
import Hyper

/-!
# Corollary 3.2: Busemann, CAT(0), coarsely injective and Helly spaces
-/

open Set Metric

universe u

namespace PropA

theorem spaceConclusion_of_radial {X : Type u} [MetricSpace X] [Nonempty X] {E D : ℝ} (hE : 1 ≤ E)
    (hD : 0 ≤ D) (hX : RadialHypotheses X E D) (hB : BoundedGeometry X) : SpaceConclusion X := by
  have key := fun b Z hb hZ => theorem_2_1 X b Z hb hZ E D hE hD hX
  refine ⟨hB, fun b Z hb hZ => ⟨(key b Z hb hZ).2.1, (key b Z hb hZ).2.2.2.2⟩, ?_⟩
  obtain ⟨b, Z, hb, hZ⟩ := hB
  exact (large_scale_of_net hb (key b Z hb hZ).2.2.2.1).1

/-! ### Busemann convex and `CAT(0)` spaces -/

section Busemann

variable {X : Type u} [MetricSpace X]

theorem BusemannConvex.radial (h : BusemannConvex X) : RadialHypotheses X 1 0 := by
  choose γ hγ using h.1
  refine ⟨fun t p x => γ p x t, fun t ht p x y => ⟨?_, ?_, ?_⟩⟩
  · obtain ⟨h0, -, h2⟩ := hγ p x
    have := h2 0 ⟨le_rfl, zero_le_one⟩ t ht
    rw [h0, zero_sub, abs_neg, abs_of_nonneg ht.1] at this
    linarith
  · obtain ⟨-, h1, h2⟩ := hγ p x
    have := h2 1 ⟨zero_le_one, le_rfl⟩ t ht
    rw [h1, abs_of_nonneg (by linarith [ht.2])] at this
    linarith
  · have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have h1 := (h.2 _ _ _ _ _ _ (hγ p x) (hγ p y)).2 h0 h1 (by linarith [ht.2] : 0 ≤ 1 - t) ht.1
      (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, (hγ p x).1, (hγ p y).1, (hγ p x).2.1,
      (hγ p y).2.1, dist_self] at h1
    linarith

/-- The restriction of a constant-speed geodesic to `[s,t]`, in either direction. -/
lemma IsGeodesicPath.restrict {γ : ℝ → X} {x y : X} (h : IsGeodesicPath γ x y) {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    IsGeodesicPath (fun u => γ ((1 - u) * s + u * t)) (γ s) (γ t) := by
  refine ⟨by simp, by simp, fun a ha b hb => ?_⟩
  have mem : ∀ u ∈ Icc (0 : ℝ) 1, (1 - u) * s + u * t ∈ Icc (0 : ℝ) 1 := fun u hu =>
    ⟨add_nonneg (mul_nonneg (by linarith [hu.2]) hs.1) (mul_nonneg hu.1 ht.1), by
      nlinarith [hu.1, hu.2, hs.2, ht.2]⟩
  rw [h.2.2 _ (mem a ha) _ (mem b hb), h.2.2 s hs t ht, ← mul_assoc, ← abs_mul]
  have e : (1 - a) * s + a * t - ((1 - b) * s + b * t) = -((a - b) * (s - t)) := by ring
  rw [e, abs_neg]

lemma IsGeodesicPath.reverse {γ : ℝ → X} {x y : X} (h : IsGeodesicPath γ x y) :
    IsGeodesicPath (fun u => γ (1 - u)) y x := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have := h.restrict h1 h0
  rw [h.1, h.2.1] at this
  convert this using 3
  ring

/-- Three numbers with the triangle inequalities are the side lengths of a Euclidean triangle. -/
lemma exists_comparison {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h1 : a ≤ b + c) (h2 : b ≤ a + c)
    (h3 : c ≤ a + b) : ∃ p q r : EuclideanSpace ℝ (Fin 2),
      dist p q = a ∧ dist p r = b ∧ dist q r = c := by
  have hc : 0 ≤ c := by linarith
  have dist_eq : ∀ x y x' y' : ℝ, dist (!₂[x, y] : EuclideanSpace ℝ (Fin 2)) !₂[x', y'] =
      √((x - x') ^ 2 + (y - y') ^ 2) := fun x y x' y' => by
    rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  rcases ha.eq_or_lt with rfl | ha'
  · obtain rfl : b = c := by linarith
    refine ⟨!₂[0, 0], !₂[0, 0], !₂[b, 0], ?_, ?_, ?_⟩ <;> rw [dist_eq]
    · simp
    · simp [Real.sqrt_sq hb]
    · simp [Real.sqrt_sq hb]
  · set u : ℝ := (a ^ 2 + b ^ 2 - c ^ 2) / (2 * a) with hu
    have hu' : 2 * a * u = a ^ 2 + b ^ 2 - c ^ 2 := by rw [hu]; field_simp
    have hub : u ^ 2 ≤ b ^ 2 := by
      have e1 : 2 * a * (b - u) = (c - a + b) * (c + a - b) := by linear_combination -hu'
      have e2 : 2 * a * (b + u) = (a + b - c) * (a + b + c) := by linear_combination hu'
      have p1 : 0 ≤ 2 * a * (b - u) := by
        rw [e1]; exact mul_nonneg (by linarith) (by linarith)
      have p2 : 0 ≤ 2 * a * (b + u) := by
        rw [e2]; exact mul_nonneg (by linarith) (by linarith)
      have q1 : 0 ≤ b - u := nonneg_of_mul_nonneg_right p1 (by linarith)
      have q2 : 0 ≤ b + u := nonneg_of_mul_nonneg_right p2 (by linarith)
      nlinarith [mul_nonneg q1 q2]
    have hv : √(b ^ 2 - u ^ 2) ^ 2 = b ^ 2 - u ^ 2 := Real.sq_sqrt (by linarith)
    refine ⟨!₂[0, 0], !₂[a, 0], !₂[u, √(b ^ 2 - u ^ 2)], ?_, ?_, ?_⟩ <;> rw [dist_eq]
    · simp [Real.sqrt_sq ha]
    · rw [zero_sub, zero_sub, neg_sq, neg_sq, hv, add_sub_cancel, Real.sqrt_sq hb]
    · have : (a - u) ^ 2 + (0 - √(b ^ 2 - u ^ 2)) ^ 2 = c ^ 2 := by
        rw [zero_sub, neg_sq, hv]; linear_combination -hu'
      rw [this, Real.sqrt_sq hc]

/-- Geodesics with a common start in a `CAT(0)` space. -/
lemma IsCAT0.dist_le (h : IsCAT0 X) {p q r : X} {α β : ℝ → X} (hα : IsGeodesicPath α p q)
    (hβ : IsGeodesicPath β p r) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (α t) (β t) ≤ t * dist q r := by
  obtain ⟨p', q', r', h1, h2, h3⟩ := exists_comparison (dist_nonneg (x := p) (y := q))
    (dist_nonneg (x := p) (y := r)) (c := dist q r)
    (by linarith [dist_triangle p r q, dist_comm r q]) (dist_triangle p q r)
    (by linarith [dist_triangle q p r, dist_comm q p])
  refine (h.2 p q r α β hα hβ p' q' r' h1 h2 h3 t ht t ht).trans (le_of_eq ?_)
  rw [← h3, dist_eq_norm, dist_eq_norm, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
  have : (t • (q' -ᵥ p') +ᵥ p') - (t • (r' -ᵥ p') +ᵥ p') = t • (q' - r') := by
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub]; abel
  rw [this, norm_smul, Real.norm_of_nonneg ht.1]

/-- A `CAT(0)` space is Busemann convex. -/
theorem IsCAT0.busemannConvex (h : IsCAT0 X) : BusemannConvex X := by
  refine ⟨h.1, fun γ η x y x' y' hγ hη => ⟨convex_Icc 0 1, ?_⟩⟩
  intro s hs t ht a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have hb1 : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hb2 : 1 - b ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
  obtain ⟨ζ, hζ⟩ := h.1 (γ s) (η t)
  have h1 := h.dist_le (hγ.restrict hs ht) hζ hb1
  have h2 := h.dist_le hζ.reverse (hη.restrict hs ht).reverse hb2
  have e : 1 - (1 - b) = b := by ring
  simp only [e] at h2
  simp only [smul_eq_mul]
  have := dist_triangle (γ ((1 - b) * s + b * t)) (ζ b) (η ((1 - b) * s + b * t))
  linarith

end Busemann

/-! ### Coarsely injective spaces -/

section Injective

open Hyper

variable {X : Type u} [MetricSpace X]

lemma mem_injectiveHull {f : X → ℝ} (hf : Adm f) (h : ∀ z, f z ≤ dual f z) :
    f ∈ injectiveHull X := by
  refine ⟨hf, fun g hg hgf => funext fun z => le_antisymm (hgf z) ?_⟩
  have : Nonempty X := ⟨z⟩
  exact (h z).trans ((dual_anti hg hgf z).trans (Adm.dual_le hg z))

lemma P_le_self {f : X → ℝ} (hf : Adm f) (z : X) : P f z ≤ f z := P_le hf 0 z

/-- Points of the injective hull are self-dual. -/
lemma le_dual_of_mem {f : X → ℝ} (h : f ∈ injectiveHull X) (z : X) : f z ≤ dual f z := by
  have h1 : P f = f := h.2 _ (P_adm h.1) (P_le_self h.1)
  have := P_le_dual h.1 z
  rwa [h1] at this

/-- Coarse injectivity, defined with the injective hull, is coarse hyperconvexity
(Chalopin, Chepoi, Genevois, Hirai and Osajda, Proposition 3.12). -/
theorem coarselyInjective_iff [Nonempty X] :
    CoarselyInjective X ↔ ∃ δ : ℝ, 0 ≤ δ ∧ Hyperconvex X δ := by
  constructor
  · rintro ⟨δ, h⟩
    obtain ⟨p⟩ := ‹Nonempty X›
    have hδ : 0 ≤ δ := by
      have h1 : (fun z => dist p z) ∈ injectiveHull X :=
        mem_injectiveHull (adm_dist p) fun z => by
          have := P_le_dual (adm_dist p) z
          rwa [P_dist] at this
      obtain ⟨x, hx⟩ := h _ h1
      exact (abs_nonneg _).trans (hx p)
    refine ⟨δ, hδ, fun ι z r hr hzr => ?_⟩
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact ⟨p, fun i => (hι.false i).elim⟩
    -- extend the radii to an admissible function on `X`
    have hbdd : ∀ x, BddBelow (range fun i => r i + dist x (z i)) := fun x =>
      ⟨0, by rintro _ ⟨i, rfl⟩; exact add_nonneg (hr i) dist_nonneg⟩
    set f : X → ℝ := fun x => ⨅ i, (r i + dist x (z i)) with hf
    have hfa : Adm f := fun x y => by
      rw [← sub_le_iff_le_add]
      refine le_ciInf fun i => ?_
      rw [sub_le_comm]
      refine le_ciInf fun j => ?_
      have h1 := hzr i j
      have h2 := dist_triangle4 x (z i) (z j) y
      rw [dist_comm (z j) y] at h2
      linarith
    obtain ⟨x, hx⟩ := h _ (mem_injectiveHull (P_adm hfa) (P_le_dual hfa))
    refine ⟨x, fun i => ?_⟩
    have h1 := (abs_le.1 (hx (z i))).1
    have h2 := P_le_self hfa (z i)
    have h3 : f (z i) ≤ r i := by
      have := ciInf_le (hbdd (z i)) i
      simpa using this
    rw [dist_comm]
    linarith
  · rintro ⟨δ, -, h⟩
    refine ⟨δ, fun f hf => ?_⟩
    obtain ⟨q, hq⟩ := h X id f (fun z => Adm.nonneg hf.1 z) hf.1
    refine ⟨q, fun z => abs_le.2 ⟨?_, ?_⟩⟩
    · have := hq z
      rw [id, dist_comm] at this
      linarith
    · have : f z ≤ dist q z + δ := (le_dual_of_mem hf z).trans (ciSup_le fun w => by
        have h1 := hq w
        have h2 := dist_triangle z q w
        rw [id, dist_comm] at h1
        rw [dist_comm z q] at h2
        linarith)
      linarith

/-- Corollary 3.2 for coarsely injective spaces. -/
theorem CoarselyInjective.spaceConclusion [Nonempty X] (h : CoarselyInjective X)
    (hB : BoundedGeometry X) : SpaceConclusion X := by
  obtain ⟨δ, hδ, h⟩ := coarselyInjective_iff.1 h
  exact spaceConclusion_of_radial le_rfl (by positivity) (lemma_3_1 X δ hδ h) hB

end Injective

/-! ### Helly graphs -/

section Helly

variable {V : Type u} {G : SimpleGraph V}

/-- Balls of radii `m` and `n` meet when the distance of the centers is at most `m + n`. -/
lemma exists_between (hG : G.Connected) (m n : ℕ) (a b : V) (h : G.dist a b ≤ m + n) :
    ∃ v, G.dist a v ≤ m ∧ G.dist b v ≤ n := by
  induction m generalizing a with
  | zero => exact ⟨a, by simp, by rw [G.dist_comm]; omega⟩
  | succ m ih =>
    by_cases h0 : G.dist a b ≤ n
    · exact ⟨a, by simp, by rw [G.dist_comm]; exact h0⟩
    obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist a b
    cases p with
    | nil => simp at h0
    | cons h' q =>
      rename_i c
      rw [SimpleGraph.Walk.length_cons] at hp
      have := SimpleGraph.dist_le q
      obtain ⟨v, h1, h2⟩ := ih c (by omega)
      refine ⟨v, ?_, h2⟩
      have := hG.dist_triangle (u := a) (v := c) (w := v)
      rw [SimpleGraph.dist_eq_one_iff_adj.2 h'] at this
      omega

/-- In a graph with finite balls the Helly property for finite families is enough. -/
theorem IsFinitelyHellyGraph.isHellyGraph (h : IsFinitelyHellyGraph G) (hD : BoundedDegree G) :
    IsHellyGraph G := by
  refine ⟨h.1, fun S hS => ?_⟩
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · obtain ⟨v⟩ := h.1.nonempty
    exact ⟨v, fun a ha => ha.elim⟩
  by_contra hne
  push Not at hne
  choose F hF1 hF2 using hne
  obtain ⟨M, hM⟩ := hD.finite_ball h.1 a₀.2
  have hfin : {v | G.dist a₀.1 v ≤ a₀.2}.Finite := finite_of_encard_le_coe (hM a₀.1)
  have hsub : insert a₀ (F '' {v | G.dist a₀.1 v ≤ a₀.2}) ⊆ S := by
    rintro _ (rfl | ⟨v, -, rfl⟩)
    exacts [ha₀, hF1 v]
  obtain ⟨v, hv⟩ := h.2 _ ((hfin.image F).insert a₀) fun a ha b hb => hS a (hsub ha) b (hsub hb)
  exact absurd (hv _ (Or.inr ⟨v, hv a₀ (Or.inl rfl), rfl⟩)) (not_le.2 (hF2 v))

theorem IsHellyGraph.hyperconvex (h : IsHellyGraph G) :
    @Hyperconvex V (graphMetric G h.1) 1 := by
  let _ := graphMetric G h.1
  intro ι z r hr hz
  have hle : ∀ i, r i ≤ ⌈r i⌉₊ := fun i => Nat.le_ceil _
  obtain ⟨v, hv⟩ := h.2 (range fun i => (z i, ⌈r i⌉₊)) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine exists_between h.1 _ _ _ _ ?_
    have h1 : (G.dist (z i) (z j) : ℝ) ≤ r i + r j := hz i j
    have := hle i
    have := hle j
    exact_mod_cast (by linarith : (G.dist (z i) (z j) : ℝ) ≤ ⌈r i⌉₊ + ⌈r j⌉₊))
  refine ⟨v, fun i => ?_⟩
  have h1 : (G.dist (z i) v : ℝ) ≤ ⌈r i⌉₊ := by exact_mod_cast hv _ ⟨i, rfl⟩
  exact h1.trans (Nat.ceil_lt_add_one (hr i)).le

theorem graphConclusion_of_radial [Nonempty V] (hG : G.Connected) (hD : BoundedDegree G) {E D : ℝ}
    (hE : 1 ≤ E) (hD' : 0 ≤ D) (hX : @RadialHypotheses V (graphMetric G hG) E D) :
    GraphConclusion G hG := by
  let _ := graphMetric G hG
  have hZ := graph_ulf hG hD
  have hnet : IsNet 0 (univ : Set V) := fun x => ⟨x, mem_closedBall_self le_rfl, mem_univ x⟩
  have hZ' : UniformlyLocallyFinite (univ : Set V) := fun r => by
    obtain ⟨M, hM⟩ := hZ r
    refine ⟨M, fun x => ?_⟩
    rw [← Subtype.val_injective.encard_image]
    refine (encard_le_encard ?_).trans (hM x)
    rintro _ ⟨y, hy, rfl⟩
    exact hy
  have hm := theorem_2_1 V 0 univ hnet hZ' E D hE hD' hX
  have hu : HasLogCompressionMap V := by
    obtain ⟨H, i1, i2, i3, F, ⟨K, hK⟩, a, ha, r₀, hF⟩ := hm.2.2.2.1
    exact ⟨H, i1, i2, i3, fun x => F ⟨x, mem_univ x⟩, ⟨K, fun x y => hK _ _⟩, a, ha, r₀,
      fun x y => hF ⟨x, mem_univ x⟩ ⟨y, mem_univ y⟩⟩
  refine ⟨hZ, ?_, (large_scale_of_net hnet hm.2.2.2.1).1, hu.half_le⟩
  exact hm.2.1.pullback (fun x : V => (⟨x, mem_univ x⟩ : (univ : Set V)))
    (fun R => ⟨R, fun _ _ h => h⟩) (fun S => ⟨S, fun _ _ h => h⟩)

/-- Corollary 3.2 for Helly graphs of bounded degree. -/
theorem IsHellyGraph.graphConclusion (h : IsHellyGraph G) (hD : BoundedDegree G) :
    GraphConclusion G h.1 := by
  have := h.1.nonempty
  refine graphConclusion_of_radial h.1 hD le_rfl (by norm_num : (0 : ℝ) ≤ 2 * 1) ?_
  let _ := graphMetric G h.1
  exact lemma_3_1 V 1 zero_le_one h.hyperconvex

end Helly

end PropA
