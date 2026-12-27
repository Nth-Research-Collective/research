import Geometry

/-!
# Examples: the real line

The real line satisfies the hypotheses of Theorems 1.1 and 2.1, of Lemmas 3.1 and 3.3, and of the
clauses of Corollary 3.2 on spaces.
-/

open Set Metric Filter
open scoped NNReal RealInnerProductSpace

namespace PropA.Examples

/-- The integers as a net in the real line. -/
def intNet : Set ℝ := range ((↑) : ℤ → ℝ)

theorem intNet_isNet : IsNet 1 intNet := fun x =>
  ⟨⌊x⌋, by
    rw [mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> linarith [Int.floor_le x, Int.lt_floor_add_one x], ⌊x⌋, rfl⟩

theorem uniformlyLocallyFinite_int : UniformlyLocallyFinite ℤ := fun r => by
  refine ⟨(Finset.Icc (-⌈r⌉) ⌈r⌉).card, fun x => ?_⟩
  rw [← Set.encard_coe_eq_coe_finsetCard]
  refine Set.encard_le_encard_of_injOn (f := fun y => y - x) (fun y hy => ?_)
    (fun a _ b _ h => sub_left_injective h)
  rw [mem_closedBall, Int.dist_eq] at hy
  have h1 := abs_le.1 (hy.trans (Int.le_ceil r))
  simp only [Finset.coe_Icc, mem_Icc]
  constructor
  · have : ((-⌈r⌉ : ℤ) : ℝ) ≤ ((y - x : ℤ) : ℝ) := by push_cast; exact h1.1
    exact_mod_cast this
  · have : ((y - x : ℤ) : ℝ) ≤ ((⌈r⌉ : ℤ) : ℝ) := by push_cast; exact h1.2
    exact_mod_cast this

theorem uniformlyLocallyFinite_intNet : UniformlyLocallyFinite intNet := fun r => by
  obtain ⟨M, hM⟩ := uniformlyLocallyFinite_int r
  refine ⟨M, ?_⟩
  rintro ⟨_, n, rfl⟩
  refine le_trans ?_ (hM n)
  have : closedBall (⟨(n : ℝ), n, rfl⟩ : intNet) r ⊆
      (fun k : ℤ => (⟨(k : ℝ), k, rfl⟩ : intNet)) '' closedBall n r := by
    rintro ⟨_, k, rfl⟩ hk
    exact ⟨k, hk, rfl⟩
  exact (Set.encard_le_encard this).trans (Set.encard_image_le _ _)

theorem boundedGeometry_real : BoundedGeometry ℝ :=
  ⟨1, intNet, intNet_isNet, uniformlyLocallyFinite_intNet⟩

/-- The paths with constant speed one in the real line. -/
theorem coarselyConvex_real : CoarselyConvex ℝ := by
  refine ⟨1, 1, 0, 0, id, {γ | ∃ v σ : ℝ, |σ| = 1 ∧ ∀ s, γ.toFun s = v + σ * s}, le_rfl, le_rfl,
    le_rfl, le_rfl, monotone_id, fun v w => ?_, ?_, ?_, ?_⟩
  · rcases le_total v w with h | h
    · exact ⟨⟨w - v, sub_nonneg.2 h, fun s => v + 1 * s⟩, ⟨v, 1, abs_one, fun _ => rfl⟩, by simp,
        by simp⟩
    · exact ⟨⟨v - w, sub_nonneg.2 h, fun s => v + -1 * s⟩, ⟨v, -1, by simp, fun _ => rfl⟩, by simp,
        by simp⟩
  · rintro γ ⟨v, σ, hσ, h⟩ s - t -
    have : dist (γ.toFun s) (γ.toFun t) = |s - t| := by
      rw [h, h, Real.dist_eq, add_sub_add_left_eq_sub, ← mul_sub, abs_mul, hσ, one_mul]
    rw [this]; constructor <;> linarith
  · rintro γ ⟨v, σ, -, h⟩ η ⟨v', σ', -, h'⟩ t - s - u ⟨hu, hu'⟩
    simp only [h, h', Real.dist_eq]
    calc |v + σ * (u * t) - (v' + σ' * (u * s))|
        = |u * (v + σ * t - (v' + σ' * s)) + (1 - u) * (v + σ * 0 - (v' + σ' * 0))| := by
          congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (sub_nonneg.2 hu')]; ring
  · rintro γ ⟨v, σ, hσ, h⟩ η ⟨v', σ', hσ', h'⟩ t ht s hs
    show |t - s| ≤ dist (γ.toFun 0) (η.toFun 0) + dist (γ.toFun t) (η.toFun s)
    simp only [h, h', Real.dist_eq]
    have e1 : t = |σ * t| := by rw [abs_mul, hσ, one_mul, abs_of_nonneg ht.1]
    have e2 : s = |σ' * s| := by rw [abs_mul, hσ', one_mul, abs_of_nonneg hs.1]
    calc |t - s| = |(|σ * t| - |σ' * s|)| := by rw [← e1, ← e2]
      _ ≤ |σ * t - σ' * s| := abs_abs_sub_abs_le_abs_sub _ _
      _ = |(v + σ * t - (v' + σ' * s)) - (v + σ * 0 - (v' + σ' * 0))| := by congr 1; ring
      _ ≤ |v + σ * t - (v' + σ' * s)| + |v + σ * 0 - (v' + σ' * 0)| := abs_sub _ _
      _ = _ := add_comm _ _

/-- The radial points `p + t (x - p)`. -/
theorem radialHypotheses_real : RadialHypotheses ℝ 1 0 := by
  refine ⟨fun t p x => p + t * (x - p), fun t ⟨h0, h1⟩ p x y => ⟨?_, ?_, ?_⟩⟩
  · rw [Real.dist_eq, Real.dist_eq, show p - (p + t * (x - p)) = t * (p - x) by ring, abs_mul,
      abs_of_nonneg h0, add_zero]
  · rw [Real.dist_eq, Real.dist_eq, show x - (p + t * (x - p)) = -((1 - t) * (p - x)) by ring,
      abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 h1), add_zero]
  · rw [Real.dist_eq, Real.dist_eq, show p + t * (x - p) - (p + t * (y - p)) = t * (x - y) by ring,
      abs_mul, abs_of_nonneg h0, add_zero, mul_one]

theorem hyperconvex_real : Hyperconvex ℝ 0 := by
  intro ι z r _ h
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨0, fun i => isEmptyElim i⟩
  have h1 : ∀ i j, z i - r i ≤ z j + r j := fun i j => by
    have := (abs_le.1 ((Real.dist_eq _ _).symm.trans_le (h i j))).2
    linarith
  have hb : BddAbove (range fun i => z i - r i) :=
    ⟨z hι.some + r hι.some, by rintro _ ⟨i, rfl⟩; exact h1 i _⟩
  refine ⟨⨆ i, (z i - r i), fun i => ?_⟩
  rw [Real.dist_eq, abs_le]
  constructor
  · linarith [ciSup_le fun j => h1 j i]
  · linarith [le_ciSup hb i]

theorem coarselyInjective_real : CoarselyInjective ℝ :=
  coarselyInjective_iff.2 ⟨0, le_rfl, hyperconvex_real⟩

lemma geodesic_real {γ : ℝ → ℝ} {x y : ℝ} (h : IsGeodesicPath γ x y) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ t = x + t * (y - x) := by
  obtain ⟨h0, h1, h2⟩ := h
  have a := h2 t ht 0 ⟨le_rfl, zero_le_one⟩
  have b := h2 t ht 1 ⟨zero_le_one, le_rfl⟩
  rw [h0, Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg ht.1] at a
  rw [h1, Real.dist_eq, Real.dist_eq, abs_sub_comm t 1, abs_of_nonneg (sub_nonneg.2 ht.2)] at b
  rcases le_total x y with h | h
  · rw [abs_of_nonpos (sub_nonpos.2 h)] at a b
    have a1 := le_abs_self (γ t - x)
    have b1 := neg_abs_le (γ t - y)
    nlinarith
  · rw [abs_of_nonneg (sub_nonneg.2 h)] at a b
    have a1 := neg_abs_le (γ t - x)
    have b1 := le_abs_self (γ t - y)
    nlinarith

theorem geodesicSpace_real : IsGeodesicSpace ℝ := fun x y =>
  ⟨fun t => x + t * (y - x), by simp, by simp, fun s _ t _ => by
    rw [Real.dist_eq, Real.dist_eq, show x + s * (y - x) - (x + t * (y - x)) = -((s - t) * (x - y))
      by ring, abs_neg, abs_mul]⟩

theorem busemannConvex_real : BusemannConvex ℝ := by
  refine ⟨geodesicSpace_real, fun γ η x y x' y' hγ hη => ⟨convex_Icc _ _, ?_⟩⟩
  intro s hs t ht a b ha hb hab
  have hc : a * s + b * t ∈ Icc (0 : ℝ) 1 := (convex_Icc (0 : ℝ) 1) hs ht ha hb hab
  show dist (γ (a * s + b * t)) (η (a * s + b * t)) ≤ a * dist (γ s) (η s) + b * dist (γ t) (η t)
  simp only [geodesic_real hγ hc, geodesic_real hη hc, geodesic_real hγ hs, geodesic_real hη hs,
    geodesic_real hγ ht, geodesic_real hη ht, Real.dist_eq]
  clear hc
  obtain rfl : b = 1 - a := by linarith
  calc _ = |a * (x + s * (y - x) - (x' + s * (y' - x'))) +
        (1 - a) * (x + t * (y - x) - (x' + t * (y' - x')))| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
    _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

theorem isCAT0_real : IsCAT0 ℝ := by
  refine ⟨geodesicSpace_real, fun p q r α β hα hβ p' q' r' h1 h2 h3 s hs t ht => ?_⟩
  rw [geodesic_real hα hs, geodesic_real hβ ht, Real.dist_eq, dist_eq_norm]
  set u := q' - p' with hu
  set v := r' - p' with hv
  have e1 : ‖u‖ = |q - p| := by rw [hu, ← dist_eq_norm, dist_comm, h1, dist_comm, Real.dist_eq]
  have e2 : ‖v‖ = |r - p| := by rw [hv, ← dist_eq_norm, dist_comm, h2, dist_comm, Real.dist_eq]
  have e3 : ‖u - v‖ = |q - r| := by
    rw [hu, hv, sub_sub_sub_cancel_right, ← dist_eq_norm, h3, Real.dist_eq]
  have e4 : ⟪u, v⟫ = (q - p) * (r - p) := by
    have h := norm_sub_sq_real u v
    rw [e1, e2, e3, sq_abs, sq_abs, sq_abs] at h
    linarith
  have e5 : AffineMap.lineMap p' q' s - AffineMap.lineMap p' r' t = s • u - t • v := by
    rw [AffineMap.lineMap_apply, AffineMap.lineMap_apply]; simp [hu, hv]
  rw [e5]
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_sub_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, e1, e2, sq_abs, sq_abs,
    real_inner_smul_left, real_inner_smul_right, e4, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]
  apply le_of_eq; ring

/-- The hypotheses of Lemma 3.3 hold for the map `n ↦ 2 n` of the integers, and the target has
both properties. -/
theorem lemma_3_3_example : UniformlyLocallyFinite ℤ ∧ PropertyA ℤ ∧ HasLogCompressionMap ℤ ∧
    (∀ x y : ℤ, dist (2 * x) (2 * y) ≤ 2 * dist x y) ∧
    ∀ x y : ℤ, dist x y ≤ 1 * (dist (2 * x) (2 * y) + 1) := by
  -- the integers inherit the properties of the net in the real line
  have hZ := theorem_1_1 ℝ coarselyConvex_real 1 intNet intNet_isNet uniformlyLocallyFinite_intNet
  have : Nonempty intNet := ⟨⟨0, 0, by simp⟩⟩
  have h := lemma_3_3 ℤ intNet uniformlyLocallyFinite_int uniformlyLocallyFinite_intNet
    (fun n => ⟨n, n, rfl⟩) 1 1 le_rfl le_rfl (fun x y => by rw [one_mul]; exact le_rfl)
    (fun x y => by rw [one_mul]; exact (le_add_of_nonneg_right zero_le_one))
  have e : ∀ x y : ℤ, dist (2 * x) (2 * y) = 2 * dist x y := fun x y => by
    rw [Int.dist_eq, Int.dist_eq]; push_cast
    rw [← mul_sub, abs_mul, abs_two]
  refine ⟨uniformlyLocallyFinite_int, h.1 hZ.2.1, (h.2 hZ.2.2.2.1).1, fun x y => (e x y).le,
    fun x y => ?_⟩
  rw [e, one_mul]; linarith [dist_nonneg (x := x) (y := y)]

end PropA.Examples
