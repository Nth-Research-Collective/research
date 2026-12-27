import Systems
import Hyper

/-!
# Section 3.3: transfer, and the conclusions on a space with a net
-/

open Set Metric Filter
open scoped NNReal

universe u v

namespace PropA

/-- Property A pulls back through a map with two control functions. Probabilities are pushed
forward through a choice of nearly closest points. -/
theorem PropertyA.pullback {Y : Type u} {W : Type v} [MetricSpace Y] [MetricSpace W] [Nonempty Y]
    (hA : PropertyA W) (f : Y → W)
    (h1 : ∀ R : ℝ, ∃ R' : ℝ, ∀ x y, dist x y ≤ R → dist (f x) (f y) ≤ R')
    (h2 : ∀ S : ℝ, ∃ S' : ℝ, ∀ x y, dist (f x) (f y) ≤ S → dist x y ≤ S') : PropertyA Y := by
  intro R _ ε hε
  obtain ⟨R', hR'⟩ := h1 R
  obtain ⟨S, ν, hν0, hν1, hνS, hνR⟩ := hA (max R' 1) (by positivity) ε hε
  obtain ⟨S', hS'⟩ := h2 (2 * S + 1)
  -- `h w` has image within one of the distance from `w` to the image
  have hex : ∀ w : W, ∃ y : Y, dist w (f y) < infDist w (range f) + 1 := fun w => by
    obtain ⟨_, ⟨y, rfl⟩, hy⟩ := (infDist_lt_iff (range_nonempty f)).1
      (lt_add_one (infDist w (range f)))
    exact ⟨y, hy⟩
  choose h hh using hex
  have hpush : ∀ x, HasSum (fun y => ∑' w : h ⁻¹' {y}, ν (f x) w) 1 := fun x =>
    (hν1 (f x)).tsum_fiberwise h
  refine ⟨S', fun x y => ∑' w : h ⁻¹' {y}, ν (f x) w,
    fun x y => tsum_nonneg fun w => hν0 _ _, hpush, fun x y hy => ?_, fun x y hxy => ?_⟩
  · obtain ⟨⟨w, hw⟩, hne⟩ : ∃ w : h ⁻¹' {y}, ν (f x) w ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hy (by simp [hall])
    have hw' : h w = y := hw
    have h3 : dist w (f x) ≤ S := mem_closedBall.1 (hνS (f x) (Function.mem_support.2 hne))
    have h4 := hh w
    have h5 : infDist w (range f) ≤ dist w (f x) := infDist_le_dist_of_mem ⟨x, rfl⟩
    rw [hw'] at h4
    rw [mem_closedBall]
    refine hS' _ _ ?_
    have := dist_triangle_left (f y) (f x) w
    linarith
  · have h3 := hνR (f x) (f y) ((hR' x y hxy).trans (le_max_left _ _))
    refine lt_of_le_of_lt ?_ h3
    have hsd : Summable fun w => |ν (f x) w - ν (f y) w| :=
      ((hν1 (f x)).summable.sub (hν1 (f y)).summable).abs
    have hfib := hsd.hasSum.tsum_fiberwise h
    have hle : ∀ z, |(∑' w : h ⁻¹' {z}, ν (f x) w) - ∑' w : h ⁻¹' {z}, ν (f y) w| ≤
        ∑' w : h ⁻¹' {z}, |ν (f x) w - ν (f y) w| := fun z => by
      have s1 : Summable fun w : h ⁻¹' {z} => ν (f x) w := (hν1 (f x)).summable.subtype _
      have s2 : Summable fun w : h ⁻¹' {z} => ν (f y) w := (hν1 (f y)).summable.subtype _
      rw [← s1.tsum_sub s2]
      have s3 : Summable fun w : h ⁻¹' {z} => ‖ν (f x) w - ν (f y) w‖ := hsd.subtype _
      exact norm_tsum_le_tsum_norm s3
    rw [← hfib.tsum_eq]
    exact (Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle hfib.summable).tsum_le_tsum hle
      hfib.summable

/-- The logarithmic lower bound changes only by a constant if the distance changes by a constant
factor. -/
lemma log_bound_transfer {A s r q : ℝ} (hA : 1 ≤ A) (hs : 0 < s) (hr1 : 1 ≤ r) (hq1 : s * r ≤ q)
    (hq3 : q ≤ A * r) :
    √s / (1 + Real.log A) * (√r / (1 + Real.log (1 + r))) ≤ √q / (1 + Real.log (1 + q)) := by
  have hq0 : 0 ≤ q := le_trans (by positivity) hq1
  have hla := Real.log_nonneg hA
  have hlr : 0 ≤ Real.log (1 + r) := Real.log_nonneg (by linarith)
  have hlq : 0 ≤ Real.log (1 + q) := Real.log_nonneg (by linarith)
  have hlog : 1 + Real.log (1 + q) ≤ (1 + Real.log A) * (1 + Real.log (1 + r)) := by
    have h3 : Real.log (1 + q) ≤ Real.log (A * (1 + r)) :=
      Real.log_le_log (by linarith) (by nlinarith)
    rw [Real.log_mul (by linarith) (by linarith)] at h3
    nlinarith
  have hsqrt : √s * √r ≤ √q := by
    rw [← Real.sqrt_mul hs.le]
    exact Real.sqrt_le_sqrt hq1
  rw [div_mul_div_comm]
  exact div_le_div₀ (Real.sqrt_nonneg _) hsqrt (by linarith) hlog

theorem lemma_3_3 : Lemma_3_3.{u} := by
  intro Y W _ _ _ _ _ _ f a b ha hb h1 h2
  refine ⟨fun hA => hA.pullback f (fun R => ⟨a * R, fun x y hxy => (h1 x y).trans (by gcongr)⟩)
    (fun S => ⟨b * (S + 1), fun x y hxy => (h2 x y).trans (by gcongr)⟩), fun hW => ?_⟩
  suffices h : HasLogCompressionMap Y from ⟨h, h.half_le⟩
  obtain ⟨H, i1, i2, i3, F, ⟨K, hK⟩, c, hc, r₀, hF⟩ := hW
  refine ⟨H, i1, i2, i3, F ∘ f, ⟨K * ⟨a, by linarith⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩,
    c * (√(1 / (2 * b)) / (1 + Real.log a)), ?_, max (max 1 (2 * b)) (2 * b * r₀),
    fun x y hr => ?_⟩
  · calc dist (F (f x)) (F (f y)) ≤ K * dist (f x) (f y) := hK.dist_le_mul _ _
      _ ≤ K * (a * dist x y) := by gcongr; exact h1 x y
      _ = _ := (mul_assoc _ _ _).symm
  · have := Real.log_nonneg ha
    positivity
  have hr1 : 1 ≤ dist x y := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr2 : 2 * b ≤ dist x y := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr3 : 2 * b * r₀ ≤ dist x y := (le_max_right _ _).trans hr
  have hq1 : 1 / (2 * b) * dist x y ≤ dist (f x) (f y) := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have := h2 x y
    linarith
  have hq2 : r₀ ≤ dist (f x) (f y) := by
    refine le_trans ?_ hq1
    rw [one_div, le_inv_mul_iff₀ (by positivity)]; exact hr3
  refine le_trans ?_ (hF (f x) (f y) hq2)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (log_bound_transfer ha (by positivity) hr1 hq1 (h1 x y)) hc.le

/-- The logarithmic map on a space `X`, from the logarithmic map on a net. -/
theorem log_map_of_net {X : Type u} [MetricSpace X] {b : ℝ} {Z : Set X} (hb : IsNet b Z)
    (hZ : HasLogCompressionMap Z) : HasLargeScaleLogCompressionMap X := by
  choose near hnear using hb.exists_dist_le
  have h1 : ∀ x y, |dist (near x) (near y) - dist x y| ≤ 2 * b := fun x y => by
    have e : dist (near x) (near y) = dist (near x : X) (near y) := rfl
    have h2 := dist_triangle4 (near x : X) x y (near y)
    have h3 := dist_triangle4 x (near x : X) (near y) y
    have h4 := hnear x
    have h5 := hnear y
    rw [dist_comm x (near x : X)] at h3
    rw [dist_comm y (near y : X)] at h2
    rw [abs_le]
    constructor <;> linarith
  obtain ⟨H, i1, i2, i3, F, ⟨K, hK⟩, c, hc, r₀, hF⟩ := hZ
  refine ⟨H, i1, i2, i3, F ∘ near, ⟨K, K * (2 * b), fun x y => ?_⟩,
    c * (√(1 / 2) / (1 + Real.log 2)), ?_, max (max 1 (4 * b)) (r₀ + 2 * b), fun x y hr => ?_⟩
  · refine (hK.dist_le_mul _ _).trans ?_
    rw [← mul_add]
    gcongr
    linarith [(abs_le.1 (h1 x y)).2]
  · have := Real.log_nonneg (one_le_two (α := ℝ))
    positivity
  have hr1 : 1 ≤ dist x y := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr2 : 4 * b ≤ dist x y := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr3 : r₀ + 2 * b ≤ dist x y := (le_max_right _ _).trans hr
  obtain ⟨h2, h3⟩ := abs_le.1 (h1 x y)
  refine le_trans ?_ (hF (near x) (near y) (by linarith))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (log_bound_transfer one_le_two (by norm_num) hr1 (by linarith) (by linarith)) hc.le

/-- The two large-scale conclusions on a space `X`, from a net with the logarithmic map. -/
theorem large_scale_of_net {X : Type u} [MetricSpace X] {b : ℝ} {Z : Set X} (hb : IsNet b Z)
    (hZ : HasLogCompressionMap Z) :
    CoarselyEmbedsInHilbert X ∧ 1 / 2 ≤ compressionExponent X := by
  rcases isEmpty_or_nonempty X with hX | hX
  · refine ⟨⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => 0, id, id, monotone_id,
      monotone_id, tendsto_id, fun x => (hX.false x).elim⟩, half_le_compressionExponent
        fun α _ => ⟨PUnit, inferInstance, inferInstance, inferInstance, fun _ => 0,
          ⟨0, 0, fun x => (hX.false x).elim⟩, 1, one_pos, 0, fun x => (hX.false x).elim⟩⟩
  choose near hnear using hb.exists_dist_le
  have hb0 := hb.nonneg
  have h1 : ∀ x y, dist (near x) (near y) ≤ 1 * dist x y + 2 * b := fun x y => by
    have e : dist (near x) (near y) = dist (near x : X) (near y) := rfl
    have := dist_triangle4 (near x : X) x y (near y)
    have := hnear x
    have := hnear y
    rw [dist_comm] at this
    linarith
  have h2 : ∀ x y, dist x y ≤ 1 * dist (near x) (near y) + 2 * b := fun x y => by
    have e : dist (near x) (near y) = dist (near x : X) (near y) := rfl
    have := dist_triangle4 x (near x : X) (near y) y
    have := hnear y
    have := hnear x
    rw [dist_comm] at this
    linarith
  have hrate : ∀ α : ℝ, α < 1 / 2 → IsCompressionRate X α := fun α hα =>
    hZ.rate_of_map near one_pos (by linarith) h1 h2 hα
  refine ⟨?_, half_le_compressionExponent hrate⟩
  -- the rate `1/4` gives a coarse embedding
  obtain ⟨H, i1, i2, i3, F, ⟨A, B, hAB⟩, a, ha, r₀, hF⟩ := hrate (1 / 4) (by norm_num)
  refine ⟨H, i1, i2, i3, F, fun r => if r₀ ≤ r ∧ 0 ≤ r then a * r ^ (1 / 4 : ℝ) else 0,
    fun r => |A| * max r 0 + |B|, ?_, ?_, ?_, fun x y => ⟨?_, ?_⟩⟩
  · intro r s hrs
    dsimp only
    split_ifs with h3 h4 h4
    · have := h3.2
      gcongr
    · exact absurd ⟨h3.1.trans hrs, h3.2.trans hrs⟩ h4
    · have := h4.2
      positivity
    · exact le_rfl
  · intro r s hrs
    dsimp only
    gcongr
  · refine Tendsto.congr' ?_ ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).const_mul_atTop
      ha)
    filter_upwards [eventually_ge_atTop r₀, eventually_ge_atTop 0] with r h3 h4
    exact (ite_eq_left ⟨h3, h4⟩).symm
  · dsimp only
    split_ifs with h3
    · rw [dist_eq_norm]; exact hF x y h3.1
    · exact dist_nonneg
  · refine (hAB x y).trans ?_
    dsimp only
    rw [max_eq_left dist_nonneg]
    gcongr <;> exact le_abs_self _

theorem theorem_1_1_on_space : Theorem_1_1_on_space.{u} := fun X _ _ hX ⟨b, Z, hb, hZ⟩ =>
  have h := (theorem_1_1 X hX b Z hb hZ).2.2.2.1
  ⟨log_map_of_net hb h, large_scale_of_net hb h⟩

end PropA
