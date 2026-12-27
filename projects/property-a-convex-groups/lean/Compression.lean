import Challenge
import Mathlib.Analysis.PSeries

/-!
# Section 2.4: the Hilbert map and the compression exponent
-/

open Set Metric Finset
open scoped RealInnerProductSpace NNReal

universe u

namespace PropA

variable {Z : Type u} [MetricSpace Z]

/-- The sum map `F(x) = ⊕_i (2^{i/2}/i) (ξ_x^{(2^i)} - ξ_o^{(2^i)})`. -/
theorem HasDescentVectors.logCompressionMap [Nonempty Z] (h : HasDescentVectors Z) :
    HasLogCompressionMap Z := by
  obtain ⟨L, K, c, C₁, hL, hK, -, -, n₀, hn₀, H⟩ := h
  have o : Z := Classical.arbitrary Z
  choose! ξ hpos hunit hsupp hlip _ using H
  -- an index `i₀ ≥ 1` with `2^{i₀} ≥ n₀`
  set i₀ : ℕ := n₀
  have hpow : ∀ i, i₀ ≤ i → n₀ ≤ 2 ^ i := fun i hi => hi.trans (Nat.lt_two_pow_self).le
  let E := lp (fun _ : Z => ℝ) 2
  let G : Z → ℕ → E := fun x i =>
    if i₀ ≤ i then (√(2 ^ i) / i) • (ξ (2 ^ i) x - ξ (2 ^ i) o) else 0
  have hGsub : ∀ x y i, i₀ ≤ i →
      G x i - G y i = (√(2 ^ i) / i) • (ξ (2 ^ i) x - ξ (2 ^ i) y) := by
    intro x y i hi
    simp only [G, hi, ite_true]
    rw [← smul_sub, sub_sub_sub_cancel_right]
  have hGnorm : ∀ x y i, ‖G x i - G y i‖ ≤ K * dist x y * (1 / i) := by
    intro x y i
    by_cases hi : i₀ ≤ i
    · have hi0 : (0 : ℝ) < i := by exact_mod_cast hn₀.trans hi
      have h2 : (0 : ℝ) < √(2 ^ i) := by positivity
      rw [hGsub x y i hi, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 := hlip (2 ^ i) (hpow i hi) x y
      push_cast at h1
      calc √(2 ^ i) / i * ‖ξ (2 ^ i) x - ξ (2 ^ i) y‖
          ≤ √(2 ^ i) / i * (K * dist x y / √(2 ^ i)) := by gcongr
        _ = K * dist x y * (1 / i) := by field_simp
    · simp only [G, hi, ite_false, sub_self, norm_zero]
      positivity
  have hG0 : ∀ i, G o i = 0 := fun i => by simp [G]
  have hsq : Summable fun i : ℕ => (1 / (i : ℝ)) ^ 2 := by
    simp
  have hGmem : ∀ x, Memℓp (G x) 2 := fun x => by
    refine memℓp_gen ?_
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
      (hsq.mul_left ((K * dist x o) ^ 2))
    have h1 := hGnorm x o i
    rw [hG0, sub_zero] at h1
    rw [ENNReal.toReal_ofNat, Real.rpow_two, ← mul_pow]
    gcongr
  let F : Z → lp (fun _ : ℕ => E) 2 := fun x => ⟨G x, hGmem x⟩
  set s : ℝ := ∑' i : ℕ, (1 / (i : ℝ)) ^ 2
  have hs : 0 ≤ s := tsum_nonneg fun i => by positivity
  have hFlip : ∀ x y, ‖F x - F y‖ ≤ K * √s * dist x y := by
    intro x y
    have h1 : HasSum (fun i => ‖(F x - F y) i‖ ^ 2) (‖F x - F y‖ ^ 2) := by
      have := lp.hasSum_norm (by norm_num : 0 < (2 : ENNReal).toReal) (F x - F y)
      simpa using this
    have h2 : ‖F x - F y‖ ^ 2 ≤ (K * dist x y) ^ 2 * s := by
      rw [← h1.tsum_eq, ← tsum_mul_left]
      refine h1.summable.tsum_le_tsum (fun i => ?_) (hsq.mul_left _)
      rw [← mul_pow]
      have : ‖(F x - F y) i‖ ≤ K * dist x y * (1 / i) := hGnorm x y i
      gcongr
    have h3 : (K * √s * dist x y) ^ 2 = (K * dist x y) ^ 2 * s := by
      calc _ = (K * dist x y) ^ 2 * √s ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hs]
    rw [← h3] at h2
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  refine ⟨lp (fun _ : ℕ => E) 2, inferInstance, inferInstance, inferInstance, F,
    ⟨⟨K * √s, by positivity⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩, ?_⟩
  · rw [dist_eq_norm]; exact hFlip x y
  refine ⟨Real.log 2 / (2 * √L), by positivity, 4 * L * 2 ^ i₀, fun x y hr => ?_⟩
  set r := dist x y
  have hL0 : 0 < L := by linarith
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hr
  have hx1 : (1 : ℝ) ≤ r / (4 * L) := by
    rw [le_div_iff₀ (by positivity)]
    have : (1 : ℝ) ≤ 2 ^ i₀ := one_le_pow₀ one_le_two
    nlinarith
  obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near hx1 one_lt_two
  have hi : i₀ ≤ i := by
    have h1 : (2 : ℝ) ^ i₀ < 2 ^ (i + 1) := by
      refine lt_of_le_of_lt ?_ hi2
      rw [le_div_iff₀ (by positivity)]; linarith
    have := (pow_lt_pow_iff_right₀ (one_lt_two (α := ℝ))).1 h1
    omega
  have hi0 : (0 : ℝ) < i := by exact_mod_cast hn₀.trans hi
  rw [le_div_iff₀ (by positivity)] at hi1
  rw [div_lt_iff₀ (by positivity)] at hi2
  -- the supports at scale `2^i` are disjoint
  have horth : ⟪ξ (2 ^ i) x, ξ (2 ^ i) y⟫ = 0 := by
    rw [lp.inner_eq_tsum]
    refine (tsum_congr fun z => ?_).trans tsum_zero
    by_contra hz
    have hzx : ξ (2 ^ i) x z ≠ 0 := fun h => hz (by simp [h])
    have hzy : ξ (2 ^ i) y z ≠ 0 := fun h => hz (by simp [h])
    have d1 := mem_closedBall'.1 (hsupp (2 ^ i) (hpow i hi) x hzx)
    have d2 := mem_closedBall.1 (hsupp (2 ^ i) (hpow i hi) y hzy)
    push_cast at d1 d2
    have := dist_triangle x z y
    nlinarith
  have hsqrt2 : ‖ξ (2 ^ i) x - ξ (2 ^ i) y‖ = √2 := by
    rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (norm_nonneg _), ← sq,
      norm_sub_sq_real, horth, hunit _ (hpow i hi), hunit _ (hpow i hi)]
    norm_num
  have h1 : √(2 ^ i) / i * √2 ≤ ‖F x - F y‖ := by
    have h2 := lp.norm_apply_le_norm (by norm_num : (2 : ENNReal) ≠ 0) (F x - F y) i
    have h3 : (F x - F y) i = (√(2 ^ i) / i) • (ξ (2 ^ i) x - ξ (2 ^ i) y) := hGsub x y i hi
    rwa [h3, norm_smul, Real.norm_of_nonneg (by positivity), hsqrt2] at h2
  refine le_trans ?_ h1
  -- `√r / (2 √L) ≤ √(2^i) √2` and `i log 2 ≤ 1 + log (1 + r)`
  have h4 : √r ≤ 2 * √L * (√(2 ^ i) * √2) := by
    rw [Real.sqrt_le_left (by positivity)]
    have : (2 * √L * (√(2 ^ i) * √2)) ^ 2 = 4 * L * (2 ^ i * 2) := by
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hL0.le, Real.sq_sqrt (by positivity),
        Real.sq_sqrt (by norm_num)]
      ring
    rw [this, ← pow_succ]; linarith
  have h5 : i * Real.log 2 ≤ 1 + Real.log (1 + r) := by
    have h6 : (2 : ℝ) ^ i ≤ 1 + r := by
      have : (0 : ℝ) < 2 ^ i := by positivity
      nlinarith
    have h7 := Real.log_le_log (by positivity) h6
    rw [Real.log_pow] at h7
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlogr : 0 < 1 + Real.log (1 + r) := lt_of_lt_of_le (by positivity) h5
  rw [div_mul_div_comm, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hi0]
  calc Real.log 2 * √r * i ≤ Real.log 2 * (2 * √L * (√(2 ^ i) * √2)) * i := by gcongr
    _ = √(2 ^ i) * √2 * (2 * √L * (i * Real.log 2)) := by ring
    _ ≤ √(2 ^ i) * √2 * (2 * √L * (1 + Real.log (1 + r))) := by gcongr

/-- `1 + log (1 + r) ≤ C r^s` for `r ≥ 1`. -/
lemma one_add_log_le {s : ℝ} (hs : 0 < s) {r : ℝ} (hr : 1 ≤ r) :
    1 + Real.log (1 + r) ≤ (1 + 2 ^ s / s) * r ^ s := by
  have h1 : Real.log (1 + r) ≤ (1 + r) ^ s / s := Real.log_le_rpow_div (by linarith) hs
  have h2 : (1 + r) ^ s ≤ (2 * r) ^ s := by gcongr; linarith
  rw [Real.mul_rpow (by norm_num) (by linarith)] at h2
  have h3 : 1 ≤ r ^ s := Real.one_le_rpow hr hs.le
  calc 1 + Real.log (1 + r) ≤ r ^ s + 2 ^ s * r ^ s / s := by gcongr; exact h1.trans (by gcongr)
    _ = (1 + 2 ^ s / s) * r ^ s := by ring

/-- The logarithmic lower bound pulls back through a map that changes distances by a bounded
factor and a bounded additive amount, and gives each compression rate below `1/2`. -/
theorem HasLogCompressionMap.rate_of_map {Y W : Type u} [MetricSpace Y] [MetricSpace W]
    (h : HasLogCompressionMap W) (f : Y → W) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (h1 : ∀ x y, dist (f x) (f y) ≤ a * dist x y + b)
    (h2 : ∀ x y, dist x y ≤ a * dist (f x) (f y) + b) {α : ℝ} (hα : α < 1 / 2) :
    IsCompressionRate Y α := by
  obtain ⟨H, i1, i2, i3, F, ⟨K, hK⟩, c, hc, r₀, hF⟩ := h
  refine ⟨H, i1, i2, i3, F ∘ f, ⟨K * a, K * b, fun x y => ?_⟩, ?_⟩
  · have := hK.dist_le_mul (f x) (f y)
    calc dist (F (f x)) (F (f y)) ≤ K * dist (f x) (f y) := this
      _ ≤ K * (a * dist x y + b) := by gcongr; exact h1 x y
      _ = K * a * dist x y + K * b := by ring
  set s : ℝ := 1 / 2 - α
  have hs : 0 < s := by simp only [s]; linarith
  set C : ℝ := 1 + 2 ^ s / s
  have hC : 0 < C := by positivity
  -- for large `r`, the image distance `q` satisfies `r / (2a) ≤ q ≤ (a + b) r`
  refine ⟨c * (√(1 / (2 * a)) / (C * (a + b) ^ s)), by positivity,
    max (max 1 (2 * b)) (2 * a * max r₀ 1), fun x y hr => ?_⟩
  set r := dist x y
  set q := dist (f x) (f y)
  have hr1 : 1 ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans hr)
  have hr2 : 2 * b ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans hr)
  have hr3 : 2 * a * max r₀ 1 ≤ r := (le_max_right _ _).trans hr
  have hq1 : 1 / (2 * a) * r ≤ q := by
    rw [one_div, inv_mul_le_iff₀ (by positivity)]
    have := h2 x y
    linarith
  have hq2 : max r₀ 1 ≤ q := by
    refine le_trans ?_ hq1
    rw [one_div, le_inv_mul_iff₀ (by positivity)]; exact hr3
  have hq3 : 1 ≤ q := (le_max_right _ _).trans hq2
  have hq4 : q ≤ (a + b) * r := by
    have := h1 x y
    nlinarith
  refine le_trans ?_ (hF (f x) (f y) ((le_max_left _ _).trans hq2))
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hc.le
  have hlog : 1 + Real.log (1 + q) ≤ C * ((a + b) ^ s * r ^ s) := by
    refine (one_add_log_le hs hq3).trans ?_
    rw [← Real.mul_rpow (by positivity) (by linarith)]
    gcongr
  have hlog0 : 0 < 1 + Real.log (1 + q) := by
    have := Real.log_nonneg (by linarith : 1 ≤ 1 + q)
    linarith
  have hsqrt : √(1 / (2 * a)) * √r ≤ √q := by
    rw [← Real.sqrt_mul (by positivity)]
    exact Real.sqrt_le_sqrt hq1
  have hrpow : r ^ α * r ^ s = √r := by
    rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]
    congr 1; simp only [s]; ring
  have hrs : 0 < r ^ s := Real.rpow_pos_of_pos (by linarith) _
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) hlog0]
  calc √(1 / (2 * a)) * r ^ α * (1 + Real.log (1 + q))
      ≤ √(1 / (2 * a)) * r ^ α * (C * ((a + b) ^ s * r ^ s)) := by gcongr
    _ = √(1 / (2 * a)) * (r ^ α * r ^ s) * (C * (a + b) ^ s) := by ring
    _ ≤ √q * (C * (a + b) ^ s) := by rw [hrpow]; gcongr

/-- Rates for all `α < 1/2` give compression exponent at least `1/2`. -/
theorem half_le_compressionExponent (h : ∀ α : ℝ, α < 1 / 2 → IsCompressionRate Z α) :
    1 / 2 ≤ compressionExponent Z := by
  refine le_of_forall_lt_imp_le_of_dense fun α hα => ?_
  have hbdd : BddAbove {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ IsCompressionRate Z α} :=
    ⟨1, fun _ h => h.1.2⟩
  refine (le_max_left α 0).trans (le_csSup hbdd ⟨⟨le_max_right _ _, ?_⟩, h _ ?_⟩)
  · exact max_le (by linarith) zero_le_one
  · exact max_lt hα (by norm_num)

theorem HasLogCompressionMap.half_le (h : HasLogCompressionMap Z) :
    1 / 2 ≤ compressionExponent Z :=
  half_le_compressionExponent fun _ hα =>
    h.rate_of_map id one_pos le_rfl (by simp) (by simp) hα

end PropA
