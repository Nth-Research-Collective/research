import Laws
import Challenge

/-!
# Section 2.4, first part: the unit vectors and Property A in the probability form
-/

open Set Metric Finset
open scoped RealInnerProductSpace

universe u

namespace PropA

variable {Z : Type u}

/-- The vector `√μ` in `ℓ²(Z)` of a finitely supported function. -/
noncomputable def sqrtVec (μ : Z →₀ ℝ) : lp (fun _ : Z => ℝ) 2 :=
  ⟨fun z => √(μ z), by
    refine (memℓp_zero ?_).of_exponent_ge zero_le
    refine μ.support.finite_toSet.subset fun z hz => ?_
    simp only [Finset.mem_coe, Finsupp.mem_support_iff]
    intro h; exact hz (by simp [h])⟩

lemma sqrtVec_apply (μ : Z →₀ ℝ) (z : Z) : sqrtVec μ z = √(μ z) := rfl

lemma inner_sqrtVec (μ ν : Z →₀ ℝ) : ⟪sqrtVec μ, sqrtVec ν⟫ = DescentSystem.aff μ ν := by
  rw [lp.inner_eq_tsum, tsum_eq_sum (s := μ.support)]
  · refine Finset.sum_congr rfl fun z _ => ?_
    simp [sqrtVec_apply, mul_comm]
  · intro z hz
    simp [sqrtVec_apply, Finsupp.notMem_support_iff.1 hz]

/-- The vectors of Theorem 1.1, with `L = B`, `K = 2 H √M(R)`, `c = 1/K` and `C₁ = K²`. -/
theorem DescentSystem.hasDescentVectors [MetricSpace Z] [Nonempty Z] (S : DescentSystem Z) :
    HasDescentVectors Z := by
  have hK := S.one_le_K
  refine ⟨S.B, S.K, S.K⁻¹, S.K ^ 2, S.one_le_B, hK, by positivity, by positivity, S.n₀,
    S.one_le_n₀, fun n hn => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast S.one_le_n₀.trans hn
  obtain ⟨μ, hμ, hμ'⟩ := S.exists_laws (Classical.arbitrary Z) hn
  have hnorm : ∀ x, ‖sqrtVec (μ x)‖ = 1 := fun x => by
    have h : ‖sqrtVec (μ x)‖ ^ 2 = 1 := by
      rw [← real_inner_self_eq_norm_sq, inner_sqrtVec, ← (hμ x).sum_eq]
      exact Finset.sum_congr rfl fun p _ => Real.mul_self_sqrt ((hμ x).nonneg p)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h
  refine ⟨fun x => sqrtVec (μ x), fun x z => Real.sqrt_nonneg _, hnorm, ?_, ?_, ?_⟩
  · intro x z hz
    have hz' : z ∈ (μ x).support := by
      rw [Finsupp.mem_support_iff]
      intro h; exact hz (by simp [sqrtVec_apply, h])
    rw [mem_closedBall, dist_comm]
    exact S.dist_le n hn x z ((hμ x).a_le z hz')
  · intro x y
    have h1 : ‖sqrtVec (μ x) - sqrtVec (μ y)‖ ^ 2 ≤ (S.K * dist x y / √n) ^ 2 := by
      rw [norm_sub_sq_real, hnorm, hnorm, inner_sqrtVec, div_pow, Real.sq_sqrt hn0.le]
      have h2 := (hμ' x y).1
      have h3 : (S.K * dist x y) ^ 2 / n = 2 * (S.K ^ 2 * dist x y ^ 2 / (2 * n)) := by
        field_simp
      rw [h3]; linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h1
  · intro x y hxy
    rw [inner_sqrtVec]
    refine (hμ' x y).2 ?_
    rwa [inv_mul_eq_div, le_div_iff₀ (by linarith), mul_comm] at hxy

variable [MetricSpace Z]

omit [MetricSpace Z] in
/-- `‖ξ² - η²‖₁ ≤ 2 ‖ξ - η‖₂` for unit vectors, in the form used below. -/
lemma tsum_abs_sq_sub_sq_le {ξ η : lp (fun _ : Z => ℝ) 2} (hξ : ‖ξ‖ = 1) (hη : ‖η‖ = 1)
    {δ : ℝ} (hδ : 0 < δ) (h : ‖ξ - η‖ ≤ δ) : ∑' z, |ξ z ^ 2 - η z ^ 2| ≤ 2 * δ := by
  have hs : ∀ v : lp (fun _ : Z => ℝ) 2, HasSum (fun z => v z ^ 2) (‖v‖ ^ 2) := fun v => by
    have := lp.hasSum_inner (𝕜 := ℝ) v v
    rw [real_inner_self_eq_norm_sq] at this
    simpa [sq] using this
  have h1 := ((hs (ξ - η)).mul_left (δ⁻¹)).add ((hs (ξ + η)).mul_left (δ / 4))
  have hle : ∀ z, |ξ z ^ 2 - η z ^ 2| ≤ δ⁻¹ * (ξ - η) z ^ 2 + δ / 4 * (ξ + η) z ^ 2 := by
    intro z
    have e1 : (ξ - η) z = ξ z - η z := rfl
    have e2 : (ξ + η) z = ξ z + η z := rfl
    rw [e1, e2]
    set u := ξ z - η z
    set v := ξ z + η z
    have e3 : ξ z ^ 2 - η z ^ 2 = u * v := by ring
    have e4 : δ⁻¹ * u ^ 2 + δ / 4 * v ^ 2 - u * v = δ⁻¹ * (u - δ / 2 * v) ^ 2 := by
      field_simp; ring
    have e5 : δ⁻¹ * u ^ 2 + δ / 4 * v ^ 2 + u * v = δ⁻¹ * (u + δ / 2 * v) ^ 2 := by
      field_simp; ring
    have p1 : 0 ≤ δ⁻¹ * (u - δ / 2 * v) ^ 2 := by positivity
    have p2 : 0 ≤ δ⁻¹ * (u + δ / 2 * v) ^ 2 := by positivity
    rw [e3, abs_le]
    constructor <;> linarith
  have hsum : Summable fun z => |ξ z ^ 2 - η z ^ 2| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hle h1.summable
  refine (hsum.tsum_le_tsum hle h1.summable).trans ?_
  rw [h1.tsum_eq]
  have h2 : ‖ξ + η‖ ≤ 2 := (norm_add_le _ _).trans (by rw [hξ, hη]; norm_num)
  have h3 : ‖ξ - η‖ ^ 2 ≤ δ ^ 2 := by gcongr
  have h4 : ‖ξ + η‖ ^ 2 ≤ 2 ^ 2 := by gcongr
  calc δ⁻¹ * ‖ξ - η‖ ^ 2 + δ / 4 * ‖ξ + η‖ ^ 2 ≤ δ⁻¹ * δ ^ 2 + δ / 4 * 2 ^ 2 := by gcongr
    _ = 2 * δ := by field_simp; ring

/-- The vectors give Property A in the probability form. -/
theorem HasDescentVectors.propertyA (h : HasDescentVectors Z) : PropertyA Z := by
  obtain ⟨L, K, c, C₁, -, hK, -, -, n₀, hn₀, H⟩ := h
  intro R hR ε hε
  set n : ℕ := max n₀ ⌈(4 * K * R / ε) ^ 2⌉₊
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn₀.trans (le_max_left _ _)
  obtain ⟨ξ, -, h1, h2, h3, -⟩ := H n (le_max_left _ _)
  have hs : ∀ x, HasSum (fun z => ξ x z ^ 2) 1 := fun x => by
    have := lp.hasSum_inner (𝕜 := ℝ) (ξ x) (ξ x)
    rw [real_inner_self_eq_norm_sq, h1] at this
    simpa [sq] using this
  refine ⟨L * n, fun x z => ξ x z ^ 2, fun x z => sq_nonneg _, hs, fun x z hz => ?_,
    fun x y hxy => ?_⟩
  · refine h2 x (?_ : ξ x z ≠ 0)
    intro h0; exact hz (by simp [h0])
  · have h4 : ‖ξ x - ξ y‖ ≤ ε / 4 := by
      refine (h3 x y).trans ?_
      have h5 : 4 * K * R / ε ≤ √n := by
        rw [Real.le_sqrt' (by positivity)]
        exact (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      rw [div_le_iff₀ (Real.sqrt_pos.2 hn0)]
      calc K * dist x y ≤ K * R := by gcongr
        _ = ε / 4 * (4 * K * R / ε) := by field_simp
        _ ≤ ε / 4 * √n := by gcongr
    have := tsum_abs_sq_sub_sq_le (h1 x) (h1 y) (by positivity) h4
    exact this.trans_lt (by linarith)

end PropA
