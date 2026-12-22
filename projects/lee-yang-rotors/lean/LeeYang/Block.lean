import LeeYang.Moments

/-! One block of `N⁴` rotors: the limit and a Gaussian bound. -/

open Finset Filter Topology MeasureTheory

namespace LeeYang

variable {m : ℕ}

/-- The transform of a block of `N⁴` spins with its Gaussian weight. -/
noncomputable def gN (r β : ℝ) (N : ℕ) (η : EuclideanSpace ℝ (Fin (m + 2))) (w : Fin (m + 2) → ℂ) : ℂ :=
  (phiC (fun j => ((r / N * η j : ℝ) : ℂ) + (((m + 2) / (r * N ^ 3) : ℝ) : ℂ) * w j) *
    Complex.exp (((-(r ^ 2 * ‖η‖ ^ 2 / (2 * (m + 2) * N ^ 2) + β * ‖η‖ ^ 2 / N ^ 4) : ℝ)) : ℂ)) ^ (N ^ 4)

theorem pow_exp_lim {ι : Type*} {l : Filter ι} {M : ι → ℕ} (hM : Tendsto M l atTop) {z : ι → ℂ} {L : ℂ}
    (hz : Tendsto z l (𝓝 L)) : Tendsto (fun i => (1 + z i / M i) ^ M i) l (𝓝 (Complex.exp L)) := by
  have h1 : Tendsto (fun i => Complex.exp (z i)) l (𝓝 (Complex.exp L)) :=
    (Complex.continuous_exp.tendsto L).comp hz
  have hM' : Tendsto (fun i => ((M i : ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hM)
  have h2 : Tendsto (fun i => ‖z i‖ ^ 2 / M i * Real.exp (2 * ‖z i‖)) l (𝓝 0) := by
    have := (((hz.norm.pow 2).mul hM').mul
      ((Real.continuous_exp.tendsto _).comp (hz.norm.const_mul 2)))
    simpa [div_eq_mul_inv, Function.comp] using this
  have h3 : Tendsto (fun i => (1 + z i / M i) ^ M i - Complex.exp (z i)) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h2
    filter_upwards [hM.eventually_gt_atTop 0] with i hi
    exact exp_approx (z i) hi
  simpa using h3.add h1

theorem gN_limit {ι : Type*} {l : Filter ι} {N : ι → ℕ} (hN : Tendsto N l atTop) {r : ℝ} (hr : 0 < r)
    (β : ℝ) (η : EuclideanSpace ℝ (Fin (m + 2))) {w : ι → Fin (m + 2) → ℂ} {w₀ : Fin (m + 2) → ℂ}
    (hw : Tendsto w l (𝓝 w₀)) :
    Tendsto (fun i => gN r β (N i) η (w i)) l (𝓝 (Complex.exp
      (((-(β * ‖η‖ ^ 2) - r ^ 4 * ‖η‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) : ℝ) : ℂ) + ∑ j, w₀ j * η j))) := by
  have hD : (0 : ℝ) < m + 2 := by positivity
  have hD4 : (0 : ℝ) < m + 4 := by positivity
  set ε : ι → ℝ := fun i => ((N i : ℝ))⁻¹ with hε
  have hε0 : Tendsto ε l (𝓝 0) := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hN)
  set x : ℝ := r ^ 2 * ‖η‖ ^ 2 / (2 * (m + 2)) with hx
  set Q : ℝ := r ^ 4 * ‖η‖ ^ 4 / (8 * ((m + 2) * (m + 4))) with hQ
  set b : ℝ := β * ‖η‖ ^ 2 with hb
  set W : ι → ℂ := fun i => ∑ j, w i j * η j with hW
  have hW0 : Tendsto W l (𝓝 (∑ j, w₀ j * η j)) := by
    have : Continuous fun w : Fin (m + 2) → ℂ => ∑ j, w j * (η j : ℂ) := by fun_prop
    exact (this.tendsto w₀).comp hw
  set S : ι → ℝ := fun i => ∑ j, ‖w i j‖ with hS
  have hS0 : Tendsto S l (𝓝 (∑ j, ‖w₀ j‖)) := by
    have : Continuous fun w : Fin (m + 2) → ℂ => ∑ j, ‖w j‖ := by fun_prop
    exact (this.tendsto w₀).comp hw
  set P : ι → ℂ := fun i => phiC (fun j => ((r / N i * η j : ℝ) : ℂ) +
    (((m + 2) / (r * N i ^ 3) : ℝ) : ℂ) * w i j) with hP
  set E : ι → ℂ := fun i => Complex.exp
    (((-(r ^ 2 * ‖η‖ ^ 2 / (2 * (m + 2) * N i ^ 2) + β * ‖η‖ ^ 2 / N i ^ 4) : ℝ)) : ℂ) with hE
  set σ₁ : ι → ℂ := fun i => (P i - (1 + x * ε i ^ 2 + (Q + W i) * ε i ^ 4)) / ε i ^ 4 with hσ₁
  set σ₂ : ι → ℂ := fun i => (E i - (1 - x * ε i ^ 2 + (x ^ 2 / 2 - b) * ε i ^ 4)) / ε i ^ 4 with hσ₂
  have hNpos : ∀ᶠ i in l, 0 < N i := hN.eventually_gt_atTop 0
  -- remainder of the Laplace transform
  have h1 : Tendsto σ₁ l (𝓝 0) := by
    set a₀ : ℝ := r * ‖η‖ with ha₀
    set d : ι → ℝ := fun i => (m + 2) / r * S i with hd
    have hd0 : Tendsto d l (𝓝 ((m + 2) / r * ∑ j, ‖w₀ j‖)) := hS0.const_mul _
    have hb1 : Tendsto (fun i => 9 * (a₀ ^ 5 * ε i) + 9 * (d i ^ 2 * ε i ^ 2) + 9 * (a₀ ^ 2 * d i * ε i))
        l (𝓝 0) := by
      have := ((hε0.const_mul (a₀ ^ 5)).const_mul 9).add ((((hd0.pow 2).mul (hε0.pow 2)).const_mul 9)) |>.add
        (((hd0.const_mul (a₀ ^ 2)).mul hε0).const_mul 9)
      simpa using this
    have hs1 : ∀ᶠ i in l, a₀ * ε i ≤ 1 := by
      have : Tendsto (fun i => a₀ * ε i) l (𝓝 0) := by simpa using hε0.const_mul a₀
      exact this.eventually_le_const one_pos
    have hs2 : ∀ᶠ i in l, d i * ε i ^ 3 ≤ 1 := by
      have : Tendsto (fun i => d i * ε i ^ 3) l (𝓝 0) := by simpa using hd0.mul (hε0.pow 3)
      exact this.eventually_le_const one_pos
    refine squeeze_zero_norm' ?_ hb1
    filter_upwards [hNpos, hs1, hs2] with i hi h2 h3
    have hNi : (0 : ℝ) < N i := by exact_mod_cast hi
    have hεi : 0 < ε i := inv_pos.2 hNi
    have hu : ‖((r / N i : ℝ)) • η‖ = a₀ * ε i := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), ha₀, hε]; field_simp
    have hδ : ∑ j, ‖(((m + 2) / (r * N i ^ 3) : ℝ) : ℂ) * w i j‖ = d i * ε i ^ 3 := by
      simp only [norm_mul, ← mul_sum, Complex.norm_real]
      rw [Real.norm_of_nonneg (by positivity), hd, hε]; field_simp; rfl
    have h4 := phiC_taylor (m := m) ((r / N i : ℝ) • η)
      (fun j => (((m + 2) / (r * N i ^ 3) : ℝ) : ℂ) * w i j) (by rw [hu]; exact h2) (by rw [hδ]; exact h3)
    rw [hu, hδ] at h4
    have e1 : (fun j => ((((r / N i : ℝ) • η) j : ℝ) : ℂ) + (((m + 2) / (r * N i ^ 3) : ℝ) : ℂ) * w i j) =
        fun j => ((r / N i * η j : ℝ) : ℂ) + (((m + 2) / (r * N i ^ 3) : ℝ) : ℂ) * w i j := by
      funext j; simp
    have e2 : (∑ j, (((m + 2) / (r * N i ^ 3) : ℝ) : ℂ) * w i j * ((((r / N i : ℝ) • η) j : ℝ) : ℂ)) / (m + 2) =
        W i * (ε i : ℂ) ^ 4 := by
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
      have hNc : ((N i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hNi.ne'
      have hDc : ((m : ℂ) + 2) ≠ 0 := by exact_mod_cast hD.ne'
      rw [hW, sum_mul, sum_div]
      refine sum_congr rfl fun j _ => ?_
      simp only [hε, PiLp.smul_apply, smul_eq_mul]
      push_cast at hNc ⊢; field_simp
    have e3 : (((a₀ * ε i) ^ 2 / (2 * (m + 2)) + (a₀ * ε i) ^ 4 / (8 * ((m + 2) * (m + 4))) : ℝ) : ℂ) =
        x * ε i ^ 2 + Q * ε i ^ 4 := by
      rw [hx, hQ, ha₀]; push_cast; ring
    rw [e1, e2, e3] at h4
    have e4 : P i - (1 + x * ε i ^ 2 + (Q + W i) * ε i ^ 4) =
        P i - (1 + ((x : ℂ) * ε i ^ 2 + Q * ε i ^ 4) + W i * (ε i : ℂ) ^ 4) := by ring
    rw [hσ₁]
    show ‖(P i - _) / _‖ ≤ _
    rw [norm_div, e4, div_le_iff₀ (by rw [norm_pow, Complex.norm_real]; exact pow_pos (norm_pos_iff.2 hεi.ne') 4)]
    refine h4.trans (le_of_eq ?_)
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hεi.le]; ring
  -- remainder of the exponential
  have h2 : Tendsto σ₂ l (𝓝 0) := by
    set y : ι → ℝ := fun i => x * ε i ^ 2 + b * ε i ^ 4 with hy
    have hy0 : Tendsto y l (𝓝 0) := by
      simpa using ((hε0.pow 2).const_mul x).add ((hε0.pow 4).const_mul b)
    have hb1 : Tendsto (fun i => |x + b * ε i ^ 2| ^ 3 * ε i ^ 2 * Real.exp |y i| +
        |x * b * ε i ^ 2 + b ^ 2 * ε i ^ 4 / 2|) l (𝓝 0) := by
      have t1 : Tendsto (fun i => |x + b * ε i ^ 2| ^ 3) l (𝓝 (|x + b * 0 ^ 2| ^ 3)) :=
        ((((hε0.pow 2).const_mul b).const_add x).abs).pow 3
      have t2 : Tendsto (fun i => Real.exp |y i|) l (𝓝 (Real.exp |0|)) :=
        (Real.continuous_exp.tendsto _).comp hy0.abs
      have t3 : Tendsto (fun i => |x * b * ε i ^ 2 + b ^ 2 * ε i ^ 4 / 2|) l
          (𝓝 |x * b * 0 ^ 2 + b ^ 2 * 0 ^ 4 / 2|) :=
        (((hε0.pow 2).const_mul (x * b)).add (((hε0.pow 4).const_mul (b ^ 2)).div_const 2)).abs
      simpa using ((t1.mul (hε0.pow 2)).mul t2).add t3
    refine squeeze_zero_norm' ?_ hb1
    filter_upwards [hNpos] with i hi
    have hNi : (0 : ℝ) < N i := by exact_mod_cast hi
    have hεi : 0 < ε i := inv_pos.2 hNi
    have hεc : (ε i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hεi.ne'
    have e1 : E i = Complex.exp ((-(y i) : ℝ) : ℂ) := by
      simp only [hE, hy, hx, hb, hε]; congr 2; field_simp
    have h3 := Complex.norm_exp_sub_sum_le_norm_mul_exp ((-(y i) : ℝ) : ℂ) 3
    simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h3
    rw [Complex.norm_real, Real.norm_eq_abs, abs_neg] at h3
    have e2 : σ₂ i = (Complex.exp ((-(y i) : ℝ) : ℂ) - (0 + ((-(y i) : ℝ) : ℂ) ^ 0 / ((1 : ℕ) : ℂ) +
        ((-(y i) : ℝ) : ℂ) ^ 1 / ((1 * 1 : ℕ) : ℂ) + ((-(y i) : ℝ) : ℂ) ^ 2 / ((2 * (1 * 1) : ℕ) : ℂ))) / (ε i : ℂ) ^ 4 +
        ((x * b * ε i ^ 2 + b ^ 2 * ε i ^ 4 / 2 : ℝ) : ℂ) := by
      simp only [hσ₂]; rw [e1, hy]; push_cast; field_simp; ring
    rw [e2]
    refine (norm_add_le _ _).trans (add_le_add ?_ (by rw [Complex.norm_real, Real.norm_eq_abs]))
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hεi.le, div_le_iff₀ (by positivity)]
    refine (le_trans (le_of_eq ?_) h3).trans (le_of_eq ?_)
    · norm_num
    · have : |y i| = |x + b * ε i ^ 2| * ε i ^ 2 := by
        rw [hy, ← abs_of_nonneg (sq_nonneg (ε i)), ← abs_mul, abs_of_nonneg (sq_nonneg (ε i))]
        congr 1; ring
      rw [this, mul_pow]; ring
  -- the product
  have h3 : Tendsto (fun i => ((Q : ℂ) + W i + σ₁ i) + ((x : ℂ) ^ 2 / 2 - b + σ₂ i) - x ^ 2 +
      ε i ^ 2 * (x * ((x : ℂ) ^ 2 / 2 - b + σ₂ i) - x * (Q + W i + σ₁ i)) +
      ε i ^ 4 * ((Q + W i + σ₁ i) * ((x : ℂ) ^ 2 / 2 - b + σ₂ i))) l
      (𝓝 (((-(β * ‖η‖ ^ 2) - r ^ 4 * ‖η‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) : ℝ) : ℂ) + ∑ j, w₀ j * η j)) := by
    have c0 : Tendsto (fun i => (ε i : ℂ)) l (𝓝 0) := by
      have := (Complex.continuous_ofReal.tendsto 0).comp hε0
      rw [Complex.ofReal_zero] at this; exact this
    have a1 := ((tendsto_const_nhds (x := (Q : ℂ))).add hW0).add h1
    have a2 := (tendsto_const_nhds (x := (x : ℂ) ^ 2 / 2 - b)).add h2
    have := (((a1.add a2).sub_const ((x : ℂ) ^ 2)).add ((c0.pow 2).mul ((a2.const_mul (x : ℂ)).sub
      (a1.const_mul (x : ℂ))))).add ((c0.pow 4).mul (a1.mul a2))
    have hlim : ((-(β * ‖η‖ ^ 2) - r ^ 4 * ‖η‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) : ℝ) : ℂ) +
        ∑ j, w₀ j * η j = (Q : ℂ) + ∑ j, w₀ j * η j + 0 + ((x : ℂ) ^ 2 / 2 - b + 0) - x ^ 2 +
        0 ^ 2 * (x * ((x : ℂ) ^ 2 / 2 - b + 0) - x * (Q + ∑ j, w₀ j * η j + 0)) +
        0 ^ 4 * ((Q + ∑ j, w₀ j * η j + 0) * ((x : ℂ) ^ 2 / 2 - b + 0)) := by
      have h4 : -(β * ‖η‖ ^ 2) - r ^ 4 * ‖η‖ ^ 4 / (4 * (m + 2) ^ 2 * (m + 4)) =
          Q + (x ^ 2 / 2 - b) - x ^ 2 := by
        rw [hQ, hx, hb]; field_simp; ring
      rw [h4]; push_cast; ring
    rw [hlim]; exact this
  have hN4 : Tendsto (fun i => N i ^ 4) l atTop := (tendsto_pow_atTop (by norm_num)).comp hN
  refine (pow_exp_lim hN4 h3).congr' ?_
  filter_upwards [hNpos] with i hi
  have hNi : (0 : ℝ) < N i := by exact_mod_cast hi
  have hεi : 0 < ε i := inv_pos.2 hNi
  have hεc : (ε i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hεi.ne'
  show _ = (P i * E i) ^ (N i ^ 4)
  congr 1
  have e1 : P i = 1 + x * ε i ^ 2 + (Q + W i + σ₁ i) * ε i ^ 4 := by simp only [hσ₁]; field_simp; ring
  have e2 : E i = 1 - x * ε i ^ 2 + (x ^ 2 / 2 - b + σ₂ i) * ε i ^ 4 := by simp only [hσ₂]; field_simp; ring
  have e3 : (((N i ^ 4 : ℕ) : ℂ))⁻¹ = (ε i : ℂ) ^ 4 := by simp only [hε]; push_cast; field_simp
  rw [div_eq_mul_inv, e3, e1, e2]; ring

/-- Uniform Gaussian-type bound on powers of the Laplace transform. -/
theorem phiC_pow_bound (m : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ (K : ℝ) (N : ℕ), 0 ≤ K → K ≤ (N : ℝ) ^ 2 →
    ∀ (v : Fin (m + 2) → ℂ) (u : EuclideanSpace ℝ (Fin (m + 2))), (∀ j, (v j).re = u j) →
    ‖phiC v‖ ^ (N ^ 4) ≤ Real.exp ((N : ℝ) ^ 4 * ‖u‖ ^ 2 / (2 * (m + 2)) -
      c * (K * ((N : ℝ) ^ 2 * ‖u‖ ^ 2) - K ^ 2)) := by
  have hD : (0 : ℝ) < m + 2 := by positivity
  set T : ℝ := 4 * (m + 2) with hT
  set κ : ℝ := 1 / (4 * (m + 2) ^ 2 * (m + 4)) * Real.exp (-(T ^ 2 / (2 * (m + 2)))) with hκ
  have hκ0 : 0 < κ := by positivity
  refine ⟨min κ (1 / (4 * (m + 2))), lt_min hκ0 (by positivity), fun K N hK hKN v u hu => ?_⟩
  set c := min κ (1 / (4 * ((m : ℝ) + 2))) with hc
  have hc0 : 0 < c := lt_min hκ0 (by positivity)
  set t := ‖u‖ with ht
  have ht0 : 0 ≤ t := norm_nonneg _
  have key : ‖phiC v‖ ≤ Real.exp (t ^ 2 / (2 * (m + 2)) - c * min (t ^ 4) (t ^ 2)) := by
    by_cases hcase : t ≤ T
    · refine (phiC_le v u hu).trans ?_
      rw [← ht]
      have h1 : c * min (t ^ 4) (t ^ 2) ≤ κ * t ^ 4 :=
        mul_le_mul (min_le_left _ _) (min_le_left _ _) (le_min (by positivity) (by positivity)) hκ0.le
      refine le_trans ?_ (Real.exp_le_exp.2 (sub_le_sub_left h1 _))
      rw [sub_eq_add_neg _ (κ * t ^ 4), Real.exp_add]
      have h2 := Real.add_one_le_exp (-(κ * t ^ 4))
      refine le_trans ?_ (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)
      have h3 : Real.exp (t ^ 2 / (2 * (m + 2))) * Real.exp (-(T ^ 2 / (2 * (m + 2)))) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have : t ^ 2 / (2 * ((m : ℝ) + 2)) ≤ T ^ 2 / (2 * (m + 2)) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ ht0 hcase 2) (by positivity)
        linarith
      have h4 : 0 ≤ t ^ 4 / (4 * ((m : ℝ) + 2) ^ 2 * (m + 4)) := by positivity
      have h5 := mul_le_mul_of_nonneg_left h3 h4
      have h6 : Real.exp (t ^ 2 / (2 * (m + 2))) * (-(κ * t ^ 4) + 1) =
          Real.exp (t ^ 2 / (2 * (m + 2))) - t ^ 4 / (4 * ((m : ℝ) + 2) ^ 2 * (m + 4)) *
            (Real.exp (t ^ 2 / (2 * (m + 2))) * Real.exp (-(T ^ 2 / (2 * (m + 2))))) := by
        rw [hκ]; ring
      rw [h6]; linarith
    · push Not at hcase
      refine (phiC_le_exp v u hu).trans (Real.exp_le_exp.2 ?_)
      rw [← ht]
      have h1 : c * min (t ^ 4) (t ^ 2) ≤ 1 / (4 * (m + 2)) * t ^ 2 :=
        mul_le_mul (min_le_right _ _) (min_le_right _ _) (le_min (by positivity) (by positivity)) (by positivity)
      have h2 : t ≤ t ^ 2 / (4 * (m + 2)) := by
        rw [le_div_iff₀ (by positivity), pow_two]
        exact mul_le_mul_of_nonneg_left hcase.le ht0
      have h3 : t ^ 2 / (2 * ((m : ℝ) + 2)) = t ^ 2 / (4 * (m + 2)) + 1 / (4 * (m + 2)) * t ^ 2 := by
        field_simp; ring
      linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) key _).trans ?_
  rw [← Real.exp_nat_mul]
  refine Real.exp_le_exp.2 ?_
  push_cast
  have h1 : K * ((N : ℝ) ^ 2 * t ^ 2) - K ^ 2 ≤ (N : ℝ) ^ 4 * min (t ^ 4) (t ^ 2) := by
    rw [mul_min_of_nonneg _ _ (by positivity)]
    refine le_min ?_ ?_
    · nlinarith [sq_nonneg (K - (N : ℝ) ^ 2 * t ^ 2), sq_nonneg ((N : ℝ) ^ 2 * t ^ 2), sq_nonneg K]
    · have h2 := mul_le_mul_of_nonneg_right hKN (by positivity : 0 ≤ (N : ℝ) ^ 2 * t ^ 2)
      nlinarith [sq_nonneg K]
  have h2 := mul_le_mul_of_nonneg_left h1 hc0.le
  have h3 : (N : ℝ) ^ 4 * (t ^ 2 / (2 * (m + 2)) - c * min (t ^ 4) (t ^ 2)) =
      (N : ℝ) ^ 4 * t ^ 2 / (2 * (m + 2)) - c * ((N : ℝ) ^ 4 * min (t ^ 4) (t ^ 2)) := by ring
  rw [h3]; linarith

/-- Uniform domination of the block transform. -/
theorem gN_bound {r : ℝ} (hr : 0 < r) (β : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (C : ℝ) (N₀ : ℕ), 0 ≤ C ∧ ∀ N, N₀ ≤ N → ∀ (η : EuclideanSpace ℝ (Fin (m + 2)))
      (w : Fin (m + 2) → ℂ), ‖gN r β N η w‖ ≤ C * Real.exp (-‖η‖ ^ 2 + δ * ∑ j, (w j).re ^ 2) := by
  have hD : (0 : ℝ) < m + 2 := by positivity
  obtain ⟨c, hc, hpow⟩ := phiC_pow_bound m
  set K : ℝ := 2 / (c * r ^ 2) * (1 + |β| + 1 / (2 * δ)) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKc : c * K * r ^ 2 / 2 = 1 + |β| + 1 / (2 * δ) := by rw [hK]; field_simp
  have hN2 : Tendsto (fun N : ℕ => (N : ℝ) ^ 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N : ℕ => (m + 2) / (2 * r ^ 2) * ((N : ℝ) ^ 2)⁻¹ +
      c * K * (m + 2) ^ 2 / r ^ 2 * (((N : ℝ) ^ 2)⁻¹) ^ 2) atTop (𝓝 0) := by
    have h0 := tendsto_inv_atTop_zero.comp hN2
    have := (h0.const_mul (((m : ℝ) + 2) / (2 * r ^ 2))).add ((h0.pow 2).const_mul (c * K * (m + 2) ^ 2 / r ^ 2))
    simpa [Function.comp] using this
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1 ((hN2.eventually_ge_atTop K).and
    ((hlim.eventually_le_const (half_pos hδ)).and (eventually_gt_atTop 0)))
  refine ⟨Real.exp (c * K ^ 2), N₀, (Real.exp_pos _).le, fun N hN η w => ?_⟩
  obtain ⟨hKN, hsmall, hNpos⟩ := hN₀ N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  set ω : EuclideanSpace ℝ (Fin (m + 2)) := WithLp.toLp 2 fun j => (w j).re with hω
  have hω2 : ∑ j, (w j).re ^ 2 = ‖ω‖ ^ 2 := by rw [EuclideanSpace.real_norm_sq_eq]
  set u : EuclideanSpace ℝ (Fin (m + 2)) := (r / N : ℝ) • η + ((m + 2) / (r * N ^ 3) : ℝ) • ω with hu
  have hp := hpow K N hK0 hKN (fun j => ((r / N * η j : ℝ) : ℂ) + (((m + 2) / (r * N ^ 3) : ℝ) : ℂ) * w j) u
    (fun j => by
      rw [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul]; simp [hu, hω])
  rw [gN, norm_pow, norm_mul, mul_pow, Complex.norm_exp, Complex.ofReal_re, ← Real.exp_nat_mul, hω2]
  refine (mul_le_mul_of_nonneg_right hp (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, ← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  push_cast
  set I : ℝ := inner ℝ η ω with hI
  have hnu : (N : ℝ) ^ 2 * ‖u‖ ^ 2 = r ^ 2 * ‖η‖ ^ 2 + 2 * (m + 2) / N ^ 2 * I +
      (m + 2) ^ 2 / (r ^ 2 * N ^ 4) * ‖ω‖ ^ 2 := by
    rw [hu, norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    simp only [conj_trivial]; rw [← hI]; field_simp
  have hnu0 : r ^ 2 * ‖η‖ ^ 2 / 2 - (m + 2) ^ 2 / (r ^ 2 * N ^ 4) * ‖ω‖ ^ 2 ≤ (N : ℝ) ^ 2 * ‖u‖ ^ 2 := by
    have h1 : 0 ≤ ‖r • η + (2 * (m + 2) / (r * N ^ 2) : ℝ) • ω‖ ^ 2 := by positivity
    rw [norm_add_sq_real, norm_smul, norm_smul, inner_smul_left, inner_smul_right,
      Real.norm_of_nonneg hr.le, Real.norm_of_nonneg (by positivity)] at h1
    simp only [conj_trivial] at h1
    have h2 : (r * ‖η‖) ^ 2 + 2 * (r * (2 * (m + 2) / (r * N ^ 2) * I)) +
        (2 * (m + 2) / (r * N ^ 2) * ‖ω‖) ^ 2 = r ^ 2 * ‖η‖ ^ 2 + 2 * (2 * (m + 2) / N ^ 2 * I) +
        4 * ((m + 2) ^ 2 / (r ^ 2 * N ^ 4) * ‖ω‖ ^ 2) := by field_simp; ring
    rw [h2] at h1
    rw [hnu]; linarith
  have hyoung : I ≤ ‖η‖ ^ 2 / (2 * δ) + δ * ‖ω‖ ^ 2 / 2 := by
    refine (real_inner_le_norm _ _).trans ?_
    have h1 : 0 ≤ (‖η‖ - δ * ‖ω‖) ^ 2 / (2 * δ) := by positivity
    have h2 : (‖η‖ - δ * ‖ω‖) ^ 2 / (2 * δ) = ‖η‖ ^ 2 / (2 * δ) + δ * ‖ω‖ ^ 2 / 2 - ‖η‖ * ‖ω‖ := by
      field_simp; ring
    linarith
  have e1 : (N : ℝ) ^ 4 * ‖u‖ ^ 2 / (2 * (m + 2)) +
      (N : ℝ) ^ 4 * -(r ^ 2 * ‖η‖ ^ 2 / (2 * (m + 2) * N ^ 2) + β * ‖η‖ ^ 2 / N ^ 4) =
      I + (m + 2) / (2 * r ^ 2) * ((N : ℝ) ^ 2)⁻¹ * ‖ω‖ ^ 2 - β * ‖η‖ ^ 2 := by
    have : (N : ℝ) ^ 4 * ‖u‖ ^ 2 = N ^ 2 * (r ^ 2 * ‖η‖ ^ 2 + 2 * (m + 2) / N ^ 2 * I +
      (m + 2) ^ 2 / (r ^ 2 * N ^ 4) * ‖ω‖ ^ 2) := by rw [← hnu]; ring
    rw [this]; field_simp; ring
  have h1 := mul_le_mul_of_nonneg_left hnu0 (mul_nonneg hc.le hK0)
  have h2 := mul_le_mul_of_nonneg_right hsmall (sq_nonneg ‖ω‖)
  have h3 : -β * ‖η‖ ^ 2 ≤ |β| * ‖η‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (neg_le_abs β) (sq_nonneg _)
  have h4 : c * K * (r ^ 2 * ‖η‖ ^ 2 / 2 - (m + 2) ^ 2 / (r ^ 2 * N ^ 4) * ‖ω‖ ^ 2) =
      (1 + |β| + 1 / (2 * δ)) * ‖η‖ ^ 2 - c * K * (m + 2) ^ 2 / r ^ 2 * (((N : ℝ) ^ 2)⁻¹) ^ 2 * ‖ω‖ ^ 2 := by
    rw [← hKc]; field_simp
  have h5 : (1 + |β| + 1 / (2 * δ)) * ‖η‖ ^ 2 = ‖η‖ ^ 2 + |β| * ‖η‖ ^ 2 + ‖η‖ ^ 2 / (2 * δ) := by ring
  rw [h4, h5] at h1
  have e2 : (N : ℝ) ^ 4 * ‖u‖ ^ 2 / (2 * (m + 2)) - c * (K * ((N : ℝ) ^ 2 * ‖u‖ ^ 2) - K ^ 2) +
      (N : ℝ) ^ 4 * -(r ^ 2 * ‖η‖ ^ 2 / (2 * (m + 2) * N ^ 2) + β * ‖η‖ ^ 2 / N ^ 4) =
      ((N : ℝ) ^ 4 * ‖u‖ ^ 2 / (2 * (m + 2)) +
      (N : ℝ) ^ 4 * -(r ^ 2 * ‖η‖ ^ 2 / (2 * (m + 2) * N ^ 2) + β * ‖η‖ ^ 2 / N ^ 4)) -
      c * K * ((N : ℝ) ^ 2 * ‖u‖ ^ 2) + c * K ^ 2 := by ring
  rw [e2, e1]
  rw [add_mul] at h2
  linarith

end LeeYang
