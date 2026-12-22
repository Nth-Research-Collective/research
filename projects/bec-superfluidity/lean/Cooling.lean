import TorusFlow
import Mathlib.Analysis.Matrix.Spectrum

/-! Existence of the cooling limits at fixed volume, and the bound for the cooled values. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator BigOperators Topology
open Matrix Challenge Filter

namespace Bec.Cooling

open TraceDerivatives Kernel Pairing Gibbs Flow

/-! ### The scalar limit -/

/-- The divided difference of the exponential. -/
def dd (x y : ℝ) : ℝ := if x = y then Real.exp x else (Real.exp x - Real.exp y) / (x - y)

/-- A spectral quotient converges when it is nonnegative and its off-diagonal weights are
nonpositive. The terms that grow with `β` must cancel. -/
theorem quotient_tendsto {ι : Type*} [Fintype ι] [Nonempty ι] (E p : ι → ℝ) (c : ι → ι → ℝ)
    (hc : ∀ i j, c i j ≤ 0) (f : ℝ → ℝ)
    (hf : ∀ β, 0 < β → f β = (∑ i, Real.exp (-β * E i) * p i +
      ∑ i, ∑ j, c i j * (β * dd (-β * E i) (-β * E j))) / ∑ i, Real.exp (-β * E i))
    (hpos : ∀ β, 0 < β → 0 ≤ f β) : ∃ s, Tendsto f atTop (𝓝 s) := by
  classical
  obtain ⟨m, hm⟩ := Finite.exists_min E
  -- decay of the scaled weights
  have ha (i : ι) : Tendsto (fun β => Real.exp (-β * (E i - E m))) atTop
      (𝓝 (if E i = E m then 1 else 0)) := by
    split_ifs with h
    · simp [h]
    · have hΔ : 0 < E i - E m := sub_pos.mpr (lt_of_le_of_ne (hm i) (Ne.symm h))
      have h₁ : Tendsto (fun β : ℝ => -(β * (E i - E m))) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_mul_const hΔ)
      refine (Real.tendsto_exp_atBot.comp h₁).congr fun β => ?_
      simp [Function.comp]
  have hlin {Δ : ℝ} (hΔ : 0 < Δ) : Tendsto (fun β : ℝ => β * Real.exp (-β * Δ)) atTop (𝓝 0) := by
    have h₁ := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have h₂ : Tendsto (fun β : ℝ => β * Δ) atTop atTop := tendsto_id.atTop_mul_const hΔ
    have h₃ := (h₁.comp h₂).const_mul Δ⁻¹
    rw [mul_zero] at h₃
    refine h₃.congr fun β => ?_
    simp only [Function.comp, pow_one, neg_mul]
    field_simp
  let g : ι → ι → ℝ := fun i j => if E i = E m ∧ E j = E m then 1 else 0
  -- the scaled kernel is its growing part plus a convergent part
  have hb (i j : ι) : ∃ l, Tendsto (fun β => Real.exp (β * E m) *
      (β * dd (-β * E i) (-β * E j)) - g i j * β) atTop (𝓝 l) := by
    by_cases hij : E i = E j
    · have e (β : ℝ) : Real.exp (β * E m) * (β * dd (-β * E i) (-β * E j)) =
          β * Real.exp (-β * (E i - E m)) := by
        rw [dd, if_pos (by rw [hij]), mul_left_comm, ← Real.exp_add]
        congr 2
        ring
      by_cases him : E i = E m
      · refine ⟨0, tendsto_const_nhds.congr fun β => ?_⟩
        rw [e, him]
        simp [g, him, ← hij]
      · refine ⟨0, (hlin (sub_pos.mpr (lt_of_le_of_ne (hm i) (Ne.symm him)))).congr fun β => ?_⟩
        rw [e]
        simp [g, him]
    · have hg : g i j = 0 := if_neg fun h => hij (h.1.trans h.2.symm)
      refine ⟨_, (((ha i).sub (ha j)).div_const (E j - E i)).congr' ?_⟩
      filter_upwards [eventually_gt_atTop 0] with β hβ
      have h₁ : -β * E i ≠ -β * E j := fun h => hij (mul_left_cancel₀ (neg_ne_zero.mpr hβ.ne') h)
      have h₂ : E j - E i ≠ 0 := sub_ne_zero.mpr (Ne.symm hij)
      have h₃ : -β * E i - -β * E j = β * (E j - E i) := by ring
      have e₁ (k : ι) : Real.exp (-β * (E k - E m)) = Real.exp (β * E m) * Real.exp (-β * E k) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hg, zero_mul, sub_zero, dd, if_neg h₁, h₃, e₁, e₁]
      field_simp
  choose l hl using hb
  let γ := ∑ i, ∑ j, c i j * g i j
  let N : ℝ → ℝ := fun β => ∑ i, Real.exp (-β * (E i - E m)) * p i + ∑ i, ∑ j, c i j *
    (Real.exp (β * E m) * (β * dd (-β * E i) (-β * E j)) - g i j * β)
  let D : ℝ → ℝ := fun β => ∑ i, Real.exp (-β * (E i - E m))
  have hN : ∃ N₀, Tendsto N atTop (𝓝 N₀) :=
    ⟨_, (tendsto_finset_sum _ fun i _ => (ha i).mul_const (p i)).add
      (tendsto_finset_sum _ fun i _ => tendsto_finset_sum _ fun j _ => (hl i j).const_mul (c i j))⟩
  obtain ⟨N₀, hN⟩ := hN
  have hD : Tendsto D atTop (𝓝 (∑ i, if E i = E m then 1 else 0)) :=
    tendsto_finset_sum _ fun i _ => ha i
  have hD₀ : (0 : ℝ) < ∑ i, if E i = E m then 1 else 0 := by
    refine Finset.sum_pos' (fun i _ => by split_ifs <;> norm_num) ⟨m, Finset.mem_univ m, ?_⟩
    simp
  have hDpos (β : ℝ) : 0 < D β := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have hfe (β : ℝ) (hβ : 0 < β) : f β = (N β + γ * β) / D β := by
    have hz : Real.exp (β * E m) ≠ 0 := (Real.exp_pos _).ne'
    have e₁ (k : ι) : Real.exp (-β * (E k - E m)) = Real.exp (β * E m) * Real.exp (-β * E k) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hDe : D β = Real.exp (β * E m) * ∑ i, Real.exp (-β * E i) := by
      simp only [D, e₁, Finset.mul_sum]
    have hNe : N β + γ * β = Real.exp (β * E m) * (∑ i, Real.exp (-β * E i) * p i +
        ∑ i, ∑ j, c i j * (β * dd (-β * E i) (-β * E j))) := by
      simp only [N, γ, e₁, Finset.mul_sum, Finset.sum_mul, mul_add]
      rw [add_assoc, ← Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
    rw [hf β hβ, hDe, hNe, mul_div_mul_left _ _ hz]
  have hγ : γ ≤ 0 := Finset.sum_nonpos fun i _ => Finset.sum_nonpos fun j _ =>
    mul_nonpos_of_nonpos_of_nonneg (hc i j) (by simp only [g]; split_ifs <;> norm_num)
  have hγ₀ : γ = 0 := by
    by_contra hne
    have hneg : γ < 0 := lt_of_le_of_ne hγ hne
    have h₁ : Tendsto (fun β : ℝ => N β + γ * β) atTop atBot :=
      hN.add_atBot (tendsto_id.const_mul_atTop_of_neg hneg)
    obtain ⟨β, hβ₁, hβ₂⟩ := ((h₁.eventually (eventually_lt_atBot 0)).and
      (eventually_gt_atTop 0)).exists
    have h₂ := hpos β hβ₂
    rw [hfe β hβ₂] at h₂
    exact absurd h₂ (not_le.mpr (div_neg_of_neg_of_pos hβ₁ (hDpos β)))
  refine ⟨N₀ / ∑ i, if E i = E m then 1 else 0, (hN.div hD hD₀.ne').congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with β hβ
  rw [hfe β hβ, hγ₀, zero_mul, add_zero]
  rfl

/-! ### The spectral form of traces and pairings -/

section Spectral

variable {n : Type*} [Fintype n] [DecidableEq n]

theorem exp_real_diagonal (x : n → ℝ) :
    NormedSpace.exp (Matrix.diagonal fun i => (x i : ℂ)) =
      Matrix.diagonal fun i => ((Real.exp (x i) : ℝ) : ℂ) := by
  rw [Matrix.exp_diagonal]
  congr 1
  funext i
  rw [Pi.coe_exp, ← Complex.exp_eq_exp_ℂ, Complex.ofReal_exp]

theorem dd_eq (x y : ℝ) :
    ∫ t : ℝ in (0 : ℝ)..1, Real.exp (t * x) * Real.exp ((1 - t) * y) = dd x y := by
  have h := scalar_kernel x y
  unfold kernel at h
  simp only [mul_one, smul_eq_mul, ← Real.exp_eq_exp_ℝ] at h
  exact h

theorem pair_diagonal (x : n → ℝ) (Y W : Matrix n n ℂ) :
    pair (Matrix.diagonal fun i => (x i : ℂ)) Y W =
      ∑ i, ∑ j, Y i j * W j i * ((dd (x i) (x j) : ℝ) : ℂ) := by
  unfold pair
  rw [trace_kernel]
  have hs (t : ℝ) : t • Matrix.diagonal (fun i => (x i : ℂ)) =
      Matrix.diagonal fun i => ((t * x i : ℝ) : ℂ) := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]
  have he (t : ℝ) : trace (NormedSpace.exp (t • Matrix.diagonal fun i => (x i : ℂ)) * Y *
      NormedSpace.exp ((1 - t) • Matrix.diagonal fun i => (x i : ℂ)) * W) =
      ∑ i, ∑ j, Y i j * W j i * ((Real.exp (t * x i) * Real.exp ((1 - t) * x j) : ℝ) : ℂ) := by
    rw [hs, hs, exp_real_diagonal, exp_real_diagonal]
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    push_cast
    ring
  simp only [he]
  have hcont (i j : n) : Continuous fun t : ℝ =>
      Y i j * W j i * ((Real.exp (t * x i) * Real.exp ((1 - t) * x j) : ℝ) : ℂ) := by fun_prop
  rw [intervalIntegral.integral_finset_sum fun i _ =>
    (continuous_finset_sum _ fun j _ => hcont i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finset_sum fun j _ => (hcont i j).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal, dd_eq]

/-- Change to an eigenbasis. -/
def eig {H : Matrix n n ℂ} (hH : H.IsHermitian) : Matrix n n ℂ →ₐ[ℂ] Matrix n n ℂ :=
  (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star hH.eigenvectorUnitary)).toAlgEquiv.toAlgHom

variable {H : Matrix n n ℂ} (hH : H.IsHermitian)

theorem eig_apply (T : Matrix n n ℂ) : eig hH T =
    Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star hH.eigenvectorUnitary) T := rfl

theorem eig_self : eig hH H = Matrix.diagonal fun i => (hH.eigenvalues i : ℂ) :=
  hH.conjStarAlgAut_star_eigenvectorUnitary

theorem eig_star (T : Matrix n n ℂ) : eig hH Tᴴ = (eig hH T)ᴴ :=
  map_star (Unitary.conjStarAlgAut ℂ (Matrix n n ℂ) (star hH.eigenvectorUnitary)) T

theorem eig_trace (T : Matrix n n ℂ) : trace (eig hH T) = trace T := by
  rw [eig_apply, Unitary.conjStarAlgAut_star_apply, Matrix.trace_mul_comm, ← mul_assoc]
  have h : (hH.eigenvectorUnitary : Matrix n n ℂ) * star (hH.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
    Unitary.coe_mul_star_self _
  rw [h, one_mul]

theorem eig_exp (T : Matrix n n ℂ) : eig hH (NormedSpace.exp T) = NormedSpace.exp (eig hH T) :=
  NormedSpace.map_exp (eig hH).toRingHom (eig hH).toLinearMap.continuous_of_finiteDimensional T

theorem eig_scaled (β : ℝ) : eig hH ((-β : ℂ) • H) =
    Matrix.diagonal fun i => ((-β * hH.eigenvalues i : ℝ) : ℂ) := by
  rw [map_smul, eig_self]
  ext i j
  by_cases h : i = j <;> simp [Matrix.diagonal_apply, h]

theorem trace_spectral (β : ℝ) (T : Matrix n n ℂ) :
    (trace (NormedSpace.exp ((-β : ℂ) • H) * T)).re =
      ∑ i, Real.exp (-β * hH.eigenvalues i) * (eig hH T i i).re := by
  rw [← eig_trace hH, map_mul, eig_exp, eig_scaled, exp_real_diagonal]
  unfold Matrix.trace
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_ofReal_mul]

theorem pair_spectral (β : ℝ) (Y : Matrix n n ℂ) :
    (pair ((-β : ℂ) • H) Y Y).re = ∑ i, ∑ j, (eig hH Y i j * eig hH Y j i).re *
      dd (-β * hH.eigenvalues i) (-β * hH.eigenvalues j) := by
  have h : pair ((-β : ℂ) • H) Y Y = pair (eig hH ((-β : ℂ) • H)) (eig hH Y) (eig hH Y) := by
    unfold pair
    have hk := map_kernel ((eig hH).restrictScalars ℝ) ((-β : ℂ) • H) Y
    change eig hH _ = kernel (eig hH _) (eig hH _) (eig hH _) at hk
    rw [← hk, ← map_mul, eig_trace]
  rw [h, eig_scaled, pair_diagonal]
  simp only [Complex.re_sum, Complex.re_mul_ofReal]

theorem anti_entry {Y : Matrix n n ℂ} (hY : Yᴴ = -Y) (i j : n) :
    (eig hH Y i j * eig hH Y j i).re ≤ 0 := by
  have h : (eig hH Y)ᴴ = -eig hH Y := by rw [← eig_star, hY, map_neg]
  have h₁ : eig hH Y j i = -star (eig hH Y i j) := by
    have := congrFun (congrFun h j) i
    rw [Matrix.conjTranspose_apply, Matrix.neg_apply] at this
    rw [this, neg_neg]
  rw [h₁, mul_neg, Complex.neg_re]
  have : (eig hH Y i j * star (eig hH Y i j)).re = Complex.normSq (eig hH Y i j) := by
    change (_ * (starRingEnd ℂ) _).re = _
    rw [Complex.mul_conj, Complex.ofReal_re]
  rw [this]
  exact neg_nonpos.mpr (Complex.normSq_nonneg _)

end Spectral

/-! ### Limits of correlations and curvature -/

section Limits

variable {X : Type} [Fintype X] [DecidableEq X] {w : X → X → ℝ} (v : X → ℝ) {a : X → X → ℝ}

/-- The untwisted Hamiltonian is self-adjoint. -/
theorem hamiltonian_isHermitian (hs : ∀ x y, w x y = w y x) :
    (hamiltonian w v (fun _ _ => 0) 0).IsHermitian := by
  have h := gen_isHermitian w v (-1) hs
  unfold gen at h
  simpa using h

theorem Z_spectral (hs : ∀ x y, w x y = w y x) (β : ℝ) :
    Z w v β = ∑ i, Real.exp (-β * (hamiltonian_isHermitian v hs).eigenvalues i) := by
  have h := trace_spectral (hamiltonian_isHermitian v hs) β 1
  rw [mul_one] at h
  unfold Z gen
  rw [h]
  simp

theorem corr_tendsto (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (x y : X) :
    ∃ l, Tendsto (fun β => corr w v β x y) atTop (𝓝 l) := by
  refine quotient_tendsto (hamiltonian_isHermitian v hs).eigenvalues
    (fun i => (eig (hamiltonian_isHermitian v hs) (hop x y) i i).re) (fun _ _ => 0)
    (fun _ _ => le_rfl) _ (fun β hβ => ?_) fun β hβ => corr_nonneg v hβ.le hw x y
  have hZ := trace_exp_eq v hβ.le hw
  have h : corr w v β x y = (F (gen w v β) x y / trace (NormedSpace.exp (gen w v β))).re := rfl
  rw [h, hZ.1, Complex.div_ofReal_re, Z_spectral v hs]
  simp only [zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  exact trace_spectral (hamiltonian_isHermitian v hs) β (hop x y)

theorem J₁_star (hs : ∀ x y, w x y = w y x) (ha : IsAntisymm a) : (J₁ w a)ᴴ = -J₁ w a := by
  have h₁ : (J₁ w a)ᴴ = (J₁ w a)ᵀ := by
    unfold J₁
    rw [hops_star, hops_transpose]
  rw [h₁, J₁_transpose hs ha]

theorem curvature_tendsto (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    (hd : ∀ x, w x x = 0) (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y)
    (ha : IsAntisymm a) : ∃ l, Tendsto (fun β => curvature w v a β) atTop (𝓝 l) := by
  refine quotient_tendsto (hamiltonian_isHermitian v hs).eigenvalues
    (fun i => (eig (hamiltonian_isHermitian v hs) (J₂ w a) i i).re)
    (fun i j => (eig (hamiltonian_isHermitian v hs) (J₁ w a) i j *
      eig (hamiltonian_isHermitian v hs) (J₁ w a) j i).re)
    (fun i j => anti_entry _ (J₁_star hs ha) i j) _ (fun β hβ => ?_)
    fun β hβ => curvature_nonneg v hβ hw hs hd hc ha
  rw [curvature_eq v hβ hw hs ha, Z_spectral v hs, Complex.add_re, Complex.re_ofReal_mul]
  congr 2
  · exact trace_spectral (hamiltonian_isHermitian v hs) β (J₂ w a)
  · have h := pair_spectral (hamiltonian_isHermitian v hs) β (J₁ w a)
    unfold gen
    rw [h, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring

end Limits

end Bec.Cooling

#print axioms Bec.Cooling.quotient_tendsto
#print axioms Bec.Cooling.corr_tendsto
#print axioms Bec.Cooling.curvature_tendsto
