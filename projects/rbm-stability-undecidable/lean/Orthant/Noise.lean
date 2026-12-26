import Orthant.Challenge
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Brownian motion stays below `(ϱ + t)^{3/4}` with probability at least `1/2`, if `ϱ` is large -/

namespace Orthant
open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal ENNReal

variable {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}

/-- What is used about one coordinate of the noise: independent centered increments with variance `v (t - s)`. -/
structure Bm1 (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (v : ℝ) (M : ℝ≥0 → Ω → ℝ) : Prop where
  zero : ∀ᵐ ω ∂P, M 0 ω = 0
  adapted : ∀ t, Measurable[ℱ t] (M t)
  indep : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => M t ω - M s ω) inferInstance) (ℱ s) P
  law : ∀ s t : ℝ≥0, s ≤ t → P.map (fun ω => M t ω - M s ω) = gaussianReal 0 (Real.toNNReal ((t - s) * v))

theorem IsBM.coord {d : ℕ} {Γ : Matrix (Fin d) (Fin d) ℝ} {B : ℝ≥0 → Ω → Fin d → ℝ} (h : IsBM P ℱ Γ B) (i : Fin d) :
    Bm1 P ℱ (Γ i i) (fun t ω => B t ω i) := by
  refine ⟨h.zero.mono fun ω hω => by rw [hω]; rfl, fun t => (measurable_pi_apply i).comp (h.adapted t), fun s t hst => ?_, fun s t hst => ?_⟩
  · refine indep_of_indep_of_le_left (h.indep s t hst) ?_
    have : (fun ω => B t ω i - B s ω i) = (fun x : Fin d → ℝ => x i) ∘ fun ω => B t ω - B s ω := rfl
    rw [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply i).comap_le
  · have := h.law s t hst (Pi.single i 1)
    simpa [Pi.single_apply, Finset.sum_ite_eq'] using this

namespace Bm1
variable {v : ℝ} {M : ℝ≥0 → Ω → ℝ} (h : Bm1 P ℱ v M)
include h

theorem meas (t : ℝ≥0) : Measurable (M t) := (h.adapted t).mono (ℱ.le t) le_rfl

theorem incr (s t : ℝ≥0) (hst : s ≤ t) : MemLp (fun ω => M t ω - M s ω) 2 P ∧ ∫ ω, (M t ω - M s ω) ∂P = 0 ∧
    ∫ ω, (M t ω - M s ω) ^ 2 ∂P = Real.toNNReal ((t - s) * v) := by
  have m : Measurable (fun ω => M t ω - M s ω) := (h.meas t).sub (h.meas s)
  have L := h.law s t hst
  have h2 : MemLp (id : ℝ → ℝ) 2 (P.map (fun ω => M t ω - M s ω)) := by rw [L]; exact memLp_id_gaussianReal 2
  have h3 : ∫ ω, (M t ω - M s ω) ∂P = 0 := by
    have := integral_map (μ := P) m.aemeasurable (f := id) measurable_id.aestronglyMeasurable
    rw [L] at this; simp only [id] at this; rw [← this, integral_id_gaussianReal]
  refine ⟨(memLp_map_measure_iff measurable_id.aestronglyMeasurable m.aemeasurable).1 h2, h3, ?_⟩
  have e1 := integral_map (μ := P) m.aemeasurable (f := fun x : ℝ => x ^ 2) (by fun_prop)
  have e2 := variance_id_gaussianReal (μ := 0) (v := Real.toNNReal ((t - s) * v))
  rw [variance_eq_integral measurable_id.aemeasurable] at e2
  simp only [id, integral_id_gaussianReal, sub_zero] at e2
  rw [← e1, L, e2]

theorem mart : Martingale M ℱ P := by
  have int : ∀ t, Integrable (M t) P := fun t => by
    have h1 := ((h.incr 0 t zero_le).1.integrable one_le_two)
    refine h1.congr (h.zero.mono fun ω hω => ?_)
    simp only [hω, sub_zero]
  refine ⟨fun t => (h.adapted t).stronglyMeasurable, fun s t hst => ?_⟩
  have m : Measurable (fun ω => M t ω - M s ω) := (h.meas t).sub (h.meas s)
  have h1 := condExp_indep_eq (μ := P) (m₁ := MeasurableSpace.comap (fun ω => M t ω - M s ω) inferInstance) (m₂ := ℱ s)
    m.comap_le (ℱ.le s) (f := fun ω => M t ω - M s ω) (comap_measurable _).stronglyMeasurable (h.indep s t hst)
  have h2 := condExp_sub (int t) (int s) (ℱ s)
  have h3 := condExp_of_stronglyMeasurable (ℱ.le s) (h.adapted s).stronglyMeasurable (int s)
  have h4 := (h.incr s t hst).2.1
  filter_upwards [h1, h2] with ω k1 k2
  rw [Pi.sub_apply, h3] at k2
  have : (P[M t - M s | ℱ s]) ω = 0 := by
    have : (M t - M s) = fun ω => M t ω - M s ω := rfl
    rw [this, k1, h4]
  linarith

/-- The mean of `|M_T|`, with a free scale `g`: `T = g²`. -/
theorem mean_abs (v0 : 0 ≤ v) {T : ℝ≥0} {g : ℝ} (g0 : 0 < g) (hT : (T : ℝ) = g ^ 2) : ∫ ω, |M T ω| ∂P ≤ g * (v + 1) / 2 := by
  obtain ⟨h1, -, h3⟩ := h.incr 0 T zero_le
  have ae : (fun ω => M T ω - M 0 ω) =ᵐ[P] M T := h.zero.mono fun ω hω => by simp only [hω, sub_zero]
  have L2 : MemLp (M T) 2 P := h1.ae_eq ae
  have i2 : ∫ ω, M T ω ^ 2 ∂P = g ^ 2 * v := by
    have : ∫ ω, M T ω ^ 2 ∂P = ∫ ω, (M T ω - M 0 ω) ^ 2 ∂P := integral_congr_ae (h.zero.mono fun ω hω => by simp only [hω, sub_zero])
    rw [this, h3, NNReal.coe_zero, sub_zero, hT, Real.coe_toNNReal _ (by positivity)]
  have I2 : Integrable (fun ω => M T ω ^ 2) P := L2.integrable_sq
  have le : ∀ ω, |M T ω| ≤ M T ω ^ 2 * (1 / (2 * g)) + g / 2 := fun ω => by
    have : 0 ≤ (|M T ω| - g) ^ 2 * (1 / (2 * g)) := by positivity
    have e : (|M T ω| - g) ^ 2 * (1 / (2 * g)) = M T ω ^ 2 * (1 / (2 * g)) + g / 2 - |M T ω| := by
      rw [← sq_abs (M T ω)]; field_simp; ring
    linarith
  calc ∫ ω, |M T ω| ∂P ≤ ∫ ω, (M T ω ^ 2 * (1 / (2 * g)) + g / 2) ∂P :=
        integral_mono (L2.integrable one_le_two).abs ((I2.mul_const _).add (integrable_const _)) le
    _ = g ^ 2 * v * (1 / (2 * g)) + g / 2 := by
        rw [integral_add (I2.mul_const _) (integrable_const _), integral_mul_const, i2]; simp
    _ = g * (v + 1) / 2 := by field_simp

/-- The points of the grid. -/
noncomputable def _root_.Orthant.grid (T : ℝ≥0) (n k : ℕ) : ℝ≥0 := k * (T / 2 ^ n)

/-- The event that `|M|` reaches `a` on the grid. -/
def _root_.Orthant.Ev' (M : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (a : ℝ≥0) (n : ℕ) : Set Ω := {ω | ∃ k ≤ 2 ^ n, (a : ℝ) ≤ |M (grid T n k) ω|}

theorem ev_meas (T a : ℝ≥0) (n : ℕ) : MeasurableSet (Ev' M T a n) := by
  have : Ev' M T a n = ⋃ k ∈ {k | k ≤ 2 ^ n}, {ω | (a : ℝ) ≤ |M (grid T n k) ω|} := by ext; simp [Ev']
  rw [this]
  exact MeasurableSet.biUnion (Set.to_countable _) fun k _ => measurableSet_le measurable_const (h.meas _).abs

/-- Doob's inequality on the grid. -/
theorem ev_le (v0 : 0 ≤ v) {T a : ℝ≥0} {g : ℝ} (g0 : 0 < g) (hT : (T : ℝ) = g ^ 2) (n : ℕ) :
    a * P (Ev' M T a n) ≤ ENNReal.ofReal (g * (v + 1) / 2) := by
  have mono : Monotone (grid T n) := fun i j hij => mul_le_mul_of_nonneg_right (by exact_mod_cast hij) zero_le
  let 𝒢 : Filtration ℕ mΩ := ⟨fun k => ℱ (grid T n k), fun i j hij => ℱ.mono (mono hij), fun k => ℱ.le _⟩
  have mt : Martingale (fun k => M (grid T n k)) 𝒢 P := ⟨fun k => h.mart.1 _, fun i j hij => h.mart.2 _ _ (mono hij)⟩
  have sub : Submartingale (fun k ω => |M (grid T n k) ω|) 𝒢 P := mt.submartingale.sup mt.neg.submartingale
  have := maximal_ineq sub (fun k ω => abs_nonneg _) (ε := a) (2 ^ n)
  have e : {ω | (a : ℝ) ≤ (range (2 ^ n + 1)).sup' nonempty_range_add_one fun k => |M (grid T n k) ω|} = Ev' M T a n := by
    ext ω; simp only [Set.mem_setOf_eq, Ev', le_sup'_iff, mem_range, Nat.lt_succ_iff]
  rw [e] at this
  refine this.trans (ENNReal.ofReal_le_ofReal ?_)
  have eT : grid T n (2 ^ n) = T := by unfold grid; push_cast; field_simp
  rw [eT]
  have I : Integrable (fun ω => |M T ω|) P := (h.mart.integrable T).abs
  exact (setIntegral_le_integral I (Eventually.of_forall fun ω => abs_nonneg _)).trans (h.mean_abs v0 g0 hT)

omit h [IsProbabilityMeasure P] in
theorem _root_.Orthant.ev_mono (T a : ℝ≥0) : Monotone (Ev' M T a) := monotone_nat_of_le_succ fun n ω ⟨k, hk, H⟩ =>
  ⟨2 * k, by rw [pow_succ]; omega, by
    have : grid T (n + 1) (2 * k) = grid T n k := by unfold grid; push_cast; rw [pow_succ]; field_simp
    rwa [this]⟩

theorem ev_iUnion (v0 : 0 ≤ v) {T a : ℝ≥0} {g : ℝ} (g0 : 0 < g) (hT : (T : ℝ) = g ^ 2) :
    a * P (⋃ n, Ev' M T a n) ≤ ENNReal.ofReal (g * (v + 1) / 2) := by
  rw [(ev_mono T a).measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le fun n => h.ev_le v0 g0 hT n

end Bm1

omit [mΩ : MeasurableSpace Ω] in
/-- Outside of these events, a continuous path stays below `a` on `[0, T]`. -/
theorem off_ev {M : ℝ≥0 → Ω → ℝ} {T a : ℝ≥0} {ω : Ω} (hc : Continuous fun t => M t ω) (h : ω ∉ ⋃ n, Ev' M T a n) {t : ℝ≥0}
    (ht : t ≤ T) : |M t ω| ≤ a := by
  rcases eq_or_ne T 0 with rfl | T0
  · obtain rfl := le_zero_iff.1 ht
    by_contra hcon
    exact h (Set.mem_iUnion.2 ⟨0, 0, by simp, by simpa [grid] using (not_le.1 hcon).le⟩)
  have Tp : 0 < T := pos_iff_ne_zero.2 T0
  let k : ℕ → ℕ := fun n => ⌊t / (T / 2 ^ n)⌋₊
  have q0 : ∀ n : ℕ, 0 < T / 2 ^ n := fun n => by positivity
  have lo : ∀ n, grid T n (k n) ≤ t := fun n => by
    unfold grid; rw [← le_div_iff₀ (q0 n)]; exact Nat.floor_le zero_le
  have hi : ∀ n, t ≤ grid T n (k n) + T / 2 ^ n := fun n => by
    have := (Nat.lt_floor_add_one (t / (T / 2 ^ n))).le
    rw [div_le_iff₀ (q0 n), add_mul, one_mul] at this; exact this
  have lim : Tendsto (fun n => grid T n (k n)) atTop (𝓝 t) := by
    have l0 : Tendsto (fun n : ℕ => (T : ℝ) / 2 ^ n) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).const_mul (T : ℝ)
      rw [mul_zero] at this; refine this.congr fun n => ?_
      rw [one_div, inv_pow, div_eq_mul_inv]
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => (t : ℝ) - T / 2 ^ n) (h := fun _ => (t : ℝ)) ?_ tendsto_const_nhds
      (fun n => ?_) fun n => NNReal.coe_le_coe.2 (lo n)
    · simpa using tendsto_const_nhds.sub l0
    · have := NNReal.coe_le_coe.2 (hi n); push_cast at this; change (t : ℝ) - T / 2 ^ n ≤ _; linarith
  refine le_of_tendsto ((hc.tendsto t).comp lim).abs (Eventually.of_forall fun n => ?_)
  by_contra hcon
  refine h (Set.mem_iUnion.2 ⟨n, k n, ?_, (not_le.1 hcon).le⟩)
  have h1 : grid T n (k n) ≤ T := (lo n).trans ht
  unfold grid at h1
  have h2 : (k n : ℝ≥0) ≤ 2 ^ n := by
    have : (k n : ℝ≥0) * (T / 2 ^ n) ≤ 2 ^ n * (T / 2 ^ n) := h1.trans (by rw [mul_div_cancel₀]; positivity)
    exact le_of_mul_le_mul_right this (q0 n)
  exact_mod_cast h2

/-- The bound for all times, for one coordinate. The scale is `ϱ = y⁴`. -/
theorem noise1 {v : ℝ} (v0 : 0 ≤ v) {y : ℝ} (y0 : 0 < y) {M : ℝ≥0 → Ω → ℝ} (h : Bm1 P ℱ v M) : ∃ F, MeasurableSet F ∧
    P F ≤ ENNReal.ofReal (4 * (v + 1) / y) ∧
    ∀ ω ∉ F, (Continuous fun t => M t ω) → ∀ t : ℝ≥0, |M t ω| ≤ (y ^ 4 + t) ^ (3 / 4 : ℝ) := by
  let G : ℕ → ℝ := fun j => 2 ^ j * y
  have G0 : ∀ j, 0 < G j := fun j => by positivity
  let T : ℕ → ℝ≥0 := fun j => ⟨(4 * G j ^ 2) ^ 2, by positivity⟩
  let a : ℕ → ℝ≥0 := fun j => ⟨G j ^ 3, by positivity⟩
  have a0 : ∀ j, (a j : ℝ≥0∞) ≠ 0 := fun j => by
    rw [Ne, ENNReal.coe_eq_zero, ← NNReal.coe_eq_zero]; exact (pow_pos (G0 j) 3).ne'
  refine ⟨⋃ j, ⋃ n, Ev' M (T j) (a j) n, MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun n => h.ev_meas _ _ _, ?_, fun ω hω hc t => ?_⟩
  · have b1 : ∀ j, P (⋃ n, Ev' M (T j) (a j) n) ≤ ENNReal.ofReal (2 * (v + 1) / y * (1 / 2) ^ j) := fun j => by
      have h1 := h.ev_iUnion v0 (T := T j) (a := a j) (g := 4 * G j ^ 2) (by have := G0 j; positivity) rfl
      rw [mul_comm, ← ENNReal.le_div_iff_mul_le (Or.inl (a0 j)) (Or.inl ENNReal.coe_ne_top)] at h1
      refine h1.trans (le_of_eq ?_)
      have : (a j : ℝ≥0∞) = ENNReal.ofReal (G j ^ 3) := by rw [ENNReal.ofReal]; congr 1; exact (Real.toNNReal_of_nonneg _).symm
      rw [this, ← ENNReal.ofReal_div_of_pos (pow_pos (G0 j) 3)]
      congr 1
      have := (G0 j).ne'
      have e : 2 * (v + 1) / y * (1 / 2) ^ j = 2 * (v + 1) / G j := by
        simp only [G]; rw [one_div, inv_pow]; field_simp
      rw [e]; field_simp; ring
    refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum b1).trans (le_of_eq ?_))
    have sm : Summable fun j : ℕ => 2 * (v + 1) / y * (1 / 2 : ℝ) ^ j := summable_geometric_two.mul_left _
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) sm, tsum_mul_left, tsum_geometric_two]
    congr 1; ring
  · have hω : ∀ j, ω ∉ ⋃ n, Ev' M (T j) (a j) n := fun j hj => hω (Set.mem_iUnion.2 ⟨j, hj⟩)
    have cmp : ∀ j, G j ^ 4 ≤ y ^ 4 + t → G j ^ 3 ≤ (y ^ 4 + t) ^ (3 / 4 : ℝ) := fun j hj => by
      calc G j ^ 3 = (G j ^ 4) ^ (3 / 4 : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (G0 j).le]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by have := G0 j; positivity) hj (by norm_num)
    have T4 : ∀ j, (T j : ℝ) = G (j + 1) ^ 4 := fun j => by change (4 * G j ^ 2) ^ 2 = _; simp only [G]; rw [pow_succ]; ring
    have ex : ∃ j, t ≤ T j := by
      obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((t : ℝ) / y ^ 4) (by norm_num : (1 : ℝ) < 16)
      refine ⟨j, NNReal.coe_le_coe.1 ?_⟩
      rw [T4]; rw [div_lt_iff₀ (by positivity)] at hj
      have e : G (j + 1) ^ 4 = 16 * (16 ^ j * y ^ 4) := by
        simp only [G]; rw [mul_pow, ← pow_mul, mul_comm (j + 1) 4, pow_mul, pow_succ]; norm_num; ring
      rw [e]; have : 0 < (16 : ℝ) ^ j * y ^ 4 := by positivity
      linarith
    classical
    refine (off_ev hc (hω (Nat.find ex)) (Nat.find_spec ex)).trans (cmp _ ?_)
    rcases Nat.eq_zero_or_pos (Nat.find ex) with h0 | h0
    · rw [h0]; simp only [G, pow_zero, one_mul]; have := t.2; linarith [NNReal.coe_nonneg t]
    · have := NNReal.coe_lt_coe.2 (not_le.1 (Nat.find_min ex (Nat.sub_lt h0 one_pos)))
      rw [T4, show Nat.find ex - 1 + 1 = Nat.find ex by omega] at this
      have : 0 < y ^ 4 := by positivity
      linarith

/-- The bound for all coordinates: there is one scale for all Brownian motions with covariance `Γ`. -/
theorem noise {d : ℕ} (Γ : Matrix (Fin d) (Fin d) ℝ) (hΓ : ∀ i, 0 ≤ Γ i i) : ∃ ϱ1 : ℝ, 0 < ϱ1 ∧ ∀ ϱ, ϱ1 ≤ ϱ →
    ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 ‹_›)
      (B : ℝ≥0 → Ω → Fin d → ℝ), IsBM P ℱ Γ B → ∃ E, MeasurableSet E ∧ 1 / 2 ≤ P E ∧
        ∀ ω ∈ E, (Continuous fun t => B t ω) → ∀ (t : ℝ≥0) i, |B t ω i| ≤ (ϱ + t) ^ (3 / 4 : ℝ) := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, 4 * (Γ i i + 1) := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ sum_nonneg fun i _ => by have := hΓ i; linarith
  refine ⟨(2 * S + 1) ^ 4, by positivity, fun ϱ hϱ Ω _ P _ ℱ B h => ?_⟩
  have ϱ0 : 0 < ϱ := lt_of_lt_of_le (by positivity) hϱ
  obtain ⟨y, hy⟩ : ∃ y, y = ϱ ^ (1 / 4 : ℝ) := ⟨_, rfl⟩
  have y0 : 0 < y := hy ▸ Real.rpow_pos_of_pos ϱ0 _
  have y4 : y ^ 4 = ϱ := by rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul ϱ0.le]; norm_num
  have yS : 2 * S + 1 ≤ y := le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) y0.le (by rw [y4]; exact hϱ)
  choose F hF1 hF2 hF3 using fun i => noise1 (hΓ i) y0 (h.coord i)
  have hm : MeasurableSet (⋃ i, F i) := MeasurableSet.iUnion hF1
  refine ⟨(⋃ i, F i)ᶜ, hm.compl, ?_, fun ω hω hc t i => ?_⟩
  · have b : P (⋃ i, F i) ≤ 1 / 2 := by
      refine (measure_iUnion_fintype_le _ _).trans ((sum_le_sum fun i _ => hF2 i).trans ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => by have := hΓ i; positivity, ← sum_div, ← hS]
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [div_le_iff₀ y0]; linarith
    rw [prob_compl_eq_one_sub hm]
    calc (1 / 2 : ℝ≥0∞) = 1 - 1 / 2 := by rw [one_div, ENNReal.one_sub_inv_two]
      _ ≤ 1 - P (⋃ i, F i) := tsub_le_tsub_left b _
  · have := hF3 i ω (fun hi => hω (Set.mem_iUnion.2 ⟨i, hi⟩)) ((continuous_apply i).comp hc) t
    rwa [y4] at this

end Orthant
