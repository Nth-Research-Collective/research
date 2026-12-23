import DefinitionChecks
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace FossHalfLoad

open MeasureTheory
open scoped ENNReal BigOperators

noncomputable section

section TwoServerFluidDelay

private lemma fluidInsert_zero_zero {u : ℝ} (hu : 0 ≤ u) :
    fluidInsert u [0, 0] = [0, u] := by
  simp only [fluidInsert, zero_add, List.insertionSort, List.foldr, List.orderedInsert]
  split_ifs with h
  · have hu0 : u = 0 := le_antisymm h hu
    subst hu0; rfl
  · rfl

private lemma fluidAdvance_one_zero (t u : ℝ) (ht : 0 < t) (hu : 0 ≤ u) :
    fluidAdvance 1 t [0, u] = [0, max 0 (u - t)] := by
  by_cases htu : t ≤ u
  · have hw : waterLevel 1 t [0, u] = t := by
      apply level_of_positive_fill 1 t [0, u] t (by linarith)
      simp only [fillWork, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sub_zero,
        add_zero, one_mul]
      rw [max_eq_right ht.le, max_eq_left (by linarith : t - u ≤ 0), add_zero]
    simp only [fluidAdvance, hw, List.map_cons, List.map_nil]
    rw [max_eq_right ht.le, max_self, sub_self, max_eq_left htu, max_eq_left htu,
      max_eq_right (by linarith : 0 ≤ u - t)]
  · push Not at htu
    have hw : waterLevel 1 t [0, u] = (u + t) / 2 := by
      apply level_of_positive_fill 1 t [0, u] ((u + t) / 2) (by linarith)
      simp only [fillWork, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, sub_zero,
        add_zero, one_mul]
      rw [max_eq_right (by linarith : 0 ≤ (u + t) / 2),
        max_eq_right (by linarith : 0 ≤ (u + t) / 2 - u)]
      ring
    simp only [fluidAdvance, hw, List.map_cons, List.map_nil]
    rw [max_eq_right (by linarith : 0 ≤ (u + t) / 2), max_eq_right (by linarith : (u + t) / 2 ≤ t),
      sub_self, max_eq_right (by linarith : u ≤ (u + t) / 2),
      max_eq_right (by linarith : (u + t) / 2 ≤ t), sub_self,
      max_eq_left (by linarith : u - t ≤ 0)]

private lemma fluidInsert_zero_w (v w : ℝ) :
    fluidInsert v [0, w] = [min v w, max v w] := by
  simp only [fluidInsert, zero_add, List.insertionSort, List.foldr, List.orderedInsert]
  split_ifs with h
  · rw [min_eq_left h, max_eq_right h]
  · have h' : w ≤ v := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h']

private lemma fillWork_two_symm (v w z : ℝ) :
    fillWork [min v w, max v w] z = max 0 (z - w) + max 0 (z - v) := by
  simp only [fillWork, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  by_cases h : v ≤ w
  · rw [min_eq_left h, max_eq_right h, add_comm]
  · have h' : w ≤ v := le_of_not_ge h
    rw [min_eq_right h', max_eq_left h']

private lemma fillWork_lt_iff_lt_waterLevel {b : ℝ} (hb : 0 < b) (v w z : ℝ) :
    z < max (min v w) (waterLevel 1 b [min v w, max v w]) ↔
      fillWork [min v w, max v w] z < b := by
  set y := waterLevel 1 b [min v w, max v w]
  have hy : fillWork [min v w, max v w] y = b := by
    simpa [one_mul] using fillWork_waterLevel 1 b [min v w, max v w] (by simp) (by linarith)
  have hmono : ∀ x₁ x₂ : ℝ, x₁ ≤ x₂ →
      fillWork [min v w, max v w] x₁ ≤ fillWork [min v w, max v w] x₂ := by
    intro x₁ x₂ hle
    simp only [fillWork_two_symm]
    exact add_le_add (max_le_max le_rfl (by linarith)) (max_le_max le_rfl (by linarith))
  have hstrict : ∀ x₁ x₂ : ℝ, min v w ≤ x₁ → x₁ < x₂ →
      fillWork [min v w, max v w] x₁ < fillWork [min v w, max v w] x₂ := by
    intro x₁ x₂ hmin hlt
    simp only [fillWork_two_symm]
    by_cases hvw : v ≤ w
    · have hvx : v ≤ x₁ := by rwa [min_eq_left hvw] at hmin
      have h1 : max 0 (x₁ - w) ≤ max 0 (x₂ - w) := max_le_max le_rfl (by linarith)
      have h2 : max 0 (x₁ - v) < max 0 (x₂ - v) := by
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      linarith
    · have hwx : w ≤ x₁ := by rwa [min_eq_right (le_of_not_ge hvw)] at hmin
      have h1 : max 0 (x₁ - w) < max 0 (x₂ - w) := by
        rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
      have h2 : max 0 (x₁ - v) ≤ max 0 (x₂ - v) := max_le_max le_rfl (by linarith)
      linarith
  have hmin_lt_y : min v w < y := by
    by_contra hge; push Not at hge
    have hz : fillWork [min v w, max v w] y = 0 := by
      simp only [fillWork_two_symm]
      have h1 : y ≤ w := hge.trans (min_le_right v w)
      have h2 : y ≤ v := hge.trans (min_le_left v w)
      rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
    linarith
  rw [max_eq_right hmin_lt_y.le]
  constructor
  · intro hzy
    by_cases hzm : min v w ≤ z
    · exact (hstrict z y hzm hzy).trans_eq hy
    · push Not at hzm
      have hz : fillWork [min v w, max v w] z = 0 := by
        simp only [fillWork_two_symm]
        have h1 : z ≤ w := hzm.le.trans (min_le_right v w)
        have h2 : z ≤ v := hzm.le.trans (min_le_left v w)
        rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]
      linarith
  · intro hlt
    by_contra hge; push Not at hge
    have := hmono y z hge
    linarith

/-- Exact region characterization for the two-server half-load fluid delay (`summation.tex` Section 6):
    under `admissibleMarks`, `1 < fluidDelay 2 1` holds iff `1 < u`, `1 < v`, `0 < b < a`,
    `a < u + v - 2`, and `a - u + 1 < b`. -/
theorem fluidDelay_two_one_gt_one_iff (a u b v : ℝ)
    (hba : b < a) (hb : 0 < b) (hu : 0 < u) (_hv : 0 < v) :
    1 < fluidDelay 2 1 (Fin.cons (a, u) (Fin.cons (b, v) finZeroElim)) ↔
      1 < u ∧ 1 < v ∧ a < u + v - 2 ∧ a - u + 1 < b := by
  have hlist : List.ofFn (Fin.cons (a, u) (Fin.cons (b, v) finZeroElim)) = [(a, u), (b, v)] := rfl
  have hrep : List.replicate 2 (0 : ℝ) = [0, 0] := rfl
  unfold fluidDelay
  rw [hlist, hrep]
  simp only [fluidRun, List.headD_cons, List.headD_nil, sub_zero]
  rw [fluidInsert_zero_zero hu.le, fluidAdvance_one_zero (a - b) u (by linarith) hu.le,
    fluidInsert_zero_w v (max 0 (u - (a - b)))]
  set w := max 0 (u - (a - b))
  simp only [fluidAdvance, List.map_cons, List.headD_cons]
  have h1 : 1 < max (max (min v w) (waterLevel 1 b [min v w, max v w])) b - b ↔
      b + 1 < max (min v w) (waterLevel 1 b [min v w, max v w]) := by
    constructor
    · intro h
      have h' : b + 1 < max (max (min v w) (waterLevel 1 b [min v w, max v w])) b := by linarith
      rcases lt_max_iff.mp h' with hl | hr
      · exact hl
      · linarith
    · intro h
      have : b + 1 < max (max (min v w) (waterLevel 1 b [min v w, max v w])) b :=
        lt_of_lt_of_le h (le_max_left _ _)
      linarith
  rw [h1, fillWork_lt_iff_lt_waterLevel hb v w (b + 1), fillWork_two_symm]
  -- Now max 0 (b + 1 - w) + max 0 (b + 1 - v) < b ↔ 1 < u ∧ 1 < v ∧ a < u + v - 2 ∧ a - u + 1 < b
  have hstep : max 0 (b + 1 - w) + max 0 (b + 1 - v) < b ↔
      1 < w ∧ 1 < v ∧ b < w + v - 2 := by
    constructor
    · intro h
      have h1w : b + 1 - w < b := by linarith [le_max_right 0 (b + 1 - w), le_max_left 0 (b + 1 - v)]
      have h1v : b + 1 - v < b := by linarith [le_max_left 0 (b + 1 - w), le_max_right 0 (b + 1 - v)]
      have hsum : (b + 1 - w) + (b + 1 - v) < b := by
        linarith [le_max_right 0 (b + 1 - w), le_max_right 0 (b + 1 - v)]
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hw1, hv1, hsum⟩
      by_cases hbw : b + 1 ≤ w <;> by_cases hbv : b + 1 ≤ v
      · rw [max_eq_left (by linarith), max_eq_left (by linarith), add_zero]; exact hb
      · rw [max_eq_left (by linarith), max_eq_right (by linarith), zero_add]; linarith
      · rw [max_eq_right (by linarith), max_eq_left (by linarith), add_zero]; linarith
      · rw [max_eq_right (by linarith), max_eq_right (by linarith)]; linarith
  rw [hstep]
  constructor
  · rintro ⟨hw1, hv1, hsum⟩
    have huab : 0 ≤ u - (a - b) := by
      by_contra hlt; push Not at hlt
      have : w = 0 := max_eq_left hlt.le
      linarith
    have hw_eq : w = u - (a - b) := max_eq_right huab
    rw [hw_eq] at hw1 hsum
    exact ⟨by linarith, hv1, by linarith, by linarith⟩
  · rintro ⟨hu1, hv1, ha_lt, hb_gt⟩
    have hw_eq : w = u - (a - b) := max_eq_right (by linarith)
    rw [hw_eq]
    exact ⟨by linarith, hv1, by linarith⟩

end TwoServerFluidDelay

section ExactIntegral

private lemma integral_b_length (a u v : ℝ) (_hu : 1 < u) (_hv : 1 < v)
    (_ha0 : 0 < a) (_ha1 : a < u + v - 2) :
    ∫⁻ b : ℝ,
      Set.indicator {b : ℝ | 0 < b ∧ b < a ∧ a - u + 1 < b} (fun _ => (1 : ℝ≥0∞)) b
      ∂volume = ENNReal.ofReal (min a (u - 1)) := by
  have hset : {b : ℝ | 0 < b ∧ b < a ∧ a - u + 1 < b} = Set.Ioo (max 0 (a - u + 1)) a := by
    ext b
    simp only [Set.mem_setOf_eq, Set.mem_Ioo, max_lt_iff]
    tauto
  rw [hset, lintegral_indicator measurableSet_Ioo, setLIntegral_one, Real.volume_Ioo]
  congr 1
  by_cases h : a ≤ u - 1
  · rw [max_eq_left (by linarith), min_eq_left h, sub_zero]
  · rw [max_eq_right (by linarith), min_eq_right (le_of_not_ge h)]
    ring

private lemma integral_a_area (u v : ℝ) (hu : 1 < u) (hv : 1 < v) :
    ∫⁻ a : ℝ,
      Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) a
      ∂volume = ENNReal.ofReal ((u - 1) ^ (2 : ℕ) / 2 + (u - 1) * (v - 1)) := by
  have hle1 : (0 : ℝ) ≤ u - 1 := by linarith
  have hle2 : u - 1 ≤ u + v - 2 := by linarith
  have hsplit : Set.Ioo (0 : ℝ) (u + v - 2) =
      Set.Ioo (0 : ℝ) (u - 1) ∪ Set.Ico (u - 1) (u + v - 2) := by
    ext a
    simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Ico]
    constructor
    · intro ⟨h0, h1⟩
      by_cases h : a < u - 1
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨le_of_not_gt h, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨h0, lt_of_lt_of_le h1 hle2⟩
      · exact ⟨lt_of_lt_of_le (by linarith) h0, h1⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) (u - 1)) (Set.Ico (u - 1) (u + v - 2)) := by
    rw [Set.disjoint_left]; intro a h1 h2; linarith [h1.2, h2.1]
  rw [lintegral_indicator measurableSet_Ioo, hsplit,
    lintegral_union measurableSet_Ico hdisj]
  -- First piece: ∫_0^(u-1) a da = (u-1)^2 / 2
  have h1 : ∫⁻ a in Set.Ioo (0 : ℝ) (u - 1), ENNReal.ofReal (min a (u - 1)) ∂volume =
      ENNReal.ofReal ((u - 1) ^ (2 : ℕ) / 2) := by
    have hcongr : ∫⁻ a in Set.Ioo (0 : ℝ) (u - 1), ENNReal.ofReal (min a (u - 1)) ∂volume =
        ∫⁻ a in Set.Ioc (0 : ℝ) (u - 1), ENNReal.ofReal a ∂volume := by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setLIntegral_congr_fun measurableSet_Ioc (fun a ha => ?_)
      rw [min_eq_left ha.2]
    rw [hcongr]
    have hint : IntegrableOn (fun a : ℝ => a) (Set.Ioc 0 (u - 1)) volume :=
      continuous_id.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc 0 (u - 1))] (fun a : ℝ => a) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha; exact ha.1.le
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
      ← intervalIntegral.integral_of_le hle1, integral_id]
    congr 1; ring
  -- Second piece: ∫_{u-1}^{u+v-2} (u - 1) da = (u - 1) * (v - 1)
  have h2 : ∫⁻ a in Set.Ico (u - 1) (u + v - 2), ENNReal.ofReal (min a (u - 1)) ∂volume =
      ENNReal.ofReal ((u - 1) * (v - 1)) := by
    have hcongr : ∫⁻ a in Set.Ico (u - 1) (u + v - 2), ENNReal.ofReal (min a (u - 1)) ∂volume =
        ∫⁻ _ in Set.Ico (u - 1) (u + v - 2), ENNReal.ofReal (u - 1) ∂volume := by
      refine setLIntegral_congr_fun measurableSet_Ico (fun a ha => ?_)
      rw [min_eq_right ha.1]
    rw [hcongr, setLIntegral_const, Real.volume_Ico,
      ← ENNReal.ofReal_mul (by linarith : 0 ≤ u - 1)]
    congr 1; ring
  rw [h1, h2, ← ENNReal.ofReal_add (by positivity) (by positivity)]

private lemma integral_rpow_Ioi_one {r : ℝ} (hr : r < -1) :
    ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (x ^ r) ∂volume = ENNReal.ofReal (-(1 / (r + 1))) := by
  have hint : IntegrableOn (fun x : ℝ => x ^ r) (Set.Ioi 1) volume :=
    integrableOn_Ioi_rpow_of_lt hr zero_lt_one
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] (fun x : ℝ => x ^ r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    exact Real.rpow_nonneg (zero_le_one.trans hx.le) r
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_Ioi_rpow_of_lt hr zero_lt_one,
    Real.one_rpow]
  congr 1; ring

private lemma integral_pareto_unit {α : ℝ} (hα : 1 < α) :
    ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (α * x ^ (-α - 1)) ∂volume = 1 := by
  have hα0 : 0 < α := by linarith
  have hpull : ∀ x : ℝ, ENNReal.ofReal (α * x ^ (-α - 1)) =
      ENNReal.ofReal α * ENNReal.ofReal (x ^ (-α - 1)) :=
    fun _ => ENNReal.ofReal_mul hα0.le
  simp_rw [hpull]
  have hmeas : Measurable (fun x : ℝ => ENNReal.ofReal (x ^ (-α - 1))) :=
    (measurable_id.pow_const _).ennreal_ofReal
  rw [lintegral_const_mul _ hmeas,
    integral_rpow_Ioi_one (by linarith), ← ENNReal.ofReal_mul hα0.le]
  have hval : α * -(1 / (-α - 1 + 1)) = 1 := by
    have hα_ne : α ≠ 0 := by linarith
    have : -α - 1 + 1 = -α := by ring
    rw [this]; field_simp [hα_ne]
  rw [hval, ENNReal.ofReal_one]

private lemma integral_pareto_sub_one {α : ℝ} (hα : 1 < α) :
    ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal ((x - 1) * (α * x ^ (-α - 1))) ∂volume =
      ENNReal.ofReal (1 / (α - 1)) := by
  have hα0 : 0 < α := by linarith
  have hint1 : IntegrableOn (fun x : ℝ => α * x ^ (-α)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul α
  have hint2 : IntegrableOn (fun x : ℝ => α * x ^ (-α - 1)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).const_mul α
  have hint : IntegrableOn (fun x : ℝ => (x - 1) * (α * x ^ (-α - 1))) (Set.Ioi 1) volume := by
    refine (hint1.sub hint2).congr_fun (fun x hx => ?_) measurableSet_Ioi
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hpow : x * x ^ (-α - 1) = x ^ (-α) := by
      calc
        x * x ^ (-α - 1) = x ^ (1 : ℝ) * x ^ (-α - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (-α - 1)) := by rw [← Real.rpow_add hx0]
        _ = x ^ (-α) := by ring_nf
    calc
      α * x ^ (-α) - α * x ^ (-α - 1) = α * (x * x ^ (-α - 1)) - α * x ^ (-α - 1) := by rw [hpow]
      _ = (x - 1) * (α * x ^ (-α - 1)) := by ring
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))] (fun x : ℝ => (x - 1) * (α * x ^ (-α - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1 : 0 ≤ x - 1 := by linarith [hx.out]
    have h2 : 0 ≤ x ^ (-α - 1) := Real.rpow_nonneg (zero_le_one.trans hx.le) _
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hcongr : ∫ x in Set.Ioi (1 : ℝ), (x - 1) * (α * x ^ (-α - 1)) =
      ∫ x in Set.Ioi (1 : ℝ), (α * x ^ (-α) - α * x ^ (-α - 1)) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hpow : x * x ^ (-α - 1) = x ^ (-α) := by
      calc
        x * x ^ (-α - 1) = x ^ (1 : ℝ) * x ^ (-α - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (-α - 1)) := by rw [← Real.rpow_add hx0]
        _ = x ^ (-α) := by ring_nf
    calc
      (x - 1) * (α * x ^ (-α - 1)) = α * (x * x ^ (-α - 1)) - α * x ^ (-α - 1) := by ring
      _ = α * x ^ (-α) - α * x ^ (-α - 1) := by rw [hpow]
  rw [hcongr, integral_sub hint1 hint2, integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one,
    integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one,
    Real.one_rpow, Real.one_rpow]
  congr 1
  have hα_ne : α ≠ 0 := by linarith
  have hβ_ne : α - 1 ≠ 0 := by linarith
  have h1 : -α + 1 = -(α - 1) := by ring
  have h2 : -α - 1 + 1 = -α := by ring
  rw [h1, h2]
  field_simp [hα_ne, hβ_ne]
  ring

private lemma integral_pareto_sub_one_sq_half {α : ℝ} (hα : 2 < α) :
    ∫⁻ x in Set.Ioi (1 : ℝ), ENNReal.ofReal (((x - 1) ^ (2 : ℕ) / 2) * (α * x ^ (-α - 1))) ∂volume =
      ENNReal.ofReal (1 / ((α - 1) * (α - 2))) := by
  have hα0 : 0 < α := by linarith
  have hint0 : IntegrableOn (fun x : ℝ => (α / 2) * x ^ (1 - α)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : 1 - α < -1) zero_lt_one).const_mul (α / 2)
  have hint1 : IntegrableOn (fun x : ℝ => α * x ^ (-α)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one).const_mul α
  have hint2 : IntegrableOn (fun x : ℝ => (α / 2) * x ^ (-α - 1)) (Set.Ioi 1) volume :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one).const_mul (α / 2)
  have hfun_eq : ∀ x ∈ Set.Ioi (1 : ℝ),
      ((x - 1) ^ (2 : ℕ) / 2) * (α * x ^ (-α - 1)) =
        ((α / 2) * x ^ (1 - α) - α * x ^ (-α)) + (α / 2) * x ^ (-α - 1) := by
    intro x hx
    have hx0 : 0 < x := lt_trans zero_lt_one hx
    have hp1 : x * x ^ (-α - 1) = x ^ (-α) := by
      calc
        x * x ^ (-α - 1) = x ^ (1 : ℝ) * x ^ (-α - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (-α - 1)) := by rw [← Real.rpow_add hx0]
        _ = x ^ (-α) := by ring_nf
    have hp2 : x ^ (2 : ℕ) * x ^ (-α - 1) = x ^ (1 - α) := by
      calc
        x ^ (2 : ℕ) * x ^ (-α - 1) = x ^ (2 : ℝ) * x ^ (-α - 1) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        _ = x ^ (2 + (-α - 1)) := by rw [← Real.rpow_add hx0]
        _ = x ^ (1 - α) := by ring_nf
    calc
      ((x - 1) ^ (2 : ℕ) / 2) * (α * x ^ (-α - 1))
          = (α / 2) * (x ^ (2 : ℕ) * x ^ (-α - 1)) - α * (x * x ^ (-α - 1)) +
              (α / 2) * x ^ (-α - 1) := by ring
      _ = ((α / 2) * x ^ (1 - α) - α * x ^ (-α)) + (α / 2) * x ^ (-α - 1) := by rw [hp1, hp2]
  have hint : IntegrableOn (fun x : ℝ => ((x - 1) ^ (2 : ℕ) / 2) * (α * x ^ (-α - 1))) (Set.Ioi 1) volume :=
    ((hint0.sub hint1).add hint2).congr_fun (fun x hx => (hfun_eq x hx).symm) measurableSet_Ioi
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi (1 : ℝ))]
      (fun x : ℝ => ((x - 1) ^ (2 : ℕ) / 2) * (α * x ^ (-α - 1))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1 : 0 ≤ x ^ (-α - 1) := Real.rpow_nonneg (zero_le_one.trans hx.le) _
    positivity
  have h01 : IntegrableOn (fun x : ℝ => (α / 2) * x ^ (1 - α) - α * x ^ (-α)) (Set.Ioi 1) volume :=
    hint0.sub hint1
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn,
    setIntegral_congr_fun measurableSet_Ioi hfun_eq,
    integral_add h01 hint2, integral_sub hint0 hint1,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : 1 - α < -1) zero_lt_one,
    integral_Ioi_rpow_of_lt (by linarith : -α < -1) zero_lt_one,
    integral_Ioi_rpow_of_lt (by linarith : -α - 1 < -1) zero_lt_one,
    Real.one_rpow, Real.one_rpow, Real.one_rpow]
  congr 1
  have hα_ne : α ≠ 0 := by linarith
  have h1_ne : α - 1 ≠ 0 := by linarith
  have h2_ne : α - 2 ≠ 0 := by linarith
  have he0 : 1 - α + 1 = -(α - 2) := by ring
  have he1 : -α + 1 = -(α - 1) := by ring
  have he2 : -α - 1 + 1 = -α := by ring
  rw [he0, he1, he2]
  field_simp [hα_ne, h1_ne, h2_ne]
  ring

/-- Exact closed form for the two-server half-load fluid coefficient `C_2` when `α > 2`
    (`summation.tex` Section 6): `C_2 = 1 / (β * (β - 1)) + 1 / β^2` where `β = α - 1`. -/
theorem fluidCoefficient_two_one_eq {α : ℝ} (hα : 2 < α) :
    let β := α - 1
    fluidCoefficient 2 1 α 2 = ENNReal.ofReal (1 / (β * (β - 1)) + 1 / β ^ (2 : ℕ)) := by
  intro β
  unfold fluidCoefficient
  -- Rewrite over ((ℝ × ℝ) × (ℝ × ℝ)) via volume_preserving_finTwoArrow
  let e : MarkVector 2 ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) := MeasurableEquiv.piFinTwo (fun _ => ℝ × ℝ)
  have hmp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow (ℝ × ℝ)
  let g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞ := fun p =>
    Set.indicator
      {p : (ℝ × ℝ) × (ℝ × ℝ) |
        1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
        p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1}
      (fun p => ENNReal.ofReal (α * p.1.2 ^ (-α - 1)) * ENNReal.ofReal (α * p.2.2 ^ (-α - 1))) p
  have hg_comp :
      (Set.indicator {v : MarkVector 2 | admissibleMarks v ∧ 1 < fluidDelay 2 1 v}
        (fun v => ∏ i : Fin 2, ENNReal.ofReal (α * (v i).2 ^ (-α - 1)))) = g ∘ e := by
    funext v
    have hv_eq : v = Fin.cons (v 0) (Fin.cons (v 1) finZeroElim) := by
      funext i; fin_cases i <;> rfl
    have hprod_eq : (∏ i : Fin 2, ENNReal.ofReal (α * (v i).2 ^ (-α - 1))) =
        ENNReal.ofReal (α * (v 0).2 ^ (-α - 1)) * ENNReal.ofReal (α * (v 1).2 ^ (-α - 1)) := by
      rw [Fin.prod_univ_two]
    have hmem_iff : (admissibleMarks v ∧ 1 < fluidDelay 2 1 v) ↔
        (1 < (v 0).2 ∧ 1 < (v 1).2 ∧ 0 < (v 1).1 ∧ (v 1).1 < (v 0).1 ∧
          (v 0).1 < (v 0).2 + (v 1).2 - 2 ∧ (v 0).1 - (v 0).2 + 1 < (v 1).1) := by
      constructor
      · rintro ⟨⟨hanti, hpos⟩, hdel⟩
        have hba : (v 1).1 < (v 0).1 := hanti (by decide : (0 : Fin 2) < 1)
        have hb : 0 < (v 1).1 := (hpos 1).1
        have hu : 0 < (v 0).2 := (hpos 0).2
        have hv2 : 0 < (v 1).2 := (hpos 1).2
        rw [hv_eq] at hdel
        have ⟨hu1, hv1, halt, hbgt⟩ :=
          (fluidDelay_two_one_gt_one_iff (v 0).1 (v 0).2 (v 1).1 (v 1).2 hba hb hu hv2).mp hdel
        exact ⟨hu1, hv1, hb, hba, halt, hbgt⟩
      · rintro ⟨hu1, hv1, hb, hba, halt, hbgt⟩
        have ha : 0 < (v 0).1 := lt_trans hb hba
        have hu : 0 < (v 0).2 := lt_trans zero_lt_one hu1
        have hv2 : 0 < (v 1).2 := lt_trans zero_lt_one hv1
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · intro i j hij
          fin_cases i <;> fin_cases j <;> simp at hij ⊢
          exact hba
        · intro i
          fin_cases i
          · exact ⟨ha, hu⟩
          · exact ⟨hb, hv2⟩
        · rw [hv_eq]
          exact (fluidDelay_two_one_gt_one_iff (v 0).1 (v 0).2 (v 1).1 (v 1).2 hba hb hu hv2).mpr
            ⟨hu1, hv1, halt, hbgt⟩
    simp only [Function.comp_apply, g, e, MeasurableEquiv.piFinTwo_apply]
    by_cases h : v ∈ {v : MarkVector 2 | admissibleMarks v ∧ 1 < fluidDelay 2 1 v}
    · have h' : (v 0, v 1) ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) |
          1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
          p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1} := hmem_iff.mp h
      rw [Set.indicator_of_mem h, Set.indicator_of_mem h', hprod_eq]
    · have h' : (v 0, v 1) ∉ {p : (ℝ × ℝ) × (ℝ × ℝ) |
          1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
          p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1} :=
        fun hh => h (hmem_iff.mpr hh)
      rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  rw [hg_comp]
  dsimp only [Function.comp_apply]
  rw [hmp.lintegral_comp_emb e.measurableEmbedding]
  -- Evaluate ∫⁻ p, g p by Tonelli over ((a, u), (b, v))
  have hg_meas : Measurable g := by
    have hset_meas : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) |
        1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
        p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1} := by
      have m1 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.1) := measurable_fst.comp measurable_fst
      have m2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) := measurable_snd.comp measurable_fst
      have m3 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) := measurable_fst.comp measurable_snd
      have m4 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) := measurable_snd.comp measurable_snd
      exact (measurableSet_lt measurable_const m2).inter <|
        (measurableSet_lt measurable_const m4).inter <|
        (measurableSet_lt measurable_const m3).inter <|
        (measurableSet_lt m3 m1).inter <|
        (measurableSet_lt m1 ((m2.add m4).sub measurable_const)).inter <|
        measurableSet_lt ((m1.sub m2).add measurable_const) m3
    have hf_meas : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        ENNReal.ofReal (α * p.1.2 ^ (-α - 1)) * ENNReal.ofReal (α * p.2.2 ^ (-α - 1))) := by
      have m2 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1.2) := measurable_snd.comp measurable_fst
      have m4 : Measurable (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) := measurable_snd.comp measurable_snd
      exact ((measurable_const.mul (m2.pow_const _)).ennreal_ofReal).mul
        ((measurable_const.mul (m4.pow_const _)).ennreal_ofReal)
    exact hf_meas.indicator hset_meas
  change ∫⁻ p : (ℝ × ℝ) × (ℝ × ℝ), g p ∂(volume.prod volume) = _
  rw [lintegral_prod g hg_meas.aemeasurable]
  -- Swap inner (b, v) to integrate b inside v, and outer (a, u) to integrate a inside u
  have hinner_eq : ∀ au : ℝ × ℝ,
      (∫⁻ bv : ℝ × ℝ, g (au, bv) ∂volume) =
        Set.indicator (Set.Ioi (1 : ℝ)) (fun u =>
          ENNReal.ofReal (α * u ^ (-α - 1)) *
          ∫⁻ v in Set.Ioi (1 : ℝ),
            Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) au.1 *
            ENNReal.ofReal (α * v ^ (-α - 1)) ∂volume) au.2 := by
    intro ⟨a, u⟩
    have hg_au : Measurable (fun bv : ℝ × ℝ => g ((a, u), bv)) :=
      hg_meas.comp (measurable_const.prodMk measurable_id)
    change ∫⁻ bv : ℝ × ℝ, g ((a, u), bv) ∂(volume.prod volume) = _
    rw [lintegral_prod_symm (fun bv : ℝ × ℝ => g ((a, u), bv)) hg_au.aemeasurable]
    by_cases hu : u ∈ Set.Ioi (1 : ℝ)
    · rw [Set.indicator_of_mem hu]
      rw [← lintegral_indicator measurableSet_Ioi]
      have hm_v : Measurable (fun v : ℝ =>
          Set.indicator (Set.Ioi (1 : ℝ)) (fun v =>
            Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) a *
            ENNReal.ofReal (α * v ^ (-α - 1))) v) := by
        have hs : MeasurableSet {v : ℝ | 0 < a ∧ a < u + v - 2} :=
          (MeasurableSet.const (0 < a)).inter (measurableSet_lt measurable_const
            ((measurable_const.add measurable_id).sub measurable_const))
        have hrew : (fun v : ℝ => Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2))
            (fun a => ENNReal.ofReal (min a (u - 1))) a * ENNReal.ofReal (α * v ^ (-α - 1))) =
            (fun v : ℝ => Set.indicator {v : ℝ | 0 < a ∧ a < u + v - 2}
              (fun _ => ENNReal.ofReal (min a (u - 1))) v * ENNReal.ofReal (α * v ^ (-α - 1))) := by
          funext v; by_cases h : 0 < a ∧ a < u + v - 2 <;> simp [Set.mem_Ioo, h]
        have m : Measurable (fun v : ℝ =>
            Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) a *
            ENNReal.ofReal (α * v ^ (-α - 1))) := by
          rw [hrew]
          exact (measurable_const.indicator hs).mul
            ((measurable_const.mul (measurable_id.pow_const _)).ennreal_ofReal)
        exact m.indicator measurableSet_Ioi
      rw [← lintegral_const_mul _ hm_v]
      refine lintegral_congr (fun v => ?_)
      by_cases hv : v ∈ Set.Ioi (1 : ℝ)
      · rw [Set.indicator_of_mem hv]
        by_cases ha : a ∈ Set.Ioo (0 : ℝ) (u + v - 2)
        · rw [Set.indicator_of_mem ha]
          have hcond : ∀ b : ℝ, g ((a, u), (b, v)) =
              (ENNReal.ofReal (α * u ^ (-α - 1)) * ENNReal.ofReal (α * v ^ (-α - 1))) *
              Set.indicator {b : ℝ | 0 < b ∧ b < a ∧ a - u + 1 < b} (fun _ => (1 : ℝ≥0∞)) b := by
            intro b
            simp only [g]
            by_cases hb : b ∈ {b : ℝ | 0 < b ∧ b < a ∧ a - u + 1 < b}
            · have hall : ((a, u), (b, v)) ∈ {p : (ℝ × ℝ) × (ℝ × ℝ) |
                  1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
                  p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1} :=
                ⟨hu, hv, hb.1, hb.2.1, ha.2, hb.2.2⟩
              rw [Set.indicator_of_mem hall, Set.indicator_of_mem hb, mul_one]
            · have hnot : ((a, u), (b, v)) ∉ {p : (ℝ × ℝ) × (ℝ × ℝ) |
                  1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
                  p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1} :=
                fun hh => hb ⟨hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.2⟩
              rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hb, mul_zero]
          simp_rw [hcond]
          have hs_b : MeasurableSet {b : ℝ | 0 < b ∧ b < a ∧ a - u + 1 < b} :=
            (measurableSet_lt measurable_const measurable_id).inter <|
            (measurableSet_lt measurable_id measurable_const).inter <|
            measurableSet_lt measurable_const measurable_id
          rw [lintegral_const_mul _ (measurable_const.indicator hs_b),
            integral_b_length a u v hu hv ha.1 ha.2]
          ring
        · rw [Set.indicator_of_notMem ha, zero_mul, mul_zero]
          refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun b => ?_)
          · exact (hg_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aemeasurable
          · simp only [g]
            have hnot : ((a, u), (b, v)) ∉ {p : (ℝ × ℝ) × (ℝ × ℝ) |
                1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
                p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1} := by
              rintro ⟨_, _, hb0, hba, halt, _⟩
              exact ha ⟨lt_trans hb0 hba, halt⟩
            exact Set.indicator_of_notMem hnot _
      · rw [Set.indicator_of_notMem hv, mul_zero]
        refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun b => ?_)
        · exact (hg_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aemeasurable
        · simp only [g]
          have hnot : ((a, u), (b, v)) ∉ {p : (ℝ × ℝ) × (ℝ × ℝ) |
              1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
              p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1} :=
            fun hh => hv hh.2.1
          exact Set.indicator_of_notMem hnot _
    · rw [Set.indicator_of_notMem hu]
      refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun v => ?_)
      · exact (hg_au.aemeasurable).lintegral_prod_left'
      · refine (lintegral_eq_zero_iff' ?_).mpr (ae_of_all _ fun b => ?_)
        · exact (hg_meas.comp (measurable_const.prodMk (measurable_id.prodMk measurable_const))).aemeasurable
        · simp only [g]
          have hnot : ((a, u), (b, v)) ∉ {p : (ℝ × ℝ) × (ℝ × ℝ) |
              1 < p.1.2 ∧ 1 < p.2.2 ∧ 0 < p.2.1 ∧ p.2.1 < p.1.1 ∧
              p.1.1 < p.1.2 + p.2.2 - 2 ∧ p.1.1 - p.1.2 + 1 < p.2.1} :=
            fun hh => hu hh.1
          exact Set.indicator_of_notMem hnot _
  simp_rw [hinner_eq]
  -- Now integrate over (a, u) with u outer and a inner, swapping a and v via Tonelli
  have houter_meas : Measurable (fun au : ℝ × ℝ =>
      Set.indicator (Set.Ioi (1 : ℝ)) (fun u =>
        ENNReal.ofReal (α * u ^ (-α - 1)) *
        ∫⁻ v in Set.Ioi (1 : ℝ),
          Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) au.1 *
          ENNReal.ofReal (α * v ^ (-α - 1)) ∂volume) au.2) := by
    have heq : (fun au : ℝ × ℝ =>
        Set.indicator (Set.Ioi (1 : ℝ)) (fun u =>
          ENNReal.ofReal (α * u ^ (-α - 1)) *
          ∫⁻ v in Set.Ioi (1 : ℝ),
            Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) au.1 *
            ENNReal.ofReal (α * v ^ (-α - 1)) ∂volume) au.2) =
        fun au => ∫⁻ bv : ℝ × ℝ, g (au, bv) ∂volume := by
      funext au; exact (hinner_eq au).symm
    rw [heq]
    exact hg_meas.lintegral_prod_right'
  change ∫⁻ au : ℝ × ℝ, _ ∂(volume.prod volume) = _
  rw [lintegral_prod_symm _ houter_meas.aemeasurable]
  -- Pull out indicator (u > 1) and α u^(-α-1), then swap ∫⁻ a and ∫⁻ v
  have hstep_u : ∀ u : ℝ,
      (∫⁻ a : ℝ, Set.indicator (Set.Ioi (1 : ℝ)) (fun u =>
          ENNReal.ofReal (α * u ^ (-α - 1)) *
          ∫⁻ v in Set.Ioi (1 : ℝ),
            Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) a *
            ENNReal.ofReal (α * v ^ (-α - 1)) ∂volume) u ∂volume) =
      Set.indicator (Set.Ioi (1 : ℝ)) (fun u =>
        ENNReal.ofReal (((u - 1) ^ (2 : ℕ) / 2) * (α * u ^ (-α - 1))) +
        ENNReal.ofReal ((u - 1) * (α * u ^ (-α - 1))) * ENNReal.ofReal (1 / β)) u := by
    intro u
    by_cases hu : u ∈ Set.Ioi (1 : ℝ)
    · simp_rw [Set.indicator_of_mem hu]
      have hmeas_av : Measurable (fun p : ℝ × ℝ =>
          Set.indicator (Set.Ioo (0 : ℝ) (u + p.2 - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) p.1 *
          ENNReal.ofReal (α * p.2 ^ (-α - 1))) := by
        have hs : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < u + p.2 - 2} :=
          (measurableSet_lt measurable_const measurable_fst).inter
            (measurableSet_lt measurable_fst ((measurable_const.add measurable_snd).sub measurable_const))
        have hrew : (fun p : ℝ × ℝ => Set.indicator (Set.Ioo (0 : ℝ) (u + p.2 - 2))
            (fun a => ENNReal.ofReal (min a (u - 1))) p.1 * ENNReal.ofReal (α * p.2 ^ (-α - 1))) =
            (fun p : ℝ × ℝ => Set.indicator {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < u + p.2 - 2}
              (fun p => ENNReal.ofReal (min p.1 (u - 1))) p * ENNReal.ofReal (α * p.2 ^ (-α - 1))) := by
          funext p; by_cases h : 0 < p.1 ∧ p.1 < u + p.2 - 2 <;> simp [Set.mem_Ioo, h]
        rw [hrew]
        exact (((measurable_fst.min measurable_const).ennreal_ofReal).indicator hs).mul
          ((measurable_const.mul (measurable_snd.pow_const _)).ennreal_ofReal)
      have hmeas_a_v : Measurable (fun a : ℝ => ∫⁻ v in Set.Ioi (1 : ℝ),
          Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) a *
          ENNReal.ofReal (α * v ^ (-α - 1)) ∂volume) :=
        hmeas_av.lintegral_prod_right'
      rw [lintegral_const_mul _ hmeas_a_v,
        lintegral_lintegral_swap hmeas_av.aemeasurable]
      have hinner_v : ∀ v ∈ Set.Ioi (1 : ℝ),
          (∫⁻ a : ℝ,
            Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2)) (fun a => ENNReal.ofReal (min a (u - 1))) a *
            ENNReal.ofReal (α * v ^ (-α - 1)) ∂volume) =
          ENNReal.ofReal ((u - 1) ^ (2 : ℕ) / 2) * ENNReal.ofReal (α * v ^ (-α - 1)) +
          ENNReal.ofReal (u - 1) * ENNReal.ofReal ((v - 1) * (α * v ^ (-α - 1))) := by
        intro v hv
        have hm_a : Measurable (Set.indicator (Set.Ioo (0 : ℝ) (u + v - 2))
            (fun a => ENNReal.ofReal (min a (u - 1)))) :=
          ((measurable_id.min measurable_const).ennreal_ofReal).indicator measurableSet_Ioo
        rw [lintegral_mul_const _ hm_a, integral_a_area u v hu hv,
          ENNReal.ofReal_add (by positivity) (mul_nonneg (by linarith [hu.out]) (by linarith [hv.out])),
          add_mul,
          ENNReal.ofReal_mul (by linarith [hu.out] : 0 ≤ u - 1), mul_assoc,
          ← ENNReal.ofReal_mul (by linarith [hv.out] : 0 ≤ v - 1)]
      have hm_v1 : Measurable (fun v : ℝ => ENNReal.ofReal ((u - 1) ^ (2 : ℕ) / 2) *
          ENNReal.ofReal (α * v ^ (-α - 1))) := by fun_prop
      have hm_v2 : Measurable (fun v : ℝ => ENNReal.ofReal (α * v ^ (-α - 1))) := by fun_prop
      have hm_v3 : Measurable (fun v : ℝ => ENNReal.ofReal ((v - 1) * (α * v ^ (-α - 1)))) := by
        fun_prop
      rw [setLIntegral_congr_fun measurableSet_Ioi hinner_v,
        lintegral_add_left hm_v1, lintegral_const_mul _ hm_v2, lintegral_const_mul _ hm_v3,
        integral_pareto_unit (by linarith), integral_pareto_sub_one (by linarith),
        mul_one, mul_add]
      rw [mul_comm (ENNReal.ofReal (α * u ^ (-α - 1))) (ENNReal.ofReal ((u - 1) ^ (2 : ℕ) / 2)),
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ (u - 1) ^ (2 : ℕ) / 2)]
      have hterm2 :
          ENNReal.ofReal (α * u ^ (-α - 1)) *
              (ENNReal.ofReal (u - 1) * ENNReal.ofReal (1 / (α - 1))) =
            ENNReal.ofReal ((u - 1) * (α * u ^ (-α - 1))) * ENNReal.ofReal (1 / β) := by
        rw [← mul_assoc, mul_comm (ENNReal.ofReal (α * u ^ (-α - 1))) (ENNReal.ofReal (u - 1)),
          ← ENNReal.ofReal_mul (by linarith [hu.out] : 0 ≤ u - 1)]
      rw [hterm2]
    · simp_rw [Set.indicator_of_notMem hu]
      exact lintegral_zero
  simp_rw [hstep_u]
  have hm_u1 : Measurable (fun u : ℝ => ENNReal.ofReal (((u - 1) ^ (2 : ℕ) / 2) * (α * u ^ (-α - 1)))) := by
    fun_prop
  have hm_u2 : Measurable (fun u : ℝ => ENNReal.ofReal ((u - 1) * (α * u ^ (-α - 1)))) := by
    fun_prop
  have hβ_pos : 0 < β := by simp only [β]; linarith
  have hβ1_pos : 0 < α - 2 := by linarith
  rw [lintegral_indicator measurableSet_Ioi, lintegral_add_left hm_u1, lintegral_mul_const _ hm_u2,
    integral_pareto_sub_one_sq_half hα, integral_pareto_sub_one (by linarith),
    ← ENNReal.ofReal_mul (div_nonneg zero_le_one hβ_pos.le),
    ← ENNReal.ofReal_add (div_nonneg zero_le_one (mul_nonneg hβ_pos.le hβ1_pos.le))
      (mul_nonneg (div_nonneg zero_le_one hβ_pos.le) (div_nonneg zero_le_one hβ_pos.le))]
  congr 1
  simp only [β]
  have h1 : α - 1 ≠ 0 := by linarith
  have h2 : α - 2 ≠ 0 := by linarith
  have h3 : (α - 1) - 1 = α - 2 := by ring
  rw [h3]
  field_simp [h1, h2]

theorem fluidCoefficient_two_one_positiveFinite {α : ℝ} (hα : 2 < α) :
    0 < fluidCoefficient 2 1 α 2 ∧ fluidCoefficient 2 1 α 2 < ∞ := by
  rw [fluidCoefficient_two_one_eq hα]
  have hβ : 1 < α - 1 := by linarith
  have hpos : 0 < 1 / ((α - 1) * ((α - 1) - 1)) + 1 / (α - 1) ^ (2 : ℕ) := by
    have h1 : 0 < α - 1 := by linarith
    have h2 : 0 < (α - 1) - 1 := by linarith
    positivity
  exact ⟨ENNReal.ofReal_pos.mpr hpos, ENNReal.ofReal_lt_top⟩

end ExactIntegral

#print axioms fluidDelay_two_one_gt_one_iff
#print axioms fluidCoefficient_two_one_eq
#print axioms fluidCoefficient_two_one_positiveFinite

end

end FossHalfLoad
