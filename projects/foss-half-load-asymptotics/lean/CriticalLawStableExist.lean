import CriticalLawExist
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

section UniformAndShellDefs

/-- Uniform probability measure on `(0, 1)`. -/
def unitUnif : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)

private lemma isProbabilityMeasure_unitUnif : IsProbabilityMeasure unitUnif := by
  constructor
  rw [unitUnif, Measure.restrict_apply_univ, Real.volume_Ioo]
  norm_num

/-- Product uniform measure on `(0, 1) × (0, 1)`. -/
def unitSquareUnif : Measure (ℝ × ℝ) := unitUnif.prod unitUnif

private lemma isProbabilityMeasure_unitSquareUnif : IsProbabilityMeasure unitSquareUnif := by
  haveI : IsProbabilityMeasure unitUnif := isProbabilityMeasure_unitUnif
  unfold unitSquareUnif
  infer_instance

/-- Sample space for one compound Poisson shell on a unit block:
    a Poisson count `N : ℕ` and an infinite sequence of `(U_j, V_j) ∈ ℝ × ℝ` pairs. -/
abbrev CPShell := ℕ × (ℕ → ℝ × ℝ)

/-- Probability measure on one shell with Poisson rate `r : ℝ≥0`. -/
def shellMeasure (r : ℝ≥0) : Measure CPShell :=
  (poissonMeasure r).prod (Measure.infinitePi (fun _ : ℕ => unitSquareUnif))

private lemma isProbabilityMeasure_shellMeasure (r : ℝ≥0) :
    IsProbabilityMeasure (shellMeasure r) := by
  haveI : IsProbabilityMeasure unitSquareUnif := isProbabilityMeasure_unitSquareUnif
  unfold shellMeasure
  infer_instance

/-- Shell interval in `(0, ∞)`: shell `0` is `(1, ∞)`, shell `s + 1` is `(2^{-(s+1)}, 2^{-s})`. -/
def shellInterval (s : ℕ) : Set ℝ :=
  match s with
  | 0 => Set.Ioi (1 : ℝ)
  | s + 1 => Set.Ioo ((2 : ℝ) ^ (-(s + 1 : ℤ))) ((2 : ℝ) ^ (-(s : ℤ)))

private lemma measurableSet_shellInterval (s : ℕ) : MeasurableSet (shellInterval s) := by
  cases s with
  | zero => exact measurableSet_Ioi
  | succ s => exact measurableSet_Ioo

/-- Real-valued Poisson rate `λ_s = ∫_{I_s} α z^{-α-1} dz`:
    `1` for `s = 0`, and `2^{(s+1)α} - 2^{s α}` for `s + 1`. -/
def shellRateReal (α : ℝ) (s : ℕ) : ℝ :=
  match s with
  | 0 => 1
  | s + 1 => (2 : ℝ) ^ (((s + 1 : ℕ) : ℝ) * α) - (2 : ℝ) ^ ((s : ℝ) * α)

private lemma shellRateReal_pos {α : ℝ} (hα : 0 < α) (s : ℕ) : 0 < shellRateReal α s := by
  cases s with
  | zero => simp [shellRateReal]
  | succ s =>
    simp only [shellRateReal, sub_pos]
    refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
    have hlt : (s : ℝ) < ((s + 1 : ℕ) : ℝ) := by push_cast; linarith
    nlinarith

/-- Nonnegative Poisson rate for shell `s`. -/
def shellRate (α : ℝ) (s : ℕ) : ℝ≥0 :=
  ⟨max 0 (shellRateReal α s), le_max_left _ _⟩

private lemma shellRate_coe {α : ℝ} (hα : 0 < α) (s : ℕ) :
    (shellRate α s : ℝ) = shellRateReal α s := by
  change max 0 (shellRateReal α s) = shellRateReal α s
  exact max_eq_right (shellRateReal_pos hα s).le

/-- Inverse-CDF jump-size map `v ↦ z ∈ shellInterval s` for `v ∈ (0, 1)`, and `0` outside `(0, 1)`. -/
def shellJump (α : ℝ) (s : ℕ) (v : ℝ) : ℝ :=
  if 0 < v ∧ v < 1 then
    match s with
    | 0 => v ^ (-(1 / α))
    | s + 1 =>
      ((2 : ℝ) ^ ((s : ℝ) * α) + shellRateReal α (s + 1) * v) ^ (-(1 / α))
  else 0

private lemma measurable_shellJump (α : ℝ) (s : ℕ) : Measurable (shellJump α s) := by
  unfold shellJump
  have hset : MeasurableSet {v : ℝ | 0 < v ∧ v < 1} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const)
  refine Measurable.ite hset ?_ measurable_const
  cases s with
  | zero => exact measurable_id.pow_const _
  | succ s => exact (measurable_const.add (measurable_const.mul measurable_id)).pow_const _

private lemma shellJump_nonneg {α : ℝ} (hα : 0 < α) (s : ℕ) (v : ℝ) : 0 ≤ shellJump α s v := by
  unfold shellJump
  split_ifs with hv
  · cases s with
    | zero => exact Real.rpow_nonneg hv.1.le _
    | succ s =>
      have hlam : 0 < shellRateReal α (s + 1) := shellRateReal_pos hα (s + 1)
      have hbase : 0 ≤ (2 : ℝ) ^ ((s : ℝ) * α) + shellRateReal α (s + 1) * v := by
        have h1 : 0 < (2 : ℝ) ^ ((s : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
        nlinarith [hv.1]
      exact Real.rpow_nonneg hbase _
  · exact le_rfl

private lemma shellJump_succ_le {α : ℝ} (hα : 0 < α) (s : ℕ) (v : ℝ) :
    shellJump α (s + 1) v ≤ (2 : ℝ) ^ (-(s : ℤ)) := by
  unfold shellJump
  split_ifs with hv
  · have hlam : 0 < shellRateReal α (s + 1) := shellRateReal_pos hα (s + 1)
    have hA_pos : 0 < (2 : ℝ) ^ ((s : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
    have hle : (2 : ℝ) ^ ((s : ℝ) * α) ≤ (2 : ℝ) ^ ((s : ℝ) * α) + shellRateReal α (s + 1) * v := by
      nlinarith [hv.1]
    have hneg : -(1 / α) ≤ 0 := by
      have : 0 < 1 / α := by positivity
      linarith
    have hpow := Real.rpow_le_rpow_of_nonpos hA_pos hle hneg
    have heq : ((2 : ℝ) ^ ((s : ℝ) * α)) ^ (-(1 / α)) = (2 : ℝ) ^ (-(s : ℤ)) := by
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_intCast]
      congr 1
      have hne : α ≠ 0 := hα.ne'
      push_cast
      field_simp [hne]
    exact hpow.trans_eq heq
  · positivity

private lemma rpow_neg_inv_cancel {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    (x ^ (-α)) ^ (-(1 / α)) = x := by
  rw [← Real.rpow_mul hx.le]
  have h1 : -α * -(1 / α) = 1 := by field_simp [hα.ne']
  rw [h1, Real.rpow_one]

private lemma rpow_inv_neg_cancel {α x : ℝ} (hα : 0 < α) (hx : 0 < x) :
    (x ^ (-(1 / α))) ^ (-α) = x := by
  rw [← Real.rpow_mul hx.le]
  have h1 : -(1 / α) * -α = 1 := by field_simp [hα.ne']
  rw [h1, Real.rpow_one]

/-- Exact change-of-variables identity: `λ_s • E[φ(Z_s)] = ∫_{I_s} (α z^{-α-1}) • φ(z) dz`. -/
private lemma shellJump_integral_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α : ℝ} (hα : 0 < α) (s : ℕ) (φ : ℝ → F) :
    shellRateReal α s • (∫ v, φ (shellJump α s v) ∂unitUnif) =
      ∫ z in shellInterval s, (α * z ^ (-α - 1)) • φ z := by
  cases s with
  | zero =>
    simp only [shellRateReal, one_smul, shellInterval, unitUnif]
    let f : ℝ → ℝ := fun z => z ^ (-α)
    have himg : f '' Set.Ioi (1 : ℝ) = Set.Ioo (0 : ℝ) 1 := by
      ext v
      simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo, f]
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨Real.rpow_pos_of_pos (by linarith) _, ?_⟩
        exact Real.rpow_lt_one_of_one_lt_of_neg hz (by linarith)
      · rintro ⟨hv0, hv1⟩
        refine ⟨v ^ (-(1 / α)), ?_, rpow_inv_neg_cancel hα hv0⟩
        have hneg : -(1 / α) < 0 := by
          have : 0 < 1 / α := by positivity
          linarith
        exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hv0 hv1 hneg
    have hf' : ∀ z ∈ Set.Ioi (1 : ℝ), HasDerivWithinAt f ((-α) * z ^ (-α - 1)) (Set.Ioi 1) z := by
      intro z hz
      have hz0 : z ≠ 0 := by linarith [Set.mem_Ioi.mp hz]
      exact (Real.hasDerivAt_rpow_const (Or.inl hz0)).hasDerivWithinAt
    have hinj : Set.InjOn f (Set.Ioi (1 : ℝ)) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have h1 : 0 < z₁ := by linarith [Set.mem_Ioi.mp hz₁]
      have h2 : 0 < z₂ := by linarith [Set.mem_Ioi.mp hz₂]
      have h3 := congrArg (fun y => y ^ (-(1 / α))) hEq
      dsimp only [f] at h3
      rwa [rpow_neg_inv_cancel hα h1, rpow_neg_inv_cancel hα h2] at h3
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hf' hinj
      (fun v => φ (shellJump α 0 v))
    rw [himg] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi fun z hz => ?_
    have hz_gt : 1 < z := hz
    have hz_pos : 0 < z := by linarith
    have hfz_mem : f z ∈ Set.Ioo (0 : ℝ) 1 := himg ▸ Set.mem_image_of_mem f hz
    have habs : |(-α) * z ^ (-α - 1)| = α * z ^ (-α - 1) := by
      rw [abs_mul, abs_neg, abs_of_pos hα, abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
    have hjump : shellJump α 0 (f z) = z := by
      unfold shellJump
      rw [if_pos (Set.mem_Ioo.mp hfz_mem)]
      exact rpow_neg_inv_cancel hα hz_pos
    rw [habs, hjump]
  | succ s =>
    simp only [shellInterval, unitUnif]
    set a : ℝ := (2 : ℝ) ^ (-(s + 1 : ℤ))
    set b : ℝ := (2 : ℝ) ^ (-(s : ℤ))
    set A : ℝ := (2 : ℝ) ^ ((s : ℝ) * α)
    set lam : ℝ := shellRateReal α (s + 1)
    have hlam_pos : 0 < lam := shellRateReal_pos hα (s + 1)
    have ha_pos : 0 < a := by positivity
    have hb_pos : 0 < b := by positivity
    have hA_eq : b ^ (-α) = A := by
      dsimp only [b, A]
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hAlam_eq : a ^ (-α) = A + lam := by
      dsimp only [a, A, lam, shellRateReal]
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have h1 : (((-(s + 1 : ℤ) : ℤ) : ℝ) * -α) = ((s + 1 : ℕ) : ℝ) * α := by push_cast; ring
      rw [h1]; ring
    let f : ℝ → ℝ := fun z => (z ^ (-α) - A) / lam
    have himg : f '' Set.Ioo a b = Set.Ioo (0 : ℝ) 1 := by
      ext v
      simp only [Set.mem_image, Set.mem_Ioo, f]
      constructor
      · rintro ⟨z, ⟨haz, hzb⟩, rfl⟩
        have hz_pos : 0 < z := ha_pos.trans haz
        have h1 : A < z ^ (-α) := by
          rw [← hA_eq]
          exact Real.rpow_lt_rpow_of_neg hz_pos hzb (by linarith)
        have h2 : z ^ (-α) < A + lam := by
          rw [← hAlam_eq]
          exact Real.rpow_lt_rpow_of_neg ha_pos haz (by linarith)
        constructor
        · exact div_pos (by linarith) hlam_pos
        · rw [div_lt_one hlam_pos]; linarith
      · rintro ⟨hv0, hv1⟩
        have hA_pos : 0 < A := Real.rpow_pos_of_pos (by norm_num) _
        have hbase_pos : 0 < A + lam * v := by nlinarith
        have hgt_A : A < A + lam * v := by nlinarith
        have hlt_Alam : A + lam * v < A + lam := by nlinarith
        refine ⟨(A + lam * v) ^ (-(1 / α)), ⟨?_, ?_⟩, ?_⟩
        · have hneg : -(1 / α) < 0 := by
            have : 0 < 1 / α := by positivity
            linarith
          have hpow := Real.rpow_lt_rpow_of_neg hbase_pos hlt_Alam hneg
          have ha_eq : (A + lam) ^ (-(1 / α)) = a := by
            rw [← hAlam_eq]; exact rpow_neg_inv_cancel hα ha_pos
          rwa [ha_eq] at hpow
        · have hneg : -(1 / α) < 0 := by
            have : 0 < 1 / α := by positivity
            linarith
          have hpow := Real.rpow_lt_rpow_of_neg hA_pos hgt_A hneg
          have hb_eq : A ^ (-(1 / α)) = b := by
            rw [← hA_eq]; exact rpow_neg_inv_cancel hα hb_pos
          rwa [hb_eq] at hpow
        · rw [rpow_inv_neg_cancel hα hbase_pos]
          field_simp [hlam_pos.ne']; ring
    have hf' : ∀ z ∈ Set.Ioo a b,
        HasDerivWithinAt f (((-α) * z ^ (-α - 1)) / lam) (Set.Ioo a b) z := by
      intro z hz
      have hz0 : z ≠ 0 := (ha_pos.trans hz.1).ne'
      have h1 : HasDerivAt (fun x => x ^ (-α)) ((-α) * z ^ (-α - 1)) z :=
        Real.hasDerivAt_rpow_const (Or.inl hz0)
      exact ((h1.sub_const A).div_const lam).hasDerivWithinAt
    have hinj : Set.InjOn f (Set.Ioo a b) := by
      intro z₁ hz₁ z₂ hz₂ hEq
      have h1 : 0 < z₁ := ha_pos.trans hz₁.1
      have h2 : 0 < z₂ := ha_pos.trans hz₂.1
      dsimp only [f] at hEq
      have hsub : z₁ ^ (-α) - A = z₂ ^ (-α) - A := by
        have := congrArg (· * lam) hEq
        simpa [div_mul_cancel₀ _ hlam_pos.ne'] using this
      have hpow : z₁ ^ (-α) = z₂ ^ (-α) := by linarith
      have h3 := congrArg (fun y => y ^ (-(1 / α))) hpow
      rwa [rpow_neg_inv_cancel hα h1, rpow_neg_inv_cancel hα h2] at h3
    have hcov := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hf' hinj
      (fun v => φ (shellJump α (s + 1) v))
    rw [himg] at hcov
    rw [hcov, ← integral_smul]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz => ?_
    have hz_pos : 0 < z := ha_pos.trans hz.1
    have hfz_mem : f z ∈ Set.Ioo (0 : ℝ) 1 := himg ▸ Set.mem_image_of_mem f hz
    have habs : |((-α) * z ^ (-α - 1)) / lam| = (α * z ^ (-α - 1)) / lam := by
      rw [abs_div, abs_mul, abs_neg, abs_of_pos hα, abs_of_pos hlam_pos,
        abs_of_pos (Real.rpow_pos_of_pos hz_pos _)]
    have hjump : shellJump α (s + 1) (f z) = z := by
      unfold shellJump
      rw [if_pos (Set.mem_Ioo.mp hfz_mem)]
      have harg : A + lam * f z = z ^ (-α) := by
        dsimp only [f]; field_simp [hlam_pos.ne']; ring
      change (A + lam * f z) ^ (-(1 / α)) = z
      rw [harg]
      exact rpow_neg_inv_cancel hα hz_pos
    rw [habs, hjump, smul_smul, mul_div_cancel₀ _ hlam_pos.ne']

end UniformAndShellDefs

section ShellExpectationsAndCharFun

/-- Drift (mean jump sum per unit time) for shell `s`. -/
def shellMean (α : ℝ) (s : ℕ) : ℝ :=
  shellRateReal α s * ∫ v, shellJump α s v ∂unitUnif

/-- Shell contribution to the Lévy characteristic exponent. -/
def shellCharExp (α : ℝ) (s : ℕ) (u : ℝ) : ℂ :=
  ∫ z in shellInterval s,
    ((α * z ^ (-α - 1) : ℝ) : ℂ) *
      (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I)

/-- Clamping helper onto `[0, 1]`. -/
def clamp01Stable (t : ℝ) : ℝ := max 0 (min 1 t)

/-- Compensated compound Poisson process for shell `s` on `[0, 1]`. -/
def shellUnitPath (α : ℝ) (s : ℕ) (ω : CPShell) (t : ℝ) : ℝ :=
  (∑ j ∈ Finset.range ω.1,
    if 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ t then shellJump α s (ω.2 j).2 else 0) -
    shellMean α s * clamp01Stable t

private lemma shellUnitPath_zero (α : ℝ) (s : ℕ) (ω : CPShell) :
    shellUnitPath α s ω 0 = 0 := by
  unfold shellUnitPath clamp01Stable
  have hsum : (∑ j ∈ Finset.range ω.1,
      if 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ (0 : ℝ) then shellJump α s (ω.2 j).2 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [if_neg]; intro h; linarith
  rw [hsum]
  norm_num

private lemma shellUnitPath_sub (α : ℝ) (s : ℕ) (ω : CPShell) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    shellUnitPath α s ω b - shellUnitPath α s ω a =
      (∑ j ∈ Finset.range ω.1,
        if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α s (ω.2 j).2 else 0) -
        shellMean α s * (b - a) := by
  unfold shellUnitPath clamp01Stable
  have hca : max (0 : ℝ) (min 1 a) = a := by rw [min_eq_right (hab.trans hb), max_eq_right ha]
  have hcb : max (0 : ℝ) (min 1 b) = b := by rw [min_eq_right hb, max_eq_right (ha.trans hab)]
  rw [hca, hcb]
  have hdiff :
      (∑ j ∈ Finset.range ω.1, if 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α s (ω.2 j).2 else 0) -
      (∑ j ∈ Finset.range ω.1, if 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ a then shellJump α s (ω.2 j).2 else 0) =
      ∑ j ∈ Finset.range ω.1, if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α s (ω.2 j).2 else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ a
    · have h2 : 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b := ⟨h1.1, h1.2.trans hab⟩
      have h3 : ¬ (a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b) := fun h => not_lt_of_ge h1.2 h.1
      rw [if_pos h2, if_pos h1, if_neg h3, sub_self]
    · by_cases h3 : a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b
      · have h2 : 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b := ⟨ha.trans_lt h3.1, h3.2⟩
        rw [if_pos h2, if_neg h1, if_pos h3, sub_zero]
      · have h2 : ¬ (0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b) := by
          intro h2
          rcases le_or_gt (ω.2 j).1 a with hle | hgt
          · exact h1 ⟨h2.1, hle⟩
          · exact h3 ⟨hgt, h2.2⟩
        rw [if_neg h2, if_neg h1, if_neg h3, sub_self]
  linarith

private lemma measurable_shellUnitPath (α : ℝ) (s : ℕ) (t : ℝ) :
    Measurable (fun ω : CPShell => shellUnitPath α s ω t) := by
  unfold shellUnitPath
  have hset : MeasurableSet {u : ℝ | 0 < u ∧ u ≤ t} :=
    (measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_le measurable_id measurable_const)
  have hterm : ∀ j : ℕ, Measurable (fun w : ℕ → ℝ × ℝ =>
      if 0 < (w j).1 ∧ (w j).1 ≤ t then shellJump α s (w j).2 else 0) := fun j =>
    Measurable.ite (measurableSet_preimage (measurable_fst.comp (measurable_pi_apply j)) hset)
      ((measurable_shellJump α s).comp (measurable_snd.comp (measurable_pi_apply j)))
      measurable_const
  have hsum : Measurable (fun ω : CPShell =>
      ∑ j ∈ Finset.range ω.1,
        if 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ t then shellJump α s (ω.2 j).2 else 0) := by
    refine measurable_from_prod_countable_right fun n => ?_
    exact Finset.measurable_sum (Finset.range n) fun j _ => hterm j
  exact hsum.sub measurable_const

private lemma integrable_shellJump {α : ℝ} (hα1 : 1 < α) (s : ℕ) :
    Integrable (shellJump α s) unitUnif := by
  have hα : 0 < α := by linarith
  haveI : IsProbabilityMeasure unitUnif := isProbabilityMeasure_unitUnif
  cases s with
  | zero =>
    have hr : -1 < -(1 / α) := by
      have h1 : 1 / α < 1 := (div_lt_one hα).mpr hα1
      linarith
    have hint : IntervalIntegrable (fun v : ℝ => v ^ (-(1 / α))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' hr
    have hon : IntegrableOn (fun v : ℝ => v ^ (-(1 / α))) (Set.Ioo 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp hint
    refine hon.congr_fun (fun v hv => ?_) measurableSet_Ioo
    unfold shellJump
    rw [if_pos (Set.mem_Ioo.mp hv)]
  | succ s =>
    refine Integrable.of_bound (measurable_shellJump α (s + 1)).aestronglyMeasurable
      ((2 : ℝ) ^ (-(s : ℤ))) (ae_of_all _ fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (shellJump_nonneg hα (s + 1) v)]
    exact shellJump_succ_le hα s v

/-- Complex exponential series identity for `poissonMeasure r`. -/
private lemma poisson_tsum_pow (r : ℝ≥0) (z : ℂ) :
    ∑' N : ℕ, ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * z ^ N =
      Complex.exp ((r : ℂ) * (z - 1)) := by
  have hsum := (NormedSpace.expSeries_div_hasSum_exp ((r : ℂ) * z)).mul_left (Complex.exp (-(r : ℂ)))
  have hterm : ∀ N : ℕ,
      Complex.exp (-(r : ℂ)) * (((r : ℂ) * z) ^ N / (N.factorial : ℂ)) =
        ((Real.exp (-(r : ℝ)) * (r : ℝ) ^ N / (N.factorial : ℝ) : ℝ) : ℂ) * z ^ N := by
    intro N
    rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, mul_pow]
    push_cast
    ring
  simp_rw [hterm] at hsum
  rw [hsum.tsum_eq, ← Complex.exp_eq_exp_ℂ, ← Complex.exp_add]
  congr 1; ring

/-- First moment of `poissonMeasure r`. -/
private lemma poisson_first_moment (r : ℝ≥0) :
    Integrable (fun N : ℕ => (N : ℝ)) (poissonMeasure r) ∧
      ∫ N : ℕ, (N : ℝ) ∂(poissonMeasure r) = (r : ℝ) := by
  have hsum1 := hasSum_one_poissonMeasure r
  have hshift : HasSum (fun N : ℕ => Real.exp (-(r : ℝ)) * (r : ℝ) ^ N / (N.factorial : ℝ) * (N : ℝ)) (r : ℝ) := by
    rw [← hasSum_nat_add_iff' 1]
    have h0 : Real.exp (-(r : ℝ)) * (r : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ) * ((0 : ℕ) : ℝ) = 0 := by simp
    simp only [Finset.sum_range_one, h0, sub_zero]
    have h2 : HasSum (fun k : ℕ => (r : ℝ) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ))) (r : ℝ) := by
      simpa using hsum1.mul_left (r : ℝ)
    refine h2.congr_fun fun k => ?_
    rw [pow_succ, Nat.factorial_succ]
    have hk : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp [hk]
  have hint : Integrable (fun N : ℕ => (N : ℝ)) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hshift.summable.congr fun N => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg N)]
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint]
  simpa [smul_eq_mul] using hshift.tsum_eq

/-- Second factorial moment and second moment of `poissonMeasure r`. -/
private lemma poisson_second_moment (r : ℝ≥0) :
    Integrable (fun N : ℕ => ((N : ℝ) ^ (2 : ℕ))) (poissonMeasure r) ∧
      ∫ N : ℕ, ((N : ℝ) ^ (2 : ℕ)) ∂(poissonMeasure r) = (r : ℝ) ^ (2 : ℕ) + (r : ℝ) := by
  have hsum1 := hasSum_one_poissonMeasure r
  have hfact2 : HasSum (fun N : ℕ =>
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ N / (N.factorial : ℝ) * ((N : ℝ) * ((N : ℝ) - 1))) ((r : ℝ) ^ (2 : ℕ)) := by
    rw [← hasSum_nat_add_iff' 2]
    have h01 : ∑ i ∈ Finset.range 2,
        Real.exp (-(r : ℝ)) * (r : ℝ) ^ i / (i.factorial : ℝ) * ((i : ℝ) * ((i : ℝ) - 1)) = 0 := by
      simp [Finset.sum_range_succ]
    rw [h01, sub_zero]
    have h2 : HasSum (fun k : ℕ =>
        ((r : ℝ) ^ (2 : ℕ)) * (Real.exp (-(r : ℝ)) * (r : ℝ) ^ k / (k.factorial : ℝ))) ((r : ℝ) ^ (2 : ℕ)) := by
      simpa using hsum1.mul_left ((r : ℝ) ^ (2 : ℕ))
    refine h2.congr_fun fun k => ?_
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hk2 : ((k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (((k + 2).factorial : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    rw [hfac, show k + 2 = k + 1 + 1 from rfl, pow_succ, pow_succ]
    push_cast
    field_simp [hk1, hk2]
    ring
  have hfirst := poisson_first_moment r
  have hsum_first : HasSum (fun N : ℕ =>
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ N / (N.factorial : ℝ) * (N : ℝ)) (r : ℝ) := by
    have := hasSum_integral_poissonMeasure hfirst.1
    rw [hfirst.2] at this
    simpa [smul_eq_mul] using this
  have hsq : HasSum (fun N : ℕ =>
      Real.exp (-(r : ℝ)) * (r : ℝ) ^ N / (N.factorial : ℝ) * ((N : ℝ) ^ (2 : ℕ)))
      ((r : ℝ) ^ (2 : ℕ) + (r : ℝ)) := by
    refine (hfact2.add hsum_first).congr_fun fun N => ?_
    ring
  have hint : Integrable (fun N : ℕ => ((N : ℝ) ^ (2 : ℕ))) (poissonMeasure r) := by
    rw [integrable_poissonMeasure_iff]
    refine hsq.summable.congr fun N => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  refine ⟨hint, ?_⟩
  rw [integral_poissonMeasure' hint]
  simpa [smul_eq_mul] using hsq.tsum_eq

/-- Product of `N` independent bounded functions under `Measure.infinitePi (fun _ => unitSquareUnif)`. -/
private lemma infinitePi_prod_integral (N : ℕ) {h : ℝ × ℝ → ℂ} (hh_meas : Measurable h)
    (_hh_bdd : ∀ p, ‖h p‖ ≤ 1) :
    ∫ w : ℕ → ℝ × ℝ, (∏ j ∈ Finset.range N, h (w j))
      ∂(Measure.infinitePi (fun _ : ℕ => unitSquareUnif)) =
      (∫ p : ℝ × ℝ, h p ∂unitSquareUnif) ^ N := by
  haveI : IsProbabilityMeasure unitSquareUnif := isProbabilityMeasure_unitSquareUnif
  let P : Measure (ℕ → ℝ × ℝ) := Measure.infinitePi (fun _ : ℕ => unitSquareUnif)
  haveI : IsProbabilityMeasure P := by unfold P; infer_instance
  have hind : iIndepFun (fun (j : ℕ) (w : ℕ → ℝ × ℝ) => h (w j)) P := by
    unfold P
    exact iIndepFun_infinitePi (P := fun _ : ℕ => unitSquareUnif) (X := fun _ p => h p) (fun _ => hh_meas)
  have hprod_int : ∀ T : Finset ℕ,
      ∫ w : ℕ → ℝ × ℝ, (∏ j ∈ T, h (w j)) ∂P =
        ∏ j ∈ T, ∫ w : ℕ → ℝ × ℝ, h (w j) ∂P := by
    intro T
    classical
    induction T using Finset.induction with
    | empty => simp [probReal_univ]
    | insert a T ha ih =>
      simp_rw [Finset.prod_insert ha]
      have hdisj : Disjoint ({a} : Finset ℕ) T := Finset.disjoint_singleton_left.mpr ha
      have hind_pair := hind.indepFun_finset {a} T hdisj (fun j => hh_meas.comp (measurable_pi_apply j))
      have hind_f : IndepFun (fun w : ℕ → ℝ × ℝ => h (w a))
          (fun w : ℕ → ℝ × ℝ => ∏ j ∈ T, h (w j)) P := by
        have h1 : (fun w : ℕ → ℝ × ℝ => h (w a)) =
            (fun y : ({a} : Finset ℕ) → ℂ => y ⟨a, Finset.mem_singleton_self a⟩) ∘
              (fun w (j : ({a} : Finset ℕ)) => h (w j.1)) := rfl
        have h2 : (fun w : ℕ → ℝ × ℝ => ∏ j ∈ T, h (w j)) =
            (fun y : T → ℂ => ∏ j : T, y j) ∘
              (fun w (j : T) => h (w j.1)) := by
          ext w; exact (Finset.prod_coe_sort T (fun j => h (w j))).symm
        rw [h1, h2]
        exact hind_pair.comp (measurable_pi_apply _)
          (Finset.measurable_prod Finset.univ fun j _ => measurable_pi_apply j)
      have hmul := hind_f.integral_mul_eq_mul_integral
        (hh_meas.comp (measurable_pi_apply a)).aestronglyMeasurable
        (Finset.measurable_prod T fun j _ => hh_meas.comp (measurable_pi_apply j)).aestronglyMeasurable
      change ∫ (x : ℕ → ℝ × ℝ), ((fun w : ℕ → ℝ × ℝ => h (w a)) *
        fun w : ℕ → ℝ × ℝ => ∏ j ∈ T, h (w j)) x ∂P = _
      rw [hmul, ih]
  rw [hprod_int (Finset.range N)]
  have heach : ∀ j : ℕ, ∫ w : ℕ → ℝ × ℝ, h (w j) ∂P = ∫ p : ℝ × ℝ, h p ∂unitSquareUnif := fun j => by
    have hmap : P.map (fun w : ℕ → ℝ × ℝ => w j) = unitSquareUnif := by
      unfold P; exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => unitSquareUnif) j
    have hint : AEStronglyMeasurable h (P.map (fun w : ℕ → ℝ × ℝ => w j)) := by
      rw [hmap]; exact hh_meas.aestronglyMeasurable
    have h1 := integral_map (μ := P) (measurable_pi_apply j).aemeasurable hint
    rw [hmap] at h1
    exact h1.symm
  simp_rw [heach]
  rw [Finset.prod_const, Finset.card_range]

/-- Exact joint characteristic function of increments of a single shell `shellUnitPath α s`
    on any monotone partition `0 ≤ a_0 ≤ a_1 ≤ ... ≤ a_n ≤ 1`. -/
private lemma shellUnitPath_jointCharFun {α : ℝ} (hα1 : 1 < α) (s : ℕ)
    (n : ℕ) (a : Fin (n + 1) → ℝ) (ha_mono : Monotone a) (ha0 : 0 ≤ a 0) (ha1 : a (Fin.last n) ≤ 1)
    (t : Fin n → ℝ) :
    ∫ ω : CPShell,
        Complex.exp (((∑ i : Fin n, t i * (shellUnitPath α s ω (a i.succ) - shellUnitPath α s ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I)
        ∂(shellMeasure (shellRate α s)) =
      ∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℝ) : ℂ)) * shellCharExp α s (t i)) := by
  have hα : 0 < α := by linarith
  haveI : IsProbabilityMeasure unitUnif := isProbabilityMeasure_unitUnif
  haveI : IsProbabilityMeasure unitSquareUnif := isProbabilityMeasure_unitSquareUnif
  haveI : IsProbabilityMeasure (shellMeasure (shellRate α s)) := isProbabilityMeasure_shellMeasure _
  set r : ℝ≥0 := shellRate α s
  have hr_coe : (r : ℝ) = shellRateReal α s := shellRate_coe hα s
  -- Define single-jump phase h(u, v) = exp(i * ∑_i 1_{a_i < u ≤ a_{i+1}} t_i J(v))
  let h : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (((∑ i : Fin n, if a i.castSucc < p.1 ∧ p.1 ≤ a i.succ then t i * shellJump α s p.2 else 0 : ℝ) : ℂ) * Complex.I)
  have hh_meas : Measurable h := by
    refine Complex.continuous_exp.measurable.comp ((Complex.continuous_ofReal.measurable.comp ?_).mul measurable_const)
    refine Finset.measurable_sum Finset.univ fun i _ => ?_
    have hset : MeasurableSet {u : ℝ | a i.castSucc < u ∧ u ≤ a i.succ} :=
      (measurableSet_lt measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)
    exact Measurable.ite (measurableSet_preimage measurable_fst hset)
      (measurable_const.mul ((measurable_shellJump α s).comp measurable_snd)) measurable_const
  have hh_bdd : ∀ p, ‖h p‖ ≤ 1 := fun p => by
    dsimp only [h]; rw [Complex.norm_exp_ofReal_mul_I]
  -- Deterministic drift factor
  let drift : ℝ := ∑ i : Fin n, t i * (shellMean α s * (a i.succ - a i.castSucc))
  -- Factor integrand as exp(-i * drift) * ∏_{j < N} h (w j)
  have hrew : ∀ ω : CPShell,
      Complex.exp (((∑ i : Fin n, t i * (shellUnitPath α s ω (a i.succ) - shellUnitPath α s ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((-drift : ℝ) : ℂ) * Complex.I) * ∏ j ∈ Finset.range ω.1, h (ω.2 j) := by
    intro ω
    have hsum_eq :
        ∑ i : Fin n, t i * (shellUnitPath α s ω (a i.succ) - shellUnitPath α s ω (a i.castSucc)) =
          (-drift) + ∑ j ∈ Finset.range ω.1,
            ∑ i : Fin n, if a i.castSucc < (ω.2 j).1 ∧ (ω.2 j).1 ≤ a i.succ then t i * shellJump α s (ω.2 j).2 else 0 := by
      have hterm : ∀ i : Fin n,
          t i * (shellUnitPath α s ω (a i.succ) - shellUnitPath α s ω (a i.castSucc)) =
            (∑ j ∈ Finset.range ω.1,
              if a i.castSucc < (ω.2 j).1 ∧ (ω.2 j).1 ≤ a i.succ then t i * shellJump α s (ω.2 j).2 else 0) -
            t i * (shellMean α s * (a i.succ - a i.castSucc)) := by
        intro i
        have hi0 : 0 ≤ a i.castSucc := ha0.trans (ha_mono (Fin.zero_le _))
        have hi_le : a i.castSucc ≤ a i.succ := ha_mono (i.castSucc_lt_succ).le
        have hi1 : a i.succ ≤ 1 := (ha_mono (Fin.le_last _)).trans ha1
        rw [shellUnitPath_sub α s ω hi0 hi_le hi1, mul_sub, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ) (t := Finset.range ω.1)]
      dsimp only [drift]; ring
    rw [hsum_eq, Complex.ofReal_add, add_mul, Complex.exp_add]
    congr 1
    rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hrew]
  rw [integral_const_mul]
  -- Apply Fubini on shellMeasure r = (poissonMeasure r).prod (infinitePi _)
  have hint_prod : Integrable (fun ω : CPShell => ∏ j ∈ Finset.range ω.1, h (ω.2 j)) (shellMeasure r) := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun ω => ?_)
    · refine (measurable_from_prod_countable_right fun N => ?_).aestronglyMeasurable
      exact Finset.measurable_prod (Finset.range N) fun j _ => hh_meas.comp (measurable_pi_apply j)
    · rw [norm_prod]
      exact Finset.prod_le_one (fun j _ => norm_nonneg _) (fun j _ => hh_bdd _)
  unfold shellMeasure
  rw [integral_prod _ hint_prod]
  simp_rw [infinitePi_prod_integral _ hh_meas hh_bdd]
  set z : ℂ := ∫ p : ℝ × ℝ, h p ∂unitSquareUnif
  have hz_norm : ‖z‖ ≤ 1 := by
    calc
      ‖z‖ ≤ ∫ p : ℝ × ℝ, ‖h p‖ ∂unitSquareUnif := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : ℝ × ℝ, (1 : ℝ) ∂unitSquareUnif :=
            integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const 1)
              (ae_of_all _ hh_bdd)
      _ = 1 := by simp [probReal_univ]
  have hint_po : Integrable (fun N : ℕ => z ^ N) (poissonMeasure r) := by
    refine Integrable.of_bound (Measurable.of_discrete).aestronglyMeasurable 1 (ae_of_all _ fun N => ?_)
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) hz_norm
  rw [integral_poissonMeasure' hint_po]
  have hpo_eval : ∑' N : ℕ, (Real.exp (-(r : ℝ)) * (r : ℝ) ^ N / (N.factorial : ℝ)) • z ^ N =
      Complex.exp ((r : ℂ) * (z - 1)) := by
    simpa [Complex.real_smul] using poisson_tsum_pow r z
  rw [hpo_eval, ← Complex.exp_add]
  -- Now evaluate z - 1 = ∫ (u, v), (h(u, v) - 1) ∂unitSquareUnif
  have hz_sub : z - 1 = ∑ i : Fin n, ((a i.succ - a i.castSucc : ℝ) : ℂ) *
      ∫ v : ℝ, (Complex.exp (((t i * shellJump α s v : ℝ) : ℂ) * Complex.I) - 1) ∂unitUnif := by
    have h1_eq : (1 : ℂ) = ∫ _ : ℝ × ℝ, (1 : ℂ) ∂unitSquareUnif := by
      rw [integral_const, probReal_univ, Complex.real_smul, Complex.ofReal_one, one_mul]
    have hh_int : Integrable h unitSquareUnif :=
      Integrable.of_bound hh_meas.aestronglyMeasurable 1 (ae_of_all _ hh_bdd)
    have hsub_int : z - 1 = ∫ p : ℝ × ℝ, (h p - 1) ∂unitSquareUnif := by
      dsimp only [z]
      rw [integral_sub hh_int (integrable_const 1), ← h1_eq]
    rw [hsub_int]
    -- Disjointness of half-open intervals (a i.castSucc, a i.succ] gives pointwise sum decomposition
    have hpoint : ∀ p : ℝ × ℝ, h p - 1 =
        ∑ i : Fin n, if a i.castSucc < p.1 ∧ p.1 ≤ a i.succ then
          Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1 else 0 := by
      intro p
      by_cases hex : ∃ i : Fin n, a i.castSucc < p.1 ∧ p.1 ≤ a i.succ
      · rcases hex with ⟨i₀, hi₀⟩
        have huniq : ∀ i : Fin n, i ≠ i₀ → ¬ (a i.castSucc < p.1 ∧ p.1 ≤ a i.succ) := by
          intro i hne hi
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle : a i.succ ≤ a i₀.castSucc := ha_mono (Fin.succ_le_castSucc_iff.mpr hlt)
            linarith [hi.2, hi₀.1]
          · have hle : a i₀.succ ≤ a i.castSucc := ha_mono (Fin.succ_le_castSucc_iff.mpr hgt)
            linarith [hi₀.2, hi.1]
        have hsum1 : (∑ i : Fin n, if a i.castSucc < p.1 ∧ p.1 ≤ a i.succ then
            t i * shellJump α s p.2 else 0) = t i₀ * shellJump α s p.2 := by
          rw [Finset.sum_eq_single i₀]
          · rw [if_pos hi₀]
          · intro i _ hne; rw [if_neg (huniq i hne)]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        have hsum2 : (∑ i : Fin n, if a i.castSucc < p.1 ∧ p.1 ≤ a i.succ then
            Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1 else 0) =
            Complex.exp (((t i₀ * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1 := by
          rw [Finset.sum_eq_single i₀]
          · rw [if_pos hi₀]
          · intro i _ hne; rw [if_neg (huniq i hne)]
          · intro h; exact absurd (Finset.mem_univ i₀) h
        dsimp only [h]
        rw [hsum1, hsum2]
      · push Not at hex
        have hnone : ∀ i : Fin n, ¬ (a i.castSucc < p.1 ∧ p.1 ≤ a i.succ) := fun i h =>
          not_lt.mpr h.2 (hex i h.1)
        have hsum1' : (∑ i : Fin n, if a i.castSucc < p.1 ∧ p.1 ≤ a i.succ then
            t i * shellJump α s p.2 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => if_neg (hnone i)
        have hsum2' : (∑ i : Fin n, if a i.castSucc < p.1 ∧ p.1 ≤ a i.succ then
            Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1 else 0) = 0 :=
          Finset.sum_eq_zero fun i _ => if_neg (hnone i)
        dsimp only [h]
        rw [hsum1', hsum2']
        simp
    simp_rw [hpoint]
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun i _ => ?_
      have hfactor : ∀ p : ℝ × ℝ,
          (if a i.castSucc < p.1 ∧ p.1 ≤ a i.succ then
            Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1 else 0) =
          (Set.Ioc (a i.castSucc) (a i.succ)).indicator (fun _ => (1 : ℂ)) p.1 *
            (Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1) := by
        intro p
        by_cases hp : p.1 ∈ Set.Ioc (a i.castSucc) (a i.succ)
        · rw [Set.indicator_of_mem hp, one_mul, if_pos (Set.mem_Ioc.mp hp)]
        · rw [Set.indicator_of_notMem hp, zero_mul, if_neg (show ¬ (a i.castSucc < p.1 ∧ p.1 ≤ a i.succ) from fun h => hp h)]
      simp_rw [hfactor]
      have hint_fac : Integrable (fun p : ℝ × ℝ =>
          (Set.Ioc (a i.castSucc) (a i.succ)).indicator (fun _ => (1 : ℂ)) p.1 *
            (Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1)) unitSquareUnif := by
        refine Integrable.of_bound ?_ 2 (ae_of_all _ fun p => ?_)
        · exact ((measurable_const.indicator measurableSet_Ioc).comp measurable_fst |>.mul
            ((Complex.continuous_exp.measurable.comp
              ((Complex.continuous_ofReal.measurable.comp
                (measurable_const.mul ((measurable_shellJump α s).comp measurable_snd))).mul measurable_const)).sub
              measurable_const)).aestronglyMeasurable
        · rw [norm_mul]
          have h1 : ‖(Set.Ioc (a i.castSucc) (a i.succ)).indicator (fun _ => (1 : ℂ)) p.1‖ ≤ 1 := by
            by_cases hp : p.1 ∈ Set.Ioc (a i.castSucc) (a i.succ) <;> simp [hp]
          have h2 : ‖Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1‖ ≤ 2 := by
            calc
              _ ≤ ‖Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
              _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
          nlinarith [norm_nonneg ((Set.Ioc (a i.castSucc) (a i.succ)).indicator (fun _ => (1 : ℂ)) p.1),
            norm_nonneg (Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1)]
      unfold unitSquareUnif at hint_fac ⊢
      rw [integral_prod _ hint_fac]
      simp_rw [integral_const_mul]
      rw [integral_mul_const]
      congr 1
      rw [integral_indicator measurableSet_Ioc, integral_const]
      have hvol : (unitUnif.restrict (Set.Ioc (a i.castSucc) (a i.succ))).real Set.univ = a i.succ - a i.castSucc := by
        rw [measureReal_def, Measure.restrict_apply_univ]
        have hhi0 : 0 ≤ a i.castSucc := ha0.trans (ha_mono (Fin.zero_le _))
        have hhi_le : a i.castSucc ≤ a i.succ := ha_mono (i.castSucc_lt_succ).le
        have hhi1 : a i.succ ≤ 1 := (ha_mono (Fin.le_last _)).trans ha1
        have hinter : Set.Ioc (a i.castSucc) (a i.succ) ∩ Set.Ioo (0 : ℝ) 1 =
            Set.Ioo (a i.castSucc) (a i.succ) ∪
              (if a i.succ < 1 ∧ a i.castSucc < a i.succ then {a i.succ} else ∅) := by
          ext u
          simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_union]
          constructor
          · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩
            rcases eq_or_lt_of_le h2 with rfl | hlt
            · right; rw [if_pos ⟨h4, h1⟩]; rfl
            · left; exact ⟨h1, hlt⟩
          · rintro (⟨h1, h2⟩ | h)
            · exact ⟨⟨h1, h2.le⟩, ⟨hhi0.trans_lt h1, h2.trans_le hhi1⟩⟩
            · split_ifs at h with hc
              · subst h; exact ⟨⟨hc.2, le_rfl⟩, ⟨hhi0.trans_lt hc.2, hc.1⟩⟩
              · exact False.elim h
        have hmeas_eq : unitUnif (Set.Ioc (a i.castSucc) (a i.succ)) =
            volume (Set.Ioo (a i.castSucc) (a i.succ)) := by
          rw [unitUnif, Measure.restrict_apply measurableSet_Ioc, hinter]
          have hzero : volume (if a i.succ < 1 ∧ a i.castSucc < a i.succ then ({a i.succ} : Set ℝ) else ∅) = 0 := by
            split_ifs <;> simp
          exact le_antisymm ((measure_union_le _ _).trans (by simp [hzero])) (measure_mono Set.subset_union_left)
        rw [hmeas_eq, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hhi_le)]
      rw [hvol, Complex.real_smul, mul_one]
    · intro i _
      refine Integrable.of_bound ?_ 2 (ae_of_all _ fun p => ?_)
      · have hset : MeasurableSet {u : ℝ | a i.castSucc < u ∧ u ≤ a i.succ} :=
          (measurableSet_lt measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)
        exact (Measurable.ite (measurableSet_preimage measurable_fst hset)
          ((Complex.continuous_exp.measurable.comp
            ((Complex.continuous_ofReal.measurable.comp
              (measurable_const.mul ((measurable_shellJump α s).comp measurable_snd))).mul measurable_const)).sub
            measurable_const)
          measurable_const).aestronglyMeasurable
      · split_ifs
        · calc
            ‖Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I) - 1‖
                ≤ ‖Complex.exp (((t i * shellJump α s p.2 : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ :=
                  norm_sub_le _ _
            _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
        · norm_num
  -- Combine drift + r * (z - 1) into ∑_i (a_{i+1} - a_i) * shellCharExp α s (t i)
  rw [← Complex.exp_sum]
  congr 1
  rw [hz_sub, Finset.mul_sum]
  have hdrift_eq : (((-drift : ℝ) : ℂ) * Complex.I) =
      ∑ i : Fin n, (((a i.succ - a i.castSucc : ℝ) : ℂ)) *
        (-(((r : ℝ) * ∫ v : ℝ, shellJump α s v ∂unitUnif : ℝ) : ℂ) * ((t i : ℂ) * Complex.I)) := by
    dsimp only [drift, shellMean]
    rw [Complex.ofReal_neg, Complex.ofReal_sum, neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hr_coe]
    simp only [Complex.ofReal_mul]
    ring
  rw [hdrift_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcomb :
      ((a i.succ - a i.castSucc : ℝ) : ℂ) *
        (-(((r : ℝ) * ∫ v : ℝ, shellJump α s v ∂unitUnif : ℝ) : ℂ) * ((t i : ℂ) * Complex.I)) +
      (r : ℂ) * (((a i.succ - a i.castSucc : ℝ) : ℂ) *
        ∫ v : ℝ, (Complex.exp (((t i * shellJump α s v : ℝ) : ℂ) * Complex.I) - 1) ∂unitUnif) =
      ((a i.succ - a i.castSucc : ℝ) : ℂ) *
        ((r : ℝ) • ∫ v : ℝ, (Complex.exp (((t i * shellJump α s v : ℝ) : ℂ) * Complex.I) - 1 -
          ((t i * shellJump α s v : ℝ) : ℂ) * Complex.I) ∂unitUnif) := by
    have hint1 : Integrable (fun v : ℝ => Complex.exp (((t i * shellJump α s v : ℝ) : ℂ) * Complex.I) - 1) unitUnif := by
      refine Integrable.of_bound ?_ 2 (ae_of_all _ fun v => ?_)
      · exact ((Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (measurable_const.mul (measurable_shellJump α s))).mul measurable_const)).sub
          measurable_const).aestronglyMeasurable
      · calc
          ‖Complex.exp (((t i * shellJump α s v : ℝ) : ℂ) * Complex.I) - 1‖
              ≤ ‖Complex.exp (((t i * shellJump α s v : ℝ) : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    have hint2 : Integrable (fun v : ℝ => ((t i * shellJump α s v : ℝ) : ℂ) * Complex.I) unitUnif := by
      have h := (integrable_shellJump hα1 s).const_mul (t i)
      have hC : Integrable (fun v : ℝ => ((t i * shellJump α s v : ℝ) : ℂ)) unitUnif :=
        h.ofReal
      exact hC.mul_const Complex.I
    rw [integral_sub hint1 hint2, integral_mul_const]
    have hreal : (∫ v : ℝ, ((t i * shellJump α s v : ℝ) : ℂ) ∂unitUnif) =
        ((t i : ℂ) * ((∫ v : ℝ, shellJump α s v ∂unitUnif : ℝ) : ℂ)) := by
      simp_rw [Complex.ofReal_mul]
      rw [integral_const_mul]
      have hc := Complex.ofRealCLM.integral_comp_comm (integrable_shellJump hα1 s)
      dsimp only [Complex.ofRealCLM_apply] at hc
      rw [hc]
    rw [hreal, Complex.real_smul, Complex.ofReal_mul]
    ring
  rw [hcomb]
  congr 1
  rw [hr_coe]
  have hcov := shellJump_integral_eq (F := ℂ) hα s
    (fun z => Complex.exp (((t i * z : ℝ) : ℂ) * Complex.I) - 1 - ((t i * z : ℝ) : ℂ) * Complex.I)
  simpa [shellCharExp, Complex.real_smul] using hcov

/-- Independence of disjoint increments of a single shell `shellUnitPath α s`. -/
private lemma shellUnitPath_iIndepFun {α : ℝ} (hα1 : 1 < α) (s : ℕ)
    (n : ℕ) (a : Fin (n + 1) → ℝ) (ha_mono : Monotone a) (ha0 : 0 ≤ a 0) (ha1 : a (Fin.last n) ≤ 1) :
    iIndepFun (fun (i : Fin n) (ω : CPShell) =>
      shellUnitPath α s ω (a i.succ) - shellUnitPath α s ω (a i.castSucc))
      (shellMeasure (shellRate α s)) := by
  haveI : IsProbabilityMeasure (shellMeasure (shellRate α s)) := isProbabilityMeasure_shellMeasure _
  let P := shellMeasure (shellRate α s)
  let X : Fin n → CPShell → ℝ := fun i ω =>
    shellUnitPath α s ω (a i.succ) - shellUnitPath α s ω (a i.castSucc)
  have hX_meas : ∀ i : Fin n, Measurable (X i) := fun i =>
    (measurable_shellUnitPath α s _).sub (measurable_shellUnitPath α s _)
  rw [iIndepFun_iff_charFun_pi (fun i => (hX_meas i).aemeasurable)]
  intro t
  have htoLp_meas : Measurable (fun ω : CPShell => WithLp.toLp 2 (fun i : Fin n => X i ω)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).measurable.comp (measurable_pi_lambda _ hX_meas)
  have hlhs : charFun (P.map (fun ω : CPShell => WithLp.toLp 2 (fun i : Fin n => X i ω))) t =
      ∫ ω : CPShell, Complex.exp (((∑ i : Fin n, t i * X i ω : ℝ) : ℂ) * Complex.I) ∂P := by
    rw [charFun_apply]
    have h1 := integral_map (μ := P) htoLp_meas.aemeasurable
      (f := fun y : PiLp 2 (fun _ : Fin n => ℝ) => Complex.exp ((inner ℝ y t : ℂ) * Complex.I))
      (by fun_prop)
    rw [h1]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    have hinner : inner ℝ (WithLp.toLp 2 (fun i : Fin n => X i ω)) t =
        ∑ i : Fin n, t i * X i ω := by
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ => by simp [mul_comm]
    simp [hinner]
  have hrhs : ∏ i : Fin n, charFun (P.map (X i)) (t i) =
      ∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℝ) : ℂ)) * shellCharExp α s (t i)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [charFun_apply_real]
    have h1 := integral_map (μ := P) (hX_meas i).aemeasurable
      (f := fun x : ℝ => Complex.exp ((t i : ℂ) * (x : ℂ) * Complex.I)) (by fun_prop)
    rw [h1]
    let pts : Fin 2 → ℝ := ![a i.castSucc, a i.succ]
    have hpts_mono : Monotone pts := by
      intro p q hpq
      fin_cases p <;> fin_cases q <;> simp_all [pts]
      exact ha_mono (i.castSucc_lt_succ).le
    have hsingle := shellUnitPath_jointCharFun hα1 s 1 pts hpts_mono
      (ha0.trans (ha_mono (Fin.zero_le _))) ((ha_mono (Fin.le_last _)).trans ha1) ![t i]
    simpa [pts, X, P, Fin.sum_univ_one, Fin.prod_univ_one, Complex.ofReal_mul] using hsingle
  rw [hlhs, hrhs]
  exact shellUnitPath_jointCharFun hα1 s n a ha_mono ha0 ha1 (fun i => t i)

/-- Every bounded shell `s + 1` increment has `L²` integrability and mean `0`. -/
private lemma shellUnitPath_succ_L2_and_mean_zero {α : ℝ} (hα1 : 1 < α) (s : ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    let P := shellMeasure (shellRate α (s + 1))
    let X : CPShell → ℝ := fun ω => shellUnitPath α (s + 1) ω b - shellUnitPath α (s + 1) ω a
    Integrable X P ∧ Integrable (fun ω => X ω ^ (2 : ℕ)) P ∧ ∫ ω, X ω ∂P = 0 := by
  have hα : 0 < α := by linarith
  haveI : IsProbabilityMeasure unitUnif := isProbabilityMeasure_unitUnif
  haveI : IsProbabilityMeasure unitSquareUnif := isProbabilityMeasure_unitSquareUnif
  set r : ℝ≥0 := shellRate α (s + 1)
  have hr_coe : (r : ℝ) = shellRateReal α (s + 1) := shellRate_coe hα (s + 1)
  let P := shellMeasure r
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_shellMeasure r
  let X : CPShell → ℝ := fun ω => shellUnitPath α (s + 1) ω b - shellUnitPath α (s + 1) ω a
  have hX_meas : Measurable X := (measurable_shellUnitPath α (s + 1) b).sub (measurable_shellUnitPath α (s + 1) a)
  set C : ℝ := (2 : ℝ) ^ (-(s : ℤ))
  have hC_pos : 0 < C := by positivity
  set D : ℝ := |shellMean α (s + 1) * (b - a)|
  have hX_bound : ∀ ω : CPShell, |X ω| ≤ C * (ω.1 : ℝ) + D := fun ω => by
    dsimp only [X]
    rw [shellUnitPath_sub α (s + 1) ω ha hab hb]
    have hsum_le : |∑ j ∈ Finset.range ω.1,
        if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α (s + 1) (ω.2 j).2 else 0| ≤ C * (ω.1 : ℝ) := by
      calc
        |∑ j ∈ Finset.range ω.1,
            if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α (s + 1) (ω.2 j).2 else 0|
            ≤ ∑ j ∈ Finset.range ω.1,
                |if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α (s + 1) (ω.2 j).2 else 0| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range ω.1, C := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · rw [abs_of_nonneg (shellJump_nonneg hα (s + 1) _)]
                exact shellJump_succ_le hα s _
              · rw [abs_zero]; exact hC_pos.le
        _ = C * (ω.1 : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
    calc
      |(∑ j ∈ Finset.range ω.1,
          if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α (s + 1) (ω.2 j).2 else 0) -
          shellMean α (s + 1) * (b - a)|
          ≤ |∑ j ∈ Finset.range ω.1,
              if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α (s + 1) (ω.2 j).2 else 0| + D :=
            abs_sub _ _
      _ ≤ C * (ω.1 : ℝ) + D := by linarith
  -- Integrability of ω ↦ ω.1 and ω ↦ ω.1^2 on shellMeasure r
  have hint_N : Integrable (fun ω : CPShell => (ω.1 : ℝ)) P := by
    have h1 := (poisson_first_moment r).1
    have h2 := h1.comp_fst (ν := Measure.infinitePi (fun _ : ℕ => unitSquareUnif))
    exact h2
  have hint_N2 : Integrable (fun ω : CPShell => ((ω.1 : ℝ) ^ (2 : ℕ))) P := by
    have h1 := (poisson_second_moment r).1
    exact h1.comp_fst (ν := Measure.infinitePi (fun _ : ℕ => unitSquareUnif))
  have hint_X : Integrable X P := by
    refine ((hint_N.const_mul C).add (integrable_const D)).mono' hX_meas.aestronglyMeasurable
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hX_bound ω)
  have hint_X2 : Integrable (fun ω => X ω ^ (2 : ℕ)) P := by
    refine (((hint_N2.const_mul (2 * C ^ (2 : ℕ)))).add (integrable_const (2 * D ^ (2 : ℕ)))).mono'
      (hX_meas.pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := hX_bound ω
    have h2 : X ω ^ (2 : ℕ) = |X ω| ^ (2 : ℕ) := (sq_abs _).symm
    rw [h2]
    have h3 : |X ω| ^ (2 : ℕ) ≤ (C * (ω.1 : ℝ) + D) ^ (2 : ℕ) :=
      pow_le_pow_left₀ (abs_nonneg _) h1 2
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (C * (ω.1 : ℝ) - D)]
  -- Compute ∫ X = 0 via Fubini on P = (poissonMeasure r).prod (infinitePi _)
  have hmean : ∫ ω, X ω ∂P = 0 := by
    have hX_rew : ∀ ω : CPShell, X ω =
        (∑ j ∈ Finset.range ω.1,
          if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α (s + 1) (ω.2 j).2 else 0) -
        shellMean α (s + 1) * (b - a) := fun ω => shellUnitPath_sub α (s + 1) ω ha hab hb
    simp_rw [hX_rew]
    have hint_sum : Integrable (fun ω : CPShell =>
        ∑ j ∈ Finset.range ω.1,
          if a < (ω.2 j).1 ∧ (ω.2 j).1 ≤ b then shellJump α (s + 1) (ω.2 j).2 else 0) P := by
      have := hint_X.add (integrable_const (shellMean α (s + 1) * (b - a)))
      refine this.congr (ae_of_all _ fun ω => ?_)
      dsimp only [Pi.add_apply]; rw [hX_rew ω]; ring
    rw [integral_sub hint_sum (integrable_const _)]
    simp only [integral_const, probReal_univ, one_smul]
    dsimp only [P, shellMeasure]
    rw [integral_prod _ hint_sum]
    let Q := Measure.infinitePi (fun _ : ℕ => unitSquareUnif)
    haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
    let ξ : ℝ × ℝ → ℝ := fun p => if a < p.1 ∧ p.1 ≤ b then shellJump α (s + 1) p.2 else 0
    have hξ_meas : Measurable ξ := by
      have hset : MeasurableSet {u : ℝ | a < u ∧ u ≤ b} :=
        (measurableSet_lt measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)
      exact Measurable.ite (measurableSet_preimage measurable_fst hset)
        ((measurable_shellJump α (s + 1)).comp measurable_snd) measurable_const
    have hξ_int : Integrable ξ unitSquareUnif := by
      refine Integrable.of_bound hξ_meas.aestronglyMeasurable C (ae_of_all _ fun p => ?_)
      dsimp only [ξ]
      split_ifs
      · rw [Real.norm_eq_abs, abs_of_nonneg (shellJump_nonneg hα (s + 1) _)]
        exact shellJump_succ_le hα s _
      · rw [norm_zero]; exact hC_pos.le
    have hξ_eval : ∫ p : ℝ × ℝ, ξ p ∂unitSquareUnif = (b - a) * ∫ v, shellJump α (s + 1) v ∂unitUnif := by
      have hfac : ∀ p : ℝ × ℝ, ξ p = (Set.Ioc a b).indicator (fun _ => (1 : ℝ)) p.1 * shellJump α (s + 1) p.2 := by
        intro p; dsimp only [ξ]
        by_cases hp : p.1 ∈ Set.Ioc a b
        · rw [Set.indicator_of_mem hp, one_mul, if_pos (Set.mem_Ioc.mp hp)]
        · rw [Set.indicator_of_notMem hp, zero_mul, if_neg (show ¬ (a < p.1 ∧ p.1 ≤ b) from fun h => hp h)]
      simp_rw [hfac]
      unfold unitSquareUnif
      rw [integral_prod_mul]
      congr 1
      rw [integral_indicator measurableSet_Ioc, integral_const, smul_eq_mul, mul_one,
        measureReal_def, Measure.restrict_apply_univ]
      have hinter : Set.Ioc a b ∩ Set.Ioo (0 : ℝ) 1 =
          Set.Ioo a b ∪ (if b < 1 ∧ a < b then {b} else ∅) := by
        ext u; simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_union]
        constructor
        · rintro ⟨⟨h1, h2⟩, ⟨_, h4⟩⟩
          rcases eq_or_lt_of_le h2 with rfl | hlt
          · right; rw [if_pos ⟨h4, h1⟩]; rfl
          · left; exact ⟨h1, hlt⟩
        · rintro (⟨h1, h2⟩ | h)
          · exact ⟨⟨h1, h2.le⟩, ⟨ha.trans_lt h1, h2.trans_le hb⟩⟩
          · split_ifs at h with hc
            · subst h; exact ⟨⟨hc.2, le_rfl⟩, ⟨ha.trans_lt hc.2, hc.1⟩⟩
            · exact False.elim h
      have hmeas_eq : unitUnif (Set.Ioc a b) = volume (Set.Ioo a b) := by
        rw [unitUnif, Measure.restrict_apply measurableSet_Ioc, hinter]
        have hzero : volume (if b < 1 ∧ a < b then ({b} : Set ℝ) else ∅) = 0 := by split_ifs <;> simp
        exact le_antisymm ((measure_union_le _ _).trans (by simp [hzero])) (measure_mono Set.subset_union_left)
      rw [hmeas_eq, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    have hinner : ∀ N : ℕ, (∫ w : ℕ → ℝ × ℝ, (∑ j ∈ Finset.range N, ξ (w j)) ∂Q) =
        (N : ℝ) * ((b - a) * ∫ v, shellJump α (s + 1) v ∂unitUnif) := fun N => by
      rw [integral_finsetSum]
      · have heach : ∀ j : ℕ, ∫ w : ℕ → ℝ × ℝ, ξ (w j) ∂Q = ∫ p : ℝ × ℝ, ξ p ∂unitSquareUnif := fun j => by
          have hmap : Q.map (fun w : ℕ → ℝ × ℝ => w j) = unitSquareUnif := by
            unfold Q; exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => unitSquareUnif) j
          have h1 := integral_map (μ := Q) (measurable_pi_apply j).aemeasurable
            (by rw [hmap]; exact hξ_meas.aestronglyMeasurable)
          rw [hmap] at h1; exact h1.symm
        simp_rw [heach, hξ_eval]
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro j _
        refine Integrable.of_bound (hξ_meas.comp (measurable_pi_apply j)).aestronglyMeasurable C
          (ae_of_all _ fun w => ?_)
        dsimp only [ξ]
        split_ifs
        · rw [Real.norm_eq_abs, abs_of_nonneg (shellJump_nonneg hα (s + 1) _)]
          exact shellJump_succ_le hα s _
        · rw [norm_zero]; exact hC_pos.le
    have hstep : (∫ N : ℕ, (∫ w : ℕ → ℝ × ℝ,
        (∑ j ∈ Finset.range N, if a < (w j).1 ∧ (w j).1 ≤ b then shellJump α (s + 1) (w j).2 else 0) ∂Q)
        ∂(poissonMeasure r)) =
        ∫ N : ℕ, (N : ℝ) * ((b - a) * ∫ v, shellJump α (s + 1) v ∂unitUnif) ∂(poissonMeasure r) :=
      integral_congr_ae (ae_of_all _ fun N => hinner N)
    change (∫ N : ℕ, (∫ w : ℕ → ℝ × ℝ,
        (∑ j ∈ Finset.range N, if a < (w j).1 ∧ (w j).1 ≤ b then shellJump α (s + 1) (w j).2 else 0) ∂Q)
        ∂(poissonMeasure r)) - _ = 0
    rw [hstep, integral_mul_const, (poisson_first_moment r).2, hr_coe]
    unfold shellMean; ring
  exact ⟨hint_X, hint_X2, hmean⟩

/-- Explicit second-moment bound for shell `s + 1` at `t = 1`:
    `E[Y_{s+1}(1)^2] ≤ α * 2^α * (2^{-(2 - α)})^s`. -/
private lemma shellUnitPath_succ_L2_bound {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (s : ℕ) :
    ∫ ω : CPShell, (shellUnitPath α (s + 1) ω 1) ^ (2 : ℕ) ∂(shellMeasure (shellRate α (s + 1))) ≤
      α * (2 : ℝ) ^ α * ((2 : ℝ) ^ (-(2 - α))) ^ s := by
  have hα : 0 < α := by linarith
  haveI : IsProbabilityMeasure unitUnif := isProbabilityMeasure_unitUnif
  haveI : IsProbabilityMeasure unitSquareUnif := isProbabilityMeasure_unitSquareUnif
  set r : ℝ≥0 := shellRate α (s + 1)
  have hr_coe : (r : ℝ) = shellRateReal α (s + 1) := shellRate_coe hα (s + 1)
  let P := shellMeasure r
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_shellMeasure r
  let Q := Measure.infinitePi (fun _ : ℕ => unitSquareUnif)
  haveI : IsProbabilityMeasure Q := by unfold Q; infer_instance
  have hL2 := shellUnitPath_succ_L2_and_mean_zero hα1 s (a := 0) (b := 1) le_rfl (by norm_num) le_rfl
  have hint_sq : Integrable (fun ω : CPShell => (shellUnitPath α (s + 1) ω 1) ^ (2 : ℕ)) P := by
    simpa [shellUnitPath_zero] using hL2.2.1
  let ξ : ℝ × ℝ → ℝ := fun p => if 0 < p.1 ∧ p.1 ≤ 1 then shellJump α (s + 1) p.2 else 0
  set μJ : ℝ := ∫ v : ℝ, shellJump α (s + 1) v ∂unitUnif
  set m2J : ℝ := ∫ v : ℝ, (shellJump α (s + 1) v) ^ (2 : ℕ) ∂unitUnif
  set C : ℝ := (2 : ℝ) ^ (-(s : ℤ))
  have hC_pos : 0 < C := by positivity
  have hξ_meas : Measurable ξ := by
    have hset : MeasurableSet {u : ℝ | 0 < u ∧ u ≤ (1 : ℝ)} :=
      (measurableSet_lt measurable_const measurable_id).inter (measurableSet_le measurable_id measurable_const)
    exact Measurable.ite (measurableSet_preimage measurable_fst hset)
      ((measurable_shellJump α (s + 1)).comp measurable_snd) measurable_const
  have hξ_bdd : ∀ p, ‖ξ p‖ ≤ C := fun p => by
    dsimp only [ξ]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (shellJump_nonneg hα (s + 1) _)]
      exact shellJump_succ_le hα s _
    · rw [norm_zero]; exact hC_pos.le
  -- Compute E[ξ] = μJ and E[ξ^2] = m2J
  have hξ_ae : ∀ᵐ p ∂unitSquareUnif, ξ p = shellJump α (s + 1) p.2 := by
    have h1 : ∀ᵐ u ∂unitUnif, 0 < u ∧ u ≤ (1 : ℝ) := by
      rw [unitUnif, ae_restrict_iff' measurableSet_Ioo]
      exact ae_of_all _ fun u hu => ⟨hu.1, hu.2.le⟩
    have h2 : ∀ᵐ p ∂unitSquareUnif, 0 < p.1 ∧ p.1 ≤ (1 : ℝ) := by
      unfold unitSquareUnif
      exact Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst h1
    filter_upwards [h2] with p hp
    simp [ξ, hp]
  have hEξ : ∫ p : ℝ × ℝ, ξ p ∂unitSquareUnif = μJ := by
    rw [integral_congr_ae hξ_ae]
    unfold unitSquareUnif
    have hint : Integrable (fun p : ℝ × ℝ => shellJump α (s + 1) p.2) (unitUnif.prod unitUnif) :=
      (integrable_shellJump hα1 (s + 1)).comp_snd (μ := unitUnif)
    rw [integral_prod _ hint]
    dsimp only
    rw [integral_const, probReal_univ, one_smul]
  have hEξ2 : ∫ p : ℝ × ℝ, (ξ p) ^ (2 : ℕ) ∂unitSquareUnif = m2J := by
    have hsq_ae : ∀ᵐ p ∂unitSquareUnif, (ξ p) ^ (2 : ℕ) = (shellJump α (s + 1) p.2) ^ (2 : ℕ) := by
      filter_upwards [hξ_ae] with p hp; rw [hp]
    rw [integral_congr_ae hsq_ae]
    unfold unitSquareUnif
    have hint1 : Integrable (fun v : ℝ => (shellJump α (s + 1) v) ^ (2 : ℕ)) unitUnif := by
      refine Integrable.of_bound ((measurable_shellJump α (s + 1)).pow_const 2).aestronglyMeasurable (C ^ (2 : ℕ))
        (ae_of_all _ fun v => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (shellJump_nonneg hα (s + 1) v) (shellJump_succ_le hα s v) 2
    have hint : Integrable (fun p : ℝ × ℝ => (shellJump α (s + 1) p.2) ^ (2 : ℕ)) (unitUnif.prod unitUnif) :=
      hint1.comp_snd (μ := unitUnif)
    rw [integral_prod _ hint]
    dsimp only
    rw [integral_const, probReal_univ, one_smul]
  -- Evaluate E[(∑_{j < N} ξ(w j) - shellMean)^2] for fixed N
  have hind : iIndepFun (fun (j : ℕ) (w : ℕ → ℝ × ℝ) => ξ (w j)) Q := by
    unfold Q
    exact iIndepFun_infinitePi (P := fun _ : ℕ => unitSquareUnif) (X := fun _ p => ξ p) (fun _ => hξ_meas)
  have hmapQ : ∀ j : ℕ, Q.map (fun w : ℕ → ℝ × ℝ => w j) = unitSquareUnif := fun j => by
    unfold Q; exact Measure.infinitePi_map_eval (μ := fun _ : ℕ => unitSquareUnif) j
  have hQ_ξ : ∀ j : ℕ, ∫ w : ℕ → ℝ × ℝ, ξ (w j) ∂Q = μJ := fun j => by
    have h1 := integral_map (μ := Q) (measurable_pi_apply j).aemeasurable
      (by rw [hmapQ j]; exact hξ_meas.aestronglyMeasurable)
    rw [hmapQ j] at h1; rw [← h1, hEξ]
  have hQ_ξ2 : ∀ j : ℕ, ∫ w : ℕ → ℝ × ℝ, (ξ (w j)) ^ (2 : ℕ) ∂Q = m2J := fun j => by
    have h1 := integral_map (μ := Q) (measurable_pi_apply j).aemeasurable
      (f := fun p : ℝ × ℝ => (ξ p) ^ (2 : ℕ))
      (by rw [hmapQ j]; exact (hξ_meas.pow_const 2).aestronglyMeasurable)
    rw [hmapQ j] at h1; rw [← h1, hEξ2]
  have hQ_pair : ∀ i j : ℕ, i ≠ j → ∫ w : ℕ → ℝ × ℝ, ξ (w i) * ξ (w j) ∂Q = μJ * μJ := fun i j hij => by
    have h1 := (hind.indepFun hij).integral_mul_eq_mul_integral
      (hξ_meas.comp (measurable_pi_apply i)).aestronglyMeasurable
      (hξ_meas.comp (measurable_pi_apply j)).aestronglyMeasurable
    change ∫ w : ℕ → ℝ × ℝ, ((fun w : ℕ → ℝ × ℝ => ξ (w i)) * fun w : ℕ → ℝ × ℝ => ξ (w j)) w ∂Q = _
    rw [h1, hQ_ξ i, hQ_ξ j]
  have hinner : ∀ N : ℕ,
      ∫ w : ℕ → ℝ × ℝ, (shellUnitPath α (s + 1) (N, w) 1) ^ (2 : ℕ) ∂Q =
        (N : ℝ) * m2J + ((N : ℝ) ^ (2 : ℕ) - (N : ℝ)) * (μJ ^ (2 : ℕ)) -
        2 * shellMean α (s + 1) * ((N : ℝ) * μJ) + (shellMean α (s + 1)) ^ (2 : ℕ) := by
    intro N
    have hcl1 : clamp01Stable 1 = 1 := by simp [clamp01Stable]
    have hexp : ∀ w : ℕ → ℝ × ℝ,
        (shellUnitPath α (s + 1) (N, w) 1) ^ (2 : ℕ) =
          (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ξ (w i) * ξ (w j)) -
          2 * shellMean α (s + 1) * (∑ j ∈ Finset.range N, ξ (w j)) +
          (shellMean α (s + 1)) ^ (2 : ℕ) := by
      intro w
      unfold shellUnitPath
      rw [hcl1, mul_one]
      have hsq : (∑ j ∈ Finset.range N, ξ (w j)) ^ (2 : ℕ) =
          ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ξ (w i) * ξ (w j) := by
        rw [sq, Finset.sum_mul_sum]
      dsimp only [ξ] at hsq ⊢
      linarith
    simp_rw [hexp]
    have hint_dbl : Integrable (fun w : ℕ → ℝ × ℝ => ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ξ (w i) * ξ (w j)) Q := by
      refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
      refine Integrable.of_bound
        ((hξ_meas.comp (measurable_pi_apply i)).mul (hξ_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
        (C * C) (ae_of_all _ fun w => ?_)
      rw [norm_mul]; exact mul_le_mul (hξ_bdd _) (hξ_bdd _) (norm_nonneg _) hC_pos.le
    have hint_lin : Integrable (fun w : ℕ → ℝ × ℝ => 2 * shellMean α (s + 1) * ∑ j ∈ Finset.range N, ξ (w j)) Q := by
      refine Integrable.const_mul (integrable_finsetSum _ fun j _ => ?_) _
      exact Integrable.of_bound (hξ_meas.comp (measurable_pi_apply j)).aestronglyMeasurable C
        (ae_of_all _ fun w => hξ_bdd _)
    have hint_sub : Integrable (fun w : ℕ → ℝ × ℝ =>
        (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ξ (w i) * ξ (w j)) -
          2 * shellMean α (s + 1) * ∑ j ∈ Finset.range N, ξ (w j)) Q := hint_dbl.sub hint_lin
    rw [integral_add hint_sub (integrable_const _),
      integral_sub hint_dbl hint_lin, integral_const, probReal_univ, one_smul, integral_const_mul]
    have hsum_lin : ∫ w : ℕ → ℝ × ℝ, (∑ j ∈ Finset.range N, ξ (w j)) ∂Q = (N : ℝ) * μJ := by
      rw [integral_finsetSum]
      · simp_rw [hQ_ξ]; rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · intro j _
        exact Integrable.of_bound (hξ_meas.comp (measurable_pi_apply j)).aestronglyMeasurable C
          (ae_of_all _ fun w => hξ_bdd _)
    have hsum_dbl : ∫ w : ℕ → ℝ × ℝ, (∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, ξ (w i) * ξ (w j)) ∂Q =
        (N : ℝ) * m2J + ((N : ℝ) ^ (2 : ℕ) - (N : ℝ)) * (μJ ^ (2 : ℕ)) := by
      rw [integral_finsetSum]
      · have hrow : ∀ i ∈ Finset.range N,
            ∫ w : ℕ → ℝ × ℝ, (∑ j ∈ Finset.range N, ξ (w i) * ξ (w j)) ∂Q =
              m2J + ((N : ℝ) - 1) * (μJ ^ (2 : ℕ)) := by
          intro i hi
          rw [integral_finsetSum]
          · have hsplit : (∑ j ∈ Finset.range N, ∫ w : ℕ → ℝ × ℝ, ξ (w i) * ξ (w j) ∂Q) =
                (∫ w : ℕ → ℝ × ℝ, ξ (w i) * ξ (w i) ∂Q) +
                ∑ j ∈ (Finset.range N).erase i, ∫ w : ℕ → ℝ × ℝ, ξ (w i) * ξ (w j) ∂Q :=
              (Finset.add_sum_erase _ _ hi).symm
            rw [hsplit]
            have hdiag : ∫ w : ℕ → ℝ × ℝ, ξ (w i) * ξ (w i) ∂Q = m2J := by
              simpa [sq] using hQ_ξ2 i
            have hoff : ∑ j ∈ (Finset.range N).erase i, ∫ w : ℕ → ℝ × ℝ, ξ (w i) * ξ (w j) ∂Q =
                ((N : ℝ) - 1) * (μJ ^ (2 : ℕ)) := by
              have hcongr : ∀ j ∈ (Finset.range N).erase i,
                  ∫ w : ℕ → ℝ × ℝ, ξ (w i) * ξ (w j) ∂Q = μJ ^ (2 : ℕ) := by
                intro j hj
                rw [hQ_pair i j (Finset.ne_of_mem_erase hj).symm, sq]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_erase_of_mem hi,
                Finset.card_range, nsmul_eq_mul]
              have hN1 : 1 ≤ N := by
                have := Finset.mem_range.mp hi; omega
              rw [Nat.cast_sub hN1, Nat.cast_one]
            rw [hdiag, hoff]
          · intro j _
            refine Integrable.of_bound
              ((hξ_meas.comp (measurable_pi_apply i)).mul (hξ_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
              (C * C) (ae_of_all _ fun w => ?_)
            rw [norm_mul]; exact mul_le_mul (hξ_bdd _) (hξ_bdd _) (norm_nonneg _) hC_pos.le
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
      · intro i _
        refine integrable_finsetSum _ fun j _ => ?_
        refine Integrable.of_bound
          ((hξ_meas.comp (measurable_pi_apply i)).mul (hξ_meas.comp (measurable_pi_apply j))).aestronglyMeasurable
          (C * C) (ae_of_all _ fun w => ?_)
        rw [norm_mul]; exact mul_le_mul (hξ_bdd _) (hξ_bdd _) (norm_nonneg _) hC_pos.le
    rw [hsum_dbl, hsum_lin]
  -- Now integrate over N ~ poissonMeasure r
  dsimp only [P, shellMeasure]
  rw [integral_prod _ hint_sq]
  have hstep : (∫ N : ℕ, ∫ w : ℕ → ℝ × ℝ, (shellUnitPath α (s + 1) (N, w) 1) ^ (2 : ℕ) ∂Q ∂(poissonMeasure r)) =
      ∫ N : ℕ, ((N : ℝ) * m2J + ((N : ℝ) ^ (2 : ℕ) - (N : ℝ)) * μJ ^ (2 : ℕ) -
        2 * shellMean α (s + 1) * ((N : ℝ) * μJ) + shellMean α (s + 1) ^ (2 : ℕ)) ∂(poissonMeasure r) :=
    integral_congr_ae (ae_of_all _ fun N => hinner N)
  change (∫ N : ℕ, ∫ w : ℕ → ℝ × ℝ, (shellUnitPath α (s + 1) (N, w) 1) ^ (2 : ℕ) ∂Q ∂(poissonMeasure r)) ≤ _
  rw [hstep]
  have h1 := poisson_first_moment r
  have h2 := poisson_second_moment r
  have hcomb : ∫ N : ℕ, ((N : ℝ) * m2J + ((N : ℝ) ^ (2 : ℕ) - (N : ℝ)) * μJ ^ (2 : ℕ) -
      2 * shellMean α (s + 1) * ((N : ℝ) * μJ) + shellMean α (s + 1) ^ (2 : ℕ)) ∂(poissonMeasure r) =
      (r : ℝ) * m2J := by
    have heq_fn : (fun N : ℕ => (N : ℝ) * m2J + ((N : ℝ) ^ (2 : ℕ) - (N : ℝ)) * μJ ^ (2 : ℕ) -
        2 * shellMean α (s + 1) * ((N : ℝ) * μJ) + shellMean α (s + 1) ^ (2 : ℕ)) =
        fun N : ℕ => ((m2J - μJ ^ (2 : ℕ) - 2 * shellMean α (s + 1) * μJ) * (N : ℝ) +
          (μJ ^ (2 : ℕ)) * ((N : ℝ) ^ (2 : ℕ))) + shellMean α (s + 1) ^ (2 : ℕ) := by
      ext N; ring
    have hint_lin2 : Integrable (fun N : ℕ =>
        (m2J - μJ ^ (2 : ℕ) - 2 * shellMean α (s + 1) * μJ) * (N : ℝ) +
          (μJ ^ (2 : ℕ)) * ((N : ℝ) ^ (2 : ℕ))) (poissonMeasure r) :=
      (h1.1.const_mul _).add (h2.1.const_mul _)
    rw [heq_fn, integral_add hint_lin2 (integrable_const _),
      integral_add (h1.1.const_mul _) (h2.1.const_mul _),
      integral_const_mul, integral_const_mul, integral_const, probReal_univ, one_smul, h1.2, h2.2]
    have hsm : shellMean α (s + 1) = (r : ℝ) * μJ := by unfold shellMean; rw [hr_coe]
    rw [hsm]; ring
  rw [hcomb, hr_coe]
  -- Now (r : ℝ) * m2J = ∫_{z ∈ (2^{-(s+1)}, 2^{-s})} α z^{1 - α} dz ≤ α * 2^α * (2^{-(2-α)})^s
  have hcov : shellRateReal α (s + 1) * m2J =
      ∫ z in shellInterval (s + 1), (α * z ^ (-α - 1)) * z ^ (2 : ℕ) := by
    simpa [smul_eq_mul] using shellJump_integral_eq (F := ℝ) hα (s + 1) (fun z => z ^ (2 : ℕ))
  rw [hcov]
  unfold shellInterval
  set a : ℝ := (2 : ℝ) ^ (-(s + 1 : ℤ))
  set b : ℝ := (2 : ℝ) ^ (-(s : ℤ))
  have ha_pos : 0 < a := by positivity
  have hab : a ≤ b := by
    dsimp only [a, b]
    exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  have hdom : ∀ z ∈ Set.Ioo a b, (α * z ^ (-α - 1)) * z ^ (2 : ℕ) ≤ α * a ^ (1 - α) := by
    intro z hz
    have hz_pos : 0 < z := ha_pos.trans hz.1
    have hpow : (α * z ^ (-α - 1)) * z ^ (2 : ℕ) = α * z ^ (1 - α) := by
      rw [mul_assoc, ← Real.rpow_natCast z 2, ← Real.rpow_add hz_pos]
      congr 2; push_cast; ring
    rw [hpow]
    refine mul_le_mul_of_nonneg_left ?_ hα.le
    exact Real.rpow_le_rpow_of_nonpos ha_pos hz.1.le (by linarith)
  have hint_lhs : IntegrableOn (fun z => (α * z ^ (-α - 1)) * z ^ (2 : ℕ)) (Set.Ioo a b) volume := by
    have hcont : ContinuousOn (fun z => (α * z ^ (-α - 1)) * z ^ (2 : ℕ)) (Set.Icc a b) := by
      refine ((continuousOn_const.mul (continuousOn_id.rpow_const fun z hz => Or.inl (ha_pos.trans_le hz.1).ne'))).mul
        (continuousOn_id.pow 2)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hle_const : ∫ z in Set.Ioo a b, (α * z ^ (-α - 1)) * z ^ (2 : ℕ) ≤
      ∫ _ in Set.Ioo a b, (α * a ^ (1 - α)) := by
    refine setIntegral_mono_on hint_lhs (integrableOn_const (by simp [Real.volume_Ioo]))
      measurableSet_Ioo hdom
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] at hle_const
  have hba : b - a ≤ b := by linarith
  have hcalc : (b - a) * (α * a ^ (1 - α)) ≤ α * (2 : ℝ) ^ α * ((2 : ℝ) ^ (-(2 - α))) ^ s := by
    have ha_pow : a ^ (1 - α) = (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ (α - 1)) ^ s := by
      dsimp only [a]
      rw [← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; push_cast; ring
    have hb_pow : b = ((2 : ℝ) ^ (-(1 : ℝ))) ^ s := by
      dsimp only [b]
      rw [← Real.rpow_intCast, ← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    have hprod_pow : b * (α * a ^ (1 - α)) = α * (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ (-(2 - α))) ^ s := by
      rw [hb_pow, ha_pow]
      have hs_comb : ((2 : ℝ) ^ (-(1 : ℝ))) ^ s * ((2 : ℝ) ^ (α - 1)) ^ s = ((2 : ℝ) ^ (-(2 - α))) ^ s := by
        rw [← mul_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 2; ring
      calc
        ((2 : ℝ) ^ (-(1 : ℝ))) ^ s * (α * ((2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ (α - 1)) ^ s))
            = α * (2 : ℝ) ^ (α - 1) * (((2 : ℝ) ^ (-(1 : ℝ))) ^ s * ((2 : ℝ) ^ (α - 1)) ^ s) := by ring
        _ = α * (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ (-(2 - α))) ^ s := by rw [hs_comb]
    have h2_le : (2 : ℝ) ^ (α - 1) ≤ (2 : ℝ) ^ α :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc
      (b - a) * (α * a ^ (1 - α)) ≤ b * (α * a ^ (1 - α)) :=
        mul_le_mul_of_nonneg_right hba (by positivity)
      _ = α * (2 : ℝ) ^ (α - 1) * ((2 : ℝ) ^ (-(2 - α))) ^ s := hprod_pow
      _ ≤ α * (2 : ℝ) ^ α * ((2 : ℝ) ^ (-(2 - α))) ^ s :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2_le hα.le) (by positivity)
  exact hle_const.trans hcalc

end ShellExpectationsAndCharFun

section KolmogorovMaximalAndSummability

/-- Discrete Kolmogorov maximal inequality for independent mean-zero `L²` random variables. -/
private lemma kolmogorov_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin N, Measurable (X i))
    (hint : ∀ i : Fin N, Integrable (X i) P)
    (hint2 : ∀ i : Fin N, Integrable (fun ω => (X i ω) ^ (2 : ℕ)) P)
    (hmean : ∀ i : Fin N, ∫ ω, X i ω ∂P = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    let S : ℕ → Ω → ℝ := fun k ω => ∑ i : Fin N, if i.1 < k then X i ω else 0
    P {ω | ∃ k ≤ N, δ < |S k ω|} ≤ ENNReal.ofReal ((∫ ω, (S N ω) ^ (2 : ℕ) ∂P) / δ ^ (2 : ℕ)) := by
  intro S
  let A : Fin (N + 1) → Set Ω := fun k =>
    {ω | δ < |S k.1 ω| ∧ ∀ j : ℕ, j < k.1 → |S j ω| ≤ δ}
  have hS_meas : ∀ k : ℕ, Measurable (S k) := fun k =>
    Finset.measurable_sum Finset.univ fun i _ => by
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte]; exact hmeas i
      · simp only [hi, ↓reduceIte]; exact measurable_const
  have hA_meas : ∀ k : Fin (N + 1), MeasurableSet (A k) := fun k => by
    refine (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS_meas k.1))).inter ?_
    have heq : {ω : Ω | ∀ j : ℕ, j < k.1 → |S j ω| ≤ δ} =
        ⋂ j : ℕ, ⋂ (_ : j < k.1), {ω : Ω | |S j ω| ≤ δ} := by
      ext ω; simp
    change MeasurableSet {ω : Ω | ∀ j : ℕ, j < k.1 → |S j ω| ≤ δ}
    rw [heq]
    exact MeasurableSet.iInter fun j : ℕ => MeasurableSet.iInter fun (_ : j < k.1) =>
      measurableSet_le (continuous_abs.measurable.comp (hS_meas j)) measurable_const
  have hA_disj : Pairwise (fun k₁ k₂ : Fin (N + 1) => Disjoint (A k₁) (A k₂)) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact not_lt_of_ge (h2.2 k₁.1 hlt) h1.1
    · exact not_lt_of_ge (h1.2 k₂.1 hgt) h2.1
  have hunion : {ω | ∃ k ≤ N, δ < |S k ω|} = ⋃ k : Fin (N + 1), A k := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iUnion, A]
    constructor
    · intro hex
      classical
      have hex' : ∃ k : ℕ, δ < |S k ω| := let ⟨k, _, hk⟩ := hex; ⟨k, hk⟩
      set k₀ := Nat.find hex'
      have hk₀ : δ < |S k₀ ω| := Nat.find_spec hex'
      have hk₀_le : k₀ ≤ N := let ⟨k, hkN, hk⟩ := hex; (Nat.find_min' hex' hk).trans hkN
      refine ⟨⟨k₀, Nat.lt_succ_of_le hk₀_le⟩, hk₀, fun j hj => not_lt.mp (Nat.find_min hex' hj)⟩
    · rintro ⟨k, hk, _⟩
      exact ⟨k.1, Nat.le_of_lt_succ k.2, hk⟩
  -- L² integrability of partial sums
  have hint_S : ∀ k : ℕ, Integrable (S k) P := fun k =>
    integrable_finsetSum Finset.univ fun i _ => by
      by_cases hi : i.1 < k
      · simp only [hi, ↓reduceIte]; exact hint i
      · simp only [hi, ↓reduceIte]; exact integrable_const 0
  have hint_prod_X : ∀ i j : Fin N, Integrable (fun ω => X i ω * X j ω) P := fun i j => by
    refine ((hint2 i).add (hint2 j)).mono' ((hmeas i).mul (hmeas j)).aestronglyMeasurable
      (ae_of_all _ fun ω => ?_)
    change ‖X i ω * X j ω‖ ≤ X i ω ^ (2 : ℕ) + X j ω ^ (2 : ℕ)
    rw [Real.norm_eq_abs, abs_mul]
    have hsq := sq_nonneg (|X i ω| - |X j ω|)
    rw [sub_sq, sq_abs, sq_abs] at hsq
    nlinarith [abs_nonneg (X i ω), abs_nonneg (X j ω)]
  have hint_S2 : ∀ k : ℕ, Integrable (fun ω => (S k ω) ^ (2 : ℕ)) P := fun k => by
    have hexp : ∀ ω, (S k ω) ^ (2 : ℕ) =
        ∑ i : Fin N, ∑ j : Fin N, (if i.1 < k then X i ω else 0) * (if j.1 < k then X j ω else 0) := by
      intro ω; dsimp only [S]; rw [sq, Finset.sum_mul_sum]
    simp_rw [hexp]
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => ?_
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k
    · simp only [hi, hj, ↓reduceIte]; exact hint_prod_X i j
    · simp only [hi, hj, ↓reduceIte, mul_zero]; exact integrable_const 0
    · simp only [hi, hj, ↓reduceIte, zero_mul]; exact integrable_const 0
    · simp only [hi, hj, ↓reduceIte, zero_mul]; exact integrable_const 0
  -- For each k : Fin (N + 1), δ² * P.real (A k) ≤ ∫_{A k} (S N)²
  have hper_k : ∀ k : Fin (N + 1),
      δ ^ (2 : ℕ) * P.real (A k) ≤ ∫ ω in A k, (S N ω) ^ (2 : ℕ) ∂P := by
    intro k
    let T : Ω → ℝ := fun ω => ∑ i : Fin N, if k.1 ≤ i.1 then X i ω else 0
    have hT_meas : Measurable T := Finset.measurable_sum Finset.univ fun i _ => by
      by_cases hi : k.1 ≤ i.1
      · simp only [hi, ↓reduceIte]; exact hmeas i
      · simp only [hi, ↓reduceIte]; exact measurable_const
    have hT_int : Integrable T P := integrable_finsetSum Finset.univ fun i _ => by
      by_cases hi : k.1 ≤ i.1
      · simp only [hi, ↓reduceIte]; exact hint i
      · simp only [hi, ↓reduceIte]; exact integrable_const 0
    have hT_mean : ∫ ω, T ω ∂P = 0 := by
      dsimp only [T]
      rw [integral_finsetSum]
      · refine Finset.sum_eq_zero fun i _ => ?_
        by_cases hi : k.1 ≤ i.1
        · simp only [hi, ↓reduceIte]; exact hmean i
        · simp only [hi, ↓reduceIte, integral_zero]
      · intro i _
        by_cases hi : k.1 ≤ i.1
        · simp only [hi, ↓reduceIte]; exact hint i
        · simp only [hi, ↓reduceIte]; exact integrable_const 0
    have hSN_split : ∀ ω, S N ω = S k.1 ω + T ω := fun ω => by
      dsimp only [S, T]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hiN : i.1 < N := i.2
      simp only [hiN, ↓reduceIte]
      by_cases hik : i.1 < k.1
      · simp [hik, not_le.mpr hik]
      · simp [hik, not_lt.mp hik]
    -- Independence of (A k).indicator (S k.1) and T
    let F_lt : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => i.1 < k.1)
    let F_ge : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => k.1 ≤ i.1)
    have hdisjF : Disjoint F_lt F_ge := by
      rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hind_pair := hind.indepFun_finset F_lt F_ge hdisjF hmeas
    -- Express (A k).indicator (S k.1) as a measurable function of (X i)_{i ∈ F_lt}
    let g_lt : (F_lt → ℝ) → ℝ := fun y =>
      let sAt : ℕ → ℝ := fun m => ∑ i : F_lt, if i.1.1 < m then y i else 0
      if δ < |sAt k.1| ∧ ∀ j ∈ Finset.range k.1, |sAt j| ≤ δ then sAt k.1 else 0
    have hg_lt_meas : Measurable g_lt := by
      have hsAt_meas : ∀ m : ℕ, Measurable (fun y : F_lt → ℝ => ∑ i : F_lt, if i.1.1 < m then y i else 0) :=
        fun m => Finset.measurable_sum Finset.univ fun i _ => by
          by_cases hi : i.1.1 < m
          · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
          · simp only [hi, ↓reduceIte]; exact measurable_const
      have hset : MeasurableSet {y : F_lt → ℝ |
          δ < |∑ i : F_lt, if i.1.1 < k.1 then y i else 0| ∧
          ∀ j ∈ Finset.range k.1, |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ δ} := by
        refine (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hsAt_meas k.1))).inter ?_
        have heq : {y : F_lt → ℝ | ∀ j ∈ Finset.range k.1,
            |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ δ} =
            ⋂ j ∈ (Finset.range k.1 : Set ℕ), {y : F_lt → ℝ | |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ δ} := by
          ext y; simp
        change MeasurableSet {y : F_lt → ℝ | ∀ j ∈ Finset.range k.1,
            |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ δ}
        rw [heq]
        exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
          measurableSet_le (continuous_abs.measurable.comp (hsAt_meas j)) measurable_const
      exact Measurable.ite hset (hsAt_meas k.1) measurable_const
    let g_ge : (F_ge → ℝ) → ℝ := fun y => ∑ i : F_ge, y i
    have hg_ge_meas : Measurable g_ge := Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i
    have hcomp_lt : (A k).indicator (S k.1) = g_lt ∘ (fun ω (i : F_lt) => X i.1 ω) := by
      ext ω
      have hsAt_eq : ∀ m ≤ k.1,
          (∑ i : F_lt, if i.1.1 < m then X i.1 ω else 0) = S m ω := fun m hm => by
        dsimp only [S]
        rw [Finset.sum_coe_sort F_lt (fun i => if i.1 < m then X i ω else 0)]
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases him : i.1 < m
        · have hik : i.1 < k.1 := him.trans_le hm
          simp [him, hik]
        · simp [him]
      have hiff : ω ∈ A k ↔
          (δ < |∑ i : F_lt, if i.1.1 < k.1 then X i.1 ω else 0| ∧
           ∀ j ∈ Finset.range k.1, |∑ i : F_lt, if i.1.1 < j then X i.1 ω else 0| ≤ δ) := by
        simp only [A, Set.mem_setOf_eq, Finset.mem_range]
        rw [hsAt_eq k.1 le_rfl]
        refine and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => ?_
        rw [hsAt_eq j hj.le]
      dsimp only [Function.comp_def, g_lt, Set.indicator]
      by_cases hω : ω ∈ A k
      · rw [if_pos hω, if_pos (hiff.mp hω), hsAt_eq k.1 le_rfl]
      · rw [if_neg hω, if_neg (mt hiff.mpr hω)]
    have hcomp_ge : T = g_ge ∘ (fun ω (i : F_ge) => X i.1 ω) := by
      ext ω
      dsimp only [Function.comp_def, g_ge, T]
      rw [Finset.sum_coe_sort F_ge (fun i => X i ω), Finset.sum_filter]
    have hind_cross : IndepFun ((A k).indicator (S k.1)) T P := by
      rw [hcomp_lt, hcomp_ge]
      exact hind_pair.comp hg_lt_meas hg_ge_meas
    have hcross_zero : ∫ ω in A k, S k.1 ω * T ω ∂P = 0 := by
      rw [← integral_indicator (hA_meas k)]
      have hrew : ∀ ω, (A k).indicator (fun ω => S k.1 ω * T ω) ω =
          ((A k).indicator (S k.1) ω) * T ω := fun ω => by
        by_cases hω : ω ∈ A k <;> simp [hω]
      simp_rw [hrew]
      have hmul := hind_cross.integral_mul_eq_mul_integral
        ((hS_meas k.1).indicator (hA_meas k)).aestronglyMeasurable hT_meas.aestronglyMeasurable
      change ∫ ω, ((A k).indicator (S k.1) * T) ω ∂P = 0
      rw [hmul, hT_mean, mul_zero]
    -- Expand (S N)^2 = (S k)^2 + 2 * (S k) * T + T^2 on A k
    have hint_SkT : IntegrableOn (fun ω => 2 * (S k.1 ω * T ω)) (A k) P := by
      have hprod : Integrable (fun ω => S k.1 ω * T ω) P := by
        have h1 : Integrable (fun ω => (S N ω) ^ (2 : ℕ)) P := hint_S2 N
        have h2 : Integrable (fun ω => (S k.1 ω) ^ (2 : ℕ)) P := hint_S2 k.1
        have h3 : Integrable (fun ω => (T ω) ^ (2 : ℕ)) P := by
          have hexp : ∀ ω, (T ω) ^ (2 : ℕ) = (S N ω - S k.1 ω) ^ (2 : ℕ) := fun ω => by
            rw [hSN_split ω]; ring
          simp_rw [hexp]
          refine ((h1.const_mul 2).add (h2.const_mul 2)).mono'
            (((hS_meas N).sub (hS_meas k.1)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (S N ω + S k.1 ω)]
        refine (h2.add h3).mono' ((hS_meas k.1).mul hT_meas).aestronglyMeasurable (ae_of_all _ fun ω => ?_)
        change ‖S k.1 ω * T ω‖ ≤ S k.1 ω ^ (2 : ℕ) + T ω ^ (2 : ℕ)
        rw [Real.norm_eq_abs, abs_mul]
        have hsq := sq_nonneg (|S k.1 ω| - |T ω|)
        rw [sub_sq, sq_abs, sq_abs] at hsq
        nlinarith [abs_nonneg (S k.1 ω), abs_nonneg (T ω)]
      exact (hprod.const_mul 2).integrableOn
    have hint_T2 : IntegrableOn (fun ω => (T ω) ^ (2 : ℕ)) (A k) P := by
      have h1 := hint_S2 N
      have h2 := hint_S2 k.1
      have hexp : ∀ ω, (T ω) ^ (2 : ℕ) = (S N ω - S k.1 ω) ^ (2 : ℕ) := fun ω => by
        rw [hSN_split ω]; ring
      simp_rw [hexp]
      exact (((h1.const_mul 2).add (h2.const_mul 2)).mono'
        (((hS_meas N).sub (hS_meas k.1)).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω => by
          change ‖(S N ω - S k.1 ω) ^ (2 : ℕ)‖ ≤ 2 * S N ω ^ (2 : ℕ) + 2 * S k.1 ω ^ (2 : ℕ)
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          nlinarith [sq_nonneg (S N ω + S k.1 ω)])).integrableOn
    have hexpand : ∫ ω in A k, (S N ω) ^ (2 : ℕ) ∂P =
        (∫ ω in A k, (S k.1 ω) ^ (2 : ℕ) ∂P) +
        (∫ ω in A k, 2 * (S k.1 ω * T ω) ∂P) +
        (∫ ω in A k, (T ω) ^ (2 : ℕ) ∂P) := by
      have hpt : ∀ ω, (S N ω) ^ (2 : ℕ) =
          (S k.1 ω) ^ (2 : ℕ) + 2 * (S k.1 ω * T ω) + (T ω) ^ (2 : ℕ) := fun ω => by
        rw [hSN_split ω]; ring
      simp_rw [hpt]
      have hint_12 : IntegrableOn (fun ω => (S k.1 ω) ^ (2 : ℕ) + 2 * (S k.1 ω * T ω)) (A k) P :=
        (hint_S2 k.1).integrableOn.add hint_SkT
      rw [integral_add hint_12 hint_T2, integral_add (hint_S2 k.1).integrableOn hint_SkT]
    have hcross2 : ∫ ω in A k, 2 * (S k.1 ω * T ω) ∂P = 0 := by
      rw [integral_const_mul, hcross_zero, mul_zero]
    have hT2_nn : 0 ≤ ∫ ω in A k, (T ω) ^ (2 : ℕ) ∂P :=
      setIntegral_nonneg (hA_meas k) fun ω _ => sq_nonneg _
    have hSk_lb : δ ^ (2 : ℕ) * P.real (A k) ≤ ∫ ω in A k, (S k.1 ω) ^ (2 : ℕ) ∂P := by
      have h1 : ∫ _ in A k, (δ ^ (2 : ℕ)) ∂P ≤ ∫ ω in A k, (S k.1 ω) ^ (2 : ℕ) ∂P := by
        refine setIntegral_mono_on (integrableOn_const (by simp)) (hint_S2 k.1).integrableOn
          (hA_meas k) fun ω hω => ?_
        rw [← sq_abs (S k.1 ω)]
        exact pow_le_pow_left₀ hδ.le hω.1.le 2
      simpa [setIntegral_const, smul_eq_mul, mul_comm] using h1
    linarith
  -- Sum over k : Fin (N + 1)
  have hsum_A : δ ^ (2 : ℕ) * P.real (⋃ k : Fin (N + 1), A k) ≤ ∫ ω, (S N ω) ^ (2 : ℕ) ∂P := by
    have hmeas_union : P.real (⋃ k : Fin (N + 1), A k) = ∑ k : Fin (N + 1), P.real (A k) := by
      rw [measureReal_def, measure_iUnion hA_disj hA_meas, tsum_fintype,
        ENNReal.toReal_sum (fun k _ => measure_ne_top P _)]
      rfl
    have hint_union : ∫ ω in ⋃ k : Fin (N + 1), A k, (S N ω) ^ (2 : ℕ) ∂P =
        ∑ k : Fin (N + 1), ∫ ω in A k, (S N ω) ^ (2 : ℕ) ∂P := by
      rw [integral_iUnion_fintype hA_meas hA_disj (fun _ => (hint_S2 N).integrableOn)]
    calc
      δ ^ (2 : ℕ) * P.real (⋃ k : Fin (N + 1), A k)
          = ∑ k : Fin (N + 1), δ ^ (2 : ℕ) * P.real (A k) := by rw [hmeas_union, Finset.mul_sum]
      _ ≤ ∑ k : Fin (N + 1), ∫ ω in A k, (S N ω) ^ (2 : ℕ) ∂P := Finset.sum_le_sum fun k _ => hper_k k
      _ = ∫ ω in ⋃ k : Fin (N + 1), A k, (S N ω) ^ (2 : ℕ) ∂P := hint_union.symm
      _ ≤ ∫ ω, (S N ω) ^ (2 : ℕ) ∂P :=
            setIntegral_le_integral (hint_S2 N) (ae_of_all _ fun ω => sq_nonneg _)
  rw [hunion]
  have hdiv : P.real (⋃ k : Fin (N + 1), A k) ≤ (∫ ω, (S N ω) ^ (2 : ℕ) ∂P) / δ ^ (2 : ℕ) :=
    (le_div_iff₀ (pow_pos hδ 2)).mpr (by linarith)
  rw [← ENNReal.ofReal_toReal (measure_ne_top P (⋃ k : Fin (N + 1), A k))]
  exact ENNReal.ofReal_le_ofReal hdiv

/-- Right-continuous dyadic approximation: `⌈q * 2^n⌉ / 2^n ∈ [q, 1]`. -/
private def dyadicCeil (n : ℕ) (q : ℚ) : ℝ :=
  ((min (2 ^ n) (Nat.ceil ((q : ℝ) * ((2 ^ n : ℕ) : ℝ))) : ℕ) : ℝ) / ((2 ^ n : ℕ) : ℝ)

private lemma shellUnitPath_right_cont_dyadic (α : ℝ) (s : ℕ) (ω : CPShell)
    {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    Tendsto (fun n : ℕ => shellUnitPath α s ω (dyadicCeil n q)) atTop
      (𝓝 (shellUnitPath α s ω (q : ℝ))) := by
  have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
  have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq1
  have hd_ge : ∀ n : ℕ, (q : ℝ) ≤ dyadicCeil n q := fun n => by
    unfold dyadicCeil
    rw [le_div_iff₀ (by positivity)]
    have hle1 : (q : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by
      nlinarith [show (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) by positivity]
    have hle2 : (q : ℝ) * ((2 ^ n : ℕ) : ℝ) ≤ ((Nat.ceil ((q : ℝ) * ((2 ^ n : ℕ) : ℝ)) : ℕ) : ℝ) :=
      Nat.le_ceil _
    rcases le_total (2 ^ n) (Nat.ceil ((q : ℝ) * ((2 ^ n : ℕ) : ℝ))) with h | h
    · rw [min_eq_left h]; exact hle1
    · rw [min_eq_right h]; exact hle2
  have hd_le : ∀ n : ℕ, dyadicCeil n q ≤ (q : ℝ) + 1 / ((2 ^ n : ℕ) : ℝ) := fun n => by
    unfold dyadicCeil
    have h2n_pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
    have hmin_le : ((min (2 ^ n) (Nat.ceil ((q : ℝ) * ((2 ^ n : ℕ) : ℝ))) : ℕ) : ℝ) ≤
        ((Nat.ceil ((q : ℝ) * ((2 ^ n : ℕ) : ℝ)) : ℕ) : ℝ) := by
      exact_mod_cast min_le_right _ _
    have hceil_lt : ((Nat.ceil ((q : ℝ) * ((2 ^ n : ℕ) : ℝ)) : ℕ) : ℝ) <
        (q : ℝ) * ((2 ^ n : ℕ) : ℝ) + 1 := Nat.ceil_lt_add_one (by positivity)
    rw [div_le_iff₀ h2n_pos]
    have : ((q : ℝ) + 1 / ((2 ^ n : ℕ) : ℝ)) * ((2 ^ n : ℕ) : ℝ) = (q : ℝ) * ((2 ^ n : ℕ) : ℝ) + 1 := by
      field_simp [h2n_pos.ne']
    linarith
  have hd_tend : Tendsto (fun n : ℕ => dyadicCeil n q) atTop (𝓝 (q : ℝ)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ hd_ge hd_le
    have hinv : Tendsto (fun n : ℕ => 1 / ((2 ^ n : ℕ) : ℝ)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ => ((1 / 2 : ℝ) ^ n)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine h1.congr fun n => ?_
      rw [one_div_pow]; push_cast; rfl
    simpa using tendsto_const_nhds.add hinv
  unfold shellUnitPath
  refine Tendsto.sub ?_ ?_
  · refine tendsto_finsetSum (Finset.range ω.1) fun j _ => ?_
    by_cases hj : 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ (q : ℝ)
    · refine tendsto_const_nhds.congr fun n => ?_
      have hjn : 0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ dyadicCeil n q := ⟨hj.1, hj.2.trans (hd_ge n)⟩
      simp [hj, hjn]
    · by_cases hpos : 0 < (ω.2 j).1
      · have hgt : (q : ℝ) < (ω.2 j).1 := not_le.mp fun hle => hj ⟨hpos, hle⟩
        have hev : ∀ᶠ n in atTop, dyadicCeil n q < (ω.2 j).1 :=
          hd_tend.eventually (gt_mem_nhds hgt)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev] with n hn
        have hnot : ¬ (0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ dyadicCeil n q) := fun h => not_lt_of_ge h.2 hn
        simp [hj, hnot]
      · refine tendsto_const_nhds.congr fun n => ?_
        have hnot : ¬ (0 < (ω.2 j).1 ∧ (ω.2 j).1 ≤ dyadicCeil n q) := fun h => hpos h.1
        simp [hj, hnot]
  · have hcont : Continuous (fun t : ℝ => shellMean α s * clamp01Stable t) :=
      continuous_const.mul (continuous_const.max (continuous_const.min continuous_id))
    exact (hcont.tendsto (q : ℝ)).comp hd_tend

/-- Maximal tail bound on `[0, 1] ∩ ℚ` for shell `s + 1`. -/
private lemma shellUnitPath_sup_tail_le {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (s : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    shellMeasure (shellRate α (s + 1))
      {ω : CPShell | ∃ q ∈ Set.Icc (0 : ℚ) 1, δ < |shellUnitPath α (s + 1) ω (q : ℝ)|} ≤
      ENNReal.ofReal ((α * (2 : ℝ) ^ α * ((2 : ℝ) ^ (-(2 - α))) ^ s) / δ ^ (2 : ℕ)) := by
  let P := shellMeasure (shellRate α (s + 1))
  haveI : IsProbabilityMeasure P := isProbabilityMeasure_shellMeasure _
  let D : ℕ → Set CPShell := fun n =>
    {ω : CPShell | ∃ k : ℕ, k ≤ 2 ^ n ∧ δ < |shellUnitPath α (s + 1) ω ((k : ℝ) / ((2 ^ n : ℕ) : ℝ))|}
  have hsub : {ω : CPShell | ∃ q ∈ Set.Icc (0 : ℚ) 1, δ < |shellUnitPath α (s + 1) ω (q : ℝ)|} ⊆
      ⋃ n : ℕ, D n := by
    intro ω hω
    rcases hω with ⟨q, ⟨hq0, hq1⟩, hgt⟩
    have htend := (continuous_abs.tendsto _).comp (shellUnitPath_right_cont_dyadic α (s + 1) ω hq0 hq1)
    have hev : ∀ᶠ n in atTop, δ < |shellUnitPath α (s + 1) ω (dyadicCeil n q)| :=
      htend.eventually (lt_mem_nhds hgt)
    rcases hev.exists with ⟨n, hn⟩
    refine Set.mem_iUnion.mpr ⟨n, min (2 ^ n) (Nat.ceil ((q : ℝ) * ((2 ^ n : ℕ) : ℝ))), min_le_left _ _, hn⟩
  have hD_mono : Monotone D := by
    intro n₁ n₂ hle ω hω
    rcases hω with ⟨k, hk, hgt⟩
    refine ⟨k * 2 ^ (n₂ - n₁), ?_, ?_⟩
    · calc
        k * 2 ^ (n₂ - n₁) ≤ 2 ^ n₁ * 2 ^ (n₂ - n₁) := Nat.mul_le_mul_right _ hk
        _ = 2 ^ n₂ := by rw [← pow_add, Nat.add_sub_of_le hle]
    · have heq : ((k * 2 ^ (n₂ - n₁) : ℕ) : ℝ) / ((2 ^ n₂ : ℕ) : ℝ) =
          (k : ℝ) / ((2 ^ n₁ : ℕ) : ℝ) := by
        have hpow : 2 ^ n₂ = 2 ^ n₁ * 2 ^ (n₂ - n₁) := by rw [← pow_add, Nat.add_sub_of_le hle]
        rw [hpow]; push_cast
        have hne : (2 : ℝ) ^ (n₂ - n₁) ≠ 0 := by positivity
        field_simp [hne]
      rwa [heq]
  have hper_n : ∀ n : ℕ, P (D n) ≤
      ENNReal.ofReal ((α * (2 : ℝ) ^ α * ((2 : ℝ) ^ (-(2 - α))) ^ s) / δ ^ (2 : ℕ)) := by
    intro n
    let N : ℕ := 2 ^ n
    let a : Fin (N + 1) → ℝ := fun i => (i.1 : ℝ) / (N : ℝ)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp only [N]; positivity
    have ha_mono : Monotone a := fun i j hij =>
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) hN_pos.le
    have ha0 : 0 ≤ a 0 := by simp [a]
    have ha1 : a (Fin.last N) ≤ 1 := by simp [a]
    let X : Fin N → CPShell → ℝ := fun i ω =>
      shellUnitPath α (s + 1) ω (a i.succ) - shellUnitPath α (s + 1) ω (a i.castSucc)
    have hind := shellUnitPath_iIndepFun hα1 (s + 1) N a ha_mono ha0 ha1
    have hmeas : ∀ i : Fin N, Measurable (X i) := fun i =>
      (measurable_shellUnitPath α (s + 1) _).sub (measurable_shellUnitPath α (s + 1) _)
    have hprops : ∀ i : Fin N, Integrable (X i) P ∧ Integrable (fun ω => (X i ω) ^ (2 : ℕ)) P ∧
        ∫ ω, X i ω ∂P = 0 := fun i =>
      shellUnitPath_succ_L2_and_mean_zero hα1 s (ha0.trans (ha_mono (Fin.zero_le _)))
        (ha_mono (i.castSucc_lt_succ).le) ((ha_mono (Fin.le_last _)).trans ha1)
    have hkol := kolmogorov_maximal_ineq hind hmeas (fun i => (hprops i).1)
      (fun i => (hprops i).2.1) (fun i => (hprops i).2.2) hδ
    have htele : ∀ (k : ℕ) (hk : k ≤ N) (ω : CPShell),
        (∑ i : Fin N, if i.1 < k then X i ω else 0) =
          shellUnitPath α (s + 1) ω ((k : ℝ) / (N : ℝ)) := by
      intro k hk ω
      induction k with
      | zero => simp [shellUnitPath_zero]
      | succ k ih =>
        have hkN : k < N := Nat.lt_of_succ_le hk
        have hstep : (∑ i : Fin N, if i.1 < k + 1 then X i ω else 0) =
            (∑ i : Fin N, if i.1 < k then X i ω else 0) + X ⟨k, hkN⟩ ω := by
          have hpt : ∀ i : Fin N,
              (if i.1 < k + 1 then X i ω else 0) =
                (if i.1 < k then X i ω else 0) + (if i = ⟨k, hkN⟩ then X i ω else 0) := by
            intro i
            by_cases hik : i.1 < k
            · have hne : i ≠ ⟨k, hkN⟩ := fun h => Nat.ne_of_lt hik (congrArg Fin.val h)
              simp [hik, Nat.lt_succ_of_lt hik, hne]
            · by_cases heq : i = ⟨k, hkN⟩
              · subst heq; simp
              · have hne_val : i.1 ≠ k := fun h => heq (Fin.ext h)
                have hnot : ¬ (i.1 < k + 1) := by omega
                simp [hik, heq, hnot]
          simp_rw [hpt]
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [hstep, ih (Nat.le_of_lt hkN)]
        dsimp only [X, a]
        simp only [Fin.val_succ, Fin.val_castSucc]
        ring
    have hD_eq : D n = {ω : CPShell | ∃ k ≤ N, δ < |∑ i : Fin N, if i.1 < k then X i ω else 0|} := by
      ext ω; simp only [D, Set.mem_setOf_eq]
      refine exists_congr fun k => and_congr_right fun hk => ?_
      rw [htele k hk ω]
    have hSN_eq : ∀ ω : CPShell, (∑ i : Fin N, if i.1 < N then X i ω else 0) =
        shellUnitPath α (s + 1) ω 1 := fun ω => by
      rw [htele N le_rfl ω, div_self hN_pos.ne']
    rw [hD_eq]
    refine hkol.trans ?_
    have hint_eq : (∫ ω : CPShell, (∑ i : Fin N, if i.1 < N then X i ω else 0) ^ (2 : ℕ) ∂P) =
        ∫ ω : CPShell, (shellUnitPath α (s + 1) ω 1) ^ (2 : ℕ) ∂P :=
      integral_congr_ae (ae_of_all _ fun ω => by dsimp only; rw [hSN_eq ω])
    change ENNReal.ofReal ((∫ ω : CPShell, (∑ i : Fin N, if i.1 < N then X i ω else 0) ^ (2 : ℕ) ∂P) / δ ^ (2 : ℕ)) ≤ _
    rw [hint_eq]
    refine ENNReal.ofReal_le_ofReal ?_
    exact div_le_div_of_nonneg_right (shellUnitPath_succ_L2_bound hα1 hα2 s) (pow_nonneg hδ.le 2)
  calc
    P {ω : CPShell | ∃ q ∈ Set.Icc (0 : ℚ) 1, δ < |shellUnitPath α (s + 1) ω (q : ℝ)|}
        ≤ P (⋃ n : ℕ, D n) := measure_mono hsub
    _ = ⨆ n : ℕ, P (D n) := hD_mono.measure_iUnion
    _ ≤ ENNReal.ofReal ((α * (2 : ℝ) ^ α * ((2 : ℝ) ^ (-(2 - α))) ^ s) / δ ^ (2 : ℕ)) :=
          iSup_le hper_n

/-- Full sample space for the stitched `α`-stable Lévy process (`1 < α < 2`):
    independent shells `(m, s) : ℕ × ℕ` across unit time blocks `m` and dyadic jump shells `s`. -/
abbrev StableSpace := (ℕ × ℕ) → CPShell

/-- Product probability measure on `StableSpace`. -/
def stableMeasure (α : ℝ) : Measure StableSpace :=
  Measure.infinitePi (fun p : ℕ × ℕ => shellMeasure (shellRate α p.2))

private lemma isProbabilityMeasure_stableMeasure (α : ℝ) :
    IsProbabilityMeasure (stableMeasure α) := by
  haveI : ∀ p : ℕ × ℕ, IsProbabilityMeasure (shellMeasure (shellRate α p.2)) :=
    fun p => isProbabilityMeasure_shellMeasure _
  unfold stableMeasure
  infer_instance

/-- Almost surely, for every unit block `m : ℕ`, the small-jump shells `s ≥ 1` are
    uniformly summable on `[0, 1] ∩ ℚ`. -/
private lemma stable_shells_summable_ae {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∀ᵐ ω ∂(stableMeasure α), ∀ m : ℕ, ∃ B : ℕ → ℝ, Summable B ∧
      ∀ s : ℕ, ∀ q ∈ Set.Icc (0 : ℚ) 1, |shellUnitPath α (s + 1) (ω (m, s + 1)) (q : ℝ)| ≤ B s := by
  haveI : ∀ p : ℕ × ℕ, IsProbabilityMeasure (shellMeasure (shellRate α p.2)) :=
    fun p => isProbabilityMeasure_shellMeasure _
  haveI : IsProbabilityMeasure (stableMeasure α) := isProbabilityMeasure_stableMeasure α
  rw [ae_all_iff]
  intro m
  set ρ : ℝ := (2 : ℝ) ^ (-(2 - α) / 4)
  have hρ_pos : 0 < ρ := by positivity
  have hρ_lt : ρ < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  let E : ℕ → Set StableSpace := fun s =>
    {ω : StableSpace | ∃ q ∈ Set.Icc (0 : ℚ) 1, ρ ^ s < |shellUnitPath α (s + 1) (ω (m, s + 1)) (q : ℝ)|}
  have hsum_fin : ∑' s : ℕ, stableMeasure α (E s) ≠ ∞ := by
    have hper_s : ∀ s : ℕ, stableMeasure α (E s) ≤
        ENNReal.ofReal ((α * (2 : ℝ) ^ α) * (ρ ^ (2 : ℕ)) ^ s) := by
      intro s
      have hmap : (stableMeasure α).map (fun ω : StableSpace => ω (m, s + 1)) =
          shellMeasure (shellRate α (s + 1)) := by
        unfold stableMeasure
        exact Measure.infinitePi_map_eval (μ := fun p : ℕ × ℕ => shellMeasure (shellRate α p.2)) (m, s + 1)
      let S_set : Set CPShell :=
        {c : CPShell | ∃ q ∈ Set.Icc (0 : ℚ) 1, ρ ^ s < |shellUnitPath α (s + 1) c (q : ℝ)|}
      have hS_meas : MeasurableSet S_set := by
        have heq : S_set = ⋃ q : ℚ, ⋃ (_ : q ∈ Set.Icc (0 : ℚ) 1),
            {c : CPShell | ρ ^ s < |shellUnitPath α (s + 1) c (q : ℝ)|} := by
          ext c; simp [S_set]
        rw [heq]
        exact MeasurableSet.iUnion fun q => MeasurableSet.iUnion fun _ =>
          measurableSet_lt measurable_const (continuous_abs.measurable.comp (measurable_shellUnitPath α (s + 1) (q : ℝ)))
      have hmeas_eq : stableMeasure α (E s) = shellMeasure (shellRate α (s + 1)) S_set := by
        have h1 := Measure.map_apply (μ := stableMeasure α) (s := S_set)
          (measurable_pi_apply (m, s + 1)) hS_meas
        rw [hmap] at h1
        exact h1.symm
      rw [hmeas_eq]
      refine (shellUnitPath_sup_tail_le hα1 hα2 s (pow_pos hρ_pos s)).trans ?_
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      have hratio : ((2 : ℝ) ^ (-(2 - α))) ^ s / (ρ ^ s) ^ (2 : ℕ) = (ρ ^ (2 : ℕ)) ^ s := by
        rw [← pow_mul, mul_comm s 2, pow_mul, ← div_pow]
        congr 1
        dsimp only [ρ]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
        congr 1; push_cast; ring
      rw [mul_div_assoc, hratio]
    have hρ2_lt : ρ ^ (2 : ℕ) < 1 := by nlinarith
    have hsumm : Summable (fun s : ℕ => (α * (2 : ℝ) ^ α) * (ρ ^ (2 : ℕ)) ^ s) :=
      (summable_geometric_of_lt_one (by positivity) hρ2_lt).mul_left _
    have hle : ∑' s : ℕ, stableMeasure α (E s) ≤
        ENNReal.ofReal (∑' s : ℕ, (α * (2 : ℝ) ^ α) * (ρ ^ (2 : ℕ)) ^ s) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsumm]
      exact ENNReal.tsum_le_tsum hper_s
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  filter_upwards [ae_eventually_notMem hsum_fin] with ω hω
  rw [Filter.eventually_atTop] at hω
  rcases hω with ⟨S₀, hS₀⟩
  let B : ℕ → ℝ := fun s =>
    if s < S₀ then ((ω (m, s + 1)).1 : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) + |shellMean α (s + 1)|
    else ρ ^ s
  have hB_summ : Summable B := by
    have hgeom : Summable (fun s : ℕ => ρ ^ s) := summable_geometric_of_lt_one hρ_pos.le hρ_lt
    rw [← summable_nat_add_iff S₀] at hgeom ⊢
    refine hgeom.congr fun s => ?_
    simp [B, show ¬ (s + S₀ < S₀) by omega]
  refine ⟨B, hB_summ, fun s q hq => ?_⟩
  by_cases hs : s < S₀
  · simp only [B, hs, ↓reduceIte]
    have hα : 0 < α := by linarith
    unfold shellUnitPath
    have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq.1
    have hq1' : (q : ℝ) ≤ 1 := by exact_mod_cast hq.2
    have hcl : clamp01Stable (q : ℝ) = (q : ℝ) := by
      unfold clamp01Stable; rw [min_eq_right hq1', max_eq_right hq0']
    rw [hcl]
    have hsum_le : |∑ j ∈ Finset.range (ω (m, s + 1)).1,
        if 0 < ((ω (m, s + 1)).2 j).1 ∧ ((ω (m, s + 1)).2 j).1 ≤ (q : ℝ) then
          shellJump α (s + 1) ((ω (m, s + 1)).2 j).2 else 0| ≤
        ((ω (m, s + 1)).1 : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) := by
      calc
        _ ≤ ∑ j ∈ Finset.range (ω (m, s + 1)).1,
              |if 0 < ((ω (m, s + 1)).2 j).1 ∧ ((ω (m, s + 1)).2 j).1 ≤ (q : ℝ) then
                shellJump α (s + 1) ((ω (m, s + 1)).2 j).2 else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j ∈ Finset.range (ω (m, s + 1)).1, (2 : ℝ) ^ (-(s : ℤ)) := by
              refine Finset.sum_le_sum fun j _ => ?_
              split_ifs
              · rw [abs_of_nonneg (shellJump_nonneg hα (s + 1) _)]
                exact shellJump_succ_le hα s _
              · rw [abs_zero]; positivity
        _ = ((ω (m, s + 1)).1 : ℝ) * (2 : ℝ) ^ (-(s : ℤ)) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hdrift_le : |shellMean α (s + 1) * (q : ℝ)| ≤ |shellMean α (s + 1)| := by
      rw [abs_mul, abs_of_nonneg hq0']
      exact mul_le_of_le_one_right (abs_nonneg _) hq1'
    exact (abs_sub _ _).trans (add_le_add hsum_le hdrift_le)
  · simp only [B, hs, ↓reduceIte]
    have hnot : ω ∉ E s := hS₀ s (Nat.le_of_not_lt hs)
    simp only [E, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hnot
    exact hnot q hq

end KolmogorovMaximalAndSummability

section StitchedStableAndExistence

/-- Full stitched `α`-stable path on `ℚ`: `0` on `q ≤ 0`, and sum of unit blocks plus
    the fractional block on `q > 0`. -/
def stitchedStable (α : ℝ) (ω : StableSpace) (q : ℚ) : ℝ :=
  if q ≤ 0 then 0
  else
    let m := Nat.floor (q : ℝ)
    let r := (q : ℝ) - (m : ℝ)
    (∑ j ∈ Finset.range m, ∑' s : ℕ, shellUnitPath α s (ω (j, s)) 1) +
      (∑' s : ℕ, shellUnitPath α s (ω (m, s)) r)

/-- Truncated stitched path keeping only shells `0, 1, ..., K`. -/
def stitchedStableTrunc (α : ℝ) (K : ℕ) (ω : StableSpace) (q : ℚ) : ℝ :=
  if q ≤ 0 then 0
  else
    let m := Nat.floor (q : ℝ)
    let r := (q : ℝ) - (m : ℝ)
    (∑ j ∈ Finset.range m, ∑ s ∈ Finset.range (K + 1), shellUnitPath α s (ω (j, s)) 1) +
      (∑ s ∈ Finset.range (K + 1), shellUnitPath α s (ω (m, s)) r)

/-- Exact increment decomposition of `stitchedStableTrunc` across blocks `0, ..., M - 1`. -/
private lemma stitchedStableTrunc_eq_blockSum (α : ℝ) (K M : ℕ) (ω : StableSpace)
    {q : ℚ} (hq0 : 0 ≤ q) (hqM : (q : ℝ) ≤ (M : ℝ)) :
    stitchedStableTrunc α K ω q =
      ∑ m ∈ Finset.range M, ∑ s ∈ Finset.range (K + 1),
        shellUnitPath α s (ω (m, s)) (clamp01Stable ((q : ℝ) - (m : ℝ))) := by
  by_cases hq_zero : q ≤ 0
  · have hq_eq : q = 0 := le_antisymm hq_zero hq0
    subst hq_eq
    simp only [stitchedStableTrunc, le_rfl, ↓reduceIte, Rat.cast_zero]
    symm
    refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun s _ => ?_
    have hcl : clamp01Stable ((0 : ℝ) - (m : ℝ)) = 0 := by
      unfold clamp01Stable
      have hm : (0 : ℝ) - (m : ℝ) ≤ 0 := by linarith [Nat.cast_nonneg (α := ℝ) m]
      rw [min_eq_right (hm.trans (by norm_num)), max_eq_left hm]
    rw [hcl, shellUnitPath_zero]
  · simp only [stitchedStableTrunc, hq_zero, ↓reduceIte]
    set k : ℕ := Nat.floor (q : ℝ)
    have hk_le : (k : ℝ) ≤ (q : ℝ) := Nat.floor_le (by exact_mod_cast hq0)
    have hlt_k1 : (q : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one (q : ℝ)
    rcases eq_or_lt_of_le hqM with hEq | hLt
    · -- q = M, so k = M and r = 0
      have hkM : k = M := by
        dsimp only [k]; rw [hEq, Nat.floor_natCast]
      have hzero : ∀ s, shellUnitPath α s (ω (k, s)) ((q : ℝ) - (k : ℝ)) = 0 := fun s => by
        rw [hEq, hkM, sub_self, shellUnitPath_zero]
      simp_rw [hzero, Finset.sum_const_zero, add_zero, hkM]
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun s _ => ?_
      have hm_lt : m < M := Finset.mem_range.mp hm
      have hge1 : (1 : ℝ) ≤ (q : ℝ) - (m : ℝ) := by
        rw [hEq]
        have : (m : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hm_lt
        linarith
      have hcl : clamp01Stable ((q : ℝ) - (m : ℝ)) = 1 := by
        unfold clamp01Stable; rw [min_eq_left hge1, max_eq_right (by norm_num)]
      rw [hcl]
    · have hk_lt_M : k < M := by
        have h1 : (k : ℝ) < (M : ℝ) := hk_le.trans_lt hLt
        exact_mod_cast h1
      have hsplit : (∑ m ∈ Finset.range M, ∑ s ∈ Finset.range (K + 1),
          shellUnitPath α s (ω (m, s)) (clamp01Stable ((q : ℝ) - (m : ℝ)))) =
          (∑ m ∈ Finset.range k, ∑ s ∈ Finset.range (K + 1),
            shellUnitPath α s (ω (m, s)) (clamp01Stable ((q : ℝ) - (m : ℝ)))) +
          (∑ s ∈ Finset.range (K + 1),
            shellUnitPath α s (ω (k, s)) (clamp01Stable ((q : ℝ) - (k : ℝ)))) +
          (∑ m ∈ Finset.Ico (k + 1) M, ∑ s ∈ Finset.range (K + 1),
            shellUnitPath α s (ω (m, s)) (clamp01Stable ((q : ℝ) - (m : ℝ)))) := by
        have h1 : Finset.range M = Finset.range (k + 1) ∪ Finset.Ico (k + 1) M := by
          ext m; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (k + 1)) (Finset.Ico (k + 1) M) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        rw [h1, Finset.sum_union hdisj, Finset.sum_range_succ]
      rw [hsplit]
      have hleft : (∑ m ∈ Finset.range k, ∑ s ∈ Finset.range (K + 1),
          shellUnitPath α s (ω (m, s)) (clamp01Stable ((q : ℝ) - (m : ℝ)))) =
          ∑ m ∈ Finset.range k, ∑ s ∈ Finset.range (K + 1), shellUnitPath α s (ω (m, s)) 1 := by
        refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun s _ => ?_
        have hge1 : (1 : ℝ) ≤ (q : ℝ) - (m : ℝ) := by
          have : (m : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
          linarith
        have hcl : clamp01Stable ((q : ℝ) - (m : ℝ)) = 1 := by
          unfold clamp01Stable; rw [min_eq_left hge1, max_eq_right (by norm_num)]
        rw [hcl]
      have hmid : clamp01Stable ((q : ℝ) - (k : ℝ)) = (q : ℝ) - (k : ℝ) := by
        unfold clamp01Stable
        rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hright : (∑ m ∈ Finset.Ico (k + 1) M, ∑ s ∈ Finset.range (K + 1),
          shellUnitPath α s (ω (m, s)) (clamp01Stable ((q : ℝ) - (m : ℝ)))) = 0 := by
        refine Finset.sum_eq_zero fun m hm => Finset.sum_eq_zero fun s _ => ?_
        have hm_ge : (k : ℝ) + 1 ≤ (m : ℝ) := by
          have := (Finset.mem_Ico.mp hm).1; exact_mod_cast this
        have hle0 : (q : ℝ) - (m : ℝ) ≤ 0 := by linarith
        have hcl : clamp01Stable ((q : ℝ) - (m : ℝ)) = 0 := by
          unfold clamp01Stable
          rw [min_eq_right (hle0.trans (by norm_num)), max_eq_left hle0]
        rw [hcl, shellUnitPath_zero]
      rw [hleft, hmid, hright, add_zero]

/-- Sum of `shellCharExp` over `s = 0, ..., K` equals the integral over `Set.Ioi (2^{-K})`. -/
private lemma shellCharExp_sum_eq {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (K : ℕ) (u : ℝ) :
    ∑ s ∈ Finset.range (K + 1), shellCharExp α s u =
      ∫ z in Set.Ioi ((2 : ℝ) ^ (-(K : ℤ))),
        ((α * z ^ (-α - 1) : ℝ) : ℂ) *
          (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I) := by
  have hint_all : IntegrableOn (fun z : ℝ =>
      ((α * z ^ (-α - 1) : ℝ) : ℂ) *
        (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I))
      (Set.Ioi 0) volume := (characteristicExponent_stable_bounds hα1 hα2 u).1
  induction K with
  | zero =>
    simp [shellCharExp, shellInterval]
  | succ K ih =>
    rw [Finset.sum_range_succ, ih]
    unfold shellCharExp shellInterval
    set a : ℝ := (2 : ℝ) ^ (-(K + 1 : ℤ))
    set b : ℝ := (2 : ℝ) ^ (-(K : ℤ))
    have ha_pos : 0 < a := by positivity
    have hab : a < b := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
    have hdisj : Disjoint (Set.Ioi b) (Set.Ioo a b) := by
      rw [Set.disjoint_left]; intro z h1 h2; exact not_lt_of_ge h2.2.le h1
    have hint1 : IntegrableOn (fun z : ℝ =>
        ((α * z ^ (-α - 1) : ℝ) : ℂ) *
          (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I))
        (Set.Ioi b) volume :=
      hint_all.mono_set (Set.Ioi_subset_Ioi (ha_pos.trans hab).le)
    have hint2 : IntegrableOn (fun z : ℝ =>
        ((α * z ^ (-α - 1) : ℝ) : ℂ) *
          (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I))
        (Set.Ioo a b) volume :=
      hint_all.mono_set fun z hz => ha_pos.trans hz.1
    rw [← setIntegral_union hdisj measurableSet_Ioo hint1 hint2]
    refine setIntegral_congr_set ?_
    have hunion : Set.Ioi b ∪ Set.Ioo a b = Set.Ioi a \ {b} := by
      ext z
      simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact ⟨hab.trans h, h.ne'⟩
        · exact ⟨h1, h2.ne⟩
      · rintro ⟨h1, hne⟩
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inr ⟨h1, hlt⟩
        · exact Or.inl hgt
    rw [hunion]
    exact sdiff_ae_eq_self.mpr (measure_mono_null Set.inter_subset_right (by simp))

/-- Convergence of the truncated shell characteristic exponents to `characteristicExponent α u`. -/
private lemma shellCharExp_sum_tendsto {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (u : ℝ) :
    Tendsto (fun K : ℕ => ∑ s ∈ Finset.range (K + 1), shellCharExp α s u) atTop
      (𝓝 (characteristicExponent α u)) := by
  let g : ℝ → ℂ := fun z =>
    ((α * z ^ (-α - 1) : ℝ) : ℂ) *
      (Complex.exp (((u * z : ℝ) : ℂ) * Complex.I) - 1 - ((u * z : ℝ) : ℂ) * Complex.I)
  have hint_all : IntegrableOn g (Set.Ioi 0) volume :=
    (characteristicExponent_stable_bounds hα1 hα2 u).1
  have hce : characteristicExponent α u = ∫ z in Set.Ioi (0 : ℝ), g z := by
    unfold characteristicExponent; rw [if_pos hα2]
  rw [hce]
  have hrew : ∀ K : ℕ, ∑ s ∈ Finset.range (K + 1), shellCharExp α s u =
      ∫ z in Set.Ioi (0 : ℝ), (Set.Ioi ((2 : ℝ) ^ (-(K : ℤ)))).indicator g z := fun K => by
    rw [shellCharExp_sum_eq hα1 hα2 K u, setIntegral_indicator measurableSet_Ioi]
    have hinter : Set.Ioi (0 : ℝ) ∩ Set.Ioi ((2 : ℝ) ^ (-(K : ℤ))) = Set.Ioi ((2 : ℝ) ^ (-(K : ℤ))) :=
      Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by positivity))
    rw [hinter]
  simp_rw [hrew]
  refine tendsto_integral_of_dominated_convergence (fun z => ‖g z‖) ?_ hint_all.norm ?_ ?_
  · intro K
    exact hint_all.aestronglyMeasurable.indicator measurableSet_Ioi
  · intro K
    exact ae_of_all _ fun z => by
      by_cases hz : z ∈ Set.Ioi ((2 : ℝ) ^ (-(K : ℤ)))
      · rw [Set.indicator_of_mem hz]
      · rw [Set.indicator_of_notMem hz, norm_zero]; exact norm_nonneg _
  · rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun z hz => ?_
    have hpow : Tendsto (fun K : ℕ => (2 : ℝ) ^ (-(K : ℤ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ => ((1 / 2 : ℝ) ^ K)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      refine h1.congr fun K => ?_
      rw [zpow_neg, zpow_natCast, one_div_pow, inv_eq_one_div]
    have hev : ∀ᶠ K : ℕ in atTop, (2 : ℝ) ^ (-(K : ℤ)) < z := hpow.eventually (gt_mem_nhds hz)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with K hK
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hK)]

/-- Joint characteristic function of finite-shell truncated paths `stitchedStableTrunc α K`. -/
private lemma stitchedStableTrunc_jointCharFun {α : ℝ} (hα1 : 1 < α) (K : ℕ)
    (n : ℕ) (a : Fin (n + 1) → ℚ) (ha_mono : StrictMono a) (ha0 : 0 ≤ a 0) (t : Fin n → ℝ) :
    ∫ ω : StableSpace,
        Complex.exp (((∑ i : Fin n, t i * (stitchedStableTrunc α K ω (a i.succ) -
          stitchedStableTrunc α K ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I)
        ∂(stableMeasure α) =
      ∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℚ) : ℝ) : ℂ) *
        ∑ s ∈ Finset.range (K + 1), shellCharExp α s (t i)) := by
  haveI : ∀ p : ℕ × ℕ, IsProbabilityMeasure (shellMeasure (shellRate α p.2)) :=
    fun p => isProbabilityMeasure_shellMeasure _
  haveI : IsProbabilityMeasure (stableMeasure α) := isProbabilityMeasure_stableMeasure α
  set M : ℕ := Nat.ceil ((a (Fin.last n) : ℝ)) + 1
  have haM : ∀ j : Fin (n + 1), (a j : ℝ) ≤ (M : ℝ) := fun j => by
    have h1 : (a j : ℝ) ≤ (a (Fin.last n) : ℝ) := by
      exact_mod_cast ha_mono.monotone (Fin.le_last j)
    have h2 : (a (Fin.last n) : ℝ) ≤ (Nat.ceil ((a (Fin.last n) : ℝ)) : ℝ) := Nat.le_ceil _
    have h3 : (Nat.ceil ((a (Fin.last n) : ℝ)) : ℝ) ≤ (M : ℝ) := by dsimp only [M]; push_cast; linarith
    linarith
  -- Clamped endpoints per block m
  let c : ℕ → Fin (n + 1) → ℝ := fun m j => clamp01Stable ((a j : ℝ) - (m : ℝ))
  let W : (ℕ × ℕ) → CPShell → ℂ := fun p x =>
    Complex.exp (((∑ i : Fin n, t i * (shellUnitPath α p.2 x (c p.1 i.succ) -
      shellUnitPath α p.2 x (c p.1 i.castSucc)) : ℝ) : ℂ) * Complex.I)
  have hW_meas : ∀ p : ℕ × ℕ, Measurable (W p) := fun p => by
    refine Complex.continuous_exp.measurable.comp
      ((Complex.continuous_ofReal.measurable.comp ?_).mul measurable_const)
    exact Finset.measurable_sum Finset.univ fun i _ =>
      measurable_const.mul ((measurable_shellUnitPath α p.2 _).sub (measurable_shellUnitPath α p.2 _))
  -- Rewrite integrand as ∏_{p ∈ range M ×ˢ range (K + 1)} W p (ω p)
  let S : Finset (ℕ × ℕ) := Finset.range M ×ˢ Finset.range (K + 1)
  have hprod_eq : ∀ ω : StableSpace,
      Complex.exp (((∑ i : Fin n, t i * (stitchedStableTrunc α K ω (a i.succ) -
        stitchedStableTrunc α K ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I) =
      ∏ p ∈ S, W p (ω p) := fun ω => by
    have hsum :
        ∑ i : Fin n, t i * (stitchedStableTrunc α K ω (a i.succ) -
          stitchedStableTrunc α K ω (a i.castSucc)) =
        ∑ p ∈ S, ∑ i : Fin n, t i * (shellUnitPath α p.2 (ω p) (c p.1 i.succ) -
          shellUnitPath α p.2 (ω p) (c p.1 i.castSucc)) := by
      have hterm : ∀ i : Fin n,
          t i * (stitchedStableTrunc α K ω (a i.succ) - stitchedStableTrunc α K ω (a i.castSucc)) =
            ∑ m ∈ Finset.range M, ∑ s ∈ Finset.range (K + 1),
              t i * (shellUnitPath α s (ω (m, s)) (c m i.succ) -
                shellUnitPath α s (ω (m, s)) (c m i.castSucc)) := by
        intro i
        have hi0 : 0 ≤ a i.castSucc := ha0.trans (ha_mono.monotone (Fin.zero_le _))
        have hi0' : 0 ≤ a i.succ := ha0.trans (ha_mono.monotone (Fin.zero_le _))
        rw [stitchedStableTrunc_eq_blockSum α K M ω hi0' (haM i.succ),
          stitchedStableTrunc_eq_blockSum α K M ω hi0 (haM i.castSucc),
          ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hswap : ∀ m ∈ Finset.range M,
          (∑ i : Fin n, ∑ s ∈ Finset.range (K + 1),
            t i * (shellUnitPath α s (ω (m, s)) (c m i.succ) -
              shellUnitPath α s (ω (m, s)) (c m i.castSucc))) =
          ∑ s ∈ Finset.range (K + 1), ∑ i : Fin n,
            t i * (shellUnitPath α s (ω (m, s)) (c m i.succ) -
              shellUnitPath α s (ω (m, s)) (c m i.castSucc)) := fun m _ => Finset.sum_comm
      rw [Finset.sum_congr rfl hswap, ← Finset.sum_product']
    rw [hsum, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hprod_eq]
  -- Factor expectation over independent shells p ∈ S
  have hind : iIndepFun (fun (p : ℕ × ℕ) (ω : StableSpace) => W p (ω p)) (stableMeasure α) := by
    unfold stableMeasure
    exact iIndepFun_infinitePi (P := fun p : ℕ × ℕ => shellMeasure (shellRate α p.2))
      (X := fun p x => W p x) hW_meas
  have hprod_int : ∀ T : Finset (ℕ × ℕ),
      ∫ ω : StableSpace, (∏ p ∈ T, W p (ω p)) ∂(stableMeasure α) =
        ∏ p ∈ T, ∫ ω : StableSpace, W p (ω p) ∂(stableMeasure α) := by
    intro T
    classical
    induction T using Finset.induction with
    | empty => simp [probReal_univ]
    | insert q T hq ih =>
      simp_rw [Finset.prod_insert hq]
      have hdisj : Disjoint ({q} : Finset (ℕ × ℕ)) T := Finset.disjoint_singleton_left.mpr hq
      have hind_pair := hind.indepFun_finset {q} T hdisj (fun p => (hW_meas p).comp (measurable_pi_apply p))
      have hind_f : IndepFun (fun ω : StableSpace => W q (ω q))
          (fun ω : StableSpace => ∏ p ∈ T, W p (ω p)) (stableMeasure α) := by
        have h1 : (fun ω : StableSpace => W q (ω q)) =
            (fun y : ({q} : Finset (ℕ × ℕ)) → ℂ => y ⟨q, Finset.mem_singleton_self q⟩) ∘
              (fun ω (p : ({q} : Finset (ℕ × ℕ))) => W p.1 (ω p.1)) := rfl
        have h2 : (fun ω : StableSpace => ∏ p ∈ T, W p (ω p)) =
            (fun y : T → ℂ => ∏ p : T, y p) ∘
              (fun ω (p : T) => W p.1 (ω p.1)) := by
          ext ω; exact (Finset.prod_coe_sort T (fun p => W p (ω p))).symm
        rw [h1, h2]
        exact hind_pair.comp (measurable_pi_apply _)
          (Finset.measurable_prod Finset.univ fun p _ => measurable_pi_apply p)
      have hmul := hind_f.integral_mul_eq_mul_integral
        ((hW_meas q).comp (measurable_pi_apply q)).aestronglyMeasurable
        (Finset.measurable_prod T fun p _ => (hW_meas p).comp (measurable_pi_apply p)).aestronglyMeasurable
      change ∫ (x : StableSpace), ((fun ω : StableSpace => W q (ω q)) *
        fun ω : StableSpace => ∏ p ∈ T, W p (ω p)) x ∂(stableMeasure α) = _
      rw [hmul, ih]
  rw [hprod_int S]
  -- Evaluate each factor via shellUnitPath_jointCharFun
  have hfactor : ∀ p : ℕ × ℕ,
      ∫ ω : StableSpace, W p (ω p) ∂(stableMeasure α) =
        ∏ i : Fin n, Complex.exp ((((c p.1 i.succ - c p.1 i.castSucc : ℝ) : ℂ)) * shellCharExp α p.2 (t i)) := by
    intro p
    have hmap : (stableMeasure α).map (fun ω : StableSpace => ω p) = shellMeasure (shellRate α p.2) := by
      unfold stableMeasure
      exact Measure.infinitePi_map_eval (μ := fun q : ℕ × ℕ => shellMeasure (shellRate α q.2)) p
    have h1 := integral_map (μ := stableMeasure α) (measurable_pi_apply p).aemeasurable
      (f := W p) (by rw [hmap]; exact (hW_meas p).aestronglyMeasurable)
    rw [hmap] at h1
    rw [← h1]
    have hc_mono : Monotone (c p.1) := fun i j hij => by
      dsimp only [c, clamp01Stable]
      have hle : (a i : ℝ) ≤ (a j : ℝ) := by exact_mod_cast ha_mono.monotone hij
      exact max_le_max_left 0 (min_le_min_left 1 (by linarith))
    have hc0 : 0 ≤ c p.1 0 := le_max_left _ _
    have hc1 : c p.1 (Fin.last n) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
    exact shellUnitPath_jointCharFun hα1 p.2 n (c p.1) hc_mono hc0 hc1 t
  simp_rw [hfactor]
  -- Recombine products: ∏_{(m, s)} ∏_i exp((c m (i+1) - c m i) ψ_s(t i)) = ∏_i exp((a_{i+1} - a_i) ∑_s ψ_s(t i))
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Complex.exp_sum]
  congr 1
  dsimp only [S]
  rw [Finset.sum_product]
  have hclamp_sum : ∀ (N : ℕ) (x : ℝ), 0 ≤ x → x ≤ (N : ℝ) →
      ∑ m ∈ Finset.range N, clamp01Stable (x - (m : ℝ)) = x := by
    intro N
    induction N with
    | zero => intro x hx0 hxle; have hx0' : x = 0 := by push_cast at hxle; linarith
              simp [hx0']
    | succ N ih =>
      intro x hx0 hxle
      rw [Finset.sum_range_succ]
      rcases le_total x (N : ℝ) with hle | hge
      · have hlast : clamp01Stable (x - (N : ℝ)) = 0 := by
          unfold clamp01Stable
          rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [hlast, add_zero, ih x hx0 hle]
      · have hfirst : ∑ m ∈ Finset.range N, clamp01Stable (x - (m : ℝ)) = (N : ℝ) := by
          have hall : ∀ m ∈ Finset.range N, clamp01Stable (x - (m : ℝ)) = 1 := by
            intro m hm
            have hm_le : (m : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Finset.mem_range.mp hm
            unfold clamp01Stable
            rw [min_eq_left (by linarith), max_eq_right (by norm_num)]
          rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        have hlast : clamp01Stable (x - (N : ℝ)) = x - (N : ℝ) := by
          unfold clamp01Stable
          have hxle' : x ≤ (N : ℝ) + 1 := by push_cast at hxle; exact hxle
          rw [min_eq_right (by linarith), max_eq_right (by linarith)]
        rw [hfirst, hlast]; ring
  have hlen : ∑ m ∈ Finset.range M, (c m i.succ - c m i.castSucc) = ((a i.succ - a i.castSucc : ℚ) : ℝ) := by
    rw [Finset.sum_sub_distrib]
    have hi0 : (0 : ℝ) ≤ (a i.castSucc : ℝ) := by exact_mod_cast ha0.trans (ha_mono.monotone (Fin.zero_le _))
    have hi0' : (0 : ℝ) ≤ (a i.succ : ℝ) := by exact_mod_cast ha0.trans (ha_mono.monotone (Fin.zero_le _))
    dsimp only [c]
    rw [hclamp_sum M (a i.succ : ℝ) hi0' (haM i.succ),
      hclamp_sum M (a i.castSucc : ℝ) hi0 (haM i.castSucc)]
    push_cast; rfl
  have hinner : ∀ m ∈ Finset.range M,
      (∑ s ∈ Finset.range (K + 1), (((c m i.succ - c m i.castSucc : ℝ) : ℂ)) * shellCharExp α s (t i)) =
        (((c m i.succ - c m i.castSucc : ℝ) : ℂ)) * ∑ s ∈ Finset.range (K + 1), shellCharExp α s (t i) :=
    fun m _ => (Finset.mul_sum _ _ _).symm
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Complex.ofReal_sum, hlen]

/-- Existence of `CriticalLaw α ν` for all `1 < α < 2` (spectrally positive `α`-stable Lévy process). -/
theorem exists_criticalLaw_stable {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ ν : Measure Path, CriticalLaw α ν := by
  have hα : 0 < α := by linarith
  haveI : ∀ p : ℕ × ℕ, IsProbabilityMeasure (shellMeasure (shellRate α p.2)) :=
    fun p => isProbabilityMeasure_shellMeasure _
  haveI : IsProbabilityMeasure (stableMeasure α) := isProbabilityMeasure_stableMeasure α
  refine ⟨(stableMeasure α).map (stitchedStable α), criticalLaw_of_jointCharFun ?_ ?_ ?_⟩
  · -- Measurability of ω ↦ stitchedStable α ω q
    intro q
    unfold stitchedStable
    split_ifs
    · exact measurable_const
    · have h1 : Measurable (fun ω : StableSpace =>
          ∑ j ∈ Finset.range (Nat.floor (q : ℝ)), ∑' s : ℕ, shellUnitPath α s (ω (j, s)) 1) :=
        Finset.measurable_sum _ fun j _ =>
          Measurable.tsum fun s => (measurable_shellUnitPath α s 1).comp (measurable_pi_apply (j, s))
      have h2 : Measurable (fun ω : StableSpace =>
          ∑' s : ℕ, shellUnitPath α s (ω (Nat.floor (q : ℝ), s)) ((q : ℝ) - (Nat.floor (q : ℝ) : ℝ))) :=
        Measurable.tsum fun s =>
          (measurable_shellUnitPath α s _).comp (measurable_pi_apply (Nat.floor (q : ℝ), s))
      exact h1.add h2
  · -- Almost surely stitchedStable α ω 0 = 0 and bounded above on [0, 1] ∩ ℚ
    filter_upwards [stable_shells_summable_ae hα1 hα2] with ω hω
    refine ⟨by simp [stitchedStable], ?_⟩
    obtain ⟨B, hB_summ, hB_le⟩ := hω 0
    have hB_nn : ∀ s, 0 ≤ B s := fun s => (abs_nonneg _).trans (hB_le s 0 ⟨le_rfl, by norm_num⟩)
    -- Shell 0 on block 0 is bounded everywhere on [0, 1] by ∑_{j < N} J_0(V_j) + |μ_0|
    let C0 : ℝ := (∑ j ∈ Finset.range (ω (0, 0)).1, shellJump α 0 ((ω (0, 0)).2 j).2) + |shellMean α 0|
    have hC0_nn : 0 ≤ C0 :=
      add_nonneg (Finset.sum_nonneg fun j _ => shellJump_nonneg hα 0 _) (abs_nonneg _)
    have hsh0_le : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → |shellUnitPath α 0 (ω (0, 0)) t| ≤ C0 := fun t ht0 ht1 => by
      unfold shellUnitPath
      have hcl : clamp01Stable t = t := by
        unfold clamp01Stable; rw [min_eq_right ht1, max_eq_right ht0]
      rw [hcl]
      have h1 : |∑ j ∈ Finset.range (ω (0, 0)).1,
          if 0 < ((ω (0, 0)).2 j).1 ∧ ((ω (0, 0)).2 j).1 ≤ t then shellJump α 0 ((ω (0, 0)).2 j).2 else 0| ≤
          ∑ j ∈ Finset.range (ω (0, 0)).1, shellJump α 0 ((ω (0, 0)).2 j).2 := by
        calc
          _ ≤ ∑ j ∈ Finset.range (ω (0, 0)).1,
                |if 0 < ((ω (0, 0)).2 j).1 ∧ ((ω (0, 0)).2 j).1 ≤ t then shellJump α 0 ((ω (0, 0)).2 j).2 else 0| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ Finset.range (ω (0, 0)).1, shellJump α 0 ((ω (0, 0)).2 j).2 := by
                refine Finset.sum_le_sum fun j _ => ?_
                split_ifs
                · rw [abs_of_nonneg (shellJump_nonneg hα 0 _)]
                · rw [abs_zero]; exact shellJump_nonneg hα 0 _
      have h2 : |shellMean α 0 * t| ≤ |shellMean α 0| := by
        rw [abs_mul, abs_of_nonneg ht0]; exact mul_le_of_le_one_right (abs_nonneg _) ht1
      exact (abs_sub _ _).trans (add_le_add h1 h2)
    refine ⟨C0 + ∑' s : ℕ, B s, ?_⟩
    rintro _ ⟨q, ⟨hq0, hq1⟩, rfl⟩
    by_cases hq_zero : q ≤ 0
    · simp only [stitchedStable, hq_zero, ↓reduceIte]
      exact add_nonneg hC0_nn (tsum_nonneg hB_nn)
    · push Not at hq_zero
      by_cases hq_one : q = 1
      · subst hq_one
        have hfl : Nat.floor (1 : ℝ) = 1 := by norm_num
        have hst1 : stitchedStable α ω 1 = ∑' s : ℕ, shellUnitPath α s (ω (0, s)) 1 := by
          unfold stitchedStable
          rw [if_neg (by norm_num : ¬ ((1 : ℚ) ≤ 0))]
          simp only [Rat.cast_one, hfl, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
            sub_self, shellUnitPath_zero, tsum_zero, add_zero]
        rw [hst1]
        have hsumm_s : Summable (fun s : ℕ => shellUnitPath α (s + 1) (ω (0, s + 1)) 1) :=
          Summable.of_norm_bounded hB_summ fun s => by
            simpa [Real.norm_eq_abs] using hB_le s 1 ⟨by norm_num, le_rfl⟩
        have hsumm_all : Summable (fun s : ℕ => shellUnitPath α s (ω (0, s)) 1) :=
          (summable_nat_add_iff 1).mp hsumm_s
        rw [hsumm_all.tsum_eq_zero_add]
        have h0_le : shellUnitPath α 0 (ω (0, 0)) 1 ≤ C0 :=
          (le_abs_self _).trans (hsh0_le 1 (by norm_num) le_rfl)
        have htail_le : ∑' s : ℕ, shellUnitPath α (s + 1) (ω (0, s + 1)) 1 ≤ ∑' s : ℕ, B s :=
          hsumm_s.tsum_le_tsum (fun s => (le_abs_self _).trans (by
            simpa using hB_le s 1 ⟨by norm_num, le_rfl⟩)) hB_summ
        linarith
      · have hq_lt1 : (q : ℝ) < 1 := by exact_mod_cast lt_of_le_of_ne hq1 hq_one
        have hfl : Nat.floor (q : ℝ) = 0 := Nat.floor_eq_zero.mpr hq_lt1
        simp only [stitchedStable, show ¬ (q ≤ 0) from not_le.mpr hq_zero, ↓reduceIte, hfl,
          Finset.range_zero, Finset.sum_empty, Nat.cast_zero, sub_zero, zero_add]
        have hsumm_s : Summable (fun s : ℕ => shellUnitPath α (s + 1) (ω (0, s + 1)) (q : ℝ)) :=
          Summable.of_norm_bounded hB_summ fun s => by
            simpa [Real.norm_eq_abs] using hB_le s q ⟨hq0, hq1⟩
        have hsumm_all : Summable (fun s : ℕ => shellUnitPath α s (ω (0, s)) (q : ℝ)) :=
          (summable_nat_add_iff 1).mp hsumm_s
        rw [hsumm_all.tsum_eq_zero_add]
        have hq0' : (0 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq0
        have h0_le : shellUnitPath α 0 (ω (0, 0)) (q : ℝ) ≤ C0 :=
          (le_abs_self _).trans (hsh0_le (q : ℝ) hq0' hq_lt1.le)
        have htail_le : ∑' s : ℕ, shellUnitPath α (s + 1) (ω (0, s + 1)) (q : ℝ) ≤ ∑' s : ℕ, B s :=
          hsumm_s.tsum_le_tsum (fun s => (le_abs_self _).trans (hB_le s q ⟨hq0, hq1⟩)) hB_summ
        linarith
  · -- Joint characteristic function via dominated convergence as K → ∞
    intro n a ha_mono ha0 t
    have htrunc_tend : Tendsto (fun K : ℕ =>
        ∫ ω : StableSpace,
          Complex.exp (((∑ i : Fin n, t i * (stitchedStableTrunc α K ω (a i.succ) -
            stitchedStableTrunc α K ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I)
          ∂(stableMeasure α))
        atTop
        (𝓝 (∫ ω : StableSpace,
          Complex.exp (((∑ i : Fin n, t i * (stitchedStable α ω (a i.succ) -
            stitchedStable α ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I)
          ∂(stableMeasure α))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
      · intro K
        have htr_meas : ∀ q : ℚ, Measurable (fun ω : StableSpace => stitchedStableTrunc α K ω q) := fun q => by
          unfold stitchedStableTrunc
          split_ifs
          · exact measurable_const
          · exact (Finset.measurable_sum _ fun j _ => Finset.measurable_sum _ fun s _ =>
                (measurable_shellUnitPath α s 1).comp (measurable_pi_apply (j, s))).add
              (Finset.measurable_sum _ fun s _ =>
                (measurable_shellUnitPath α s _).comp (measurable_pi_apply (_, s)))
        exact (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp
            (Finset.measurable_sum Finset.univ fun i _ =>
              measurable_const.mul ((htr_meas _).sub (htr_meas _)))).mul measurable_const)).aestronglyMeasurable
      · intro K
        exact ae_of_all _ fun ω => by rw [Complex.norm_exp_ofReal_mul_I]
      · filter_upwards [stable_shells_summable_ae hα1 hα2] with ω hω
        have hq_tend : ∀ q : ℚ, Tendsto (fun K : ℕ => stitchedStableTrunc α K ω q) atTop
            (𝓝 (stitchedStable α ω q)) := fun q => by
          unfold stitchedStableTrunc stitchedStable
          split_ifs with hq
          · exact tendsto_const_nhds
          · set m := Nat.floor (q : ℝ)
            set r := (q : ℝ) - (m : ℝ)
            have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast not_le.mp hq
            have hr0 : (0 : ℝ) ≤ r := sub_nonneg.mpr (Nat.floor_le hq0.le)
            have hr1 : r < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one (q : ℝ))
            have hblock : ∀ j : ℕ, Tendsto (fun K : ℕ => ∑ s ∈ Finset.range (K + 1), shellUnitPath α s (ω (j, s)) 1)
                atTop (𝓝 (∑' s : ℕ, shellUnitPath α s (ω (j, s)) 1)) := fun j => by
              obtain ⟨B, hB_summ, hB_le⟩ := hω j
              have hsumm_s : Summable (fun s : ℕ => shellUnitPath α (s + 1) (ω (j, s + 1)) 1) :=
                Summable.of_norm_bounded hB_summ fun s => by
                  simpa [Real.norm_eq_abs] using hB_le s 1 ⟨by norm_num, le_rfl⟩
              have hsumm : Summable (fun s : ℕ => shellUnitPath α s (ω (j, s)) 1) :=
                (summable_nat_add_iff 1).mp hsumm_s
              exact (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
            have hfrac : Tendsto (fun K : ℕ => ∑ s ∈ Finset.range (K + 1), shellUnitPath α s (ω (m, s)) r)
                atTop (𝓝 (∑' s : ℕ, shellUnitPath α s (ω (m, s)) r)) := by
              obtain ⟨B, hB_summ, hB_le⟩ := hω m
              have hr_rat : ∃ q' : ℚ, q' ∈ Set.Icc (0 : ℚ) 1 ∧ (q' : ℝ) = r := by
                have hcast : ((q - (m : ℚ) : ℚ) : ℝ) = r := by dsimp only [r]; push_cast; rfl
                refine ⟨q - (m : ℚ), ⟨?_, ?_⟩, hcast⟩
                · exact_mod_cast (hcast.symm ▸ hr0 : (0 : ℝ) ≤ ((q - (m : ℚ) : ℚ) : ℝ))
                · exact_mod_cast (hcast.symm ▸ hr1.le : ((q - (m : ℚ) : ℚ) : ℝ) ≤ 1)
              rcases hr_rat with ⟨q', hq'mem, hq'eq⟩
              have hsumm_s : Summable (fun s : ℕ => shellUnitPath α (s + 1) (ω (m, s + 1)) r) :=
                Summable.of_norm_bounded hB_summ fun s => by
                  rw [← hq'eq]; simpa [Real.norm_eq_abs] using hB_le s q' hq'mem
              have hsumm : Summable (fun s : ℕ => shellUnitPath α s (ω (m, s)) r) :=
                (summable_nat_add_iff 1).mp hsumm_s
              exact (hsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
            exact (tendsto_finsetSum (Finset.range m) fun j _ => hblock j).add hfrac
        have hlin : Tendsto (fun K : ℕ =>
            ∑ i : Fin n, t i * (stitchedStableTrunc α K ω (a i.succ) -
              stitchedStableTrunc α K ω (a i.castSucc)))
            atTop
            (𝓝 (∑ i : Fin n, t i * (stitchedStable α ω (a i.succ) -
              stitchedStable α ω (a i.castSucc)))) :=
          tendsto_finsetSum Finset.univ fun i _ =>
            tendsto_const_nhds.mul ((hq_tend _).sub (hq_tend _))
        have hcont : Continuous (fun x : ℝ => Complex.exp ((x : ℂ) * Complex.I)) :=
          Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
        exact (hcont.tendsto _).comp hlin
    have hrhs_tend : Tendsto (fun K : ℕ =>
        ∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℚ) : ℝ) : ℂ) *
          ∑ s ∈ Finset.range (K + 1), shellCharExp α s (t i)))
        atTop
        (𝓝 (∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℚ) : ℝ) : ℂ) *
          characteristicExponent α (t i)))) := by
      refine tendsto_finsetProd Finset.univ fun i _ => ?_
      exact (Complex.continuous_exp.tendsto _).comp
        (tendsto_const_nhds.mul (shellCharExp_sum_tendsto hα1 hα2 (t i)))
    have heq_K : ∀ K : ℕ,
        ∫ ω : StableSpace,
          Complex.exp (((∑ i : Fin n, t i * (stitchedStableTrunc α K ω (a i.succ) -
            stitchedStableTrunc α K ω (a i.castSucc)) : ℝ) : ℂ) * Complex.I)
          ∂(stableMeasure α) =
        ∏ i : Fin n, Complex.exp ((((a i.succ - a i.castSucc : ℚ) : ℝ) : ℂ) *
          ∑ s ∈ Finset.range (K + 1), shellCharExp α s (t i)) :=
      fun K => stitchedStableTrunc_jointCharFun hα1 K n a ha_mono ha0 t
    simp_rw [heq_K] at htrunc_tend
    exact tendsto_nhds_unique htrunc_tend hrhs_tend

/-- Complete existence of `CriticalLaw α ν` for every `α > 1` (both stable `1 < α < 2`
    and Brownian `α ≥ 2`), closing the existential conjunct of `Challenge.frozen`. -/
theorem exists_criticalLaw_all {α : ℝ} (hα1 : 1 < α) :
    ∃ ν : Measure Path, CriticalLaw α ν := by
  by_cases hα2 : α < 2
  · exact exists_criticalLaw_stable hα1 hα2
  · exact exists_criticalLaw_gaussian (not_lt.mp hα2)

end StitchedStableAndExistence

end

end FossHalfLoad

#print axioms FossHalfLoad.exists_criticalLaw_stable
#print axioms FossHalfLoad.exists_criticalLaw_all
