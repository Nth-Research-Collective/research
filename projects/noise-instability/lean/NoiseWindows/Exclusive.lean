import NoiseWindows.Statement

/-! # The alternatives exclude each other, and the halting problem -/

noncomputable section

namespace NoiseWindows

open Set Filter Topology MeasureTheory
open scoped ENNReal

variable {ι : Type} [Fintype ι] {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {σ : ℝ}

/-- Ergodicity excludes escape. -/
theorem not_escapes (hW : Outside.WellPosed) (hb : Smooth b) (h : ExpErgodic b σ) :
    ¬ Escapes b σ := by
  intro hesc
  obtain ⟨C, m, p, hp, -, π, hπ, -, κ, hκ, hconv⟩ := h
  obtain ⟨Ω, _, P, B, X, ζ, hX⟩ := (hW ι b σ hb).2 0
  have := hX.prob
  have hes := hesc 0 Ω _ P B X ζ hX
  -- mass of a ball tends to zero
  have hball : ∀ R : ℝ, 0 ≤ R → π.real (Metric.closedBall 0 R) = 0 := by
    intro R hR
    have hf : ∀ n : ℕ, AEStronglyMeasurable (fun ω => (1 + ‖X n ω‖)⁻¹) P := fun n =>
      ((measurable_const.add measurable_norm).inv.comp_aemeasurable
        (hX.meas n (Nat.cast_nonneg n))).aestronglyMeasurable
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => (1 + ‖X n ω‖)⁻¹) atTop (𝓝 0) := by
      filter_upwards [hes] with ω hω
      exact (tendsto_atTop_add_const_left _ _
        (hω.2.comp tendsto_natCast_atTop_atTop)).inv_tendsto_atTop
    have hin := tendstoInMeasure_of_tendsto_ae hf hlim
    have hε : 0 < (1 + R)⁻¹ := by positivity
    have h1 := tendstoInMeasure_iff_norm.1 hin _ hε
    have h2 : ∀ n : ℕ, (p n 0).real (Metric.closedBall 0 R)
        ≤ (P {ω | (1 + R)⁻¹ ≤ ‖(1 + ‖X n ω‖)⁻¹ - 0‖}).toReal := by
      intro n
      have hXm := hX.meas n (Nat.cast_nonneg n)
      rw [hp 0 Ω _ P B X ζ hX n (Nat.cast_nonneg n), measureReal_def,
        Measure.map_apply_of_aemeasurable hXm.restrict Metric.isClosed_closedBall.measurableSet]
      refine ENNReal.toReal_mono (measure_ne_top _ _) ((Measure.restrict_apply_le _ _).trans
        (measure_mono fun ω hω => ?_))
      have h3 : ‖X n ω‖ ≤ R := by simpa using hω
      change (1 + R)⁻¹ ≤ ‖(1 + ‖X n ω‖)⁻¹ - 0‖
      rw [sub_zero, Real.norm_of_nonneg (by positivity)]
      gcongr
    have h3 : Tendsto (fun n : ℕ => (P {ω | (1 + R)⁻¹ ≤ ‖(1 + ‖X n ω‖)⁻¹ - 0‖}).toReal
        + C * (1 + ‖(0 : EuclideanSpace ℝ ι)‖) ^ m * Real.exp (-κ * n)) atTop (𝓝 (0 +
          C * (1 + ‖(0 : EuclideanSpace ℝ ι)‖) ^ m * 0)) := by
      refine Tendsto.add ?_ (Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop)))
      have h5 := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp h1
      rw [ENNReal.toReal_zero] at h5; exact h5
    rw [mul_zero, add_zero] at h3
    refine le_antisymm (ge_of_tendsto' h3 fun n => ?_) measureReal_nonneg
    have h4 := hconv n (Nat.cast_nonneg n) 0 _
      (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ ι)) (ε := R)).measurableSet
    have h5 := (abs_le.1 h4).1
    linarith [h2 n]
  have huniv : π univ = 0 := by
    rw [← Metric.iUnion_closedBall_nat (0 : EuclideanSpace ℝ ι), measure_iUnion_null_iff]
    intro n
    have := hball n (Nat.cast_nonneg n)
    rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at this
    exact this.resolve_right (measure_ne_top _ _)
  rw [measure_univ] at huniv; exact one_ne_zero huniv

/-- Ergodicity excludes explosion. -/
theorem not_explodes (hW : Outside.WellPosed) (hb : Smooth b) (h : ExpErgodic b σ) :
    ¬ MayExplode b σ := by
  intro hexp
  obtain ⟨C, m, p, hp, h1, -⟩ := h
  obtain ⟨Ω, _, P, B, X, ζ, hX⟩ := (hW ι b σ hb).2 0
  have := hX.prob
  have h2 : ∀ n : ℕ, ∀ᵐ ω ∂P, ENNReal.ofReal n < ζ ω := by
    intro n
    have h3 := h1 n (Nat.cast_nonneg n) 0
    have hXm := hX.meas n (Nat.cast_nonneg n)
    rw [hp 0 Ω _ P B X ζ hX n (Nat.cast_nonneg n),
      Measure.map_apply_of_aemeasurable hXm.restrict MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ] at h3
    rwa [← prob_compl_eq_zero_iff₀] at h3
    exact nullMeasurableSet_lt aemeasurable_const hX.measζ
  have h4 : ∀ᵐ ω ∂P, ζ ω = ∞ := by
    filter_upwards [ae_all_iff.2 h2] with ω hω
    refine ENNReal.eq_top_of_forall_nnreal_le fun r => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge r
    refine le_trans ?_ (hω n).le
    rw [ENNReal.ofReal_natCast]; exact_mod_cast hn
  have h5 := hexp 0 Ω _ P B X ζ hX
  have h6 : P {ω | ζ ω < ∞} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [h4] with ω hω; simp [hω]
  exact h5.ne' h6

/-! ### The halting set -/

/-- The programs that halt on input `0`, listed from `1`. -/
def haltSet : Set ℕ :=
  {n | (Nat.Partrec.Code.eval (Denumerable.ofNat Nat.Partrec.Code (n - 1)) 0).Dom}

lemma haltSet_re : REPred (· ∈ haltSet) := by
  have h := ComputablePred.halting_problem_re 0
  exact h.comp ((Computable.ofNat Nat.Partrec.Code).comp Computable.pred)

/-- Membership of `n + 1` in the halting set is not computable, and neither is its negation. -/
lemma haltSet_not_computable : ¬ ComputablePred fun n : ℕ => n + 1 ∈ haltSet := by
  intro h
  apply ComputablePred.halting_problem 0
  obtain ⟨f, hf, he⟩ := ComputablePred.computable_iff.1 h
  refine ComputablePred.computable_iff.2 ⟨fun c => f (Encodable.encode c),
    hf.comp Computable.encode, ?_⟩
  funext c
  have := congrFun he (Encodable.encode c)
  simpa [haltSet] using this

lemma not_computable_of_iff {q : ℕ → Prop} (h : ∀ n, q n ↔ n + 1 ∈ haltSet) : ¬ ComputablePred q :=
  fun hq => haltSet_not_computable (hq.of_eq h)

lemma not_computable_of_iff_not {q : ℕ → Prop} (h : ∀ n, q n ↔ n + 1 ∉ haltSet) :
    ¬ ComputablePred q := fun hq =>
  haltSet_not_computable (hq.not.of_eq fun n => by rw [h, not_not])

end NoiseWindows
