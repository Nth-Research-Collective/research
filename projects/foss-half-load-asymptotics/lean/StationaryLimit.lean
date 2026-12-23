import EmptyPastBound
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.IdentDistribIndep

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

section QueueInputHelpers

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : ℤ → Ω → ℝ} {ρ : ℝ}

theorem QueueInput.identDistribA (h : QueueInput μ A B ρ) (i : ℤ) :
    IdentDistrib (A i) (A 0) μ μ :=
  ⟨(h.measurableA i).aemeasurable, (h.measurableA 0).aemeasurable, h.sameA i⟩

theorem QueueInput.identDistribB (h : QueueInput μ A B ρ) (i : ℤ) :
    IdentDistrib (B i) (B 0) μ μ :=
  ⟨(h.measurableB i).aemeasurable, (h.measurableB 0).aemeasurable, h.sameB i⟩

/-- Shifting both input sequences by one arrival preserves all `QueueInput` hypotheses. -/
theorem QueueInput.shift (h : QueueInput μ A B ρ) :
    QueueInput μ (fun i => A (i - 1)) (fun i => B (i - 1)) ρ where
  measurableA i := h.measurableA (i - 1)
  measurableB i := h.measurableB (i - 1)
  nonnegativeA i := h.nonnegativeA (i - 1)
  nonnegativeB i := h.nonnegativeB (i - 1)
  sameA i := (h.sameA (i - 1)).trans (h.sameA (0 - 1)).symm
  sameB i := (h.sameB (i - 1)).trans (h.sameB (0 - 1)).symm
  independent := by
    let g : ℤ ⊕ ℤ → ℤ ⊕ ℤ := Sum.map (· - 1) (· - 1)
    have hg : Function.Injective g := by
      intro x y hxy
      cases x <;> cases y <;> simp [g] at hxy ⊢ <;> omega
    have hcomp := h.independent.precomp hg
    convert hcomp using 1
    funext j
    cases j <;> rfl
  integrableA := (h.identDistribA (0 - 1)).integrable_iff.mpr h.integrableA
  integrableB := (h.identDistribB (0 - 1)).integrable_iff.mpr h.integrableB
  meanA := by
    rw [(h.identDistribA (0 - 1)).integral_eq]
    exact h.meanA
  meanB := by
    rw [(h.identDistribB (0 - 1)).integral_eq]
    exact h.meanB

theorem pastIndex_injective : Function.Injective pastIndex := by
  intro i j hij
  unfold pastIndex at hij
  omega

/-- Strong law of large numbers for the reverse interarrival sequence. -/
theorem past_averages_A_ae (h : QueueInput μ A B ρ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => pastSum (fun i => A i ω) n / (n : ℝ)) atTop (𝓝 1) := by
  let X : ℕ → Ω → ℝ := fun k ω => A (pastIndex k) ω
  have hident0 : ∀ k, IdentDistrib (X k) (A 0) μ μ := fun k => h.identDistribA (pastIndex k)
  have hident : ∀ k, IdentDistrib (X k) (X 0) μ μ := fun k => (hident0 k).trans (hident0 0).symm
  have hint : Integrable (X 0) μ := (hident0 0).integrable_iff.mpr h.integrableA
  have hindep : Pairwise (fun i j => X i ⟂ᵢ[μ] X j) := by
    intro i j hij
    have hne : (Sum.inl (pastIndex i) : ℤ ⊕ ℤ) ≠ Sum.inl (pastIndex j) := fun h' =>
      hij (pastIndex_injective (Sum.inl.inj h'))
    simpa [X] using h.independent.indepFun hne
  have hmean : ∫ ω, X 0 ω ∂μ = 1 := (hident0 0).integral_eq.trans h.meanA
  simpa [X, pastSum, hmean] using ProbabilityTheory.strong_law_ae_real X hint hindep hident

/-- Strong law of large numbers for the reverse service sequence. -/
theorem past_averages_B_ae (h : QueueInput μ A B ρ) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ => pastSum (fun i => B i ω) n / (n : ℝ)) atTop (𝓝 ρ) := by
  let X : ℕ → Ω → ℝ := fun k ω => B (pastIndex k) ω
  have hident0 : ∀ k, IdentDistrib (X k) (B 0) μ μ := fun k => h.identDistribB (pastIndex k)
  have hident : ∀ k, IdentDistrib (X k) (X 0) μ μ := fun k => (hident0 k).trans (hident0 0).symm
  have hint : Integrable (X 0) μ := (hident0 0).integrable_iff.mpr h.integrableB
  have hindep : Pairwise (fun i j => X i ⟂ᵢ[μ] X j) := by
    intro i j hij
    have hne : (Sum.inr (pastIndex i) : ℤ ⊕ ℤ) ≠ Sum.inr (pastIndex j) := fun h' =>
      hij (pastIndex_injective (Sum.inr.inj h'))
    simpa [X] using h.independent.indepFun hne
  have hmean : ∫ ω, X 0 ω ∂μ = ρ := (hident0 0).integral_eq.trans h.meanB
  simpa [X, pastSum, hmean] using ProbabilityTheory.strong_law_ae_real X hint hindep hident

/-- Under `ρ < s`, all empty-past histories are almost surely bounded by one path-dependent constant. -/
theorem historiesBounded_ae (s : ℕ) (ρ : ℝ) (A B : ℤ → Ω → ℝ) (hs : 0 < s) (hρ : ρ < s)
    (h : QueueInput μ A B ρ) :
    ∀ᵐ ω ∂μ, HistoriesBounded s (fun i => A i ω) (fun i => B i ω) := by
  have hA_nonneg : ∀ᵐ ω ∂μ, ∀ i : ℤ, 0 ≤ A i ω := ae_all_iff.mpr h.nonnegativeA
  filter_upwards [hA_nonneg, past_averages_B_ae h, past_averages_A_ae h] with ω hA hBavg hAavg
  exact historiesBounded_of_past_averages s (fun i => A i ω) (fun i => B i ω) ρ hs hρ hA hBavg hAavg

theorem wait_eq_emptyLimit_head_ae (s : ℕ) (ρ : ℝ) (A B : ℤ → Ω → ℝ) (hs : 0 < s) (hρ : ρ < s)
    (h : QueueInput μ A B ρ) :
    ∀ᵐ ω ∂μ, wait s A B ω = ENNReal.ofReal ((emptyLimit s (fun i => A i ω) (fun i => B i ω)).headD 0) := by
  filter_upwards [historiesBounded_ae s ρ A B hs hρ h] with ω hb
  exact wait_eq_emptyLimit_head s A B ω hb

theorem wait_lt_top_ae (s : ℕ) (ρ : ℝ) (A B : ℤ → Ω → ℝ) (hs : 0 < s) (hρ : ρ < s)
    (h : QueueInput μ A B ρ) :
    ∀ᵐ ω ∂μ, wait s A B ω < ∞ := by
  filter_upwards [wait_eq_emptyLimit_head_ae s ρ A B hs hρ h] with ω hw
  rw [hw]
  exact ENNReal.ofReal_lt_top

/-- Almost surely, the empty-past workload limit obeys the Kiefer–Wolfowitz recursion. -/
theorem emptyLimit_shift_ae (s : ℕ) (ρ : ℝ) (A B : ℤ → Ω → ℝ) (hs : 0 < s) (hρ : ρ < s)
    (h : QueueInput μ A B ρ) :
    ∀ᵐ ω ∂μ, emptyLimit s (fun i => A i ω) (fun i => B i ω) =
      queueStep (B (-1) ω) (A (-1) ω)
        (emptyLimit s (fun i => A (i - 1) ω) (fun i => B (i - 1) ω)) := by
  filter_upwards [historiesBounded_ae s ρ A B hs hρ h,
      historiesBounded_ae s ρ _ _ hs hρ h.shift] with ω hb hbp
  exact emptyLimit_shift s (fun i => A i ω) (fun i => B i ω) hb hbp

end QueueInputHelpers

section MeasurabilityAndStationarity

private theorem getD_zero_eq_headD (l : List ℝ) : l.getD 0 0 = l.headD 0 := by
  cases l <;> rfl

private theorem measurable_orderedInsert_getD {α : Type*} [MeasurableSpace α]
    (k : ℕ) (f : α → ℝ) (g : α → List ℝ)
    (hf : Measurable f)
    (hlen : ∀ ω, (g ω).length = k)
    (hg : ∀ i : ℕ, Measurable (fun ω => (g ω).getD i 0)) :
    ∀ i : ℕ, Measurable (fun ω => (List.orderedInsert (· ≤ ·) (f ω) (g ω)).getD i 0) := by
  induction k generalizing g with
  | zero =>
    intro i
    have hnil : ∀ ω, g ω = [] := fun ω => List.eq_nil_of_length_eq_zero (hlen ω)
    have hfun : (fun ω => (List.orderedInsert (· ≤ ·) (f ω) (g ω)).getD i 0) =
        fun ω => ([f ω] : List ℝ).getD i 0 := by
      funext ω; rw [hnil ω]; rfl
    rw [hfun]
    cases i with
    | zero => simpa using hf
    | succ i =>
      have : (fun ω => ([f ω] : List ℝ).getD (i + 1) 0) = fun _ => (0 : ℝ) := by
        funext ω; rfl
      rw [this]
      exact measurable_const
  | succ k ih =>
    have hhead_meas : Measurable (fun ω => (g ω).headD 0) := by
      have hfun : (fun ω => (g ω).headD 0) = fun ω => (g ω).getD 0 0 := by
        funext ω; exact (getD_zero_eq_headD (g ω)).symm
      rw [hfun]
      exact hg 0
    have htail_len : ∀ ω, (g ω).tail.length = k := fun ω => by
      rw [List.length_tail, hlen ω]; rfl
    have htail_meas : ∀ j : ℕ, Measurable (fun ω => (g ω).tail.getD j 0) := by
      intro j
      have hfun : (fun ω => (g ω).tail.getD j 0) = fun ω => (g ω).getD (j + 1) 0 := by
        funext ω
        cases hgw : g ω with
        | nil => exfalso; have := hlen ω; simp [hgw] at this
        | cons x xs => rfl
      rw [hfun]
      exact hg (j + 1)
    have hrec := ih (fun ω => (g ω).tail) htail_len htail_meas
    intro i
    have hle_set : MeasurableSet {ω | f ω ≤ (g ω).headD 0} :=
      measurableSet_le hf hhead_meas
    cases i with
    | zero =>
      have hfun : (fun ω => (List.orderedInsert (· ≤ ·) (f ω) (g ω)).getD 0 0) =
          fun ω => if f ω ≤ (g ω).headD 0 then f ω else (g ω).headD 0 := by
        funext ω
        cases hgw : g ω with
        | nil => exfalso; have := hlen ω; simp [hgw] at this
        | cons x xs =>
          simp only [List.orderedInsert, List.headD_cons]
          split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hle_set hf hhead_meas
    | succ j =>
      have hfun : (fun ω => (List.orderedInsert (· ≤ ·) (f ω) (g ω)).getD (j + 1) 0) =
          fun ω => if f ω ≤ (g ω).headD 0 then (g ω).getD j 0
            else (List.orderedInsert (· ≤ ·) (f ω) (g ω).tail).getD j 0 := by
        funext ω
        cases hgw : g ω with
        | nil => exfalso; have := hlen ω; simp [hgw] at this
        | cons x xs =>
          simp only [List.orderedInsert, List.headD_cons, List.tail_cons]
          split_ifs <;> rfl
      rw [hfun]
      exact Measurable.ite hle_set (hg j) (hrec j)

private theorem measurable_insertionSort_getD {α : Type*} [MeasurableSpace α]
    (k : ℕ) (g : α → List ℝ)
    (hlen : ∀ ω, (g ω).length = k)
    (hg : ∀ i : ℕ, Measurable (fun ω => (g ω).getD i 0)) :
    ∀ i : ℕ, Measurable (fun ω => ((g ω).insertionSort (· ≤ ·)).getD i 0) := by
  induction k generalizing g with
  | zero =>
    intro i
    have hnil : ∀ ω, g ω = [] := fun ω => List.eq_nil_of_length_eq_zero (hlen ω)
    have hfun : (fun ω => ((g ω).insertionSort (· ≤ ·)).getD i 0) = fun _ => (0 : ℝ) := by
      funext ω; rw [hnil ω]; rfl
    rw [hfun]
    exact measurable_const
  | succ k ih =>
    have hhead_meas : Measurable (fun ω => (g ω).headD 0) := by
      have hfun : (fun ω => (g ω).headD 0) = fun ω => (g ω).getD 0 0 := by
        funext ω; exact (getD_zero_eq_headD (g ω)).symm
      rw [hfun]
      exact hg 0
    have htail_len : ∀ ω, (g ω).tail.length = k := fun ω => by
      rw [List.length_tail, hlen ω]; rfl
    have htail_meas : ∀ j : ℕ, Measurable (fun ω => (g ω).tail.getD j 0) := by
      intro j
      have hfun : (fun ω => (g ω).tail.getD j 0) = fun ω => (g ω).getD (j + 1) 0 := by
        funext ω
        cases hgw : g ω with
        | nil => exfalso; have := hlen ω; simp [hgw] at this
        | cons x xs => rfl
      rw [hfun]
      exact hg (j + 1)
    have hsort_tail := ih (fun ω => (g ω).tail) htail_len htail_meas
    have hsort_len : ∀ ω, ((g ω).tail.insertionSort (· ≤ ·)).length = k := fun ω => by
      rw [List.length_insertionSort, htail_len ω]
    have hins := measurable_orderedInsert_getD k (fun ω => (g ω).headD 0)
      (fun ω => (g ω).tail.insertionSort (· ≤ ·)) hhead_meas hsort_len hsort_tail
    intro i
    have hfun : (fun ω => ((g ω).insertionSort (· ≤ ·)).getD i 0) =
        fun ω => (List.orderedInsert (· ≤ ·) ((g ω).headD 0)
          ((g ω).tail.insertionSort (· ≤ ·))).getD i 0 := by
      funext ω
      cases hgw : g ω with
      | nil => exfalso; have := hlen ω; simp [hgw] at this
      | cons x xs => rfl
    rw [hfun]
    exact hins i

private theorem measurable_queueStep_getD {α : Type*} [MeasurableSpace α]
    (s : ℕ) (b a : α → ℝ) (g : α → List ℝ)
    (hb : Measurable b) (ha : Measurable a)
    (hlen : ∀ ω, (g ω).length = s)
    (hg : ∀ i : ℕ, Measurable (fun ω => (g ω).getD i 0)) :
    ∀ i : ℕ, Measurable (fun ω => (queueStep (b ω) (a ω) (g ω)).getD i 0) := by
  cases s with
  | zero =>
    intro i
    have hnil : ∀ ω, g ω = [] := fun ω => List.eq_nil_of_length_eq_zero (hlen ω)
    have hfun : (fun ω => (queueStep (b ω) (a ω) (g ω)).getD i 0) = fun _ => (0 : ℝ) := by
      funext ω; rw [hnil ω]; rfl
    rw [hfun]
    exact measurable_const
  | succ s =>
    let raw : α → List ℝ := fun ω =>
      (((g ω).headD 0 + b ω) :: (g ω).tail).map (fun u => max 0 (u - a ω))
    have hraw_eq : ∀ ω, queueStep (b ω) (a ω) (g ω) = (raw ω).insertionSort (· ≤ ·) := by
      intro ω
      cases hgw : g ω with
      | nil => exfalso; have := hlen ω; simp [hgw] at this
      | cons x xs => simp [queueStep, raw, hgw]
    have hraw_len : ∀ ω, (raw ω).length = s + 1 := fun ω => by
      simp [raw, hlen ω]
    have hraw_meas : ∀ j : ℕ, Measurable (fun ω => (raw ω).getD j 0) := by
      intro j
      cases j with
      | zero =>
        have hfun : (fun ω => (raw ω).getD 0 0) = fun ω => max 0 ((g ω).getD 0 0 + b ω - a ω) := by
          funext ω
          dsimp [raw]
          rw [getD_zero_eq_headD, getD_zero_eq_headD]
          rfl
        rw [hfun]
        exact measurable_const.max (((hg 0).add hb).sub ha)
      | succ j =>
        by_cases hj : j < s
        · have hfun : (fun ω => (raw ω).getD (j + 1) 0) =
              fun ω => max 0 ((g ω).getD (j + 1) 0 - a ω) := by
            funext ω
            cases hgw : g ω with
            | nil => exfalso; have := hlen ω; simp [hgw] at this
            | cons x xs =>
              have hxs : j < xs.length := by
                have := hlen ω; simp [hgw] at this; omega
              simp [raw, hgw, List.getD_eq_getElem?_getD, hxs]
          rw [hfun]
          exact measurable_const.max ((hg (j + 1)).sub ha)
        · have hfun : (fun ω => (raw ω).getD (j + 1) 0) = fun _ => (0 : ℝ) := by
            funext ω
            have hge : (raw ω).length ≤ j + 1 := by rw [hraw_len ω]; omega
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]
          rw [hfun]
          exact measurable_const
    intro i
    have hfun : (fun ω => (queueStep (b ω) (a ω) (g ω)).getD i 0) =
        fun ω => ((raw ω).insertionSort (· ≤ ·)).getD i 0 := by
      funext ω; rw [hraw_eq ω]
    rw [hfun]
    exact measurable_insertionSort_getD (s + 1) raw hraw_len hraw_meas i

/-- Every coordinate of `fromEmpty s n` is measurable with respect to any
    sigma-algebra making the inputs at indices `-n, ..., -1` measurable. -/
theorem measurable_fromEmpty_getD {α : Type*} [MeasurableSpace α]
    (s n : ℕ) (A B : ℤ → α → ℝ)
    (hA : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ -1 → Measurable (A i))
    (hB : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ -1 → Measurable (B i))
    (j : ℕ) :
    Measurable (fun ω => (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).getD j 0) := by
  induction n generalizing A B j with
  | zero =>
    have hfun : (fun ω => (fromEmpty s 0 (fun i => A i ω) (fun i => B i ω)).getD j 0) =
        fun _ => (List.replicate s (0 : ℝ)).getD j 0 := by
      funext ω; rfl
    rw [hfun]
    exact measurable_const
  | succ n ih =>
    have hfun : (fun ω => (fromEmpty s (n + 1) (fun i => A i ω) (fun i => B i ω)).getD j 0) =
        fun ω => (queueStep (B (-1) ω) (A (-1) ω)
          (fromEmpty s n (fun i => A (i - 1) ω) (fun i => B (i - 1) ω))).getD j 0 := by
      funext ω
      rw [fromEmpty_succ_shift]
    rw [hfun]
    have hA_prev : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ -1 → Measurable (A (i - 1)) := by
      intro i hlo hhi
      exact hA (i - 1) (by omega) (by omega)
    have hB_prev : ∀ i : ℤ, -(n : ℤ) ≤ i → i ≤ -1 → Measurable (B (i - 1)) := by
      intro i hlo hhi
      exact hB (i - 1) (by omega) (by omega)
    exact measurable_queueStep_getD s (B (-1)) (A (-1))
      (fun ω => fromEmpty s n (fun i => A (i - 1) ω) (fun i => B (i - 1) ω))
      (hB (-1) (by omega) le_rfl) (hA (-1) (by omega) le_rfl)
      (fun ω => fromEmpty_length s n _ _)
      (fun k => ih (fun i => A (i - 1)) (fun i => B (i - 1)) hA_prev hB_prev k) j

noncomputable def emptyLimitVec (s : ℕ) (A B : ℤ → ℝ) (i : Fin s) : ℝ :=
  ⨆ n : ℕ, (fromEmpty s n A B).getD i 0

theorem emptyLimit_eq_ofFn_emptyLimitVec_of_bounded (s : ℕ) (A B : ℤ → ℝ)
    (hb : HistoriesBounded s A B) :
    emptyLimit s A B = List.ofFn (emptyLimitVec s A B) := by
  obtain ⟨C, hC⟩ := hb
  have hlim : ListLimit (fun n => fromEmpty s n A B) (List.ofFn (emptyLimitVec s A B)) := by
    intro e he
    have hcoord : ∀ i : Fin s, ∀ᶠ n : ℕ in atTop,
        dist ((fromEmpty s n A B).getD i 0) (emptyLimitVec s A B i) < e := by
      intro i
      have hm : Monotone (fun n => (fromEmpty s n A B).getD i 0) := by
        apply monotone_nat_of_le_succ
        intro n
        have hi : (i : ℕ) < (fromEmpty s n A B).length := by rw [fromEmpty_length]; exact i.isLt
        have hi' : (i : ℕ) < (fromEmpty s (n + 1) A B).length := by
          rw [fromEmpty_length]; exact i.isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi', Option.getD_some]
        exact (fromEmpty_succ_mono s n A B).get hi hi'
      have hbound : BddAbove (Set.range fun n => (fromEmpty s n A B).getD i 0) := by
        refine ⟨C, ?_⟩
        rintro _ ⟨n, rfl⟩
        have hi : (i : ℕ) < (fromEmpty s n A B).length := by rw [fromEmpty_length]; exact i.isLt
        simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
        exact hC n _ (List.getElem_mem hi)
      exact Metric.tendsto_nhds.mp (tendsto_atTop_ciSup hm hbound) e he
    filter_upwards [Filter.eventually_all.mpr hcoord] with n hn
    apply List.forall₂_iff_get.mpr
    refine ⟨by simp [fromEmpty_length], ?_⟩
    intro j hj hj'
    have hi := hn (⟨j, by rwa [fromEmpty_length] at hj⟩ : Fin s)
    rw [Real.dist_eq] at hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] using hi.le
  exact listLimit_unique (emptyLimit_convergence s A B ⟨C, hC⟩) hlim

theorem measurable_emptyLimitVec {α : Type*} [MeasurableSpace α]
    (s : ℕ) (A B : ℤ → α → ℝ)
    (hA : ∀ i : ℤ, i ≤ -1 → Measurable (A i))
    (hB : ∀ i : ℤ, i ≤ -1 → Measurable (B i)) :
    Measurable (fun ω => emptyLimitVec s (fun i => A i ω) (fun i => B i ω)) := by
  refine measurable_pi_lambda _ fun i => ?_
  unfold emptyLimitVec
  exact Measurable.iSup fun n =>
    measurable_fromEmpty_getD s n A B
      (fun k _ hk => hA k hk) (fun k _ hk => hB k hk) i

theorem measurable_wait {α : Type*} [MeasurableSpace α]
    (s : ℕ) (A B : ℤ → α → ℝ)
    (hA : ∀ i : ℤ, i ≤ -1 → Measurable (A i))
    (hB : ∀ i : ℤ, i ≤ -1 → Measurable (B i)) :
    Measurable (wait s A B) := by
  unfold wait
  refine Measurable.iSup fun n => ?_
  have hhead : (fun ω => ENNReal.ofReal ((fromEmpty s n (fun i => A i ω) (fun i => B i ω)).headD 0)) =
      fun ω => ENNReal.ofReal ((fromEmpty s n (fun i => A i ω) (fun i => B i ω)).getD 0 0) := by
    funext ω; rw [getD_zero_eq_headD]
  rw [hhead]
  exact ENNReal.measurable_ofReal.comp
    (measurable_fromEmpty_getD s n A B (fun k _ hk => hA k hk) (fun k _ hk => hB k hk) 0)

section Stationarity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {A B : ℤ → Ω → ℝ} {ρ : ℝ}

/-- The full two-sided input process is identically distributed with its one-step shift. -/
theorem queueInput_shift_identDistrib (h : QueueInput μ A B ρ) :
    IdentDistrib
      (fun ω (j : ℤ ⊕ ℤ) => Sum.elim A B j ω)
      (fun ω (j : ℤ ⊕ ℤ) => Sum.elim (fun i => A (i - 1)) (fun i => B (i - 1)) j ω) μ μ := by
  have hmarg : ∀ j : ℤ ⊕ ℤ,
      IdentDistrib (Sum.elim A B j)
        (Sum.elim (fun i => A (i - 1)) (fun i => B (i - 1)) j) μ μ := by
    rintro (i | i)
    · exact (h.identDistribA i).trans (h.identDistribA (i - 1)).symm
    · exact (h.identDistribB i).trans (h.identDistribB (i - 1)).symm
  exact IdentDistrib.pi hmarg h.independent h.shift.independent

/-- Stationarity of the empty-past workload limit vector. -/
theorem emptyLimitVec_shift_identDistrib (s : ℕ) (h : QueueInput μ A B ρ) :
    IdentDistrib
      (fun ω => emptyLimitVec s (fun i => A i ω) (fun i => B i ω))
      (fun ω => emptyLimitVec s (fun i => A (i - 1) ω) (fun i => B (i - 1) ω)) μ μ := by
  let A₀ : ℤ → ((ℤ ⊕ ℤ) → ℝ) → ℝ := fun i p => p (Sum.inl i)
  let B₀ : ℤ → ((ℤ ⊕ ℤ) → ℝ) → ℝ := fun i p => p (Sum.inr i)
  let F : ((ℤ ⊕ ℤ) → ℝ) → (Fin s → ℝ) :=
    fun p => emptyLimitVec s (fun i => A₀ i p) (fun i => B₀ i p)
  have hF : Measurable F := by
    refine measurable_emptyLimitVec s A₀ B₀ ?_ ?_
    · intro i _; exact measurable_pi_apply (Sum.inl i)
    · intro i _; exact measurable_pi_apply (Sum.inr i)
  have hcomp := (queueInput_shift_identDistrib h).comp hF
  have h1 : F ∘ (fun ω (j : ℤ ⊕ ℤ) => Sum.elim A B j ω) =
      fun ω => emptyLimitVec s (fun i => A i ω) (fun i => B i ω) := by
    funext ω; simp only [Function.comp, F, A₀, B₀, Sum.elim_inl, Sum.elim_inr]
  have h2 : F ∘ (fun ω (j : ℤ ⊕ ℤ) => Sum.elim (fun i => A (i - 1)) (fun i => B (i - 1)) j ω) =
      fun ω => emptyLimitVec s (fun i => A (i - 1) ω) (fun i => B (i - 1) ω) := by
    funext ω; simp only [Function.comp, F, A₀, B₀, Sum.elim_inl, Sum.elim_inr]
  rwa [h1, h2] at hcomp

/-- Stationarity of the empty-past waiting time `wait s A B`. -/
theorem wait_shift_identDistrib (s : ℕ) (h : QueueInput μ A B ρ) :
    IdentDistrib (wait s A B) (wait s (fun i => A (i - 1)) (fun i => B (i - 1))) μ μ := by
  let A₀ : ℤ → ((ℤ ⊕ ℤ) → ℝ) → ℝ := fun i p => p (Sum.inl i)
  let B₀ : ℤ → ((ℤ ⊕ ℤ) → ℝ) → ℝ := fun i p => p (Sum.inr i)
  have hG : Measurable (wait s A₀ B₀) := by
    refine measurable_wait s A₀ B₀ ?_ ?_
    · intro i _; exact measurable_pi_apply (Sum.inl i)
    · intro i _; exact measurable_pi_apply (Sum.inr i)
  have hcomp := (queueInput_shift_identDistrib h).comp hG
  have h1 : (wait s A₀ B₀) ∘ (fun ω (j : ℤ ⊕ ℤ) => Sum.elim A B j ω) = wait s A B := by
    funext ω; simp only [Function.comp, wait, A₀, B₀, Sum.elim_inl, Sum.elim_inr]
  have h2 : (wait s A₀ B₀) ∘ (fun ω (j : ℤ ⊕ ℤ) => Sum.elim (fun i => A (i - 1)) (fun i => B (i - 1)) j ω) =
      wait s (fun i => A (i - 1)) (fun i => B (i - 1)) := by
    funext ω; simp only [Function.comp, wait, A₀, B₀, Sum.elim_inl, Sum.elim_inr]
  rwa [h1, h2] at hcomp

/-- Almost surely, `emptyLimitVec` obeys the Kiefer–Wolfowitz recursion. -/
theorem emptyLimitVec_shift_ae (s : ℕ) (ρ : ℝ) (A B : ℤ → Ω → ℝ) (hs : 0 < s) (hρ : ρ < s)
    (h : QueueInput μ A B ρ) :
    ∀ᵐ ω ∂μ, List.ofFn (emptyLimitVec s (fun i => A i ω) (fun i => B i ω)) =
      queueStep (B (-1) ω) (A (-1) ω)
        (List.ofFn (emptyLimitVec s (fun i => A (i - 1) ω) (fun i => B (i - 1) ω))) := by
  filter_upwards [historiesBounded_ae s ρ A B hs hρ h,
      historiesBounded_ae s ρ _ _ hs hρ h.shift] with ω hb hbp
  rw [← emptyLimit_eq_ofFn_emptyLimitVec_of_bounded s _ _ hb,
      ← emptyLimit_eq_ofFn_emptyLimitVec_of_bounded s _ _ hbp]
  exact emptyLimit_shift s (fun i => A i ω) (fun i => B i ω) hb hbp

/-- The shifted empty-past limit depends only on arrivals up to `-2`, so it is
    independent of the arrival `-1` pair `(A (-1), B (-1))`. -/
theorem emptyLimitVec_shift_indep_last (s : ℕ) (h : QueueInput μ A B ρ) :
    IndepFun
      (fun ω => emptyLimitVec s (fun i => A (i - 1) ω) (fun i => B (i - 1) ω))
      (fun ω => (A (-1) ω, B (-1) ω)) μ := by
  let X : ℤ ⊕ ℤ → Ω → ℝ := Sum.elim A B
  let m : ℤ ⊕ ℤ → MeasurableSpace Ω := fun j => MeasurableSpace.comap (X j) inferInstance
  have hm_le : ∀ j, m j ≤ ‹MeasurableSpace Ω› := by
    rintro (i | i)
    · exact (h.measurableA i).comap_le
    · exact (h.measurableB i).comap_le
  let S : Set (ℤ ⊕ ℤ) := {j | match j with | Sum.inl i => i ≤ -2 | Sum.inr i => i ≤ -2}
  let T : Set (ℤ ⊕ ℤ) := {Sum.inl (-1), Sum.inr (-1)}
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]
    intro j hjS hjT
    rcases hjT with rfl | rfl <;> simp [S] at hjS
  have hind : Indep (⨆ j ∈ S, m j) (⨆ j ∈ T, m j) μ :=
    indep_iSup_of_disjoint hm_le h.independent hST
  have hmeas_past : Measurable[⨆ j ∈ S, m j]
      (fun ω => emptyLimitVec s (fun i => A (i - 1) ω) (fun i => B (i - 1) ω)) := by
    letI : MeasurableSpace Ω := ⨆ j ∈ S, m j
    refine measurable_emptyLimitVec s (fun i => A (i - 1)) (fun i => B (i - 1)) ?_ ?_
    · intro i hi
      have hmem : (Sum.inl (i - 1) : ℤ ⊕ ℤ) ∈ S := by simp [S]; omega
      exact measurable_iff_comap_le.mpr (le_biSup m hmem)
    · intro i hi
      have hmem : (Sum.inr (i - 1) : ℤ ⊕ ℤ) ∈ S := by simp [S]; omega
      exact measurable_iff_comap_le.mpr (le_biSup m hmem)
  have hmeas_last : Measurable[⨆ j ∈ T, m j]
      (fun ω => (A (-1) ω, B (-1) ω)) := by
    letI : MeasurableSpace Ω := ⨆ j ∈ T, m j
    have hA1 : Measurable (A (-1)) :=
      measurable_iff_comap_le.mpr (le_biSup m (by simp [T] : (Sum.inl (-1) : ℤ ⊕ ℤ) ∈ T))
    have hB1 : Measurable (B (-1)) :=
      measurable_iff_comap_le.mpr (le_biSup m (by simp [T] : (Sum.inr (-1) : ℤ ⊕ ℤ) ∈ T))
    exact hA1.prodMk hB1
  exact indep_of_indep_of_le hind hmeas_past.comap_le hmeas_last.comap_le

end Stationarity

end MeasurabilityAndStationarity

section Controls

example : pastIndex 0 = -1 := rfl
example : pastIndex 1 = -2 := rfl

/-- Supercritical negative control: with `s = 1`, `A ≡ 1`, `B ≡ 2` (`ρ = 2 > 1`),
    the empty-past workload grows linearly and is not bounded. -/
theorem supercritical_unbounded_control :
    ¬ HistoriesBounded 1 (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ)) := by
  have hval : ∀ n : ℕ, fromEmpty 1 n (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ)) = [(n : ℝ)] := by
    intro n
    induction n with
    | zero => simp [fromEmpty]
    | succ n ih =>
      rw [fromEmpty_succ_shift, ih]
      have hmax : max (0 : ℝ) ((n : ℝ) + 2 - 1) = (n : ℝ) + 1 := by
        rw [max_eq_right (by linarith [Nat.cast_nonneg (α := ℝ) n])]
        ring
      simp only [queueStep, List.map_cons, List.map_nil, hmax, List.insertionSort,
        List.foldr_cons, List.foldr_nil, List.orderedInsert, Nat.cast_add, Nat.cast_one]
  rintro ⟨C, hC⟩
  obtain ⟨n, hn⟩ := exists_nat_gt C
  have hmem : (n : ℝ) ∈ fromEmpty 1 n (fun _ => (1 : ℝ)) (fun _ => (2 : ℝ)) := by
    rw [hval n]; simp
  linarith [hC n (n : ℝ) hmem]

end Controls

#print axioms past_averages_A_ae
#print axioms past_averages_B_ae
#print axioms historiesBounded_ae
#print axioms wait_eq_emptyLimit_head_ae
#print axioms wait_lt_top_ae
#print axioms emptyLimit_shift_ae
#print axioms emptyLimitVec_shift_ae
#print axioms emptyLimitVec_shift_identDistrib
#print axioms wait_shift_identDistrib
#print axioms emptyLimitVec_shift_indep_last
#print axioms supercritical_unbounded_control

end FossHalfLoad
