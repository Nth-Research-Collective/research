import SummationBands
import BoundedAges
import CriticalMomentsStable
import FluidCoeffProps
import Challenge

/-! # Full Integer-Load Asymptotics (`paper/summation.tex`, Subsections 4.2–4.3)

Assembles `O30b`, proving:
1. `fluidCoefficient_lt_top_of_p_gt_one`: for `p = m * (α - 1) > 1`, `fluidCoefficient s k α (m + 1) < ∞`.
2. `bm_mul_Slong_approx`: unified evaluation of `bm m (α - 1) * Slong μ k m A B L h x` across all 5
   regimes of the integer-load table (`p < 1`; `p = 1, m > 1`; `p = 1, m = 1`; `p > 1, m > 1`; `p > 1, m = 1`).
3. `integerTails_proved`: full proof of `FossHalfLoad.integerTails` matching `formal/Challenge.lean` verbatim.
-/

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology

namespace FossHalfLoad

noncomputable section

section Helpers

private lemma bm_pos {m : ℕ} {β : ℝ} (hβ : 0 < β) : 0 < bm m β := by
  unfold bm
  exact one_div_pos.mpr (mul_pos (by exact_mod_cast Nat.factorial_pos (m - 1)) (pow_pos hβ (m - 1)))

private lemma H_L_pow_le_eventually {α L : ℝ} {F : ℝ → ℝ} {m : ℕ}
    (hα : 1 < α) (hL : 0 < L) (hanti : Antitone F) (hF : RegularServiceTail α F) :
    ∀ᶠ x in atTop, H F (L * x) ^ m ≤ 2 * L ^ (-((m : ℝ) * (α - 1))) * H F x ^ m := by
  have hunif := regularServiceTail_H_pow_uniform_compact (m := m) hα hL le_rfl hanti hF 1 one_pos
  filter_upwards [hunif] with x hx
  simpa [show (1 + 1 : ℝ) = 2 by norm_num] using (hx L ⟨le_rfl, le_rfl⟩).2

/-- Splitting `Slong L h x = Sband (L x < n < r T) h x + Sband (r T ≤ n) h x` whenever `L x < r T`. -/
private lemma Slong_eq_add_Sband {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α L h r x : ℝ}
    (hLxrT : L * x < r * critTime μ A B α k x)
    (hsum_long : Summable (fun n : ℕ => if L * x < (n : ℝ) then
      (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0)) :
    Slong μ k m A B L h x =
      Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * critTime μ A B α k x) h x +
      Sband μ k m A B (fun n => r * critTime μ A B α k x ≤ (n : ℝ)) h x := by
  classical
  set T := critTime μ A B α k x
  let g : ℕ → ℝ := fun n => (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x
  have hg_nn : ∀ n : ℕ, 0 ≤ g n := fun n =>
    mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
      (Nat.cast_nonneg _)) measureReal_nonneg
  have h1 : Summable (fun n : ℕ => if L * x < (n : ℝ) ∧ (n : ℝ) < r * T then g n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exact hg_nn n; exact le_rfl)
      (fun n => by split_ifs with h1 h2; exact le_rfl; exact absurd h1.1 h2; exact hg_nn n; exact le_rfl)
      hsum_long
  have h2 : Summable (fun n : ℕ => if r * T ≤ (n : ℝ) then g n else 0) :=
    Summable.of_nonneg_of_le (fun n => by split_ifs; exact hg_nn n; exact le_rfl)
      (fun n => by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (lt_of_lt_of_le hLxrT h1) h2
        · exact hg_nn n
        · exact le_rfl)
      hsum_long
  have hpt : ∀ n : ℕ,
      (if L * x < (n : ℝ) then g n else 0) =
        (if L * x < (n : ℝ) ∧ (n : ℝ) < r * T then g n else 0) +
        (if r * T ≤ (n : ℝ) then g n else 0) := fun n => by
    by_cases hlt : (n : ℝ) < r * T
    · rw [if_neg (not_le_of_gt hlt), add_zero]
      by_cases hgt : L * x < (n : ℝ)
      · rw [if_pos hgt, if_pos ⟨hgt, hlt⟩]
      · rw [if_neg hgt, if_neg (fun h => hgt h.1)]
    · have hge : r * T ≤ (n : ℝ) := not_lt.mp hlt
      rw [if_pos (lt_of_lt_of_le hLxrT hge), if_neg (fun h => hlt h.2), if_pos hge, zero_add]
  have hSlong : Slong μ k m A B L h x = ∑' n : ℕ, if L * x < (n : ℝ) then g n else 0 := by
    unfold Slong Sband; apply tsum_congr; intro n; by_cases h' : L * x < (n : ℝ) <;> simp [h', g]
  have hS1 : Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * T) h x =
      ∑' n : ℕ, if L * x < (n : ℝ) ∧ (n : ℝ) < r * T then g n else 0 := by
    unfold Sband; apply tsum_congr; intro n; by_cases h' : L * x < (n : ℝ) ∧ (n : ℝ) < r * T <;> simp [h', g]
  have hS2 : Sband μ k m A B (fun n => r * T ≤ (n : ℝ)) h x =
      ∑' n : ℕ, if r * T ≤ (n : ℝ) then g n else 0 := by
    unfold Sband; apply tsum_congr; intro n; by_cases h' : r * T ≤ (n : ℝ) <;> simp [h', g]
  rw [hSlong, hS1, hS2, ← h1.tsum_add h2]
  congr 1; funext n; exact hpt n

private lemma Slong_summable_eventually {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k m : ℕ} {α L h : ℝ}
    (hm : 0 < m) (hα : 1 < α) (hL : 1 ≤ L)
    (hF : RegularServiceTail α (tail μ (B 0))) :
    ∀ᶠ x in atTop, Summable (fun n : ℕ => if L * x < (n : ℝ) then
      (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0) := by
  obtain ⟨_, _, hev⟩ := sum_H_pow_div_n_O_H_pow hα hm (tail_antitone μ (B 0)) (fun _ => tail_nonneg μ (B 0) _) hF
  filter_upwards [(Tendsto.const_mul_atTop (by linarith : 0 < L) tendsto_id).eventually hev] with x hx
  refine hx.1.of_nonneg_of_le
    (fun n => by
      by_cases h' : L * x < (n : ℝ)
      · simp only [h', ↓reduceIte]
        exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
          (Nat.cast_nonneg _)) measureReal_nonneg
      · simp only [h', ↓reduceIte]; exact le_rfl)
    (fun n => by
      by_cases h' : L * x < (n : ℝ)
      · simp only [id_eq, h', ↓reduceIte]
        have h1 : critProb μ k n A B h x ≤ 1 := by
          unfold critProb
          exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
        exact mul_le_of_le_one_right
          (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
            (Nat.cast_nonneg _)) h1
      · simp only [id_eq, h', ↓reduceIte]; exact le_rfl)

/-- Decomposition of `waitTail μ s A B x` into bounded-age (`≤ L x`), long-age (`> L x`),
    and exclusion (`¬ hasAtLeastMarks m δ x`) events. -/
private lemma waitTail_bounds_by_L {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s k : ℕ} {α δ L x : ℝ}
    (hks : k < s) (hα : 1 < α) (hδ : 0 < δ) (hx : 0 < x)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    let m := s - k
    let hm : 0 < m := by omega
    μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) +
      μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) ≤
      waitTail μ s A B x ∧
    waitTail μ s A B x ≤
      μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) +
      μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) +
      μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω}) := by
  intro m hm
  have hE_le_m : MeasurableSet ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) :=
    (measurableSet_lt measurable_const
      (measurable_wait s A B (fun i _ => hQ.measurableA i) (fun i _ => hQ.measurableB i))).inter
      (measurableSet_mthOldestCoarseLe hQ.measurableB δ x L hm)
  have hE_gt_m : MeasurableSet ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) :=
    (measurableSet_lt measurable_const
      (measurable_wait s A B (fun i _ => hQ.measurableA i) (fun i _ => hQ.measurableB i))).inter
      (measurableSet_mthOldestCoarseIn hQ.measurableB δ x _ hm)
  have hdisj : Disjoint
      ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω})
      ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) := by
    refine Disjoint.mono Set.inter_subset_right Set.inter_subset_right ?_
    exact mthOldestCoarse_disjoint (P := fun n => (n : ℝ) ≤ L * x) (Q := fun n => L * x < (n : ℝ)) hm
      (fun n ⟨h1, h2⟩ => not_lt_of_ge h1 h2)
  constructor
  · -- Lower bound: disjoint subsets of {ENNReal.ofReal x < wait s A B ω}
    have hsub : ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ∪
        ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) ⊆
        {ω | ENNReal.ofReal x < wait s A B ω} :=
      Set.union_subset Set.inter_subset_left Set.inter_subset_left
    calc μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) +
          μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω})
        = μ.real (({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ∪
            ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω})) :=
          (measureReal_union hdisj hE_gt_m).symm
      _ ≤ μ.real {ω | ENNReal.ofReal x < wait s A B ω} := measureReal_mono hsub
  · -- Upper bound: a.e. coverage by E_le ∪ E_gt ∪ E_bad
    have hae_fin := ae_eventually_no_coarse_marks hα hδ hx.le hQ hF
    have hnull : μ {ω | ¬ ∃ N : ℕ, ∀ l : ℕ, N < l → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))} = 0 :=
      ae_iff.mp hae_fin
    let E_inf : Set Ω := {ω | ¬ ∃ N : ℕ, ∀ l : ℕ, N < l → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))}
    have hcov : {ω | ENNReal.ofReal x < wait s A B ω} ⊆
        (({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ∪
         ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) ∪
         ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω})) ∪ E_inf := by
      intro ω hD
      by_cases hfin : ∃ N : ℕ, ∀ l : ℕ, N < l → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))
      · left
        by_cases hhas : hasAtLeastMarks m δ x B ω
        · have hcard_ex : ∃ N₁ : ℕ, m ≤ ((Finset.Icc (1 : ℕ) N₁).filter
              (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card := by
            rcases hhas with ⟨f, hf_marks⟩
            refine ⟨f.1 ⟨0, hm⟩, ?_⟩
            have hsub_img : Finset.image f.1 Finset.univ ⊆
                (Finset.Icc (1 : ℕ) (f.1 ⟨0, hm⟩)).filter (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω) := by
              intro l hl
              rcases Finset.mem_image.mp hl with ⟨i, _, rfl⟩
              refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨f.2.2 i, ?_⟩, hf_marks i⟩
              rcases lt_or_eq_of_le (Nat.zero_le i.1) with hpos | h0
              · exact (f.2.1 (show (⟨0, hm⟩ : Fin m) < i from hpos)).le
              · have hi0 : i = ⟨0, hm⟩ := Fin.ext h0.symm
                rw [hi0]
            have hcard_img : (Finset.image f.1 Finset.univ).card = m := by
              rw [Finset.card_image_of_injective _ f.2.1.injective, Finset.card_univ, Fintype.card_fin]
            exact le_trans (le_of_eq hcard_img.symm) (Finset.card_le_card hsub_img)
          rcases exists_mthOldestCoarse_of_finite hm hfin hcard_ex with ⟨n, hn1, hn2, _⟩
          by_cases hle : (n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) ≤ L * x
          · exact Or.inl (Or.inl ⟨hD, ⟨n, hn1, hn2, hle⟩⟩)
          · exact Or.inl (Or.inr ⟨hD, ⟨n, hn1, hn2, not_le.mp hle⟩⟩)
        · exact Or.inr ⟨hD, hhas⟩
      · exact Or.inr hfin
    have hle_enn : μ {ω | ENNReal.ofReal x < wait s A B ω} ≤
        μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) +
        μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) +
        μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω}) := by
      calc μ {ω | ENNReal.ofReal x < wait s A B ω}
          ≤ μ (((({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ∪
              ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω})) ∪
              ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω})) ∪ E_inf) :=
            measure_mono hcov
        _ ≤ μ ((({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ∪
              ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω})) ∪
              ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω})) + μ E_inf :=
            measure_union_le _ _
        _ = μ ((({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ∪
              ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω})) ∪
              ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω})) := by
            rw [hnull, add_zero]
        _ ≤ μ (({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ∪
              ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω})) +
            μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω}) :=
            measure_union_le _ _
        _ ≤ μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) +
            μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) +
            μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω}) := by
            gcongr; exact measure_union_le _ _
    have hto := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr
      ⟨measure_ne_top μ _, measure_ne_top μ _⟩, measure_ne_top μ _⟩) hle_enn
    rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩) (measure_ne_top μ _),
      ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)] at hto
    simpa only [waitTail, measureReal_def] using hto

/-- Exclusion bound in `hasAtLeastMarks` form: `μ ({D > x} ∩ {¬ hasAtLeastMarks m δ x}) ≤ C * x^(-Q)`. -/
private lemma not_hasAtLeastMarks_exclusion {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s k : ℕ} {α Q : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α) (hQ_pos : 0 < Q)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    ∃ δ_max > 0, ∃ C > 0, ∀ δ : ℝ, 0 < δ → δ ≤ δ_max →
      ∀ᶠ x in atTop,
        μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks (s - k) δ x B ω}) ≤
          ENNReal.ofReal (C * x ^ (-Q)) := by
  have hr_pos : 0 < k + 1 := Nat.succ_pos k
  have hrs : k + 1 ≤ s := Nat.succ_le_of_lt hks
  have hρ : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hρr : (k : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self k
  obtain ⟨δ_max, hδ_max, C, hC, hev⟩ :=
    coarse_marks_exclusion_prob hr_pos hrs hρ hρr hα one_pos hQ_pos hQ hF
  refine ⟨δ_max, hδ_max, C, hC, fun δ hδ hδ_le => ?_⟩
  filter_upwards [hev δ hδ hδ_le] with x hx
  refine (measure_mono ?_).trans hx
  intro ω ⟨hD, hnot⟩
  refine ⟨by simpa only [one_mul] using hD, fun N => ?_⟩
  by_contra hgt
  push Not at hgt
  set S : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω)
  have hcard : s - k ≤ S.card := by omega
  -- Extract the `s - k` elements of S sorted strictly decreasing -> witnesses `hasAtLeastMarks (s - k) δ x B ω`!
  let L_sort : List ℕ := S.sort (· ≥ ·)
  have hlen : s - k ≤ L_sort.length := by rw [Finset.length_sort]; exact hcard
  have hsorted : L_sort.Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
  have hnodup : L_sort.Nodup := Finset.sort_nodup S (· ≥ ·)
  have hstrict : L_sort.Pairwise (· > ·) :=
    (hsorted.and hnodup).imp fun ⟨hge, hne⟩ => lt_of_le_of_ne hge (Ne.symm hne)
  let f : Fin (s - k) → ℕ := fun i => L_sort.get ⟨i.1, lt_of_lt_of_le i.2 hlen⟩
  have hf_anti : StrictAnti f := fun a b hab =>
    List.pairwise_iff_get.mp hstrict ⟨a.1, lt_of_lt_of_le a.2 hlen⟩ ⟨b.1, lt_of_lt_of_le b.2 hlen⟩ hab
  have hf_pos : 1 ≤ f ⟨s - k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ := by
    have hmem : f ⟨s - k - 1, Nat.sub_lt (by omega) zero_lt_one⟩ ∈ S :=
      (Finset.mem_sort (· ≥ ·)).mp (List.get_mem L_sort _)
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
  apply hnot
  refine ⟨⟨f, hf_anti, fun i => ?_⟩, fun i => ?_⟩
  · have hmem : f i ∈ S := (Finset.mem_sort (· ≥ ·)).mp (List.get_mem L_sort _)
    exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).1
  · have hmem : f i ∈ S := (Finset.mem_sort (· ≥ ·)).mp (List.get_mem L_sort _)
    exact (Finset.mem_filter.mp hmem).2

end Helpers

section FluidCoeffFinite

/-- Finiteness of the integer-load fluid coefficient `fluidCoefficient s k α (s - k + 1)`
    when `p = (s - k) * (α - 1) > 1` (`paper/summation.tex`, Subsection 4.2). -/
theorem fluidCoefficient_lt_top_of_p_gt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s k : ℕ} {α : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α)
    (hp_gt1 : 1 < ((s - k : ℕ) : ℝ) * (α - 1))
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    fluidCoefficient s (k : ℝ) α (s - k + 1) < ∞ := by
  set m : ℕ := s - k
  have hm : 0 < m := by dsimp only [m]; omega
  set β : ℝ := α - 1
  set p : ℝ := (m : ℝ) * β
  have hanti : Antitone (tail μ (B 0)) := tail_antitone μ (B 0)
  set Q : ℝ := ((m + 2 : ℕ) : ℝ) * α + 1
  have hQ_pos : 0 < Q := by positivity
  have hQ_gt : ((s - k + 1 : ℕ) : ℝ) * α < Q := by
    change ((m + 1 : ℕ) : ℝ) * α < ((m + 2 : ℕ) : ℝ) * α + 1
    push_cast; nlinarith
  obtain ⟨δ_max, hδ_max, C_env, hC_env, hev_excl⟩ :=
    not_hasAtLeastMarks_exclusion hk hks hα hQ_pos hQ hF
  set δ : ℝ := min δ_max (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ_max (by norm_num)
  have htend_C := coarseBounded_tendsto_fluidCoefficient hk hks hα hδ_pos hQ_gt hC_env hQ hF
    (hev_excl δ hδ_pos (min_le_left _ _))
  -- Fix ε = 1/8, K = 3, θ = 1 in long_ages_upper_band and bounded_band_sum_upper_p_gt_one
  obtain ⟨C_K, hC_K, hband_up⟩ := long_ages_upper_band hk hks hα hδ_pos hQ hF
  obtain ⟨L₀, hL₀, C_err, hC_err, hband_ev⟩ := hband_up (1 / 8) (by norm_num) (by norm_num) 3 (by norm_num)
  obtain ⟨C_bd, hC_bd, hsum_bd⟩ :=
    bounded_band_sum_upper_p_gt_one hk hm hα (by norm_num : (0 : ℝ) < 1 - 1 / 8) hp_gt1 hQ hF hlight
  set W : ℝ := bm m β * (1 - (1 / 8 : ℝ)) ^ (-(m : ℝ) * α) + C_K * (3 : ℝ) ^ (-(α - 1) / 2) + 1
  have hW_pos : 0 < W := by
    have h1 : 0 < bm m β := bm_pos (by linarith)
    have h2 : 0 < (1 - (1 / 8 : ℝ)) ^ (-(m : ℝ) * α) := Real.rpow_pos_of_pos (by norm_num) _
    have h3 : 0 < (3 : ℝ) ^ (-(α - 1) / 2) := Real.rpow_pos_of_pos (by norm_num) _
    positivity
  let C_fn : ℝ → ℝ≥0∞ := fun L =>
    paretoMeasure α (s - k + 1)
      ({v : MarkVector (s - k + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩
        coarseBoundedSet δ L (show 0 < s - k by omega))
  -- Uniform finite upper bound M_const for C_fn(L).toReal for ALL L > L₀!
  set M_const : ℝ := (C_fn L₀).toReal + W * (C_bd * L₀ ^ (1 - p)) +
    C_err * (2 * L₀ ^ (-p) + 2 * L₀ ^ (-((m + 1 : ℕ) : ℝ) * β))
  have hM_nn : 0 ≤ M_const := by
    have h1 : 0 ≤ (C_fn L₀).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ L₀ ^ (1 - p) := Real.rpow_nonneg (by linarith) _
    have h3 : 0 ≤ L₀ ^ (-p) := Real.rpow_nonneg (by linarith) _
    have h4 : 0 ≤ L₀ ^ (-((m + 1 : ℕ) : ℝ) * β) := Real.rpow_nonneg (by linarith) _
    positivity
  have hC_le_M : ∀ L : ℝ, L₀ < L → C_fn L ≤ ENNReal.ofReal M_const := fun L hL => by
    have hL1 : 1 ≤ L := le_trans hL₀ hL.le
    obtain ⟨hfin_L, hlim_L⟩ := integer_bounded_ages_limit hk hks hα hδ_pos hL1 hQ hF
    obtain ⟨_, hlim_L0⟩ := integer_bounded_ages_limit hk hks hα hδ_pos hL₀ hQ hF
    have hHL0_m := H_L_pow_le_eventually (m := m) hα (by linarith : 0 < L₀) hanti hF
    have hHL0_m1 := H_L_pow_le_eventually (m := m + 1) hα (by linarith : 0 < L₀) hanti hF
    -- Eventually P(D > x, n ≤ L x) / H(x)^(m+1) ≤ P(D > x, n ≤ L₀ x) / H(x)^(m+1) + rest
    have hlim_rhs : Tendsto (fun x =>
        μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L₀ hm B ω}) /
          H (tail μ (B 0)) x ^ (m + 1) +
        (W * (C_bd * L₀ ^ (1 - p)) + C_err * (2 * L₀ ^ (-p) + 2 * L₀ ^ (-((m + 1 : ℕ) : ℝ) * β))))
        atTop (𝓝 M_const) := by
      simpa only [M_const, add_assoc] using hlim_L0.add tendsto_const_nhds
    have hev_le : ∀ᶠ x in atTop,
        μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) /
          H (tail μ (B 0)) x ^ (m + 1) ≤
        μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L₀ hm B ω}) /
          H (tail μ (B 0)) x ^ (m + 1) +
        (W * (C_bd * L₀ ^ (1 - p)) + C_err * (2 * L₀ ^ (-p) + 2 * L₀ ^ (-((m + 1 : ℕ) : ℝ) * β))) := by
      filter_upwards [hband_ev 1 one_pos L₀ le_rfl, hsum_bd L₀ hL₀ L hL, hHL0_m, hHL0_m1,
        eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hbu hsb hHm hHm1 hx hFx
      have hHx_pos : 0 < H (tail μ (B 0)) x := mul_pos hx hFx
      have hHxm1_pos : 0 < H (tail μ (B 0)) x ^ (m + 1) := pow_pos hHx_pos (m + 1)
      have hcov : ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ⊆
          ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L₀ hm B ω}) ∪
          ({ω | ENNReal.ofReal x < wait s A B ω} ∩
            {ω | mthOldestCoarseIn δ x (fun n => L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x) hm B ω}) := by
        intro ω ⟨hD, n, hn1, hn2, hnle⟩
        by_cases hle0 : (n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) ≤ L₀ * x
        · exact Or.inl ⟨hD, n, hn1, hn2, hle0⟩
        · exact Or.inr ⟨hD, n, hn1, hn2, not_le.mp hle0, hnle⟩
      have hunion : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ≤
          μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L₀ hm B ω}) +
          μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩
            {ω | mthOldestCoarseIn δ x (fun n => L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x) hm B ω}) :=
        (measureReal_mono hcov).trans (measureReal_union_le _ _)
      have hband_x := hbu (fun n => L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x) (fun _ h => h.1)
      have hHm_mul : H (tail μ (B 0)) (L₀ * x) ^ m * H (tail μ (B 0)) x ≤
          2 * L₀ ^ (-p) * H (tail μ (B 0)) x ^ (m + 1) := by
        calc H (tail μ (B 0)) (L₀ * x) ^ m * H (tail μ (B 0)) x
            ≤ (2 * L₀ ^ (-p) * H (tail μ (B 0)) x ^ m) * H (tail μ (B 0)) x :=
              mul_le_mul_of_nonneg_right hHm hHx_pos.le
          _ = 2 * L₀ ^ (-p) * H (tail μ (B 0)) x ^ (m + 1) := by rw [pow_succ]; ring
      have hHm1_eq : H (tail μ (B 0)) (L₀ * x) ^ (m + 1) ≤
          2 * L₀ ^ (-((m + 1 : ℕ) : ℝ) * β) * H (tail μ (B 0)) x ^ (m + 1) := by
        simpa only [neg_mul] using hHm1
      have hmid : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩
            {ω | mthOldestCoarseIn δ x (fun n => L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x) hm B ω}) ≤
          (W * (C_bd * L₀ ^ (1 - p)) + C_err * (2 * L₀ ^ (-p) + 2 * L₀ ^ (-((m + 1 : ℕ) : ℝ) * β))) *
            H (tail μ (B 0)) x ^ (m + 1) := by
        calc _ ≤ W * Sband μ k m A B (fun n => L₀ * x < (n : ℝ) ∧ (n : ℝ) ≤ L * x) (1 - 1 / 8) x +
              C_err * (H (tail μ (B 0)) (L₀ * x) ^ m * H (tail μ (B 0)) x + H (tail μ (B 0)) (L₀ * x) ^ (m + 1)) := hband_x
          _ ≤ W * (C_bd * L₀ ^ (1 - p) * H (tail μ (B 0)) x ^ (m + 1)) +
              C_err * (2 * L₀ ^ (-p) * H (tail μ (B 0)) x ^ (m + 1) +
                2 * L₀ ^ (-((m + 1 : ℕ) : ℝ) * β) * H (tail μ (B 0)) x ^ (m + 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left hsb hW_pos.le)
                (mul_le_mul_of_nonneg_left (add_le_add hHm_mul hHm1_eq) hC_err.le)
          _ = _ := by ring
      have hdiv := div_le_div_of_nonneg_right (hunion.trans (add_le_add le_rfl hmid)) hHxm1_pos.le
      rw [add_div, mul_div_cancel_right₀ _ hHxm1_pos.ne'] at hdiv
      exact hdiv
    have htoReal_le : (C_fn L).toReal ≤ M_const := le_of_tendsto_of_tendsto hlim_L hlim_rhs hev_le
    calc C_fn L = ENNReal.ofReal (C_fn L).toReal := (ENNReal.ofReal_toReal hfin_L.ne).symm
      _ ≤ ENNReal.ofReal M_const := ENNReal.ofReal_le_ofReal htoReal_le
  have hlim_le : fluidCoefficient s (k : ℝ) α (s - k + 1) ≤ ENNReal.ofReal M_const :=
    le_of_tendsto htend_C (eventually_gt_atTop L₀ |>.mono hC_le_M)
  exact lt_of_le_of_lt hlim_le ENNReal.ofReal_lt_top

end FluidCoeffFinite

section LongSumAllRegimes

set_option maxHeartbeats 800000 in
/-- Unified evaluation of `bm m (α - 1) * Slong μ k m A B L h x` across all 5 regimes of
    `paper/summation.tex` Subsection 4.3. -/
theorem bm_mul_Slong_approx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s k : ℕ} {α h : ℝ} {ν : Measure Path}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α) (hh : 0 < h)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (hC : CriticalLaw α ν) :
    let F := tail μ (B 0)
    let Tfn := critTime μ A B α k
    let m := s - k
    let β := α - 1
    let p := (m : ℝ) * β
    let d := min α 2
    let C := fluidCoefficient s (k : ℝ) α (m + 1)
    let J := Jterm F Tfn α k m ν
    let I := Iterm F Tfn k β m
    let extra := fun x => if m = 1 then J x else 0
    let R := fun x =>
      if p < 1 then J x
      else if p = 1 then I x + extra x
      else C.toReal * H F x ^ (m + 1) + extra x
    let Tlong := fun x =>
      if p < 1 then h ^ (-(d * p)) * J x
      else if p = 1 then h ^ (-α) * I x + (if m = 1 then h ^ (-(d * p)) * J x else 0)
      else (if m = 1 then h ^ (-(d * p)) * J x else 0)
    ∀ ζ : ℝ, 0 < ζ → ∃ L_min : ℝ, 1 ≤ L_min ∧ ∀ L : ℝ, L_min ≤ L →
      ∀ᶠ x in atTop,
        |bm m β * Slong μ k m A B L h x - Tlong x| ≤ ζ * R x := by
  intro F Tfn m β p d C J I extra R Tlong ζ hζ
  have hm : 0 < m := by dsimp only [m]; omega
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hp : 0 < p := mul_pos (by exact_mod_cast hm) hβ
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hbm : 0 < bm m β := bm_pos hβ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hTx_div := critTime_div_x_tendsto_atTop hk hα hQ hF hlight
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  have hcrit_mom := integerTails_criticalMoment_conjunct hk hks hα hC
  -- Helper: when p < 1 ∨ m = 1, J x = bm * (1/p) * criticalMoment * H(T)^m > 0 eventually,
  -- and bm * K_int r * H(T)^m → h^(-(d*p)) * J x as r ↓ 0!
  have hJ_pos_ev : p < 1 ∨ m = 1 → ∀ᶠ x in atTop, 0 < J x := fun hcond => by
    have hcm_pos : 0 < criticalMoment ν k (d * p) := (hcrit_mom hcond).2
    filter_upwards [hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      hT_atTop.eventually (regularServiceTail_pos hF)] with x hTx hFTx
    dsimp only [J, Jterm]
    exact mul_pos (mul_pos (div_pos hbm hp) hcm_pos) (pow_pos (mul_pos hTx hFTx) m)
  -- Helper: for p < 1 ∨ m = 1, given ε_J > 0, ∃ r₁ ∈ (0, 1], ∀ r ∈ (0, r₁],
  -- eventually |bm * Sband (r T ≤ n) h x - h^(-(d*p)) * J x| ≤ ε_J * J x
  have hcrit_band_J : p < 1 ∨ m = 1 → ∀ ε_J : ℝ, 0 < ε_J →
      ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 ∧ ∀ r : ℝ, 0 < r → r ≤ r₁ →
        ∀ᶠ x in atTop,
          |bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x - h ^ (-(d * p)) * J x| ≤
            ε_J * J x := fun hcond ε_J hε_J => by
    obtain ⟨hint_M, hcm_pos⟩ := hcrit_mom hcond
    obtain ⟨_, hK0_eq, hKr_lim⟩ := K_int_zero_eq_criticalMoment hk hα hp hh hC hint_M
    set c_J : ℝ := (bm m β / p) * criticalMoment ν k (d * p)
    have hc_J_pos : 0 < c_J := mul_pos (div_pos hbm hp) hcm_pos
    have htol : 0 < (ε_J / 2) * (c_J / bm m β) := by positivity
    obtain ⟨r₁', hr₁'_pos, hr₁'⟩ := Metric.tendsto_nhdsWithin_nhds.mp hKr_lim ((ε_J / 2) * (c_J / bm m β)) htol
    refine ⟨min (r₁' / 2) 1, lt_min (by positivity) one_pos, min_le_right _ _, fun r hr hrr1 => ?_⟩
    have hKr_close : |K_int ν α k p h r - K_int ν α k p h 0| < (ε_J / 2) * (c_J / bm m β) := by
      have hr_lt : r < r₁' := lt_of_le_of_lt (hrr1.trans (min_le_left _ _)) (by linarith)
      have := hr₁' hr (by simpa [Real.dist_eq, abs_of_pos hr] using hr_lt)
      simpa [Real.dist_eq] using this
    have hlim_r := critical_age_sum_limit hk hm hα hh hr hQ hF hlight hC
    filter_upwards [hlim_r.eventually (Metric.ball_mem_nhds _ htol),
      hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      hT_atTop.eventually (regularServiceTail_pos hF)] with x hx_ball hTx hFTx
    have hHTm_pos : 0 < H F (Tfn x) ^ m := pow_pos (mul_pos hTx hFTx) m
    have hball : |Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x / H F (Tfn x) ^ m -
        K_int ν α k p h r| < (ε_J / 2) * (c_J / bm m β) := by
      rw [Real.dist_eq] at hx_ball; exact hx_ball
    have hcomb : |Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x / H F (Tfn x) ^ m -
        K_int ν α k p h 0| ≤ ε_J * (c_J / bm m β) := by
      have htri := abs_sub_le
        (Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x / H F (Tfn x) ^ m)
        (K_int ν α k p h r) (K_int ν α k p h 0)
      linarith
    have hK0_J : bm m β * K_int ν α k p h 0 * H F (Tfn x) ^ m = h ^ (-(d * p)) * J x := by
      rw [hK0_eq]; dsimp only [J, Jterm]; ring
    have hJ_eq : J x = c_J * H F (Tfn x) ^ m := rfl
    have hlhs : bm m β * ((Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x / H F (Tfn x) ^ m -
        K_int ν α k p h 0) * H F (Tfn x) ^ m) =
        bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x - h ^ (-(d * p)) * J x := by
      rw [sub_mul, div_mul_cancel₀ _ hHTm_pos.ne', mul_sub, ← mul_assoc, hK0_J]
    have hrhs : bm m β * (ε_J * (c_J / bm m β) * H F (Tfn x) ^ m) = ε_J * J x := by
      rw [hJ_eq]; field_simp [hbm.ne']
    calc |bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x - h ^ (-(d * p)) * J x|
        = |bm m β * ((Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x / H F (Tfn x) ^ m -
            K_int ν α k p h 0) * H F (Tfn x) ^ m)| := by rw [hlhs]
      _ = bm m β * (|Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x / H F (Tfn x) ^ m -
            K_int ν α k p h 0| * H F (Tfn x) ^ m) := by
          rw [abs_mul, abs_mul, abs_of_pos hbm, abs_of_pos hHTm_pos]
      _ ≤ bm m β * (ε_J * (c_J / bm m β) * H F (Tfn x) ^ m) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcomb hHTm_pos.le) hbm.le
      _ = ε_J * J x := hrhs
  -- Split into the 3 regimes: p < 1, p = 1, p > 1
  by_cases hp_lt1 : p < 1
  · -- Regime 1: p < 1. R x = J x, Tlong x = h^(-(d*p)) * J x.
    have hcond : p < 1 ∨ m = 1 := Or.inl hp_lt1
    obtain ⟨_, hcm_pos⟩ := hcrit_mom hcond
    set c_J : ℝ := (bm m β / p) * criticalMoment ν k (d * p)
    have hc_J_pos : 0 < c_J := mul_pos (div_pos hbm hp) hcm_pos
    obtain ⟨r₁, hr₁_pos, hr₁_le1, hcrit_r⟩ := hcrit_band_J hcond (ζ / 2) (by positivity)
    obtain ⟨C_b, hC_b, hband_p⟩ := band_sum_upper_p_lt_one hk hm hα hh hp_lt1 hQ hF hlight
    -- Pick r ∈ (0, r₁] small enough so bm * C_b * r^((1 - p)/2) ≤ (ζ / 2) * c_J
    have hr_ex : ∃ r : ℝ, 0 < r ∧ r ≤ r₁ ∧ bm m β * C_b * r ^ ((1 - p) / 2) ≤ (ζ / 2) * c_J := by
      have hpow0 : Tendsto (fun r : ℝ => bm m β * C_b * r ^ ((1 - p) / 2)) (𝓝[>] 0) (𝓝 0) := by
        have h1 : Tendsto (fun r : ℝ => r ^ ((1 - p) / 2)) (𝓝[>] 0) (𝓝 0) := by
          have := ((Real.continuous_rpow_const (by linarith : (0 : ℝ) ≤ (1 - p) / 2)).continuousAt (x := (0 : ℝ))).tendsto
          rw [Real.zero_rpow (by linarith)] at this
          exact this.mono_left nhdsWithin_le_nhds
        simpa [mul_zero] using h1.const_mul (bm m β * C_b)
      obtain ⟨δ_r, hδ_r, hmem⟩ := Metric.tendsto_nhdsWithin_nhds.mp hpow0 ((ζ / 2) * c_J) (by positivity)
      set r : ℝ := min (δ_r / 2) r₁
      refine ⟨r, lt_min (by positivity) hr₁_pos, min_le_right _ _, ?_⟩
      have hr_pos : 0 < r := lt_min (by positivity) hr₁_pos
      have hlt := hmem hr_pos (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith))
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact hlt.le
    obtain ⟨r, hr_pos, hrr1, hr_bd⟩ := hr_ex
    refine ⟨1, le_rfl, fun L hL => ?_⟩
    filter_upwards [hcrit_r r hr_pos hrr1, hband_p L hL r hr_pos (hrr1.trans hr₁_le1),
      Slong_summable_eventually hm hα hL hF,
      hTx_div.eventually (eventually_gt_atTop (L / r)),
      eventually_gt_atTop (0 : ℝ),
      hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      hT_atTop.eventually (regularServiceTail_pos hF)] with x hcr hbd hsum hTx_gt hx hTx hFTx
    have hLxrT : L * x < r * Tfn x := by
      have h1 := (lt_div_iff₀ hx).mp hTx_gt
      have h2 := mul_lt_mul_of_pos_left h1 hr_pos
      rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne'] at h2; exact h2
    have hsplit := Slong_eq_add_Sband hLxrT hsum
    have hR_eq : R x = J x := by dsimp only [R]; rw [if_pos hp_lt1]
    have hT_eq : Tlong x = h ^ (-(d * p)) * J x := by dsimp only [Tlong]; rw [if_pos hp_lt1]
    have hSband_nn : 0 ≤ Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x := by
      unfold Sband
      exact tsum_nonneg fun n => by
        split_ifs
        · exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
            (Nat.cast_nonneg _)) measureReal_nonneg
        · exact le_rfl
    have hHTm_nn : 0 ≤ H F (Tfn x) ^ m := pow_nonneg (mul_nonneg hTx.le hFTx.le) m
    have hband_J : bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x ≤ (ζ / 2) * J x := by
      have hJ_eq : J x = c_J * H F (Tfn x) ^ m := rfl
      calc bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x
          ≤ bm m β * (C_b * H F (Tfn x) ^ m * r ^ ((1 - p) / 2)) := mul_le_mul_of_nonneg_left hbd hbm.le
        _ = (bm m β * C_b * r ^ ((1 - p) / 2)) * H F (Tfn x) ^ m := by ring
        _ ≤ ((ζ / 2) * c_J) * H F (Tfn x) ^ m := mul_le_mul_of_nonneg_right hr_bd hHTm_nn
        _ = (ζ / 2) * J x := by rw [hJ_eq]; ring
    rw [hsplit, hR_eq, hT_eq, mul_add]
    have htri : |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x +
        bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x - h ^ (-(d * p)) * J x| ≤
        |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x| +
        |bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x - h ^ (-(d * p)) * J x| := by
      rw [add_sub_assoc]; exact abs_add_le _ _
    rw [abs_of_nonneg (mul_nonneg hbm.le hSband_nn)] at htri
    linarith
  · by_cases hp_eq1 : p = 1
    · -- Regime 2: p = 1. Subcases m = 1 vs m > 1!
      obtain ⟨C_band, hC_band, hband_1⟩ := band_sum_asymp_p_eq_one hk hm hα hh hp_eq1 hQ hF hlight
      obtain ⟨hG_pos, _, hTG0⟩ := p_eq_one_endpoint_littleO hk hm hα hp_eq1 hQ hF hlight
      have hFk_pos : ∀ᶠ x in atTop, 0 < F ((k : ℝ) * x) :=
        ((Tendsto.const_mul_atTop hk_pos tendsto_id).eventually (regularServiceTail_pos hF)).mono fun _ h => h
      obtain ⟨L₀, hL₀, r₀, hr₀_pos, hr₀_lt1, hband_ev⟩ := hband_1 (ζ / 3) (by positivity)
      by_cases hm1 : m = 1
      · -- Subcase 2a: p = 1, m = 1. R x = I x + J x, Tlong x = h^(-α) * I x + h^(-(d*p)) * J x.
        have hcond : p < 1 ∨ m = 1 := Or.inr hm1
        obtain ⟨_, hcm_pos⟩ := hcrit_mom hcond
        set c_J : ℝ := (bm m β / p) * criticalMoment ν k (d * p)
        have hc_J_pos : 0 < c_J := mul_pos (div_pos hbm hp) hcm_pos
        obtain ⟨r₁, hr₁_pos, hr₁_le1, hcrit_r⟩ := hcrit_band_J hcond (ζ / 3) (by positivity)
        set r : ℝ := min (min r₀ r₁) ((ζ / 3) * c_J / (bm m β * C_band))
        have hr_pos : 0 < r := lt_min (lt_min hr₀_pos hr₁_pos) (by positivity)
        have hrr0 : r ≤ r₀ := le_trans (min_le_left _ _) (min_le_left _ _)
        have hrr1 : r ≤ r₁ := le_trans (min_le_left _ _) (min_le_right _ _)
        have hr_bd : bm m β * C_band * r ≤ (ζ / 3) * c_J := by
          have h1 : r ≤ (ζ / 3) * c_J / (bm m β * C_band) := min_le_right _ _
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ bm m β * C_band)
          rwa [mul_div_cancel₀ _ (mul_pos hbm hC_band).ne'] at this
        refine ⟨L₀, hL₀, fun L hL => ?_⟩
        have hL1 : 1 ≤ L := le_trans hL₀ hL
        filter_upwards [hband_ev L hL r hr_pos hrr0, hcrit_r r hr_pos hrr1,
          Slong_summable_eventually hm hα hL1 hF,
          hTx_div.eventually (eventually_gt_atTop (L / r)),
          eventually_gt_atTop (0 : ℝ),
          hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          hT_atTop.eventually (regularServiceTail_pos hF), hG_pos, hFk_pos]
          with x hbd hcr hsum hTx_gt hx hTx hFTx hGx hFkx
        have hLxrT : L * x < r * Tfn x := by
          have h1 := (lt_div_iff₀ hx).mp hTx_gt
          have h2 := mul_lt_mul_of_pos_left h1 hr_pos
          rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne'] at h2; exact h2
        have hsplit := Slong_eq_add_Sband hLxrT hsum
        have hR_eq : R x = I x + J x := by dsimp only [R, extra]; rw [if_neg hp_lt1, if_pos hp_eq1, if_pos hm1]
        have hT_eq : Tlong x = h ^ (-α) * I x + h ^ (-(d * p)) * J x := by
          dsimp only [Tlong]; rw [if_neg hp_lt1, if_pos hp_eq1, if_pos hm1]
        have hHTm_nn : 0 ≤ H F (Tfn x) ^ m := pow_nonneg (mul_nonneg hTx.le hFTx.le) m
        have hI_eq : I x = bm m β * F ((k : ℝ) * x) * ∫ u in x..Tfn x, H F u ^ m := rfl
        have hJ_eq : J x = c_J * H F (Tfn x) ^ m := rfl
        have hbd_bm : |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x -
            h ^ (-α) * I x| ≤ (ζ / 3) * I x + (ζ / 3) * J x := by
          have hlhs : bm m β * (Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x -
              h ^ (-α) * F ((k : ℝ) * x) * ∫ u in x..Tfn x, H F u ^ m) =
              bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x -
                h ^ (-α) * I x := by rw [hI_eq]; ring
          have h1 : |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x -
              h ^ (-α) * I x| ≤ bm m β * (ζ / 3 * F ((k : ℝ) * x) * (∫ u in x..Tfn x, H F u ^ m) +
                C_band * H F (Tfn x) ^ m * r) := by
            rw [← hlhs, abs_mul, abs_of_pos hbm]
            exact mul_le_mul_of_nonneg_left hbd hbm.le
          refine h1.trans ?_
          have h2 : bm m β * (C_band * H F (Tfn x) ^ m * r) ≤ (ζ / 3) * J x := by
            calc bm m β * (C_band * H F (Tfn x) ^ m * r)
                = (bm m β * C_band * r) * H F (Tfn x) ^ m := by ring
              _ ≤ ((ζ / 3) * c_J) * H F (Tfn x) ^ m := mul_le_mul_of_nonneg_right hr_bd hHTm_nn
              _ = (ζ / 3) * J x := by rw [hJ_eq]; ring
          have h3 : bm m β * (ζ / 3 * F ((k : ℝ) * x) * ∫ u in x..Tfn x, H F u ^ m) = (ζ / 3) * I x := by
            rw [hI_eq]; ring
          rw [mul_add, h3]; linarith
        have hI_nn : 0 ≤ I x := mul_nonneg (mul_nonneg hbm.le hFkx.le) hGx.le
        have hJ_nn : 0 ≤ J x := mul_nonneg hc_J_pos.le hHTm_nn
        rw [hsplit, hR_eq, hT_eq, mul_add]
        have htri : |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x +
            bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x -
            (h ^ (-α) * I x + h ^ (-(d * p)) * J x)| ≤
            |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x - h ^ (-α) * I x| +
            |bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x - h ^ (-(d * p)) * J x| := by
          have : ∀ a₁ a₂ b₁ b₂ : ℝ, a₁ + a₂ - (b₁ + b₂) = (a₁ - b₁) + (a₂ - b₂) := fun _ _ _ _ => by ring
          rw [this]; exact abs_add_le _ _
        have hζI : 0 ≤ ζ * I x := mul_nonneg hζ.le hI_nn
        have hζJ : 0 ≤ ζ * J x := mul_nonneg hζ.le hJ_nn
        rw [mul_add]; linarith
      · -- Subcase 2b: p = 1, m > 1 (so α = 1 + 1/m < 2, T * F(x) = 1, H(T)^m / I x → 0!).
        have hm2 : 2 ≤ m := by omega
        have hα2 : α < 2 := by
          have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
          nlinarith
        -- Show H(T)^m / I x → 0!
        have hHTm_div_I : Tendsto (fun x => H F (Tfn x) ^ m / I x) atTop (𝓝 0) := by
          have hrat_k : Tendsto (fun x => F x / F ((k : ℝ) * x)) atTop (𝓝 ((k : ℝ) ^ α)) := by
            have h1 := (regularServiceTail_ratio hF hk_pos).inv₀ (Real.rpow_pos_of_pos hk_pos (-α)).ne'
            rw [← Real.rpow_neg hk_pos.le, neg_neg] at h1
            exact h1.congr fun x => by rw [inv_div]
          have hprod : Tendsto (fun x => (bm m β)⁻¹ * (F x / F ((k : ℝ) * x)) *
              (Tfn x * H F (Tfn x) ^ m / ∫ u in x..Tfn x, H F u ^ m)) atTop (𝓝 0) := by
            simpa [mul_zero] using ((hrat_k.const_mul (bm m β)⁻¹).mul hTG0)
          refine hprod.congr' ?_
          filter_upwards [regularServiceTail_pos hF, hFk_pos, hG_pos] with x hFx hFkx hGx
          have hTF1 : Tfn x * F x = 1 := by
            dsimp only [Tfn, critTime, T]; rw [if_pos hα2, one_div_mul_cancel hFx.ne']
          dsimp only [I, Iterm]
          have : Tfn x * F x * H F (Tfn x) ^ m = H F (Tfn x) ^ m := by rw [hTF1, one_mul]
          calc (bm m β)⁻¹ * (F x / F ((k : ℝ) * x)) *
                (Tfn x * H F (Tfn x) ^ m / ∫ u in x..Tfn x, H F u ^ m)
              = (Tfn x * F x * H F (Tfn x) ^ m) /
                (bm m β * F ((k : ℝ) * x) * ∫ u in x..Tfn x, H F u ^ m) := by
                field_simp [hbm.ne', hFkx.ne', hGx.ne']
            _ = H F (Tfn x) ^ m / (bm m β * F ((k : ℝ) * x) * ∫ u in x..Tfn x, H F u ^ m) := by rw [this]
        have hlim_r0 := critical_age_sum_limit hk hm hα hh hr₀_pos hQ hF hlight hC
        have hK_nn : 0 ≤ K_int ν α k p h r₀ := by
          unfold K_int
          exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
            mul_nonneg (Real.rpow_nonneg (lt_trans hr₀_pos ht).le _) measureReal_nonneg
        have hsmall_HT : ∀ᶠ x in atTop,
            (bm m β * C_band * r₀ + bm m β * (K_int ν α k p h r₀ + 1)) * (H F (Tfn x) ^ m / I x) ≤ ζ / 3 := by
          have h1 : Tendsto (fun x => (bm m β * C_band * r₀ + bm m β * (K_int ν α k p h r₀ + 1)) *
              (H F (Tfn x) ^ m / I x)) atTop (𝓝 0) := by
            simpa [mul_zero] using hHTm_div_I.const_mul _
          exact h1.eventually (ge_mem_nhds (by positivity))
        refine ⟨L₀, hL₀, fun L hL => ?_⟩
        have hL1 : 1 ≤ L := le_trans hL₀ hL
        filter_upwards [hband_ev L hL r₀ hr₀_pos le_rfl,
          hlim_r0.eventually (Metric.ball_mem_nhds _ one_pos), hsmall_HT,
          Slong_summable_eventually hm hα hL1 hF,
          hTx_div.eventually (eventually_gt_atTop (L / r₀)),
          eventually_gt_atTop (0 : ℝ),
          hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          hT_atTop.eventually (regularServiceTail_pos hF), hG_pos, hFk_pos]
          with x hbd hcr hsm hsum hTx_gt hx hTx hFTx hGx hFkx
        have hLxrT : L * x < r₀ * Tfn x := by
          have h1 := (lt_div_iff₀ hx).mp hTx_gt
          have h2 := mul_lt_mul_of_pos_left h1 hr₀_pos
          rw [← mul_assoc, mul_div_cancel₀ _ hr₀_pos.ne'] at h2; exact h2
        have hsplit := Slong_eq_add_Sband hLxrT hsum
        have hR_eq : R x = I x := by dsimp only [R, extra]; rw [if_neg hp_lt1, if_pos hp_eq1, if_neg hm1, add_zero]
        have hT_eq : Tlong x = h ^ (-α) * I x := by
          dsimp only [Tlong]; rw [if_neg hp_lt1, if_pos hp_eq1, if_neg hm1, add_zero]
        have hI_pos : 0 < I x := mul_pos (mul_pos hbm hFkx) hGx
        have hHTm_pos : 0 < H F (Tfn x) ^ m := pow_pos (mul_pos hTx hFTx) m
        have hcr_le : Sband μ k m A B (fun n => r₀ * Tfn x ≤ (n : ℝ)) h x ≤
            (K_int ν α k p h r₀ + 1) * H F (Tfn x) ^ m := by
          rw [Real.dist_eq] at hcr
          have h1 := (abs_lt.mp hcr).2
          exact ((div_lt_iff₀ hHTm_pos).mp (by linarith)).le
        have hcr_nn : 0 ≤ Sband μ k m A B (fun n => r₀ * Tfn x ≤ (n : ℝ)) h x := by
          unfold Sband
          exact tsum_nonneg fun n => by
            split_ifs
            · exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
                (Nat.cast_nonneg _)) measureReal_nonneg
            · exact le_rfl
        have hbd_bm : |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r₀ * Tfn x) h x -
            h ^ (-α) * I x| ≤ (ζ / 3) * I x + bm m β * C_band * r₀ * H F (Tfn x) ^ m := by
          have hlhs : bm m β * (Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r₀ * Tfn x) h x -
              h ^ (-α) * F ((k : ℝ) * x) * ∫ u in x..Tfn x, H F u ^ m) =
              bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r₀ * Tfn x) h x -
                h ^ (-α) * I x := by dsimp only [I, Iterm]; ring
          have h1 : |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r₀ * Tfn x) h x -
              h ^ (-α) * I x| ≤ bm m β * (ζ / 3 * F ((k : ℝ) * x) * (∫ u in x..Tfn x, H F u ^ m) +
                C_band * H F (Tfn x) ^ m * r₀) := by
            rw [← hlhs, abs_mul, abs_of_pos hbm]
            exact mul_le_mul_of_nonneg_left hbd hbm.le
          exact h1.trans_eq (by dsimp only [I, Iterm]; ring)
        have hsm' : bm m β * C_band * r₀ * H F (Tfn x) ^ m +
            bm m β * ((K_int ν α k p h r₀ + 1) * H F (Tfn x) ^ m) ≤ (ζ / 3) * I x := by
          have h1 := mul_le_mul_of_nonneg_right hsm hI_pos.le
          rw [mul_assoc, div_mul_cancel₀ _ hI_pos.ne'] at h1
          exact (by ring : bm m β * C_band * r₀ * H F (Tfn x) ^ m +
            bm m β * ((K_int ν α k p h r₀ + 1) * H F (Tfn x) ^ m) =
            (bm m β * C_band * r₀ + bm m β * (K_int ν α k p h r₀ + 1)) * H F (Tfn x) ^ m).symm ▸ h1
        rw [hsplit, hR_eq, hT_eq, mul_add]
        have htri : |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r₀ * Tfn x) h x +
            bm m β * Sband μ k m A B (fun n => r₀ * Tfn x ≤ (n : ℝ)) h x - h ^ (-α) * I x| ≤
            |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r₀ * Tfn x) h x - h ^ (-α) * I x| +
            |bm m β * Sband μ k m A B (fun n => r₀ * Tfn x ≤ (n : ℝ)) h x| := by
          have : ∀ a₁ a₂ b : ℝ, a₁ + a₂ - b = (a₁ - b) + a₂ := fun _ _ _ => by ring
          rw [this]; exact abs_add_le _ _
        rw [abs_of_nonneg (mul_nonneg hbm.le hcr_nn)] at htri
        have hcr_bm := mul_le_mul_of_nonneg_left hcr_le hbm.le
        have hζI : 0 ≤ ζ * I x := mul_nonneg hζ.le hI_pos.le
        linarith
    · -- Regime 3: p > 1. C is positive & finite! Subcases m = 1 vs m > 1.
      have hp_gt1 : 1 < p := lt_of_le_of_ne (not_lt.mp hp_lt1) (Ne.symm hp_eq1)
      have hC_pos : 0 < C := fluidCoefficient_pos (by exact_mod_cast hk) (by exact_mod_cast hks) hα
        (by dsimp only [m]; omega) (by dsimp only [m]; exact_mod_cast (by omega : s - (s - k + 1) < k))
      have hC_lt_top : C < ∞ := fluidCoefficient_lt_top_of_p_gt_one hk hks hα hp_gt1 hQ hF hlight
      have hC_real_pos : 0 < C.toReal := ENNReal.toReal_pos hC_pos.ne' hC_lt_top.ne
      obtain ⟨C_b, hC_b, hband_p⟩ := band_sum_upper_p_gt_one hk hm hα hh hp_gt1 hQ hF hlight
      -- Pick L_min ≥ 1 so bm * C_b * L^(1 - p) ≤ (ζ / 3) * C.toReal for all L ≥ L_min!
      have hL_pow0 : Tendsto (fun L : ℝ => bm m β * C_b * L ^ (1 - p)) atTop (𝓝 0) := by
        rw [show (1 - p) = -(p - 1) by ring]
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < p - 1)).const_mul (bm m β * C_b)
      obtain ⟨L_min', hL_min'⟩ := eventually_atTop.mp (hL_pow0.eventually (ge_mem_nhds (by positivity : 0 < (ζ / 3) * C.toReal)))
      set L_min : ℝ := max L_min' 1
      by_cases hm1 : m = 1
      · -- Subcase 3a: p > 1, m = 1. R x = C.toReal * H(x)^2 + J x, Tlong x = h^(-(d*p)) * J x.
        have hcond : p < 1 ∨ m = 1 := Or.inr hm1
        obtain ⟨_, hcm_pos⟩ := hcrit_mom hcond
        set c_J : ℝ := (bm m β / p) * criticalMoment ν k (d * p)
        have hc_J_pos : 0 < c_J := mul_pos (div_pos hbm hp) hcm_pos
        obtain ⟨r₁, hr₁_pos, hr₁_le1, hcrit_r⟩ := hcrit_band_J hcond (ζ / 3) (by positivity)
        set r : ℝ := min r₁ ((ζ / 3) * c_J / (bm m β * C_b))
        have hr_pos : 0 < r := lt_min hr₁_pos (by positivity)
        have hrr1 : r ≤ r₁ := min_le_left _ _
        have hr_bd : bm m β * C_b * r ≤ (ζ / 3) * c_J := by
          have h1 : r ≤ (ζ / 3) * c_J / (bm m β * C_b) := min_le_right _ _
          have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ bm m β * C_b)
          rwa [mul_div_cancel₀ _ (mul_pos hbm hC_b).ne'] at this
        refine ⟨L_min, le_max_right _ _, fun L hL => ?_⟩
        have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
        have hL_bd : bm m β * C_b * L ^ (1 - p) ≤ (ζ / 3) * C.toReal :=
          hL_min' L (le_trans (le_max_left _ _) hL)
        filter_upwards [hband_p L hL1 r hr_pos (hrr1.trans hr₁_le1), hcrit_r r hr_pos hrr1,
          Slong_summable_eventually hm hα hL1 hF,
          hTx_div.eventually (eventually_gt_atTop (L / r)),
          eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF,
          hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          hT_atTop.eventually (regularServiceTail_pos hF)]
          with x hbd hcr hsum hTx_gt hx hFx hTx hFTx
        have hLxrT : L * x < r * Tfn x := by
          have h1 := (lt_div_iff₀ hx).mp hTx_gt
          have h2 := mul_lt_mul_of_pos_left h1 hr_pos
          rw [← mul_assoc, mul_div_cancel₀ _ hr_pos.ne'] at h2; exact h2
        have hsplit := Slong_eq_add_Sband hLxrT hsum
        have hR_eq : R x = C.toReal * H F x ^ (m + 1) + J x := by
          dsimp only [R, extra]; rw [if_neg hp_lt1, if_neg hp_eq1, if_pos hm1]
        have hT_eq : Tlong x = h ^ (-(d * p)) * J x := by
          dsimp only [Tlong]; rw [if_neg hp_lt1, if_neg hp_eq1, if_pos hm1]
        have hHxm1_nn : 0 ≤ H F x ^ (m + 1) := pow_nonneg (mul_nonneg hx.le hFx.le) (m + 1)
        have hHTm_nn : 0 ≤ H F (Tfn x) ^ m := pow_nonneg (mul_nonneg hTx.le hFTx.le) m
        have hJ_nn : 0 ≤ J x := mul_nonneg hc_J_pos.le hHTm_nn
        have hSband_nn : 0 ≤ Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x := by
          unfold Sband
          exact tsum_nonneg fun n => by
            split_ifs
            · exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
                (Nat.cast_nonneg _)) measureReal_nonneg
            · exact le_rfl
        have hbd_bm : bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x ≤
            (ζ / 3) * (C.toReal * H F x ^ (m + 1)) + (ζ / 3) * J x := by
          have hJ_eq : J x = c_J * H F (Tfn x) ^ m := rfl
          calc bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x
              ≤ bm m β * (C_b * L ^ (1 - p) * H F x ^ (m + 1) + C_b * H F (Tfn x) ^ m * r) :=
                mul_le_mul_of_nonneg_left hbd hbm.le
            _ = (bm m β * C_b * L ^ (1 - p)) * H F x ^ (m + 1) + (bm m β * C_b * r) * H F (Tfn x) ^ m := by ring
            _ ≤ ((ζ / 3) * C.toReal) * H F x ^ (m + 1) + ((ζ / 3) * c_J) * H F (Tfn x) ^ m :=
                add_le_add (mul_le_mul_of_nonneg_right hL_bd hHxm1_nn) (mul_le_mul_of_nonneg_right hr_bd hHTm_nn)
            _ = (ζ / 3) * (C.toReal * H F x ^ (m + 1)) + (ζ / 3) * J x := by rw [hJ_eq]; ring
        rw [hsplit, hR_eq, hT_eq, mul_add]
        have htri : |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x +
            bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x - h ^ (-(d * p)) * J x| ≤
            |bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < r * Tfn x) h x| +
            |bm m β * Sband μ k m A B (fun n => r * Tfn x ≤ (n : ℝ)) h x - h ^ (-(d * p)) * J x| := by
          rw [add_sub_assoc]; exact abs_add_le _ _
        rw [abs_of_nonneg (mul_nonneg hbm.le hSband_nn)] at htri
        have hζC : 0 ≤ ζ * (C.toReal * H F x ^ (m + 1)) :=
          mul_nonneg hζ.le (mul_nonneg hC_real_pos.le hHxm1_nn)
        have hζJ : 0 ≤ ζ * J x := mul_nonneg hζ.le hJ_nn
        rw [mul_add]; linarith
      · -- Subcase 3b: p > 1, m > 1. R x = C.toReal * H(x)^(m+1), Tlong x = 0, H(T)^m / H(x)^(m+1) → 0!
        have hm2 : 2 ≤ m := by omega
        have hB1B0 := B1_div_B0_tendsto_zero_of_p_gt_one_m_gt_one hk hm2 hα hp_gt1 hQ hF hlight
        have hlim_1 := critical_age_sum_limit hk hm hα hh one_pos hQ hF hlight hC
        have hK_nn : 0 ≤ K_int ν α k p h 1 := by
          unfold K_int
          exact setIntegral_nonneg measurableSet_Ioi fun t ht =>
            mul_nonneg (Real.rpow_nonneg (lt_trans one_pos ht).le _) measureReal_nonneg
        have hsmall_HT : ∀ᶠ x in atTop,
            (bm m β * C_b + bm m β * (K_int ν α k p h 1 + 1)) * (H F (Tfn x) ^ m / H F x ^ (m + 1)) ≤
              (ζ / 3) * C.toReal := by
          have h1 : Tendsto (fun x => (bm m β * C_b + bm m β * (K_int ν α k p h 1 + 1)) *
              (H F (Tfn x) ^ m / H F x ^ (m + 1))) atTop (𝓝 0) := by
            simpa [mul_zero] using hB1B0.const_mul _
          exact h1.eventually (ge_mem_nhds (by positivity))
        refine ⟨L_min, le_max_right _ _, fun L hL => ?_⟩
        have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
        have hL_bd : bm m β * C_b * L ^ (1 - p) ≤ (ζ / 3) * C.toReal :=
          hL_min' L (le_trans (le_max_left _ _) hL)
        filter_upwards [hband_p L hL1 1 one_pos le_rfl,
          hlim_1.eventually (Metric.ball_mem_nhds _ one_pos), hsmall_HT,
          Slong_summable_eventually hm hα hL1 hF,
          hTx_div.eventually (eventually_gt_atTop L),
          eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF,
          hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
          hT_atTop.eventually (regularServiceTail_pos hF)]
          with x hbd hcr hsm hsum hTx_gt hx hFx hTx hFTx
        have hLxrT : L * x < 1 * Tfn x := by
          rw [one_mul]; exact (lt_div_iff₀ hx).mp hTx_gt
        have hsplit := Slong_eq_add_Sband hLxrT hsum
        have hR_eq : R x = C.toReal * H F x ^ (m + 1) := by
          dsimp only [R, extra]; rw [if_neg hp_lt1, if_neg hp_eq1, if_neg hm1, add_zero]
        have hT_eq : Tlong x = 0 := by
          dsimp only [Tlong]; rw [if_neg hp_lt1, if_neg hp_eq1, if_neg hm1]
        have hHxm1_pos : 0 < H F x ^ (m + 1) := pow_pos (mul_pos hx hFx) (m + 1)
        have hHTm_pos : 0 < H F (Tfn x) ^ m := pow_pos (mul_pos hTx hFTx) m
        have hcr_le : Sband μ k m A B (fun n => 1 * Tfn x ≤ (n : ℝ)) h x ≤
            (K_int ν α k p h 1 + 1) * H F (Tfn x) ^ m := by
          rw [Real.dist_eq] at hcr
          have h1 := (abs_lt.mp hcr).2
          exact ((div_lt_iff₀ hHTm_pos).mp (by linarith)).le
        have hSlong_nn : 0 ≤ Slong μ k m A B L h x := by
          unfold Slong Sband
          exact tsum_nonneg fun n => by
            split_ifs
            · exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
                (Nat.cast_nonneg _)) measureReal_nonneg
            · exact le_rfl
        have hsm' : (bm m β * C_b) * H F (Tfn x) ^ m +
            bm m β * (K_int ν α k p h 1 + 1) * H F (Tfn x) ^ m ≤
            (ζ / 3) * C.toReal * H F x ^ (m + 1) := by
          have h1 := mul_le_mul_of_nonneg_right hsm hHxm1_pos.le
          rw [mul_assoc, div_mul_cancel₀ _ hHxm1_pos.ne'] at h1
          exact (by ring : (bm m β * C_b) * H F (Tfn x) ^ m +
            bm m β * (K_int ν α k p h 1 + 1) * H F (Tfn x) ^ m =
            (bm m β * C_b + bm m β * (K_int ν α k p h 1 + 1)) * H F (Tfn x) ^ m).symm ▸ h1
        rw [hR_eq, hT_eq, sub_zero, abs_of_nonneg (mul_nonneg hbm.le hSlong_nn), hsplit, mul_add]
        have h1 : bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < 1 * Tfn x) h x ≤
            (bm m β * C_b * L ^ (1 - p)) * H F x ^ (m + 1) + (bm m β * C_b) * H F (Tfn x) ^ m := by
          calc bm m β * Sband μ k m A B (fun n => L * x < (n : ℝ) ∧ (n : ℝ) < 1 * Tfn x) h x
              ≤ bm m β * (C_b * L ^ (1 - p) * H F x ^ (m + 1) + C_b * H F (Tfn x) ^ m * 1) :=
                mul_le_mul_of_nonneg_left hbd hbm.le
            _ = _ := by ring
        have h2 : (bm m β * C_b * L ^ (1 - p)) * H F x ^ (m + 1) ≤ (ζ / 3) * C.toReal * H F x ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hL_bd hHxm1_pos.le
        have h3 : bm m β * Sband μ k m A B (fun n => 1 * Tfn x ≤ (n : ℝ)) h x ≤
            bm m β * (K_int ν α k p h 1 + 1) * H F (Tfn x) ^ m :=
          (mul_le_mul_of_nonneg_left hcr_le hbm.le).trans_eq (by ring)
        have hζC : 0 ≤ ζ * (C.toReal * H F x ^ (m + 1)) :=
          mul_nonneg hζ.le (mul_nonneg hC_real_pos.le hHxm1_pos.le)
        linarith

end LongSumAllRegimes

section IntegerTailsMain

set_option maxHeartbeats 800000 in
/-- Full proof of `FossHalfLoad.integerTails` (`paper/summation.tex`, Subsection 4.3,
    matching `formal/Challenge.lean` verbatim). -/
theorem integerTails_proved {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s k : ℕ} {α : ℝ} {A B : ℤ → Ω → ℝ} {ν : Measure Path}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (hC : CriticalLaw α ν) :
    integerTails s k α ν (tail μ (B 0)) (critTime μ A B α k) (waitTail μ s A B) := by
  unfold integerTails
  set F := tail μ (B 0)
  set Tfn := critTime μ A B α k
  set m : ℕ := s - k
  set β : ℝ := α - 1
  set p : ℝ := (m : ℝ) * β
  set d : ℝ := min α 2
  set C := fluidCoefficient s (k : ℝ) α (m + 1)
  set J := Jterm F Tfn α k m ν
  set I := Iterm F Tfn k β m
  set extra : ℝ → ℝ := fun x => if m = 1 then J x else 0
  set R : ℝ → ℝ := fun x =>
    if p < 1 then J x
    else if p = 1 then I x + extra x
    else C.toReal * H F x ^ (m + 1) + extra x
  have hm : 0 < m := by dsimp only [m]; omega
  have hβ : 0 < β := by dsimp only [β]; linarith
  have hp : 0 < p := mul_pos (by exact_mod_cast hm) hβ
  have hd : 0 < d := lt_min (by linarith) (by norm_num)
  have hbm : 0 < bm m β := bm_pos hβ
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hanti : Antitone F := tail_antitone μ (B 0)
  have hT_atTop := critTime_tendsto_atTop hk hα hQ hF hlight
  have hcrit_mom := integerTails_criticalMoment_conjunct hk hks hα hC
  -- Conjunct 1: p > 1 → positiveFinite C
  have hconj1 : p > 1 → positiveFinite C := fun hp_gt1 =>
    ⟨fluidCoefficient_pos (by exact_mod_cast hk) (by exact_mod_cast hks) hα
      (by dsimp only [m]; omega) (by dsimp only [m]; exact_mod_cast (by omega : s - (s - k + 1) < k)),
     fluidCoefficient_lt_top_of_p_gt_one hk hks hα hp_gt1 hQ hF hlight⟩
  -- Conjunct 2: p < 1 ∨ m = 1 → Integrable (Mpower k (d * p)) ν ∧ 0 < criticalMoment ν k (d * p)
  have hconj2 : p < 1 ∨ m = 1 → Integrable (Mpower k (d * p)) ν ∧ 0 < criticalMoment ν k (d * p) :=
    hcrit_mom
  -- Conjunct 3a: ∀ᶠ x in atTop, 0 < R x
  have hJ_pos_ev : p < 1 ∨ m = 1 → ∀ᶠ x in atTop, 0 < J x := fun hcond => by
    have hcm_pos : 0 < criticalMoment ν k (d * p) := (hcrit_mom hcond).2
    filter_upwards [hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
      hT_atTop.eventually (regularServiceTail_pos hF)] with x hTx hFTx
    dsimp only [J, Jterm]
    exact mul_pos (mul_pos (div_pos hbm hp) hcm_pos) (pow_pos (mul_pos hTx hFTx) m)
  have hextra_nn_ev : ∀ᶠ x in atTop, 0 ≤ extra x := by
    by_cases hm1 : m = 1
    · filter_upwards [hJ_pos_ev (Or.inr hm1)] with x hx
      dsimp only [extra]; rw [if_pos hm1]; exact hx.le
    · filter_upwards with x; dsimp only [extra]; rw [if_neg hm1]
  have hR_pos_ev : ∀ᶠ x in atTop, 0 < R x := by
    by_cases hp_lt1 : p < 1
    · filter_upwards [hJ_pos_ev (Or.inl hp_lt1)] with x hx
      dsimp only [R]; rw [if_pos hp_lt1]; exact hx
    · by_cases hp_eq1 : p = 1
      · obtain ⟨hG_pos, _, _⟩ := p_eq_one_endpoint_littleO hk hm hα hp_eq1 hQ hF hlight
        have hFk_pos : ∀ᶠ x in atTop, 0 < F ((k : ℝ) * x) :=
          ((Tendsto.const_mul_atTop hk_pos tendsto_id).eventually (regularServiceTail_pos hF)).mono fun _ h => h
        filter_upwards [hFk_pos, hG_pos, hextra_nn_ev] with x hFkx hGx hex
        dsimp only [R]; rw [if_neg hp_lt1, if_pos hp_eq1]
        have hI_pos : 0 < I x := mul_pos (mul_pos hbm hFkx) hGx
        linarith
      · have hp_gt1 : 1 < p := lt_of_le_of_ne (not_lt.mp hp_lt1) (Ne.symm hp_eq1)
        have hC_pos : 0 < C.toReal := ENNReal.toReal_pos (hconj1 hp_gt1).1.ne' (hconj1 hp_gt1).2.ne
        filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hextra_nn_ev] with x hx hFx hex
        dsimp only [R]; rw [if_neg hp_lt1, if_neg hp_eq1]
        have h1 : 0 < C.toReal * H F x ^ (m + 1) := mul_pos hC_pos (pow_pos (mul_pos hx hFx) (m + 1))
        linarith
  -- Helper: H(x)^(m+1) / R x → 0 when p ≤ 1, and H(x)^(m+1) ≤ C.toReal⁻¹ * R x when p > 1!
  have hH_div_R_zero_of_p_le1 : p ≤ 1 → Tendsto (fun x => H F x ^ (m + 1) / R x) atTop (𝓝 0) := fun hp_le1 => by
    by_cases hp_lt1 : p < 1
    · have hB0B1 := B0_div_B1_tendsto_zero_of_p_lt_one hk hm hα hp_lt1 hQ hF hlight
      have hcm_pos : 0 < criticalMoment ν k (d * p) := (hcrit_mom (Or.inl hp_lt1)).2
      set c_J : ℝ := (bm m β / p) * criticalMoment ν k (d * p)
      have hc_J_pos : 0 < c_J := mul_pos (div_pos hbm hp) hcm_pos
      have h1 : Tendsto (fun x => c_J⁻¹ * (H F x ^ (m + 1) / H F (Tfn x) ^ m)) atTop (𝓝 0) := by
        simpa [mul_zero] using hB0B1.const_mul c_J⁻¹
      refine h1.congr' ?_
      filter_upwards [hT_atTop.eventually (eventually_gt_atTop (0 : ℝ)),
        hT_atTop.eventually (regularServiceTail_pos hF)] with x hTx hFTx
      have hR_eq : R x = c_J * H F (Tfn x) ^ m := by dsimp only [R, J, Jterm, c_J]; rw [if_pos hp_lt1]
      rw [hR_eq]; field_simp [hc_J_pos.ne', (pow_pos (mul_pos hTx hFTx) m).ne']
    · have hp_eq1 : p = 1 := le_antisymm hp_le1 (not_lt.mp hp_lt1)
      obtain ⟨hG_pos, hxG0, _⟩ := p_eq_one_endpoint_littleO hk hm hα hp_eq1 hQ hF hlight
      have hrat_k : Tendsto (fun x => F x / F ((k : ℝ) * x)) atTop (𝓝 ((k : ℝ) ^ α)) := by
        have h1 := (regularServiceTail_ratio hF hk_pos).inv₀ (Real.rpow_pos_of_pos hk_pos (-α)).ne'
        rw [← Real.rpow_neg hk_pos.le, neg_neg] at h1
        exact h1.congr fun x => by rw [inv_div]
      have hFk_pos : ∀ᶠ x in atTop, 0 < F ((k : ℝ) * x) :=
        ((Tendsto.const_mul_atTop hk_pos tendsto_id).eventually (regularServiceTail_pos hF)).mono fun _ h => h
      have hdom : Tendsto (fun x => (bm m β)⁻¹ * (F x / F ((k : ℝ) * x)) *
          (x * H F x ^ m / ∫ u in x..Tfn x, H F u ^ m)) atTop (𝓝 0) := by
        simpa [mul_zero] using ((hrat_k.const_mul (bm m β)⁻¹).mul hxG0)
      refine squeeze_zero'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hR_pos_ev] with x hx hFx hRx
            exact div_nonneg (pow_nonneg (mul_nonneg hx.le hFx.le) (m + 1)) hRx.le)
        ?_ hdom
      filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hFk_pos, hG_pos, hextra_nn_ev]
        with x hx hFx hFkx hGx hex
      have hI_pos : 0 < I x := mul_pos (mul_pos hbm hFkx) hGx
      have hR_ge : I x ≤ R x := by
        dsimp only [R]; rw [if_neg hp_lt1, if_pos hp_eq1]; linarith
      have hrew : H F x ^ (m + 1) / I x =
          (bm m β)⁻¹ * (F x / F ((k : ℝ) * x)) * (x * H F x ^ m / ∫ u in x..Tfn x, H F u ^ m) := by
        dsimp only [I, Iterm]
        rw [pow_succ']
        unfold H
        field_simp [hbm.ne', hFkx.ne', hGx.ne']
      calc H F x ^ (m + 1) / R x ≤ H F x ^ (m + 1) / I x :=
            div_le_div_of_nonneg_left (pow_nonneg (mul_nonneg hx.le hFx.le) (m + 1)) hI_pos hR_ge
        _ = _ := hrew
  -- Fixed coarse-mark threshold δ > 0 and exclusion bound O(x^(-Q)) = o(R x)
  set Q : ℝ := ((m + 2 : ℕ) : ℝ) * α + 1
  have hQ_pos : 0 < Q := by positivity
  have hQ_gt : ((s - k + 1 : ℕ) : ℝ) * α < Q := by
    change ((m + 1 : ℕ) : ℝ) * α < ((m + 2 : ℕ) : ℝ) * α + 1
    push_cast; nlinarith
  obtain ⟨δ_max, hδ_max, C_env, hC_env, hev_excl⟩ :=
    not_hasAtLeastMarks_exclusion hk hks hα hQ_pos hQ hF
  set δ : ℝ := min δ_max (1 / 2)
  have hδ_pos : 0 < δ := lt_min hδ_max (by norm_num)
  have hδ_half : δ ≤ 1 / 2 := min_le_right _ _
  have hpoly_div_H : Tendsto (fun x => C_env * x ^ (-Q) / H F x ^ (m + 1)) atTop (𝓝 0) := by
    have h1 := poly_div_H_pow_tendsto_zero hα hanti hF (m + 1) hQ_gt
    simpa only [mul_div_assoc, mul_zero] using h1.const_mul C_env
  have hexcl_div_R : Tendsto (fun x => C_env * x ^ (-Q) / R x) atTop (𝓝 0) := by
    by_cases hp_le1 : p ≤ 1
    · have hprod := hpoly_div_H.mul (hH_div_R_zero_of_p_le1 hp_le1)
      rw [mul_zero] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
      have hHxm1 : 0 < H F x ^ (m + 1) := pow_pos (mul_pos hx hFx) (m + 1)
      field_simp [hHxm1.ne']
    · have hp_gt1 : 1 < p := not_le.mp hp_le1
      have hC_pos : 0 < C.toReal := ENNReal.toReal_pos (hconj1 hp_gt1).1.ne' (hconj1 hp_gt1).2.ne
      refine squeeze_zero'
        (by filter_upwards [eventually_gt_atTop (0 : ℝ), hR_pos_ev] with x hx hRx
            exact div_nonneg (mul_nonneg hC_env.le (Real.rpow_nonneg hx.le _)) hRx.le)
        ?_ (by simpa [mul_zero] using hpoly_div_H.const_mul C.toReal⁻¹)
      filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hextra_nn_ev] with x hx hFx hex
      have hHxm1 : 0 < H F x ^ (m + 1) := pow_pos (mul_pos hx hFx) (m + 1)
      have hR_ge : C.toReal * H F x ^ (m + 1) ≤ R x := by
        dsimp only [R]; rw [if_neg (not_lt.mpr hp_gt1.le), if_neg hp_gt1.ne']; linarith
      calc C_env * x ^ (-Q) / R x ≤ C_env * x ^ (-Q) / (C.toReal * H F x ^ (m + 1)) :=
            div_le_div_of_nonneg_left (mul_nonneg hC_env.le (Real.rpow_nonneg hx.le _)) (mul_pos hC_pos hHxm1) hR_ge
        _ = C.toReal⁻¹ * (C_env * x ^ (-Q) / H F x ^ (m + 1)) := by
            field_simp [hC_pos.ne', hHxm1.ne']
  -- Conjunct 3b: waitTail μ s A B x / R x → 1
  have htend_1 : Tendsto (fun x => waitTail μ s A B x / R x) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]
    intro η_raw hη_raw
    set η : ℝ := min η_raw (1 / 2)
    have hη : 0 < η := lt_min hη_raw (by norm_num)
    have hη_le : η ≤ η_raw := min_le_left _ _
    -- Prove BOTH eventually (1 - η / 2) * R x ≤ waitTail x AND waitTail x ≤ (1 + η / 2) * R x!
    -- Part I: LOWER BOUND (1 - η / 2) * R x ≤ waitTail μ s A B x
    have hlower_ev : ∀ᶠ x in atTop, (1 - η / 2) * R x ≤ waitTail μ s A B x := by
      -- Pick ε ∈ (0, 1/4) so (1 + ε)^(-m * α) ≥ 1 - η / 16
      have hcont_lo : ContinuousAt (fun e : ℝ => (1 + e) ^ (-(m : ℝ) * α)) 0 :=
        ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).add continuousAt_id).rpow_const
          (Or.inl (by norm_num))
      obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp hcont_lo (η / 16) (by positivity)
      set ε : ℝ := min (ε₁ / 2) (1 / 8)
      have hε_pos : 0 < ε := lt_min (by positivity) (by norm_num)
      have hε_small : ε < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
      have h1pε_ge : 1 - η / 16 ≤ (1 + ε) ^ (-(m : ℝ) * α) := by
        have hlt : ε < ε₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε₁_pos)
        have h1 := hε₁ (show dist ε 0 < ε₁ by simpa [Real.dist_eq, abs_of_pos hε_pos] using hlt)
        simp only [add_zero, Real.one_rpow, Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).1]
      obtain ⟨L₀, hL₀, C_err, hC_err, hlong_lo⟩ :=
        long_ages_lower hk hks hα hδ_pos hδ_half hε_pos hε_small hQ hF hlight
      obtain ⟨L_min, hL_min, hSlong_1⟩ :=
        bm_mul_Slong_approx hk hks hα one_pos hQ hF hlight hC (η / 16) (by positivity)
      set θ : ℝ := (η / 16) * bm m β
      have hθ_pos : 0 < θ := by positivity
      -- Choose L ≥ max L₀ L_min large enough for p > 1 (C(δ, L) close to C.toReal and error small)!
      have hL_ex : ∃ L : ℝ, max L₀ L_min ≤ L ∧
          (p > 1 → C.toReal - (η / 16) * C.toReal ≤
            (paretoMeasure α (s - k + 1)
              ({v : MarkVector (s - k + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩
                coarseBoundedSet δ L (show 0 < s - k by omega))).toReal ∧
            C_err * (2 * L ^ (-((m + 1 : ℕ) : ℝ) * β)) ≤ (η / 16) * C.toReal) := by
        by_cases hp_gt1 : p > 1
        · have hC_pos : 0 < C.toReal := ENNReal.toReal_pos (hconj1 hp_gt1).1.ne' (hconj1 hp_gt1).2.ne
          have hC_lt_top : C < ∞ := (hconj1 hp_gt1).2
          have htend_C := coarseBounded_tendsto_fluidCoefficient hk hks hα hδ_pos hQ_gt hC_env hQ hF
            (hev_excl δ hδ_pos (min_le_left _ _))
          have htend_real : Tendsto (fun L : ℝ => (paretoMeasure α (s - k + 1)
              ({v : MarkVector (s - k + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩
                coarseBoundedSet δ L (show 0 < s - k by omega))).toReal) atTop (𝓝 C.toReal) :=
            (ENNReal.continuousAt_toReal hC_lt_top.ne).tendsto.comp htend_C
          have hpow0 : Tendsto (fun L : ℝ => C_err * (2 * L ^ (-((m + 1 : ℕ) : ℝ) * β))) atTop (𝓝 0) := by
            have hexp : 0 < ((m + 1 : ℕ) : ℝ) * β := by positivity
            have h1 := (tendsto_rpow_neg_atTop hexp).const_mul (C_err * 2)
            rw [mul_zero] at h1
            exact h1.congr fun L => by rw [mul_assoc, neg_mul]
          have hev_L := (eventually_ge_atTop (max L₀ L_min)).and
            ((htend_real.eventually (lt_mem_nhds (by
              have : 0 < (η / 16) * C.toReal := by positivity
              linarith : C.toReal - (η / 16) * C.toReal < C.toReal))).and
             (hpow0.eventually (ge_mem_nhds (by positivity : 0 < (η / 16) * C.toReal))))
          obtain ⟨L, hL_ge, hC_L, hpow_L⟩ := hev_L.exists
          exact ⟨L, hL_ge, fun _ => ⟨hC_L.le, hpow_L⟩⟩
        · exact ⟨max L₀ L_min, le_rfl, fun h => absurd h hp_gt1⟩
      obtain ⟨L, hL_ge, hL_gt1⟩ := hL_ex
      have hL_ge_L0 : L₀ ≤ L := le_trans (le_max_left _ _) hL_ge
      have hL_ge_min : L_min ≤ L := le_trans (le_max_right _ _) hL_ge
      have hL1 : 1 ≤ L := le_trans hL₀ hL_ge_L0
      obtain ⟨_, hlim_bd⟩ := integer_bounded_ages_limit hk hks hα hδ_pos hL1 hQ hF
      have hHL_m1 := H_L_pow_le_eventually (m := m + 1) hα (by linarith : 0 < L) hanti hF
      by_cases hp_gt1 : p > 1
      · obtain ⟨hC_L_ge, hCerr_L⟩ := hL_gt1 hp_gt1
        have hC_pos : 0 < C.toReal := ENNReal.toReal_pos (hconj1 hp_gt1).1.ne' (hconj1 hp_gt1).2.ne
        filter_upwards [hlong_lo θ hθ_pos L hL_ge_L0, hSlong_1 L hL_ge_min,
          hlim_bd.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < (η / 16) * C.toReal)),
          hHL_m1, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hextra_nn_ev, hR_pos_ev]
          with x hlo hSl hbd_ball hHm1 hx hFx hex hRx
        have hwt := (waitTail_bounds_by_L (L := L) hks hα hδ_pos hx hQ hF).1
        have hHxm1_pos : 0 < H F x ^ (m + 1) := pow_pos (mul_pos hx hFx) (m + 1)
        have hR_eq : R x = C.toReal * H F x ^ (m + 1) + extra x := by
          dsimp only [R]; rw [if_neg (not_lt.mpr hp_gt1.le), if_neg hp_gt1.ne']
        have hT1_eq : (if p < 1 then (1 : ℝ) ^ (-(d * p)) * J x
            else if p = 1 then (1 : ℝ) ^ (-α) * I x + (if m = 1 then (1 : ℝ) ^ (-(d * p)) * J x else 0)
            else (if m = 1 then (1 : ℝ) ^ (-(d * p)) * J x else 0)) = extra x := by
          rw [if_neg (not_lt.mpr hp_gt1.le), if_neg hp_gt1.ne']
          by_cases hm1 : m = 1 <;> simp [extra, hm1]
        rw [hT1_eq] at hSl
        have hbd_ge : (1 - η / 8) * (C.toReal * H F x ^ (m + 1)) ≤
            μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) := by
          rw [Real.dist_eq] at hbd_ball
          have h1 := (abs_lt.mp hbd_ball).1
          have h1' : (1 - η / 8) * C.toReal <
              μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) /
                H F x ^ (m + 1) := by linarith
          have h2 := (lt_div_iff₀ hHxm1_pos).mp h1'
          rw [mul_assoc] at h2; exact h2.le
        have hSl_lo : extra x - (η / 16) * R x ≤ bm m β * Slong μ k m A B L 1 x := by
          linarith [(abs_le.mp hSl).1]
        have hSlong_nn : 0 ≤ Slong μ k m A B L 1 x := by
          unfold Slong Sband
          exact tsum_nonneg fun n => by
            split_ifs
            · exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
                (Nat.cast_nonneg _)) measureReal_nonneg
            · exact le_rfl
        have hcoef_ge : (1 - η / 8) * bm m β ≤ bm m β * (1 + ε) ^ (-(m : ℝ) * α) - θ := by
          have h1 := mul_le_mul_of_nonneg_left h1pε_ge hbm.le
          rw [mul_comm (bm m β) (1 - η / 16), sub_mul, one_mul] at h1
          rw [sub_mul, one_mul]
          have h2 : (η / 8) * bm m β = (η / 16) * bm m β + (η / 16) * bm m β := by ring
          dsimp only [θ]; linarith
        have hCerr_x : C_err * H F (L * x) ^ (m + 1) ≤ (η / 16) * (C.toReal * H F x ^ (m + 1)) := by
          have h1 : H F (L * x) ^ (m + 1) ≤ 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β) * H F x ^ (m + 1) := by
            simpa only [neg_mul] using hHm1
          calc C_err * H F (L * x) ^ (m + 1)
              ≤ C_err * (2 * L ^ (-((m + 1 : ℕ) : ℝ) * β) * H F x ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left h1 hC_err.le
            _ = (C_err * (2 * L ^ (-((m + 1 : ℕ) : ℝ) * β))) * H F x ^ (m + 1) := by ring
            _ ≤ ((η / 16) * C.toReal) * H F x ^ (m + 1) := mul_le_mul_of_nonneg_right hCerr_L hHxm1_pos.le
            _ = (η / 16) * (C.toReal * H F x ^ (m + 1)) := by ring
        have hgt_ge : (1 - η / 8) * (extra x - (η / 16) * R x) - (η / 16) * (C.toReal * H F x ^ (m + 1)) ≤
            μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) := by
          have h1 : (1 - η / 8) * (bm m β * Slong μ k m A B L 1 x) ≤
              (bm m β * (1 + ε) ^ (-(m : ℝ) * α) - θ) * Slong μ k m A B L 1 x := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef_ge hSlong_nn
          have h2 : (1 - η / 8) * (extra x - (η / 16) * R x) ≤ (1 - η / 8) * (bm m β * Slong μ k m A B L 1 x) :=
            mul_le_mul_of_nonneg_left hSl_lo (by linarith [min_le_right η_raw (1 / 2)])
          linarith
        have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
        have hCH_le_R : C.toReal * H F x ^ (m + 1) ≤ R x := by rw [hR_eq]; linarith
        have h1 : (1 - η / 8) * (C.toReal * H F x ^ (m + 1)) +
            ((1 - η / 8) * (extra x - (η / 16) * R x) - (η / 16) * (C.toReal * H F x ^ (m + 1))) =
            (1 - η / 8) * R x - (1 - η / 8) * ((η / 16) * R x) - (η / 16) * (C.toReal * H F x ^ (m + 1)) := by
          rw [hR_eq]; ring
        have h2 : (1 - η / 8) * ((η / 16) * R x) ≤ (η / 16) * R x :=
          mul_le_of_le_one_left (mul_nonneg (by positivity) hRx.le) (by linarith)
        have h3 : (η / 16) * (C.toReal * H F x ^ (m + 1)) ≤ (η / 16) * R x :=
          mul_le_mul_of_nonneg_left hCH_le_R (by positivity)
        have h4 : (1 - η / 2) * R x ≤ (1 - η / 4) * R x :=
          mul_le_mul_of_nonneg_right (by linarith) hRx.le
        have h5 : (1 - η / 4) * R x = (1 - η / 8) * R x - (η / 16) * R x - (η / 16) * R x := by ring
        linarith
      · -- Case p ≤ 1: Tlong(1, x) = R x, and H(L x)^(m+1) = o(R x)!
        have hp_le1 : p ≤ 1 := not_lt.mp hp_gt1
        have hH_o := hH_div_R_zero_of_p_le1 hp_le1
        have hCerr_small : ∀ᶠ x in atTop, C_err * H F (L * x) ^ (m + 1) ≤ (η / 16) * R x := by
          have h1 : Tendsto (fun x => (C_err * (2 * L ^ (-((m + 1 : ℕ) : ℝ) * β))) *
              (H F x ^ (m + 1) / R x)) atTop (𝓝 0) := by
            simpa [mul_zero] using hH_o.const_mul _
          filter_upwards [h1.eventually (ge_mem_nhds (by positivity : 0 < η / 16)), hHL_m1, hR_pos_ev]
            with x hx_le hHm1 hRx
          have h2 : H F (L * x) ^ (m + 1) ≤ 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β) * H F x ^ (m + 1) := by
            simpa only [neg_mul] using hHm1
          calc C_err * H F (L * x) ^ (m + 1)
              ≤ (C_err * (2 * L ^ (-((m + 1 : ℕ) : ℝ) * β))) * H F x ^ (m + 1) := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left h2 hC_err.le
            _ = (C_err * (2 * L ^ (-((m + 1 : ℕ) : ℝ) * β))) * (H F x ^ (m + 1) / R x) * R x := by
                field_simp [hRx.ne']
            _ ≤ (η / 16) * R x := mul_le_mul_of_nonneg_right hx_le hRx.le
        filter_upwards [hlong_lo θ hθ_pos L hL_ge_L0, hSlong_1 L hL_ge_min, hCerr_small,
          eventually_gt_atTop (0 : ℝ), hR_pos_ev] with x hlo hSl hCerr_x hx hRx
        have hwt := (waitTail_bounds_by_L (L := L) hks hα hδ_pos hx hQ hF).1
        have hT1_eq : (if p < 1 then (1 : ℝ) ^ (-(d * p)) * J x
            else if p = 1 then (1 : ℝ) ^ (-α) * I x + (if m = 1 then (1 : ℝ) ^ (-(d * p)) * J x else 0)
            else (if m = 1 then (1 : ℝ) ^ (-(d * p)) * J x else 0)) = R x := by
          by_cases hlt : p < 1
          · dsimp only [R]; rw [if_pos hlt, if_pos hlt, Real.one_rpow, one_mul]
          · have heq : p = 1 := le_antisymm hp_le1 (not_lt.mp hlt)
            dsimp only [R, extra]; rw [if_neg hlt, if_neg hlt, if_pos heq, if_pos heq, Real.one_rpow, one_mul]
            by_cases hm1 : m = 1 <;> simp [hm1]
        rw [hT1_eq] at hSl
        have hSl_lo : (1 - η / 16) * R x ≤ bm m β * Slong μ k m A B L 1 x := by
          linarith [(abs_le.mp hSl).1]
        have hSlong_nn : 0 ≤ Slong μ k m A B L 1 x := by
          unfold Slong Sband
          exact tsum_nonneg fun n => by
            split_ifs
            · exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
                (Nat.cast_nonneg _)) measureReal_nonneg
            · exact le_rfl
        have hcoef_ge : (1 - η / 8) * bm m β ≤ bm m β * (1 + ε) ^ (-(m : ℝ) * α) - θ := by
          have h1 := mul_le_mul_of_nonneg_left h1pε_ge hbm.le
          rw [mul_comm (bm m β) (1 - η / 16), sub_mul, one_mul] at h1
          rw [sub_mul, one_mul]
          have h2 : (η / 8) * bm m β = (η / 16) * bm m β + (η / 16) * bm m β := by ring
          dsimp only [θ]; linarith
        have hgt_ge : (1 - η / 8) * ((1 - η / 16) * R x) - (η / 16) * R x ≤
            μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) := by
          have h1 : (1 - η / 8) * (bm m β * Slong μ k m A B L 1 x) ≤
              (bm m β * (1 + ε) ^ (-(m : ℝ) * α) - θ) * Slong μ k m A B L 1 x := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef_ge hSlong_nn
          have h2 := mul_le_mul_of_nonneg_left hSl_lo (by linarith [min_le_right η_raw (1 / 2)] : 0 ≤ 1 - η / 8)
          linarith
        have hle_nn : 0 ≤ μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) :=
          measureReal_nonneg
        have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
        have h1 : (1 - η / 2) * R x ≤ (1 - η / 8) * ((1 - η / 16) * R x) - (η / 16) * R x := by
          have hcoef : 1 - η / 2 ≤ (1 - η / 8) * (1 - η / 16) - η / 16 := by
            have : 0 ≤ η * η := mul_nonneg hη.le hη.le
            have : (1 - η / 8) * (1 - η / 16) - η / 16 - (1 - η / 2) = η / 4 + η * η / 128 := by ring
            linarith
          have hmul := mul_le_mul_of_nonneg_right hcoef hRx.le
          exact hmul.trans_eq (by ring)
        linarith
    -- Part II: UPPER BOUND waitTail μ s A B x ≤ (1 + η / 2) * R x
    have hupper_ev : ∀ᶠ x in atTop, waitTail μ s A B x ≤ (1 + η / 2) * R x := by
      obtain ⟨C_K, hC_K, hlong_up⟩ := long_ages_upper hk hks hα hδ_pos hQ hF
      -- Pick ε ∈ (0, 1/4) so (1 - ε)^(-m α), (1 - ε)^(-d p), and (1 - ε)^(-α) are all ≤ 1 + η / 32!
      have hcont1 : ContinuousAt (fun e : ℝ => (1 - e) ^ (-(m : ℝ) * α)) 0 :=
        ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).sub continuousAt_id).rpow_const
          (Or.inl (by norm_num))
      have hcont2 : ContinuousAt (fun e : ℝ => (1 - e) ^ (-(d * p))) 0 :=
        ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).sub continuousAt_id).rpow_const
          (Or.inl (by norm_num))
      have hcont3 : ContinuousAt (fun e : ℝ => (1 - e) ^ (-α)) 0 :=
        ((continuousAt_const : ContinuousAt (fun _ : ℝ => (1 : ℝ)) 0).sub continuousAt_id).rpow_const
          (Or.inl (by norm_num))
      obtain ⟨ε₁, hε₁_pos, hε₁⟩ := Metric.continuousAt_iff.mp hcont1 (η / 32) (by positivity)
      obtain ⟨ε₂, hε₂_pos, hε₂⟩ := Metric.continuousAt_iff.mp hcont2 (η / 32) (by positivity)
      obtain ⟨ε₃, hε₃_pos, hε₃⟩ := Metric.continuousAt_iff.mp hcont3 (η / 32) (by positivity)
      set ε : ℝ := min (min (ε₁ / 2) (ε₂ / 2)) (min (ε₃ / 2) (1 / 8))
      have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by norm_num))
      have hε_small : ε < 1 / 4 := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by norm_num)
      have h1mε_pos : 0 < 1 - ε := by linarith
      have h1mε_1 : (1 - ε) ^ (-(m : ℝ) * α) ≤ 1 + η / 32 := by
        have hlt : ε < ε₁ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by linarith)
        have h1 := hε₁ (show dist ε 0 < ε₁ by simpa [Real.dist_eq, abs_of_pos hε_pos] using hlt)
        simp only [sub_zero, Real.one_rpow, Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
      have h1mε_2 : (1 - ε) ^ (-(d * p)) ≤ 1 + η / 32 := by
        have hlt : ε < ε₂ := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_right _ _)) (by linarith)
        have h1 := hε₂ (show dist ε 0 < ε₂ by simpa [Real.dist_eq, abs_of_pos hε_pos] using hlt)
        simp only [sub_zero, Real.one_rpow, Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
      have h1mε_3 : (1 - ε) ^ (-α) ≤ 1 + η / 32 := by
        have hlt : ε < ε₃ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_left _ _)) (by linarith)
        have h1 := hε₃ (show dist ε 0 < ε₃ by simpa [Real.dist_eq, abs_of_pos hε_pos] using hlt)
        simp only [sub_zero, Real.one_rpow, Real.dist_eq] at h1; linarith [(abs_lt.mp h1).2]
      -- Pick K > 2 so C_K * K^(-(α - 1)/2) ≤ (η / 32) * bm m β
      have hK_pow0 : Tendsto (fun K : ℝ => C_K * K ^ (-(α - 1) / 2)) atTop (𝓝 0) := by
        rw [show -(α - 1) / 2 = -((α - 1) / 2) by ring]
        simpa [mul_zero] using (tendsto_rpow_neg_atTop (by linarith : 0 < (α - 1) / 2)).const_mul C_K
      obtain ⟨K, hK_gt2, hK_bd⟩ := ((eventually_gt_atTop (2 : ℝ)).and
        (hK_pow0.eventually (ge_mem_nhds (by positivity : 0 < (η / 32) * bm m β)))).exists
      obtain ⟨L₀, hL₀, C_err, hC_err, hup_ev⟩ := hlong_up ε hε_pos hε_small K hK_gt2
      obtain ⟨L_min, hL_min, hSlong_1mε⟩ :=
        bm_mul_Slong_approx hk hks hα h1mε_pos hQ hF hlight hC (η / 32) (by positivity)
      set θ : ℝ := (η / 32) * bm m β
      have hθ_pos : 0 < θ := by positivity
      -- Choose L ≥ max L₀ L_min so for p > 1, C_err * (2 L^(-p) + 2 L^(-(m+1)β)) ≤ (η / 16) * C.toReal!
      have hL_ex : ∃ L : ℝ, max L₀ L_min ≤ L ∧
          (p > 1 → C_err * (2 * L ^ (-p) + 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β)) ≤ (η / 16) * C.toReal) := by
        by_cases hp_gt1 : p > 1
        · have hC_pos : 0 < C.toReal := ENNReal.toReal_pos (hconj1 hp_gt1).1.ne' (hconj1 hp_gt1).2.ne
          have hpow1 : Tendsto (fun L : ℝ => 2 * L ^ (-p)) atTop (𝓝 0) := by
            simpa [mul_zero] using (tendsto_rpow_neg_atTop hp).const_mul 2
          have hpow2 : Tendsto (fun L : ℝ => 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β)) atTop (𝓝 0) := by
            have hexp : 0 < ((m + 1 : ℕ) : ℝ) * β := by positivity
            have h1 := (tendsto_rpow_neg_atTop hexp).const_mul 2
            rw [mul_zero] at h1
            exact h1.congr fun L => by rw [neg_mul]
          have hsum0 : Tendsto (fun L : ℝ => C_err * (2 * L ^ (-p) + 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β))) atTop (𝓝 0) := by
            simpa [add_zero, mul_zero] using (hpow1.add hpow2).const_mul C_err
          obtain ⟨L, hL_ge, hL_bd⟩ := ((eventually_ge_atTop (max L₀ L_min)).and
            (hsum0.eventually (ge_mem_nhds (by positivity : 0 < (η / 16) * C.toReal)))).exists
          exact ⟨L, hL_ge, fun _ => hL_bd⟩
        · exact ⟨max L₀ L_min, le_rfl, fun h => absurd h hp_gt1⟩
      obtain ⟨L, hL_ge, hL_gt1⟩ := hL_ex
      have hL_ge_L0 : L₀ ≤ L := le_trans (le_max_left _ _) hL_ge
      have hL_ge_min : L_min ≤ L := le_trans (le_max_right _ _) hL_ge
      have hL1 : 1 ≤ L := le_trans hL₀ hL_ge_L0
      obtain ⟨hfin_L, hlim_bd⟩ := integer_bounded_ages_limit hk hks hα hδ_pos hL1 hQ hF
      have hHL_m := H_L_pow_le_eventually (m := m) hα (by linarith : 0 < L) hanti hF
      have hHL_m1 := H_L_pow_le_eventually (m := m + 1) hα (by linarith : 0 < L) hanti hF
      have hexcl_small : ∀ᶠ x in atTop,
          μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω}) ≤ (η / 16) * R x := by
        filter_upwards [hev_excl δ hδ_pos (min_le_left _ _),
          hexcl_div_R.eventually (ge_mem_nhds (by positivity : 0 < η / 16)),
          eventually_gt_atTop (0 : ℝ), hR_pos_ev] with x hexcl hdiv hx hRx
        have h1 : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω}) ≤
            C_env * x ^ (-Q) := by
          rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC_env.le (Real.rpow_nonneg hx.le _)) hexcl
        exact h1.trans ((div_le_iff₀ hRx).mp hdiv)
      have hcoef_le : bm m β * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ ≤
          (1 + 3 * η / 32) * bm m β := by
        have h1 := mul_le_mul_of_nonneg_left h1mε_1 hbm.le
        rw [mul_comm (bm m β) (1 + η / 32), add_mul, one_mul] at h1
        rw [add_mul, one_mul]
        have h3 : (3 * η / 32) * bm m β = (η / 32) * bm m β + (η / 32) * bm m β + (η / 32) * bm m β := by ring
        dsimp only [θ] at hK_bd ⊢; linarith
      by_cases hp_gt1 : p > 1
      · have hCerr_L := hL_gt1 hp_gt1
        have hC_pos : 0 < C.toReal := ENNReal.toReal_pos (hconj1 hp_gt1).1.ne' (hconj1 hp_gt1).2.ne
        have hC_lt_top : C < ∞ := (hconj1 hp_gt1).2
        -- C(δ, L).toReal ≤ C.toReal by monotonicity of paretoMeasure!
        have hCL_le_C : (paretoMeasure α (s - k + 1)
            ({v : MarkVector (s - k + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩
              coarseBoundedSet δ L (show 0 < s - k by omega))).toReal ≤ C.toReal := by
          refine ENNReal.toReal_mono hC_lt_top.ne ?_
          dsimp only [C]
          rw [fluidCoefficient_eq_paretoMeasure s (k : ℝ) α (m + 1) (by omega) hk_pos]
          exact measure_mono Set.inter_subset_left
        filter_upwards [hup_ev θ hθ_pos L hL_ge_L0, hSlong_1mε L hL_ge_min,
          hlim_bd.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < (η / 16) * C.toReal)),
          hexcl_small, hHL_m, hHL_m1, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF,
          hextra_nn_ev, hR_pos_ev]
          with x hup hSl hbd_ball hexcl_x hHm hHm1 hx hFx hex hRx
        have hwt := (waitTail_bounds_by_L (L := L) hks hα hδ_pos hx hQ hF).2
        have hHx_pos : 0 < H F x := mul_pos hx hFx
        have hHxm1_pos : 0 < H F x ^ (m + 1) := pow_pos hHx_pos (m + 1)
        have hR_eq : R x = C.toReal * H F x ^ (m + 1) + extra x := by
          dsimp only [R]; rw [if_neg (not_lt.mpr hp_gt1.le), if_neg hp_gt1.ne']
        have hT_le : (if p < 1 then (1 - ε) ^ (-(d * p)) * J x
            else if p = 1 then (1 - ε) ^ (-α) * I x + (if m = 1 then (1 - ε) ^ (-(d * p)) * J x else 0)
            else (if m = 1 then (1 - ε) ^ (-(d * p)) * J x else 0)) ≤ (1 + η / 32) * extra x := by
          rw [if_neg (not_lt.mpr hp_gt1.le), if_neg hp_gt1.ne']
          by_cases hm1 : m = 1
          · dsimp only [extra]; rw [if_pos hm1, if_pos hm1]
            exact mul_le_mul_of_nonneg_right h1mε_2 (by simpa [extra, hm1] using hex)
          · dsimp only [extra]; rw [if_neg hm1, if_neg hm1, mul_zero]
        have hSl_hi : bm m β * Slong μ k m A B L (1 - ε) x ≤ (1 + η / 32) * extra x + (η / 32) * R x := by
          linarith [(abs_le.mp hSl).2, hT_le]
        have hSlong_nn : 0 ≤ Slong μ k m A B L (1 - ε) x := by
          unfold Slong Sband
          exact tsum_nonneg fun n => by
            split_ifs
            · exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
                (Nat.cast_nonneg _)) measureReal_nonneg
            · exact le_rfl
        have hbd_le : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ≤
            (1 + η / 16) * (C.toReal * H F x ^ (m + 1)) := by
          rw [Real.dist_eq] at hbd_ball
          have h1 := (abs_lt.mp hbd_ball).2
          have h1' : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) /
              H F x ^ (m + 1) < (1 + η / 16) * C.toReal := by linarith
          have h2 := (div_lt_iff₀ hHxm1_pos).mp h1'
          rw [mul_assoc] at h2; exact h2.le
        have hCerr_x : C_err * (H F (L * x) ^ m * H F x + H F (L * x) ^ (m + 1)) ≤
            (η / 16) * (C.toReal * H F x ^ (m + 1)) := by
          have h1 : H F (L * x) ^ m * H F x ≤ 2 * L ^ (-p) * H F x ^ (m + 1) := by
            calc H F (L * x) ^ m * H F x ≤ (2 * L ^ (-p) * H F x ^ m) * H F x :=
                  mul_le_mul_of_nonneg_right hHm hHx_pos.le
              _ = 2 * L ^ (-p) * H F x ^ (m + 1) := by rw [pow_succ]; ring
          have h2 : H F (L * x) ^ (m + 1) ≤ 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β) * H F x ^ (m + 1) := by
            simpa only [neg_mul] using hHm1
          calc C_err * (H F (L * x) ^ m * H F x + H F (L * x) ^ (m + 1))
              ≤ C_err * (2 * L ^ (-p) * H F x ^ (m + 1) + 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β) * H F x ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left (add_le_add h1 h2) hC_err.le
            _ = (C_err * (2 * L ^ (-p) + 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β))) * H F x ^ (m + 1) := by ring
            _ ≤ ((η / 16) * C.toReal) * H F x ^ (m + 1) := mul_le_mul_of_nonneg_right hCerr_L hHxm1_pos.le
            _ = (η / 16) * (C.toReal * H F x ^ (m + 1)) := by ring
        have hgt_le : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) ≤
            (1 + 3 * η / 32) * ((1 + η / 32) * extra x + (η / 32) * R x) +
              (η / 16) * (C.toReal * H F x ^ (m + 1)) := by
          have h1 : (bm m β * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ) *
              Slong μ k m A B L (1 - ε) x ≤ (1 + 3 * η / 32) * (bm m β * Slong μ k m A B L (1 - ε) x) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef_le hSlong_nn
          have h2 := mul_le_mul_of_nonneg_left hSl_hi (by positivity : 0 ≤ 1 + 3 * η / 32)
          linarith
        have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
        have hCH_le_R : C.toReal * H F x ^ (m + 1) ≤ R x := by rw [hR_eq]; linarith
        have hex_le_R : extra x ≤ R x := by rw [hR_eq]; linarith [mul_nonneg hC_pos.le hHxm1_pos.le]
        have hηsq : η * η ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_left hη_le_half hη.le
          linarith
        have h1 : (1 + 3 * η / 32) * ((1 + η / 32) * extra x + (η / 32) * R x) =
            (1 + 4 * η / 32 + 3 * (η * η) / 1024) * extra x + (η / 32 + 3 * (η * η) / 1024) * R x := by ring
        have h2 : (1 + 4 * η / 32 + 3 * (η * η) / 1024) * extra x ≤ (1 + 5 * η / 32) * extra x :=
          mul_le_mul_of_nonneg_right (by linarith) hex
        have h3 : (η / 32 + 3 * (η * η) / 1024) * R x ≤ (2 * η / 32) * R x :=
          mul_le_mul_of_nonneg_right (by linarith) hRx.le
        have h4 : (1 + η / 16) * (C.toReal * H F x ^ (m + 1)) + (η / 16) * (C.toReal * H F x ^ (m + 1)) ≤
            (1 + 5 * η / 32) * (C.toReal * H F x ^ (m + 1)) := by
          calc (1 + η / 16) * (C.toReal * H F x ^ (m + 1)) + (η / 16) * (C.toReal * H F x ^ (m + 1))
              = (1 + 2 * η / 16) * (C.toReal * H F x ^ (m + 1)) := by ring
            _ ≤ (1 + 5 * η / 32) * (C.toReal * H F x ^ (m + 1)) :=
              mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC_pos.le hHxm1_pos.le)
        have h5 : (1 + 5 * η / 32) * (C.toReal * H F x ^ (m + 1)) + (1 + 5 * η / 32) * extra x =
            (1 + 5 * η / 32) * R x := by rw [hR_eq]; ring
        have h6 : (1 + 5 * η / 32) * R x + (2 * η / 32) * R x + (η / 16) * R x ≤ (1 + η / 2) * R x := by
          calc (1 + 5 * η / 32) * R x + (2 * η / 32) * R x + (η / 16) * R x
              = (1 + 5 * η / 32 + 2 * η / 32 + η / 16) * R x := by ring
            _ ≤ (1 + η / 2) * R x :=
              mul_le_mul_of_nonneg_right (by linarith) hRx.le
        linarith
      · -- Case p ≤ 1: BOTH bounded ages AND error terms are O(H(x)^(m+1)) = o(R x)!
        have hp_le1 : p ≤ 1 := not_lt.mp hp_gt1
        have hH_o := hH_div_R_zero_of_p_le1 hp_le1
        set C_L_val : ℝ := (paretoMeasure α (s - k + 1)
          ({v : MarkVector (s - k + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩
            coarseBoundedSet δ L (show 0 < s - k by omega))).toReal
        have hbd_o : ∀ᶠ x in atTop,
            μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) +
            C_err * (H F (L * x) ^ m * H F x + H F (L * x) ^ (m + 1)) ≤ (η / 16) * R x := by
          set M_err : ℝ := (C_L_val + 1) + C_err * (2 * L ^ (-p) + 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β))
          have h1 : Tendsto (fun x => M_err * (H F x ^ (m + 1) / R x)) atTop (𝓝 0) := by
            simpa [mul_zero] using hH_o.const_mul M_err
          filter_upwards [h1.eventually (ge_mem_nhds (by positivity : 0 < η / 16)),
            hlim_bd.eventually (Metric.ball_mem_nhds _ one_pos), hHL_m, hHL_m1,
            eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF, hR_pos_ev]
            with x hx_le hbd_ball hHm hHm1 hx hFx hRx
          have hHx_pos : 0 < H F x := mul_pos hx hFx
          have hHxm1_pos : 0 < H F x ^ (m + 1) := pow_pos hHx_pos (m + 1)
          have hbd1 : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ≤
              (C_L_val + 1) * H F x ^ (m + 1) := by
            rw [Real.dist_eq] at hbd_ball
            have hlt := (abs_lt.mp hbd_ball).2
            have hlt' : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) /
                H F x ^ (m + 1) < C_L_val + 1 := by linarith
            exact ((div_lt_iff₀ hHxm1_pos).mp hlt').le
          have h2 : H F (L * x) ^ m * H F x ≤ 2 * L ^ (-p) * H F x ^ (m + 1) := by
            calc H F (L * x) ^ m * H F x ≤ (2 * L ^ (-p) * H F x ^ m) * H F x :=
                  mul_le_mul_of_nonneg_right hHm hHx_pos.le
              _ = 2 * L ^ (-p) * H F x ^ (m + 1) := by rw [pow_succ]; ring
          have h3 : H F (L * x) ^ (m + 1) ≤ 2 * L ^ (-((m + 1 : ℕ) : ℝ) * β) * H F x ^ (m + 1) := by
            simpa only [neg_mul] using hHm1
          calc μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) +
                C_err * (H F (L * x) ^ m * H F x + H F (L * x) ^ (m + 1))
              ≤ M_err * H F x ^ (m + 1) := by
                have h4 := mul_le_mul_of_nonneg_left (add_le_add h2 h3) hC_err.le
                dsimp only [M_err]; linarith
            _ = M_err * (H F x ^ (m + 1) / R x) * R x := by field_simp [hRx.ne']
            _ ≤ (η / 16) * R x := mul_le_mul_of_nonneg_right hx_le hRx.le
        have hI_nn_ev : p = 1 → ∀ᶠ x in atTop, 0 ≤ I x := fun hp1 => by
          obtain ⟨hG_pos, _, _⟩ := p_eq_one_endpoint_littleO hk hm hα hp1 hQ hF hlight
          have hFk_pos : ∀ᶠ x in atTop, 0 < F ((k : ℝ) * x) :=
            ((Tendsto.const_mul_atTop hk_pos tendsto_id).eventually (regularServiceTail_pos hF)).mono fun _ h => h
          filter_upwards [hFk_pos, hG_pos] with x hFkx hGx
          exact mul_nonneg (mul_nonneg hbm.le hFkx.le) hGx.le
        have hT_le_ev : ∀ᶠ x in atTop,
            (if p < 1 then (1 - ε) ^ (-(d * p)) * J x
             else if p = 1 then (1 - ε) ^ (-α) * I x + (if m = 1 then (1 - ε) ^ (-(d * p)) * J x else 0)
             else (if m = 1 then (1 - ε) ^ (-(d * p)) * J x else 0)) ≤ (1 + η / 32) * R x := by
          by_cases hlt : p < 1
          · filter_upwards [hJ_pos_ev (Or.inl hlt)] with x hx
            dsimp only [R]; rw [if_pos hlt, if_pos hlt]
            exact mul_le_mul_of_nonneg_right h1mε_2 hx.le
          · have heq : p = 1 := le_antisymm hp_le1 (not_lt.mp hlt)
            filter_upwards [hI_nn_ev heq, hextra_nn_ev] with x hIx hex
            dsimp only [R]; rw [if_neg hlt, if_neg hlt, if_pos heq, if_pos heq, mul_add]
            refine add_le_add (mul_le_mul_of_nonneg_right h1mε_3 hIx) ?_
            by_cases hm1 : m = 1
            · dsimp only [extra] at hex ⊢; rw [if_pos hm1, if_pos hm1]
              exact mul_le_mul_of_nonneg_right h1mε_2 (by simpa [hm1] using hex)
            · dsimp only [extra]; rw [if_neg hm1, if_neg hm1, mul_zero]
        filter_upwards [hup_ev θ hθ_pos L hL_ge_L0, hSlong_1mε L hL_ge_min, hbd_o, hexcl_small,
          hT_le_ev, eventually_gt_atTop (0 : ℝ), hR_pos_ev]
          with x hup hSl hbd_x hexcl_x hT_le hx hRx
        have hwt := (waitTail_bounds_by_L (L := L) hks hα hδ_pos hx hQ hF).2
        have hSl_hi : bm m β * Slong μ k m A B L (1 - ε) x ≤ (1 + η / 16) * R x := by
          linarith [(abs_le.mp hSl).2, hT_le]
        have hSlong_nn : 0 ≤ Slong μ k m A B L (1 - ε) x := by
          unfold Slong Sband
          exact tsum_nonneg fun n => by
            split_ifs
            · exact mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg μ (B 0) _)) m)
                (Nat.cast_nonneg _)) measureReal_nonneg
            · exact le_rfl
        have hgt_le : μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) ≤
            (1 + 3 * η / 32) * ((1 + η / 16) * R x) +
              C_err * (H F (L * x) ^ m * H F x + H F (L * x) ^ (m + 1)) := by
          have h1 : (bm m β * (1 - ε) ^ (-(m : ℝ) * α) + C_K * K ^ (-(α - 1) / 2) + θ) *
              Slong μ k m A B L (1 - ε) x ≤ (1 + 3 * η / 32) * (bm m β * Slong μ k m A B L (1 - ε) x) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hcoef_le hSlong_nn
          have h2 := mul_le_mul_of_nonneg_left hSl_hi (by positivity : 0 ≤ 1 + 3 * η / 32)
          linarith
        have hη_le_half : η ≤ 1 / 2 := min_le_right _ _
        have hηsq : η * η ≤ η / 2 := by
          have := mul_le_mul_of_nonneg_left hη_le_half hη.le
          linarith
        have h1 : (1 + 3 * η / 32) * ((1 + η / 16) * R x) + (η / 16) * R x + (η / 16) * R x ≤ (1 + η / 2) * R x := by
          have hcoef : (1 + 3 * η / 32) * (1 + η / 16) + η / 16 + η / 16 ≤ 1 + η / 2 := by
            have : (1 + 3 * η / 32) * (1 + η / 16) + η / 16 + η / 16 = 1 + 9 * η / 32 + 3 * (η * η) / 512 := by ring
            linarith
          calc (1 + 3 * η / 32) * ((1 + η / 16) * R x) + (η / 16) * R x + (η / 16) * R x
              = ((1 + 3 * η / 32) * (1 + η / 16) + η / 16 + η / 16) * R x := by ring
            _ ≤ (1 + η / 2) * R x := mul_le_mul_of_nonneg_right hcoef hRx.le
        linarith
    -- Combine hlower_ev and hupper_ev!
    rcases eventually_atTop.mp ((hlower_ev.and hupper_ev).and hR_pos_ev) with ⟨X₀, hX₀⟩
    refine ⟨X₀, fun x hx => ?_⟩
    rcases hX₀ x hx with ⟨⟨hlo, hhi⟩, hRx⟩
    rw [Real.dist_eq, abs_lt]
    have hlo' : 1 - η / 2 ≤ waitTail μ s A B x / R x := (le_div_iff₀ hRx).mpr hlo
    have hhi' : waitTail μ s A B x / R x ≤ 1 + η / 2 := (div_le_iff₀ hRx).mpr hhi
    exact ⟨by linarith, by linarith⟩
  exact ⟨hconj1, hconj2, hR_pos_ev, htend_1⟩

end IntegerTailsMain

end

#print axioms fluidCoefficient_lt_top_of_p_gt_one
#print axioms bm_mul_Slong_approx
#print axioms integerTails_proved

end FossHalfLoad
