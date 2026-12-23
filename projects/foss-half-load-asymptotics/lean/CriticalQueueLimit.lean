import CriticalCharFun

/-!
# The Critical Queue Weak Limit (`paper/critical.tex`, Subsections 2.3–2.4)

Proves:
1. Etemadi's maximal inequality (`etemadi_maximal_ineq`) and fourth-moment expansion
   (`integral_pow_four_sum_indep_mean_zero`) for independent mean-zero random variables.
2. Within-block oscillation tightness for both `α ≥ 2` (Etemadi + fourth moment) and
   `1 < α < 2` (small-jump Kolmogorov maximal inequality + no negative large jumps).
3. Time-reversal invariance (`maxSuffix_identDistrib_maxPrefix`) and weak limit of the
   scaled input maximum `R_N / x ⇒ t^{1/d} M`.
4. Subsection 2.4 (`paper/critical.tex`): tracked last-assignment queue state and
   `|(k : ℝ) * critWait - maxSuffix| / x → 0` in probability for all `α > 1`, closing
   `critical_weak_limit_sandwich` and `critical_weak_limit_at_cont` (final assertion of
   Lemma 2.1 in `paper/critical.tex`).
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section EtemadiAndFourthMoment

/-- Etemadi's maximal inequality for independent measurable real random variables:
    `P(max_{r ≤ L} |S_r| > 3 δ) ≤ 3 * max_{r ≤ L} P(|S_r| > δ)`. -/
theorem etemadi_maximal_ineq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} {X : Fin L → Ω → ℝ}
    (hind : iIndepFun X P) (hmeas : ∀ i : Fin L, Measurable (X i))
    {δ : ℝ} (_hδ : 0 < δ) :
    let S : ℕ → Ω → ℝ := fun r ω => ∑ i : Fin L, if i.1 < r then X i ω else 0
    P.real {ω | ∃ r ≤ L, 3 * δ < |S r ω|} ≤
      3 * Finset.sup' (Finset.range (L + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero L))
        (fun r => P.real {ω | δ < |S r ω|}) := by
  intro S
  set M : ℝ := Finset.sup' (Finset.range (L + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero L))
    (fun r => P.real {ω | δ < |S r ω|})
  have hS_meas : ∀ r : ℕ, Measurable (S r) := fun r =>
    Finset.measurable_sum Finset.univ fun i _ => by
      by_cases hi : i.1 < r
      · simp only [hi, ↓reduceIte]; exact hmeas i
      · simp only [hi, ↓reduceIte]; exact measurable_const
  let A : Fin (L + 1) → Set Ω := fun r =>
    {ω | 3 * δ < |S r.1 ω| ∧ ∀ j : ℕ, j < r.1 → |S j ω| ≤ 3 * δ}
  have hA_meas : ∀ r : Fin (L + 1), MeasurableSet (A r) := fun r => by
    refine (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hS_meas r.1))).inter ?_
    have heq : {ω : Ω | ∀ j : ℕ, j < r.1 → |S j ω| ≤ 3 * δ} =
        ⋂ j : ℕ, ⋂ (_ : j < r.1), {ω : Ω | |S j ω| ≤ 3 * δ} := by ext ω; simp
    change MeasurableSet {ω : Ω | ∀ j : ℕ, j < r.1 → |S j ω| ≤ 3 * δ}
    rw [heq]
    exact MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ =>
      measurableSet_le (continuous_abs.measurable.comp (hS_meas j)) measurable_const
  have hA_disj : Pairwise (fun r₁ r₂ : Fin (L + 1) => Disjoint (A r₁) (A r₂)) := by
    intro r₁ r₂ hne
    rw [Set.disjoint_left]
    intro ω h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact not_lt_of_ge (h2.2 r₁.1 hlt) h1.1
    · exact not_lt_of_ge (h1.2 r₂.1 hgt) h2.1
  have hsub : {ω | ∃ r ≤ L, 3 * δ < |S r ω|} ⊆
      {ω | δ < |S L ω|} ∪ ⋃ r : Fin (L + 1), (A r ∩ {ω | 2 * δ < |S L ω - S r.1 ω|}) := by
    intro ω hex
    by_cases hL : δ < |S L ω|
    · exact Or.inl hL
    · right
      classical
      have hex' : ∃ r : ℕ, 3 * δ < |S r ω| := let ⟨r, _, hr⟩ := hex; ⟨r, hr⟩
      set r₀ := Nat.find hex'
      have hr₀ : 3 * δ < |S r₀ ω| := Nat.find_spec hex'
      have hr₀_le : r₀ ≤ L := let ⟨r, hrL, hr⟩ := hex; (Nat.find_min' hex' hr).trans hrL
      refine Set.mem_iUnion.mpr ⟨⟨r₀, Nat.lt_succ_of_le hr₀_le⟩,
        ⟨hr₀, fun j hj => not_lt.mp (Nat.find_min hex' hj)⟩, ?_⟩
      have htri : |S r₀ ω| ≤ |S L ω| + |S L ω - S r₀ ω| := by
        calc |S r₀ ω| = |S L ω - (S L ω - S r₀ ω)| := by ring_nf
          _ ≤ |S L ω| + |S L ω - S r₀ ω| := abs_sub _ _
      change 2 * δ < |S L ω - S r₀ ω|
      linarith [not_lt.mp hL]
  -- For each r, A r is independent of S L - S r
  have hind_r : ∀ r : Fin (L + 1),
      P (A r ∩ {ω | 2 * δ < |S L ω - S r.1 ω|}) = P (A r) * P {ω | 2 * δ < |S L ω - S r.1 ω|} := by
    intro r
    let F_lt : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => i.1 < r.1)
    let F_ge : Finset (Fin L) := Finset.univ.filter (fun i : Fin L => r.1 ≤ i.1)
    have hdisjF : Disjoint F_lt F_ge := by rw [Finset.disjoint_filter]; intro i _ h1 h2; omega
    have hind_pair := hind.indepFun_finset F_lt F_ge hdisjF hmeas
    let U₁ : Set (F_lt → ℝ) :=
      {y | 3 * δ < |∑ i : F_lt, if i.1.1 < r.1 then y i else 0| ∧
           ∀ j ∈ Finset.range r.1, |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ 3 * δ}
    let U₂ : Set (F_ge → ℝ) := {y | 2 * δ < |∑ i : F_ge, y i|}
    have hU₁_m : MeasurableSet U₁ := by
      have hsAt_m : ∀ m : ℕ, Measurable (fun y : F_lt → ℝ => ∑ i : F_lt, if i.1.1 < m then y i else 0) :=
        fun m => Finset.measurable_sum Finset.univ fun i _ => by
          by_cases hi : i.1.1 < m
          · simp only [hi, ↓reduceIte]; exact measurable_pi_apply i
          · simp only [hi, ↓reduceIte]; exact measurable_const
      refine (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hsAt_m r.1))).inter ?_
      have heq : {y : F_lt → ℝ | ∀ j ∈ Finset.range r.1,
          |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ 3 * δ} =
          ⋂ j ∈ (Finset.range r.1 : Set ℕ),
            {y : F_lt → ℝ | |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ 3 * δ} := by ext y; simp
      change MeasurableSet {y : F_lt → ℝ | ∀ j ∈ Finset.range r.1,
          |∑ i : F_lt, if i.1.1 < j then y i else 0| ≤ 3 * δ}
      rw [heq]
      exact MeasurableSet.biInter (Finset.countable_toSet _) fun j _ =>
        measurableSet_le (continuous_abs.measurable.comp (hsAt_m j)) measurable_const
    have hU₂_m : MeasurableSet U₂ :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ => measurable_pi_apply i))
    have hpre₁ : (fun ω (i : F_lt) => X i.1 ω) ⁻¹' U₁ = A r := by
      ext ω
      have hsAt_eq : ∀ m ≤ r.1, (∑ i : F_lt, if i.1.1 < m then X i.1 ω else 0) = S m ω := fun m hm => by
        dsimp only [S]
        rw [Finset.sum_coe_sort F_lt (fun i => if i.1 < m then X i ω else 0), Finset.sum_filter]
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases him : i.1 < m
        · have hir : i.1 < r.1 := him.trans_le hm; simp [him, hir]
        · simp [him]
      simp only [Set.mem_preimage, U₁, A, Set.mem_setOf_eq, Finset.mem_range]
      rw [hsAt_eq r.1 le_rfl]
      exact and_congr_right fun _ => forall_congr' fun j => imp_congr_right fun hj => by
        rw [hsAt_eq j hj.le]
    have hpre₂ : (fun ω (i : F_ge) => X i.1 ω) ⁻¹' U₂ = {ω | 2 * δ < |S L ω - S r.1 ω|} := by
      ext ω
      simp only [Set.mem_preimage, U₂, Set.mem_setOf_eq]
      have hdiff : ∑ i : F_ge, X i.1 ω = S L ω - S r.1 ω := by
        dsimp only [S]
        rw [Finset.sum_coe_sort F_ge (fun i => X i ω), Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hiL : i.1 < L := i.2
        simp only [hiL, ↓reduceIte]
        by_cases hir : r.1 ≤ i.1
        · simp [hir, not_lt.mpr hir]
        · simp [hir, not_le.mp hir]
      rw [hdiff]
    rw [← hpre₁, ← hpre₂]
    exact hind_pair.measure_inter_preimage_eq_mul U₁ U₂ hU₁_m hU₂_m
  -- P(|S L - S r| > 2 δ) ≤ P(|S L| > δ) + P(|S r| > δ) ≤ 2 M
  have htail_r : ∀ r : Fin (L + 1), P.real {ω | 2 * δ < |S L ω - S r.1 ω|} ≤ 2 * M := fun r => by
    have hcov : {ω | 2 * δ < |S L ω - S r.1 ω|} ⊆ {ω | δ < |S L ω|} ∪ {ω | δ < |S r.1 ω|} := by
      intro ω hω
      by_contra hnot; simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_lt] at hnot
      have htri : |S L ω - S r.1 ω| ≤ |S L ω| + |S r.1 ω| := abs_sub _ _
      have hω' : 2 * δ < |S L ω - S r.1 ω| := hω
      linarith
    have h1 : P.real {ω | 2 * δ < |S L ω - S r.1 ω|} ≤ P.real {ω | δ < |S L ω|} + P.real {ω | δ < |S r.1 ω|} := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
        ((measure_mono hcov).trans (measure_union_le _ _))
    have hL_le : P.real {ω | δ < |S L ω|} ≤ M :=
      Finset.le_sup' (fun j => P.real {ω | δ < |S j ω|}) (Finset.mem_range.mpr (Nat.lt_succ_self L))
    have hr_le : P.real {ω | δ < |S r.1 ω|} ≤ M :=
      Finset.le_sup' (fun j => P.real {ω | δ < |S j ω|}) (Finset.mem_range.mpr r.2)
    linarith
  -- Sum over disjoint A r
  have hsumA_le1 : ∑ r : Fin (L + 1), P.real (A r) ≤ 1 := by
    have hdisj_sum : P.real (⋃ r : Fin (L + 1), A r) = ∑ r : Fin (L + 1), P.real (A r) := by
      rw [measureReal_def, measure_iUnion hA_disj hA_meas, tsum_fintype,
        ENNReal.toReal_sum (fun r _ => measure_ne_top P _)]
      rfl
    rw [← hdisj_sum]; exact measureReal_le_one
  have hunion_le : P.real (⋃ r : Fin (L + 1), (A r ∩ {ω | 2 * δ < |S L ω - S r.1 ω|})) ≤ 2 * M := by
    have h1 : P (⋃ r : Fin (L + 1), (A r ∩ {ω | 2 * δ < |S L ω - S r.1 ω|})) ≤
        ∑ r : Fin (L + 1), P (A r ∩ {ω | 2 * δ < |S L ω - S r.1 ω|}) :=
      measure_iUnion_fintype_le _ _
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun r _ => measure_ne_top P _) h1
    rw [ENNReal.toReal_sum (fun r _ => measure_ne_top P _)] at hto
    have h2 : ∑ r : Fin (L + 1), (P (A r ∩ {ω | 2 * δ < |S L ω - S r.1 ω|})).toReal ≤
        ∑ r : Fin (L + 1), P.real (A r) * (2 * M) := by
      refine Finset.sum_le_sum fun r _ => ?_
      rw [hind_r r, ENNReal.toReal_mul]
      exact mul_le_mul_of_nonneg_left (htail_r r) measureReal_nonneg
    have hM_nn : 0 ≤ M := le_trans measureReal_nonneg
      (Finset.le_sup' (fun j => P.real {ω | δ < |S j ω|}) (Finset.mem_range.mpr (Nat.lt_succ_self L)))
    calc P.real (⋃ r : Fin (L + 1), (A r ∩ {ω | 2 * δ < |S L ω - S r.1 ω|}))
        ≤ ∑ r : Fin (L + 1), P.real (A r) * (2 * M) := hto.trans h2
      _ = (∑ r : Fin (L + 1), P.real (A r)) * (2 * M) := (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * (2 * M) := mul_le_mul_of_nonneg_right hsumA_le1 (by linarith)
      _ = 2 * M := one_mul _
  have htot : P.real {ω | ∃ r ≤ L, 3 * δ < |S r ω|} ≤
      P.real {ω | δ < |S L ω|} + P.real (⋃ r : Fin (L + 1), (A r ∩ {ω | 2 * δ < |S L ω - S r.1 ω|})) := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  have hL_le : P.real {ω | δ < |S L ω|} ≤ M :=
    Finset.le_sup' (fun j => P.real {ω | δ < |S j ω|}) (Finset.mem_range.mpr (Nat.lt_succ_self L))
  linarith

/-- Fourth-moment bound for a sum of independent bounded mean-zero random variables. -/
lemma integral_pow_four_sum_indep_mean_zero {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {L : ℕ} {W : Fin L → Ω → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hind : iIndepFun W P) (hmeas : ∀ i : Fin L, Measurable (W i))
    (hbd : ∀ i ω, |W i ω| ≤ B) (hmean : ∀ i : Fin L, ∫ ω, W i ω ∂P = 0) :
    ∫ ω, (∑ i : Fin L, W i ω) ^ (4 : ℕ) ∂P ≤
      (∑ i : Fin L, ∫ ω, (W i ω) ^ (4 : ℕ) ∂P) +
      3 * (∑ i : Fin L, ∫ ω, (W i ω) ^ (2 : ℕ) ∂P) ^ (2 : ℕ) := by
  induction L with
  | zero => simp
  | succ m ih =>
    let W' : Fin m → Ω → ℝ := fun i => W i.castSucc
    have hind' : iIndepFun W' P := hind.precomp (fun a b h => Fin.castSucc_injective m h)
    have hmeas' : ∀ i : Fin m, Measurable (W' i) := fun i => hmeas i.castSucc
    have hbd' : ∀ i ω, |W' i ω| ≤ B := fun i ω => hbd i.castSucc ω
    have hmean' : ∀ i : Fin m, ∫ ω, W' i ω ∂P = 0 := fun i => hmean i.castSucc
    have him := ih hind' hmeas' hbd' hmean'
    let S : Ω → ℝ := fun ω => ∑ i : Fin m, W' i ω
    let Z : Ω → ℝ := W (Fin.last m)
    have hS_meas : Measurable S := Finset.measurable_sum Finset.univ fun i _ => hmeas' i
    have hZ_meas : Measurable Z := hmeas (Fin.last m)
    have hS_bd : ∀ ω, |S ω| ≤ (m : ℝ) * B := fun ω => by
      calc |∑ i : Fin m, W' i ω| ≤ ∑ i : Fin m, |W' i ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => hbd' i ω
        _ = (m : ℝ) * B := by simp
    have hZ_bd : ∀ ω, |Z ω| ≤ B := hbd (Fin.last m)
    -- Independence of S and Z
    have hind_SZ : IndepFun S Z P := by
      let F₁ : Finset (Fin (m + 1)) := Finset.univ.image Fin.castSucc
      let F₂ : Finset (Fin (m + 1)) := {Fin.last m}
      have hdisj : Disjoint F₁ F₂ := by
        rw [Finset.disjoint_singleton_right]
        simp only [F₁, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        intro j h; exact Fin.castSucc_ne_last j h
      have hpair := hind.indepFun_finset F₁ F₂ hdisj hmeas
      let g₁ : (F₁ → ℝ) → ℝ := fun y => ∑ j : Fin m, y ⟨j.castSucc, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩
      let g₂ : (F₂ → ℝ) → ℝ := fun y => y ⟨Fin.last m, Finset.mem_singleton_self _⟩
      have hg₁ : Measurable g₁ := Finset.measurable_sum Finset.univ fun j _ => measurable_pi_apply _
      have hg₂ : Measurable g₂ := measurable_pi_apply _
      simpa [Function.comp_def, g₁, g₂, S, Z, W'] using hpair.comp hg₁ hg₂
    have hS_int_p : ∀ p : ℕ, Integrable (fun ω => (S ω) ^ p) P := fun p =>
      Integrable.of_bound (hS_meas.pow_const p).aestronglyMeasurable (((m : ℝ) * B) ^ p)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) p)
    have hZ_int_p : ∀ p : ℕ, Integrable (fun ω => (Z ω) ^ p) P := fun p =>
      Integrable.of_bound (hZ_meas.pow_const p).aestronglyMeasurable (B ^ p)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ_bd ω) p)
    have hSZ_int : ∀ a b : ℕ, Integrable (fun ω => (S ω) ^ a * (Z ω) ^ b) P := fun a b =>
      Integrable.of_bound ((hS_meas.pow_const a).mul (hZ_meas.pow_const b)).aestronglyMeasurable
        (((m : ℝ) * B) ^ a * B ^ b)
        (ae_of_all _ fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
          exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hS_bd ω) a)
            (pow_le_pow_left₀ (abs_nonneg _) (hZ_bd ω) b) (by positivity) (by positivity))
    have hS_mean : ∫ ω, S ω ∂P = 0 := by
      dsimp only [S]
      rw [integral_finsetSum _ fun i _ => Integrable.of_bound (hmeas' i).aestronglyMeasurable B
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hbd' i ω)]
      exact Finset.sum_eq_zero fun i _ => hmean' i
    have hZ_mean : ∫ ω, Z ω ∂P = 0 := hmean (Fin.last m)
    have hcross1 : ∫ ω, (S ω) ^ (3 : ℕ) * Z ω ∂P = 0 := by
      have hmul := (hind_SZ.comp (measurable_id.pow_const 3) measurable_id).integral_mul_eq_mul_integral
        (hS_meas.pow_const 3).aestronglyMeasurable hZ_meas.aestronglyMeasurable
      have hmul' : ∫ ω, (S ω) ^ (3 : ℕ) * Z ω ∂P = (∫ ω, (S ω) ^ (3 : ℕ) ∂P) * (∫ ω, Z ω ∂P) := by
        simpa [Function.comp_def, Pi.mul_apply] using hmul
      rw [hmul', hZ_mean, mul_zero]
    have hcross3 : ∫ ω, S ω * (Z ω) ^ (3 : ℕ) ∂P = 0 := by
      have hmul := (hind_SZ.comp measurable_id (measurable_id.pow_const 3)).integral_mul_eq_mul_integral
        hS_meas.aestronglyMeasurable (hZ_meas.pow_const 3).aestronglyMeasurable
      have hmul' : ∫ ω, S ω * (Z ω) ^ (3 : ℕ) ∂P = (∫ ω, S ω ∂P) * (∫ ω, (Z ω) ^ (3 : ℕ) ∂P) := by
        simpa [Function.comp_def, Pi.mul_apply] using hmul
      rw [hmul', hS_mean, zero_mul]
    have hcross2 : ∫ ω, (S ω) ^ (2 : ℕ) * (Z ω) ^ (2 : ℕ) ∂P =
        (∫ ω, (S ω) ^ (2 : ℕ) ∂P) * (∫ ω, (Z ω) ^ (2 : ℕ) ∂P) := by
      have hmul := (hind_SZ.comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)).integral_mul_eq_mul_integral
        (hS_meas.pow_const 2).aestronglyMeasurable (hZ_meas.pow_const 2).aestronglyMeasurable
      exact hmul
    have hS2_eq : ∫ ω, (S ω) ^ (2 : ℕ) ∂P = ∑ i : Fin m, ∫ ω, (W' i ω) ^ (2 : ℕ) ∂P :=
      integral_sq_sum_indep_mean_zero hind' hmeas'
        (fun i => Integrable.of_bound ((hmeas' i).pow_const 2).aestronglyMeasurable (B ^ 2)
          (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hbd' i ω) 2))
        hmean'
    have hsum_split : (fun ω => (∑ i : Fin (m + 1), W i ω) ^ (4 : ℕ)) =
        fun ω => (((S ω) ^ (4 : ℕ) + 4 * ((S ω) ^ (3 : ℕ) * Z ω)) +
          6 * ((S ω) ^ (2 : ℕ) * (Z ω) ^ (2 : ℕ))) + (4 * (S ω * (Z ω) ^ (3 : ℕ)) + (Z ω) ^ (4 : ℕ)) := by
      ext ω
      rw [Fin.sum_univ_castSucc]
      change (S ω + Z ω) ^ 4 = _
      ring
    rw [hsum_split]
    have hi1_r : Integrable (fun ω => 4 * ((S ω) ^ (3 : ℕ) * Z ω)) P :=
      ((hSZ_int 3 1).congr (ae_of_all _ fun ω => by dsimp only; ring)).const_mul 4
    have hi1 : Integrable (fun ω => (S ω) ^ (4 : ℕ) + 4 * ((S ω) ^ (3 : ℕ) * Z ω)) P :=
      (hS_int_p 4).add hi1_r
    have hi2 : Integrable (fun ω => 6 * ((S ω) ^ (2 : ℕ) * (Z ω) ^ (2 : ℕ))) P :=
      (hSZ_int 2 2).const_mul 6
    have hi3 : Integrable (fun ω => 4 * (S ω * (Z ω) ^ (3 : ℕ))) P :=
      ((hSZ_int 1 3).congr (ae_of_all _ fun ω => by dsimp only; ring)).const_mul 4
    have h1 := integral_add (hi1.add hi2) (hi3.add (hZ_int_p 4))
    have h2 := integral_add hi1 hi2
    have h3 := integral_add (hS_int_p 4) hi1_r
    have h4 := integral_add hi3 (hZ_int_p 4)
    dsimp only [Pi.add_apply] at h1 h2 h3 h4
    rw [h1, h2, h3, h4, integral_const_mul, integral_const_mul, integral_const_mul,
      hcross1, hcross2, hcross3, hS2_eq]
    simp only [mul_zero, add_zero, zero_add]
    rw [Fin.sum_univ_castSucc (f := fun i => ∫ ω, (W i ω) ^ (4 : ℕ) ∂P),
        Fin.sum_univ_castSucc (f := fun i => ∫ ω, (W i ω) ^ (2 : ℕ) ∂P)]
    change (∫ ω, (S ω) ^ (4 : ℕ) ∂P) + 6 * ((∑ i : Fin m, ∫ ω, (W' i ω) ^ (2 : ℕ) ∂P) * ∫ ω, (Z ω) ^ (2 : ℕ) ∂P) +
        ∫ ω, (Z ω) ^ (4 : ℕ) ∂P ≤
      (∑ i : Fin m, ∫ ω, (W' i ω) ^ (4 : ℕ) ∂P) + ∫ ω, (Z ω) ^ (4 : ℕ) ∂P +
        3 * ((∑ i : Fin m, ∫ ω, (W' i ω) ^ (2 : ℕ) ∂P) + ∫ ω, (Z ω) ^ (2 : ℕ) ∂P) ^ (2 : ℕ)
    nlinarith [sq_nonneg (∫ ω, (Z ω) ^ (2 : ℕ) ∂P)]

end EtemadiAndFourthMoment

section WithinBlockTightness

/-- Forward prefix maximum of net increments over `N` steps. -/
def maxPrefix (k N : ℕ) {Ω : Type*} (A B : ℤ → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.sup' (Finset.range (N + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
    (fun r => ∑ j ∈ Finset.range r, netInc k A B (j : ℤ) ω)

lemma measurable_maxPrefix {Ω : Type*} [MeasurableSpace Ω] {A B : ℤ → Ω → ℝ} {k N : ℕ}
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i)) :
    Measurable (maxPrefix k N A B) := by
  unfold maxPrefix
  have haux : ∀ s : Finset ℕ, (hs : s.Nonempty) →
      Measurable (fun ω => s.sup' hs (fun r => ∑ j ∈ Finset.range r, netInc k A B (j : ℤ) ω)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro _
      by_cases hs : s.Nonempty
      · have hstep : (fun ω => (insert a s).sup' (Finset.insert_nonempty a s)
            (fun r => ∑ j ∈ Finset.range r, netInc k A B (j : ℤ) ω)) =
            fun ω => max (∑ j ∈ Finset.range a, netInc k A B (j : ℤ) ω)
              (s.sup' hs (fun r => ∑ j ∈ Finset.range r, netInc k A B (j : ℤ) ω)) := by
          ext ω; exact Finset.sup'_insert hs _
        rw [hstep]
        exact (Finset.measurable_sum (Finset.range a) fun j _ => measurable_netInc hA hB (j : ℤ)).max (ih hs)
      · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hs_eq
        have hstep : (fun ω => (insert a (∅ : Finset ℕ)).sup' (Finset.insert_nonempty a ∅)
            (fun r => ∑ j ∈ Finset.range r, netInc k A B (j : ℤ) ω)) =
            fun ω => ∑ j ∈ Finset.range a, netInc k A B (j : ℤ) ω := by
          ext ω; exact Finset.sup'_singleton _
        rw [hstep]
        exact Finset.measurable_sum (Finset.range a) fun j _ => measurable_netInc hA hB (j : ℤ)
  exact haux _ _

/-- The dyadic grid prefix maximum is always at most `maxPrefix / x` (when `x > 0`). -/
lemma dyadicPrefixMax_le_maxPrefix_div {Ω : Type*} {A B : ℤ → Ω → ℝ} {k m N : ℕ} {x : ℝ}
    (hx : 0 < x) (ω : Ω) :
    dyadicPrefixMax k m N x A B ω ≤ maxPrefix k N A B ω / x := by
  unfold dyadicPrefixMax vecPrefixMax
  set M : ℕ := 2 ^ m
  have hM_pos : 0 < M := Nat.two_pow_pos m
  refine Finset.sup'_le _ _ fun r hr => ?_
  have hrM : r ≤ M := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
  -- Telescope ∑_{j < r} ∑_{Ico (j*N/M) ((j+1)*N/M)} X = ∑_{range (r*N/M)} X
  have htel : ∀ r ≤ M, (∑ j : Fin M, if j.1 < r then
      (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) =
      (∑ a ∈ Finset.range (r * N / M), netInc k A B (a : ℤ) ω) / x := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ s ih =>
      intro hs1
      have hsM : s < M := by omega
      have hsplit : (∑ j : Fin M, if j.1 < s + 1 then
            (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) =
          (∑ j : Fin M, if j.1 < s then
            (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) +
          (∑ a ∈ Finset.Ico (s * N / M) ((s + 1) * N / M), netInc k A B (a : ℤ) ω) / x := by
        have h1 : ∀ j : Fin M,
            (if j.1 < s + 1 then (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) =
            (if j.1 < s then (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) +
            (if j = ⟨s, hsM⟩ then (∑ a ∈ Finset.Ico (s * N / M) ((s + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) := by
          intro j
          by_cases hjs : j.1 < s
          · have hne : j ≠ ⟨s, hsM⟩ := fun h => by rw [h] at hjs; exact Nat.lt_irrefl _ hjs
            simp [hjs, Nat.lt_succ_of_lt hjs, hne]
          · by_cases heq : j.1 = s
            · have hj_eq : j = ⟨s, hsM⟩ := Fin.ext heq
              subst hj_eq; simp
            · have hne : j ≠ ⟨s, hsM⟩ := fun h => heq (congrArg Fin.val h)
              have hns : ¬ j.1 < s + 1 := by omega
              simp [hjs, hns, hne]
        simp_rw [h1]
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨s, hsM⟩ : Fin M)
          (fun _ => (∑ a ∈ Finset.Ico (s * N / M) ((s + 1) * N / M), netInc k A B (a : ℤ) ω) / x)]
        simp
      rw [hsplit, ih (Nat.le_of_lt hsM), ← add_div]
      congr 1
      have hle : s * N / M ≤ (s + 1) * N / M := Nat.div_le_div_right (Nat.mul_le_mul_right N (Nat.le_succ s))
      exact Finset.sum_range_add_sum_Ico _ hle
  rw [htel r hrM]
  refine div_le_div_of_nonneg_right ?_ hx.le
  have hidx_le : r * N / M ≤ N := by
    calc r * N / M ≤ M * N / M := Nat.div_le_div_right (Nat.mul_le_mul_right N hrM)
      _ = N := Nat.mul_div_right N hM_pos
  exact Finset.le_sup' (fun q => ∑ a ∈ Finset.range q, netInc k A B (a : ℤ) ω)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hidx_le))

/-- Any dyadic grid prefix sum `∑_{a < q * N / 2^m} X_a` is at most `dyadicPrefixMax * x`. -/
lemma sum_range_block_le_dyadicPrefixMax {Ω : Type*} {A B : ℤ → Ω → ℝ} {k m N q : ℕ} {x : ℝ}
    (hx : 0 < x) (hq : q ≤ 2 ^ m) (ω : Ω) :
    ∑ a ∈ Finset.range (q * N / 2 ^ m), netInc k A B (a : ℤ) ω ≤
      dyadicPrefixMax k m N x A B ω * x := by
  rw [← div_le_iff₀ hx]
  unfold dyadicPrefixMax vecPrefixMax
  set M : ℕ := 2 ^ m
  have htel : ∀ r ≤ M, (∑ j : Fin M, if j.1 < r then
      (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) =
      (∑ a ∈ Finset.range (r * N / M), netInc k A B (a : ℤ) ω) / x := by
    intro r
    induction r with
    | zero => intro _; simp
    | succ s ih =>
      intro hs1
      have hsM : s < M := by omega
      have h1 : ∀ j : Fin M,
          (if j.1 < s + 1 then (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) =
          (if j.1 < s then (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) +
          (if j = ⟨s, hsM⟩ then (∑ a ∈ Finset.Ico (s * N / M) ((s + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0) := by
        intro j
        by_cases hjs : j.1 < s
        · have hne : j ≠ ⟨s, hsM⟩ := fun h => by rw [h] at hjs; exact Nat.lt_irrefl _ hjs
          simp [hjs, Nat.lt_succ_of_lt hjs, hne]
        · by_cases heq : j.1 = s
          · have hj_eq : j = ⟨s, hsM⟩ := Fin.ext heq; subst hj_eq; simp
          · have hne : j ≠ ⟨s, hsM⟩ := fun h => heq (congrArg Fin.val h)
            have hns : ¬ j.1 < s + 1 := by omega
            simp [hjs, hns, hne]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ (⟨s, hsM⟩ : Fin M)
        (fun _ => (∑ a ∈ Finset.Ico (s * N / M) ((s + 1) * N / M), netInc k A B (a : ℤ) ω) / x),
        if_pos (Finset.mem_univ _), ih (Nat.le_of_lt hsM), ← add_div]
      congr 1
      exact Finset.sum_range_add_sum_Ico _ (Nat.div_le_div_right (Nat.mul_le_mul_right N (Nat.le_succ s)))
  rw [← htel q hq]
  exact Finset.le_sup' (fun u => ∑ j : Fin M, if j.1 < u then
    (∑ a ∈ Finset.Ico (j.1 * N / M) ((j.1 + 1) * N / M), netInc k A B (a : ℤ) ω) / x else 0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hq))

lemma queueInput_identDistrib_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ}
    (hQ : QueueInput μ A B ρ) (j : ℤ) :
    IdentDistrib (fun ω => (A j ω, B j ω)) (fun ω => (A 0 ω, B 0 ω)) μ μ := by
  have hi1 := hQ.independent.indepFun (show (Sum.inl j : ℤ ⊕ ℤ) ≠ Sum.inr j by simp)
  have hi0 := hQ.independent.indepFun (show (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (0 : ℤ) by simp)
  exact ⟨((hQ.measurableA j).prodMk (hQ.measurableB j)).aemeasurable,
         ((hQ.measurableA 0).prodMk (hQ.measurableB 0)).aemeasurable, by
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hQ.measurableA j).aemeasurable (hQ.measurableB j).aemeasurable).mp hi1,
        (indepFun_iff_map_prod_eq_prod_map_map (hQ.measurableA 0).aemeasurable (hQ.measurableB 0).aemeasurable).mp hi0,
        hQ.sameA j, hQ.sameB j]⟩

/-- Time-reversal identity: `maxSuffix` and `maxPrefix` have the exact same law under `QueueInput`. -/
lemma maxSuffix_identDistrib_maxPrefix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k N : ℕ}
    (hQ : QueueInput μ A B (k : ℝ)) :
    IdentDistrib (fun ω => maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) N)
      (maxPrefix k N A B) μ μ := by
  let f₁ : Ω → (Fin N → ℝ × ℝ) := fun ω r => (A (((N - 1 - r.1 : ℕ) : ℤ)) ω, B (((N - 1 - r.1 : ℕ) : ℤ)) ω)
  let f₂ : Ω → (Fin N → ℝ × ℝ) := fun ω r => (A ((r.1 : ℤ)) ω, B ((r.1 : ℤ)) ω)
  have hind₁ := queueInput_iIndepFun_pairs hQ (idx := fun r : Fin N => ((N - 1 - r.1 : ℕ) : ℤ))
    (fun a b h => Fin.ext (by dsimp only at h; have := a.2; have := b.2; omega))
  have hind₂ := queueInput_iIndepFun_pairs hQ (idx := fun r : Fin N => (r.1 : ℤ))
    (fun a b h => Fin.ext (by dsimp only at h; omega))
  have hm₁ := (iIndepFun_iff_map_fun_eq_pi_map (fun r : Fin N =>
    ((hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable)).mp hind₁
  have hm₂ := (iIndepFun_iff_map_fun_eq_pi_map (fun r : Fin N =>
    ((hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable)).mp hind₂
  have hpi : Measure.pi (fun r : Fin N => μ.map (fun ω => (A (((N - 1 - r.1 : ℕ) : ℤ)) ω, B (((N - 1 - r.1 : ℕ) : ℤ)) ω))) =
      Measure.pi (fun r : Fin N => μ.map (fun ω => (A ((r.1 : ℤ)) ω, B ((r.1 : ℤ)) ω))) := by
    congr 1; funext r
    have hi1 := hQ.independent.indepFun (show (Sum.inl ((N - 1 - r.1 : ℕ) : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr ((N - 1 - r.1 : ℕ) : ℤ) by simp)
    have hi2 := hQ.independent.indepFun (show (Sum.inl (r.1 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (r.1 : ℤ) by simp)
    rw [(indepFun_iff_map_prod_eq_prod_map_map (hQ.measurableA _).aemeasurable (hQ.measurableB _).aemeasurable).mp hi1,
        (indepFun_iff_map_prod_eq_prod_map_map (hQ.measurableA _).aemeasurable (hQ.measurableB _).aemeasurable).mp hi2,
        hQ.sameA ((N - 1 - r.1 : ℕ) : ℤ), hQ.sameB ((N - 1 - r.1 : ℕ) : ℤ),
        hQ.sameA (r.1 : ℤ), hQ.sameB (r.1 : ℤ)]
  have hid_vec : IdentDistrib f₁ f₂ μ μ :=
    ⟨(measurable_pi_lambda _ fun r => (hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable,
     (measurable_pi_lambda _ fun r => (hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable,
     by dsimp only [f₁, f₂]; rw [hm₁, hm₂, hpi]⟩
  let g : (Fin N → ℝ × ℝ) → ℝ := fun v =>
    Finset.sup' (Finset.range (N + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N))
      (fun r => ∑ j : Fin N, if j.1 < r then (v j).2 - (k : ℝ) * (v j).1 else 0)
  have hg_meas : Measurable g := by
    dsimp only [g]
    have haux : ∀ s : Finset ℕ, (hs : s.Nonempty) →
        Measurable (fun v : Fin N → ℝ × ℝ =>
          s.sup' hs (fun r => ∑ j : Fin N, if j.1 < r then (v j).2 - (k : ℝ) * (v j).1 else 0)) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
      | @insert a s ha ih =>
        intro _
        by_cases hs : s.Nonempty
        · have hstep : (fun v : Fin N → ℝ × ℝ => (insert a s).sup' (Finset.insert_nonempty a s)
              (fun r => ∑ j : Fin N, if j.1 < r then (v j).2 - (k : ℝ) * (v j).1 else 0)) =
              fun v => max (∑ j : Fin N, if j.1 < a then (v j).2 - (k : ℝ) * (v j).1 else 0)
                (s.sup' hs (fun r => ∑ j : Fin N, if j.1 < r then (v j).2 - (k : ℝ) * (v j).1 else 0)) := by
            ext v; exact Finset.sup'_insert hs _
          rw [hstep]
          exact (Finset.measurable_sum _ fun j _ => by
            by_cases hja : j.1 < a
            · simp only [hja, ↓reduceIte]
              exact (measurable_snd.comp (measurable_pi_apply j)).sub
                (measurable_const.mul (measurable_fst.comp (measurable_pi_apply j)))
            · simp only [hja, ↓reduceIte]; exact measurable_const).max (ih hs)
        · have hs_eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
          subst hs_eq
          have hstep : (fun v : Fin N → ℝ × ℝ => (insert a (∅ : Finset ℕ)).sup' (Finset.insert_nonempty a ∅)
              (fun r => ∑ j : Fin N, if j.1 < r then (v j).2 - (k : ℝ) * (v j).1 else 0)) =
              fun v => ∑ j : Fin N, if j.1 < a then (v j).2 - (k : ℝ) * (v j).1 else 0 := by
            ext v; exact Finset.sup'_singleton _
          rw [hstep]
          exact Finset.measurable_sum Finset.univ fun j _ => by
            by_cases hja : j.1 < a
            · simp only [hja, ↓reduceIte]
              exact (measurable_snd.comp (measurable_pi_apply j)).sub
                (measurable_const.mul (measurable_fst.comp (measurable_pi_apply j)))
            · simp only [hja, ↓reduceIte]; exact measurable_const
    exact haux _ _
  have hcomp := hid_vec.comp hg_meas
  have h1 : g ∘ f₁ = fun ω => maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) N := by
    ext ω
    dsimp only [Function.comp_def, g, f₁, maxSuffix]
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun r hr => ?_
      have hrN : r ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hsum : (∑ j : Fin N, if j.1 < r then B (((N - 1 - j.1 : ℕ) : ℤ)) ω -
            (k : ℝ) * A (((N - 1 - j.1 : ℕ) : ℤ)) ω else 0) =
          suffixSum k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N - r) N := by
        unfold suffixSum
        rw [← Finset.sum_filter]
        by_cases hN0 : N = 0
        · subst hN0; simp
        · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
          refine Finset.sum_nbij' (fun j : Fin N => N - 1 - j.1)
            (fun a : ℕ => if ha : a < N then ⟨N - 1 - a, by omega⟩ else ⟨0, hNpos⟩) ?_ ?_ ?_ ?_ ?_
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            simp only [Finset.mem_Ico]; have := j.2; omega
          · intro a ha; simp only [Finset.mem_Ico] at ha
            rw [dif_pos ha.2]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have := j.2; rw [dif_pos (by omega)]; exact Fin.ext (by simp only; omega)
          · intro a ha; simp only [Finset.mem_Ico] at ha
            rw [dif_pos ha.2]; simp only; omega
          · intro _ _; rfl
      rw [hsum]
      exact Finset.le_sup' (fun j => suffixSum k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) j N)
        (Finset.mem_range.mpr (by omega))
    · refine Finset.sup'_le _ _ fun j hj => ?_
      have hjN : j ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      have hsum : suffixSum k (fun i => A (i : ℤ) ω) (fun i => B (i : ℤ) ω) j N =
          ∑ i : Fin N, if i.1 < N - j then B (((N - 1 - i.1 : ℕ) : ℤ)) ω -
            (k : ℝ) * A (((N - 1 - i.1 : ℕ) : ℤ)) ω else 0 := by
        unfold suffixSum
        rw [← Finset.sum_filter]
        by_cases hN0 : N = 0
        · subst hN0; simp
        · have hNpos : 0 < N := Nat.pos_of_ne_zero hN0
          symm
          refine Finset.sum_nbij' (fun i : Fin N => N - 1 - i.1)
            (fun a : ℕ => if ha : a < N then ⟨N - 1 - a, by omega⟩ else ⟨0, hNpos⟩) ?_ ?_ ?_ ?_ ?_
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            simp only [Finset.mem_Ico]; have := i.2; omega
          · intro a ha; simp only [Finset.mem_Ico] at ha
            rw [dif_pos ha.2]; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
            have := i.2; rw [dif_pos (by omega)]; exact Fin.ext (by simp only; omega)
          · intro a ha; simp only [Finset.mem_Ico] at ha
            rw [dif_pos ha.2]; simp only; omega
          · intro _ _; rfl
      rw [hsum]
      exact Finset.le_sup' (fun r => ∑ i : Fin N, if i.1 < r then B (((N - 1 - i.1 : ℕ) : ℤ)) ω -
          (k : ℝ) * A (((N - 1 - i.1 : ℕ) : ℤ)) ω else 0) (Finset.mem_range.mpr (by omega))
  have h2 : g ∘ f₂ = maxPrefix k N A B := by
    ext ω; dsimp only [Function.comp_def, g, f₂, maxPrefix]
    refine Finset.sup'_congr _ rfl fun r hr => ?_
    have hrN : r ≤ N := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
    unfold netInc
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < r then B (j : ℤ) ω - (k : ℝ) * A (j : ℤ) ω else 0) N,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rwa [h1, h2] at hcomp

end WithinBlockTightness

section WithinBlockAndInputLimit

/-- For `1 < α < 2`, `V(y) ≤ C * y^2 * F(y)` for all large `y`, directly from `truncated_net_sq_le`. -/
lemma V_le_mul_sq_tail_stable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α : ℝ}
    (hk : 0 < k) (hα1 : 1 < α) (hα2 : α < 2)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    ∃ C > 0, ∀ᶠ y in atTop,
      V μ (A 0) (B 0) (k : ℝ) y ≤ C * y ^ (2 : ℕ) * tail μ (B 0) y := by
  obtain ⟨C_V, hC_V, hev_V⟩ := truncated_net_sq_le hk hα1 hQ hF hlight
  have hev_2y := (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).eventually hev_V
  have hrat_2 : ∀ᶠ y in atTop, tail μ (B 0) (2 * y) ≤ ((2 : ℝ) ^ (-α) + 1) * tail μ (B 0) y := by
    have h1 := (regularServiceTail_ratio hF (by norm_num : (0 : ℝ) < 2)).eventually
      (gt_mem_nhds (lt_add_one ((2 : ℝ) ^ (-α))))
    filter_upwards [h1, regularServiceTail_pos hF] with y hy hFy
    exact ((div_lt_iff₀ hFy).mp hy).le
  set C : ℝ := 4 * C_V * ((2 : ℝ) ^ (-α) + 1)
  refine ⟨C, by positivity, ?_⟩
  filter_upwards [hev_2y, hrat_2, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
    with y ⟨_, _, hsq⟩ hF2 hy_pos hFy
  have hT_eq : critTime μ A B α k (2 * y) = 1 / tail μ (B 0) (2 * y) := by
    unfold critTime T; simp [hα2]
  have hsq_bd := hsq (1 / 2) (by norm_num) (by norm_num)
  dsimp only [Function.comp_def, id_eq] at hsq_bd
  rw [hT_eq, div_div_eq_mul_div, div_one] at hsq_bd
  have hX_meas : Measurable (netInc k A B 0) := measurable_netInc hQ.measurableA hQ.measurableB 0
  have hset_m : MeasurableSet {ω | |netInc k A B 0 ω| ≤ y} :=
    measurableSet_le (continuous_abs.measurable.comp hX_meas) measurable_const
  have hV_int : Integrable (Set.indicator {ω | |netInc k A B 0 ω| ≤ y} (fun ω => (netInc k A B 0 ω) ^ (2 : ℕ))) μ :=
    Integrable.of_bound ((hX_meas.pow_const 2).indicator hset_m).aestronglyMeasurable (y ^ 2)
      (ae_of_all _ fun ω => by
        by_cases h : |netInc k A B 0 ω| ≤ y
        · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B 0 ω| ≤ y} from h), Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h 2
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B 0 ω| ≤ y} from h), norm_zero]; positivity)
  have hY_int : Integrable (fun ω => (truncNetInc k A B (1 / 2) (2 * y) 0 ω) ^ (2 : ℕ)) μ :=
    Integrable.of_bound
      ((measurable_truncNetInc hQ.measurableA hQ.measurableB (1 / 2) (2 * y) 0).pow_const 2).aestronglyMeasurable
      ((2 * y) ^ 2)
      (ae_of_all _ fun ω => by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
        refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
        rw [abs_le]
        unfold truncNetInc
        exact ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩)
  have hV_le_Y : V μ (A 0) (B 0) (k : ℝ) y ≤ ∫ ω, (truncNetInc k A B (1 / 2) (2 * y) 0 ω) ^ (2 : ℕ) ∂μ := by
    unfold V
    refine integral_mono hV_int hY_int fun ω => ?_
    by_cases h : |netInc k A B 0 ω| ≤ y
    · rw [Set.indicator_of_mem (show ω ∈ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ y} from h)]
      have hbd := abs_le.mp h
      have hY_eq : truncNetInc k A B (1 / 2) (2 * y) 0 ω = netInc k A B 0 ω := by
        unfold truncNetInc
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
      rw [hY_eq]; rfl
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ y} from h)]; exact sq_nonneg _
  calc V μ (A 0) (B 0) (k : ℝ) y
      ≤ C_V * (2 * y) ^ (2 : ℕ) * tail μ (B 0) (2 * y) := hV_le_Y.trans hsq_bd
    _ ≤ C_V * (2 * y) ^ (2 : ℕ) * (((2 : ℝ) ^ (-α) + 1) * tail μ (B 0) y) :=
        mul_le_mul_of_nonneg_left hF2 (by positivity)
    _ = C * y ^ (2 : ℕ) * tail μ (B 0) y := by dsimp only [C]; ring

set_option maxHeartbeats 400000 in
private theorem within_block_osc_small_stable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α t δ ε : ℝ}
    (hk : 0 < k) (hα : 1 < α) (hα2 : α < 2) (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    {x : ℕ → ℝ} {N : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hN : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 t)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ i in atTop,
      μ.real {ω | δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω} ≤ ε := by
  have hX_meas : ∀ j : ℤ, Measurable (netInc k A B j) := fun j =>
    measurable_netInc hQ.measurableA hQ.measurableB j
  have hX_int : Integrable (netInc k A B 0) μ := hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))
  have hX_mean : ∫ ω, netInc k A B 0 ω ∂μ = 0 := by
    unfold netInc
    rw [integral_sub hQ.integrableB (hQ.integrableA.const_mul (k : ℝ)),
      integral_const_mul, hQ.meanB, hQ.meanA, mul_one, sub_self]
  obtain ⟨C_ex, hC_ex, hev_ex⟩ := net_abs_tail_integral_le hk hα hQ hF hlight
  have hT_atTop : Tendsto (fun y => critTime μ A B α k y) atTop atTop :=
    tendsto_atTop_mono' atTop
      (by filter_upwards [challenge_side_conditions hk hα hQ hF hlight] with y hy using hy.2.2.le) tendsto_id
  have hT_pos_ev : ∀ᶠ i in atTop, 0 < critTime μ A B α k (x i) :=
    (hT_atTop.comp hx).eventually (eventually_gt_atTop 0)
  have hN_le_2t : ∀ᶠ i in atTop, (N i : ℝ) ≤ (2 * t) * critTime μ A B α k (x i) := by
    filter_upwards [hN.eventually (gt_mem_nhds (by linarith : t < 2 * t)), hT_pos_ev] with i hi hTi
    exact ((div_lt_iff₀ hTi).mp hi).le
  have hX_id : ∀ j : ℤ, IdentDistrib (netInc k A B j) (netInc k A B 0) μ μ := fun j =>
    (queueInput_identDistrib_pair hQ j).comp (measurable_snd.sub (measurable_const.mul measurable_fst))
  obtain ⟨C_V, hC_V, hev_V⟩ := V_le_mul_sq_tail_stable hk hα hα2 hQ hF hlight
  set K_s : ℝ := 128 * t * C_V / (δ ^ 2 * ε) + 1
  have hK_s_pos : 0 < K_s := by positivity
  set η : ℝ := min (1 / 2) ((1 / (2 * K_s)) ^ (1 / (2 - α)))
  have hη_pos : 0 < η := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hη_pow : η ^ (2 - α) ≤ 1 / (2 * K_s) := by
    have h1 : η ≤ (1 / (2 * K_s)) ^ (1 / (2 - α)) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hη_pos.le h1 (by linarith : 0 ≤ 2 - α)
    rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel (by linarith : 2 - α ≠ 0), Real.rpow_one] at h2
  have hη_var : 64 * t * C_V * (2 * η ^ (2 - α)) / δ ^ 2 ≤ ε / 2 := by
    have h1 : 2 * η ^ (2 - α) ≤ 1 / K_s := by
      have hmul := mul_le_mul_of_nonneg_left hη_pow (by norm_num : (0 : ℝ) ≤ 2)
      have heq : 2 * (1 / (2 * K_s)) = 1 / K_s := by field_simp
      linarith
    have h2 : 64 * t * C_V * (2 * η ^ (2 - α)) / δ ^ 2 ≤ 64 * t * C_V * (1 / K_s) / δ ^ 2 := by gcongr
    have h3 : 128 * t * C_V / (δ ^ 2 * ε) ≤ K_s := by dsimp only [K_s]; linarith
    have h4 : 64 * t * C_V * (1 / K_s) / δ ^ 2 ≤ ε / 2 := by
      rw [mul_one_div, div_div, div_le_iff₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ ε / 2 * δ ^ 2)
      have hlhs : ε / 2 * δ ^ 2 * (128 * t * C_V / (δ ^ 2 * ε)) = 64 * t * C_V := by field_simp; ring
      linarith
    exact h2.trans h4
  set M_drift : ℝ := 3 * t * C_ex * η * (η ^ (-α) + 1)
  have hM_drift_pos : 0 < M_drift := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * M_drift / δ)
  refine ⟨m₀, fun m hm => ?_⟩
  set M : ℕ := 2 ^ m
  have hM_ge : (4 * M_drift / δ) < (M : ℝ) := by
    have h1 : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (m : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    linarith
  have hM_pos : 0 < M := Nat.two_pow_pos m
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hdrift_lim : M_drift / (M : ℝ) < δ / 4 := by
    rw [div_lt_iff₀ hM_real_pos]
    have := mul_lt_mul_of_pos_left hM_ge (by positivity : 0 < δ / 4)
    have hlhs : δ / 4 * (4 * M_drift / δ) = M_drift := by field_simp
    linarith
  have hV_ηx := ((tendsto_id.const_mul_atTop hη_pos).comp hx).eventually hev_V
  have hex_ηx := ((tendsto_id.const_mul_atTop hη_pos).comp hx).eventually hev_ex
  have hrat_η : ∀ᶠ i in atTop, tail μ (B 0) (η * x i) ≤ (η ^ (-α) + 1) * tail μ (B 0) (x i) := by
    have h1 := ((regularServiceTail_ratio hF hη_pos).comp hx).eventually
      (gt_mem_nhds (lt_add_one (η ^ (-α))))
    filter_upwards [h1, hx.eventually (regularServiceTail_pos hF)] with i hi hFi
    exact ((div_lt_iff₀ hFi).mp hi).le
  have hrat_η2 : ∀ᶠ i in atTop, tail μ (B 0) (η * x i) ≤ 2 * η ^ (-α) * tail μ (B 0) (x i) := by
    have h1 := ((regularServiceTail_ratio hF hη_pos).comp hx).eventually
      (gt_mem_nhds (by linarith [Real.rpow_pos_of_pos hη_pos (-α)] : η ^ (-α) < 2 * η ^ (-α)))
    filter_upwards [h1, hx.eventually (regularServiceTail_pos hF)] with i hi hFi
    exact ((div_lt_iff₀ hFi).mp hi).le
  have hneg_small : ∀ᶠ i in atTop,
      (N i : ℝ) * μ.real {ω | netInc k A B 0 ω < -(η * x i)} ≤ ε / 2 := by
    have h1 := ((net_neg_tail_littleO hk hα hQ hF hlight).comp (tendsto_id.const_mul_atTop hη_pos)).comp hx
    have h2 := (regularServiceTail_ratio hF hη_pos).comp hx
    have h3 : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) (x i)) atTop (𝓝 t) := by
      refine hN.congr' ?_
      filter_upwards [hx.eventually (regularServiceTail_pos hF)] with i hFi
      have hT_eq : critTime μ A B α k (x i) = 1 / tail μ (B 0) (x i) := by unfold critTime T; simp [hα2]
      rw [hT_eq, one_div, div_inv_eq_mul]
    have hprod := (h3.mul h2).mul h1
    rw [mul_zero] at hprod
    have hev := hprod.eventually (gt_mem_nhds (by positivity : 0 < ε / 2))
    filter_upwards [hev, ((tendsto_id.const_mul_atTop hη_pos).comp hx).eventually (regularServiceTail_pos hF),
      hx.eventually (regularServiceTail_pos hF)] with i hi hFη hFx
    dsimp only [Function.comp_def, id_eq] at hi hFη
    have hrew : (N i : ℝ) * tail μ (B 0) (x i) * (tail μ (B 0) (η * x i) / tail μ (B 0) (x i)) *
        ((μ {ω | B 0 ω - (k : ℝ) * A 0 ω < -(η * x i)}).toReal / tail μ (B 0) (η * x i)) =
        (N i : ℝ) * μ.real {ω | netInc k A B 0 ω < -(η * x i)} := by
      simp only [measureReal_def, netInc]
      field_simp [hFx.ne', hFη.ne']
    rw [hrew] at hi; exact hi.le
  have hblk_len_ev : ∀ᶠ i in atTop, ((N i : ℝ) / (M : ℝ) + 2) * tail μ (B 0) (x i) ≤ 3 * t / (M : ℝ) := by
    have hlim : Tendsto (fun i => ((N i : ℝ) / (M : ℝ) + 2) * tail μ (B 0) (x i)) atTop (𝓝 (t / (M : ℝ))) := by
      have h1 : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) (x i)) atTop (𝓝 t) := by
        refine hN.congr' ?_
        filter_upwards [hx.eventually (regularServiceTail_pos hF)] with i hFi
        have hT_eq : critTime μ A B α k (x i) = 1 / tail μ (B 0) (x i) := by unfold critTime T; simp [hα2]
        rw [hT_eq, one_div, div_inv_eq_mul]
      have h2 := (regularServiceTail_tendsto_zero (by linarith) (tail_antitone μ (B 0)) hF).comp hx
      have hsum := (h1.div_const (M : ℝ)).add (h2.const_mul 2)
      rw [mul_zero, add_zero] at hsum
      refine hsum.congr fun i => by dsimp only [Function.comp_def]; ring
    filter_upwards [hlim.eventually (gt_mem_nhds (by
      have : t / (M : ℝ) < 3 * t / (M : ℝ) := div_lt_div_of_pos_right (by linarith) hM_real_pos
      exact this))] with i hi
    exact hi.le
  filter_upwards [hN_le_2t, hV_ηx, hex_ηx, hrat_η, hrat_η2, hneg_small, hblk_len_ev,
    hx.eventually (eventually_gt_atTop (0 : ℝ)), hx.eventually (regularServiceTail_pos hF)]
    with i hNi hVη hexη hFη1 hFη2 hneg hblk hx_pos hFx
  have hT_eq : critTime μ A B α k (x i) = 1 / tail μ (B 0) (x i) := by unfold critTime T; simp [hα2]
  rw [hT_eq, mul_one_div] at hNi
  have hNF_le : (N i : ℝ) * tail μ (B 0) (x i) ≤ 2 * t := (le_div_iff₀ hFx).mp hNi
  let Y : ℤ → Ω → ℝ := fun a ω => Set.indicator {ω | |netInc k A B a ω| ≤ η * x i} (netInc k A B a) ω
  let Z : ℤ → Ω → ℝ := fun a ω => Set.indicator {ω | η * x i < |netInc k A B a ω|} (netInc k A B a) ω
  set mY : ℝ := ∫ ω, Y 0 ω ∂μ
  have hY0_int : Integrable (Y 0) μ := hX_int.indicator (measurableSet_le (continuous_abs.measurable.comp (hX_meas 0)) measurable_const)
  have hZ0_int : Integrable (Z 0) μ := hX_int.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX_meas 0)))
  have hmY_abs : |mY| ≤ C_ex * (η * x i) * tail μ (B 0) (η * x i) := by
    have hsplit : ∀ ω, netInc k A B 0 ω = Y 0 ω + Z 0 ω := fun ω => by
      dsimp only [Y, Z]
      by_cases h : |netInc k A B 0 ω| ≤ η * x i
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B 0 ω| ≤ η * x i} from h),
          Set.indicator_of_notMem (show ω ∉ {ω | η * x i < |netInc k A B 0 ω|} from not_lt.mpr h), add_zero]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B 0 ω| ≤ η * x i} from h),
          Set.indicator_of_mem (show ω ∈ {ω | η * x i < |netInc k A B 0 ω|} from lt_of_not_ge h), zero_add]
    have hm_eq : mY = -(∫ ω, Z 0 ω ∂μ) := by
      have h0 : ∫ ω, (Y 0 ω + Z 0 ω) ∂μ = 0 := by simp_rw [← hsplit]; exact hX_mean
      rw [integral_add hY0_int hZ0_int] at h0; linarith
    rw [hm_eq, abs_neg]
    calc |∫ ω, Z 0 ω ∂μ| ≤ ∫ ω, |Z 0 ω| ∂μ := abs_integral_le_integral_abs
      _ = ∫ ω, Set.indicator {ω | η * x i < |netInc k A B 0 ω|} (fun ω => |netInc k A B 0 ω|) ω ∂μ := by
          congr 1; ext ω; dsimp only [Z]
          by_cases h : η * x i < |netInc k A B 0 ω|
          · rw [Set.indicator_of_mem (show ω ∈ {ω | η * x i < |netInc k A B 0 ω|} from h),
              Set.indicator_of_mem (show ω ∈ {ω | η * x i < |netInc k A B 0 ω|} from h)]
          · rw [Set.indicator_of_notMem (show ω ∉ {ω | η * x i < |netInc k A B 0 ω|} from h),
              Set.indicator_of_notMem (show ω ∉ {ω | η * x i < |netInc k A B 0 ω|} from h), abs_zero]
      _ ≤ C_ex * (η * x i) * tail μ (B 0) (η * x i) := hexη
  let W : Fin (N i) → Ω → ℝ := fun a ω => Y (a.1 : ℤ) ω - mY
  let E_neg : Set Ω := ⋃ a : Fin (N i), {ω | netInc k A B (a.1 : ℤ) ω < -(η * x i)}
  let E_sm : Set Ω := {ω | ∃ r ≤ N i, (δ / 4) * x i < |∑ a : Fin (N i), if a.1 < r then W a ω else 0|}
  have hsub : {ω | δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω} ⊆
      E_neg ∪ E_sm := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    have hno_neg : ∀ a < N i, -(η * x i) ≤ netInc k A B (a : ℤ) ω := fun a ha => by
      by_contra hlt; push Not at hlt
      exact hnot.1 (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hlt⟩)
    have hsm_bd : ∀ r ≤ N i, |∑ a : Fin (N i), if a.1 < r then W a ω else 0| ≤ (δ / 4) * x i := fun r hr => by
      by_contra hgt; push Not at hgt
      exact hnot.2 ⟨r, hr, hgt⟩
    have hmax_le : maxPrefix k (N i) A B ω / x i ≤ dyadicPrefixMax k m (N i) (x i) A B ω + δ := by
      rw [div_le_iff₀ hx_pos]
      unfold maxPrefix
      refine Finset.sup'_le _ _ fun r hr => ?_
      have hrN : r ≤ N i := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      have hex_j : ∃ j₀ ≤ M, r ≤ j₀ * N i / M ∧ j₀ * N i / M - r ≤ N i / M + 2 := by
        by_cases hr0 : r = N i
        · refine ⟨M, le_rfl, ?_, ?_⟩
          · rw [hr0, Nat.mul_div_right _ hM_pos]
          · rw [hr0, Nat.mul_div_right _ hM_pos]; simp
        · have hr_lt : r < N i := lt_of_le_of_ne hrN hr0
          have hex' : ∃ j : ℕ, r ≤ j * N i / M := ⟨M, by rw [Nat.mul_div_right _ hM_pos]; exact hrN⟩
          classical
          set j₀ := Nat.find hex'
          have hj₀_ge : r ≤ j₀ * N i / M := Nat.find_spec hex'
          have hj₀_le : j₀ ≤ M := Nat.find_min' hex' (by rw [Nat.mul_div_right _ hM_pos]; exact hrN)
          refine ⟨j₀, hj₀_le, hj₀_ge, ?_⟩
          by_cases hj0 : j₀ = 0
          · rw [hj0] at hj₀_ge ⊢; simp at hj₀_ge ⊢
          · have hprev : ¬ r ≤ (j₀ - 1) * N i / M := Nat.find_min hex' (Nat.sub_lt (Nat.pos_of_ne_zero hj0) Nat.one_pos)
            have hprev_lt : (j₀ - 1) * N i / M < r := not_le.mp hprev
            have hstep : j₀ * N i / M - (j₀ - 1) * N i / M ≤ N i / M + 1 := by
              have h1 : j₀ * N i = (j₀ - 1) * N i + N i := by
                have : j₀ = (j₀ - 1) + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hj0)).symm
                conv_lhs => rw [this, Nat.add_mul, one_mul]
              have hdiv : ((j₀ - 1) * N i + N i) / M ≤ (j₀ - 1) * N i / M + N i / M + 1 := by
                have hmul_lt : M * (((j₀ - 1) * N i + N i) / M) < M * ((j₀ - 1) * N i / M + N i / M + 2) := by
                  have hle_sum : M * (((j₀ - 1) * N i + N i) / M) ≤ (j₀ - 1) * N i + N i := Nat.mul_div_le _ _
                  have hm1 := Nat.div_add_mod ((j₀ - 1) * N i) M
                  have hm2 := Nat.div_add_mod (N i) M
                  have hr1 := Nat.mod_lt ((j₀ - 1) * N i) hM_pos
                  have hr2 := Nat.mod_lt (N i) hM_pos
                  have hexp : M * ((j₀ - 1) * N i / M + N i / M + 2) =
                      M * ((j₀ - 1) * N i / M) + M * (N i / M) + M + M := by ring
                  omega
                have hlt_q := Nat.lt_of_mul_lt_mul_left hmul_lt
                omega
              have hdiv' : j₀ * N i / M ≤ (j₀ - 1) * N i / M + N i / M + 1 := by rw [h1]; exact hdiv
              omega
            omega
      rcases hex_j with ⟨j₀, hj₀_le, hr_le_b, hb_diff⟩
      set b : ℕ := j₀ * N i / M
      have hb_le_N : b ≤ N i := by
        dsimp only [b]
        calc j₀ * N i / M ≤ M * N i / M := Nat.div_le_div_right (Nat.mul_le_mul_right _ hj₀_le)
          _ = N i := Nat.mul_div_right _ hM_pos
      have hZ_nn : ∀ a < N i, 0 ≤ Z (a : ℤ) ω := fun a ha => by
        dsimp only [Z]
        by_cases hbig : η * x i < |netInc k A B (a : ℤ) ω|
        · rw [Set.indicator_of_mem (show ω ∈ {ω | η * x i < |netInc k A B (a : ℤ) ω|} from hbig)]
          have hge := hno_neg a ha
          by_contra hneg_X; push Not at hneg_X
          rw [abs_of_neg hneg_X] at hbig; linarith
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | η * x i < |netInc k A B (a : ℤ) ω|} from hbig)]
      have hsum_diff : (∑ a ∈ Finset.range b, netInc k A B (a : ℤ) ω) -
          (∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω) =
          (∑ a ∈ Finset.Ico r b, Y (a : ℤ) ω) + (∑ a ∈ Finset.Ico r b, Z (a : ℤ) ω) := by
        have hIco_sub : (∑ a ∈ Finset.range b, netInc k A B (a : ℤ) ω) -
            (∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω) =
            ∑ a ∈ Finset.Ico r b, netInc k A B (a : ℤ) ω := by
          have := Finset.sum_range_add_sum_Ico (fun a => netInc k A B (a : ℤ) ω) hr_le_b; linarith
        rw [hIco_sub, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        dsimp only [Y, Z]
        by_cases h : |netInc k A B (a : ℤ) ω| ≤ η * x i
        · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B (a : ℤ) ω| ≤ η * x i} from h),
            Set.indicator_of_notMem (show ω ∉ {ω | η * x i < |netInc k A B (a : ℤ) ω|} from not_lt.mpr h), add_zero]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B (a : ℤ) ω| ≤ η * x i} from h),
            Set.indicator_of_mem (show ω ∈ {ω | η * x i < |netInc k A B (a : ℤ) ω|} from lt_of_not_ge h), zero_add]
      have hZ_sum_nn : 0 ≤ ∑ a ∈ Finset.Ico r b, Z (a : ℤ) ω :=
        Finset.sum_nonneg fun a ha => hZ_nn a (lt_of_lt_of_le (Finset.mem_Ico.mp ha).2 hb_le_N)
      have hY_sum_eq : ∑ a ∈ Finset.Ico r b, Y (a : ℤ) ω =
          ((∑ a : Fin (N i), if a.1 < b then W a ω else 0) -
           (∑ a : Fin (N i), if a.1 < r then W a ω else 0)) + ((b - r : ℕ) : ℝ) * mY := by
        have hW_eq : ∀ q ≤ N i, (∑ a : Fin (N i), if a.1 < q then W a ω else 0) =
            (∑ a ∈ Finset.range q, Y (a : ℤ) ω) - (q : ℝ) * mY := fun q hq => by
          rw [Fin.sum_univ_eq_sum_range (fun a => if a < q then Y (a : ℤ) ω - mY else 0) (N i),
            ← Finset.sum_filter]
          have hf : (Finset.range (N i)).filter (· < q) = Finset.range q := by
            ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
          rw [hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        have hIco_Y : ∑ a ∈ Finset.Ico r b, Y (a : ℤ) ω =
            (∑ a ∈ Finset.range b, Y (a : ℤ) ω) - ∑ a ∈ Finset.range r, Y (a : ℤ) ω := by
          have := Finset.sum_range_add_sum_Ico (fun a => Y (a : ℤ) ω) hr_le_b; linarith
        rw [hW_eq b hb_le_N, hW_eq r hrN, hIco_Y, Nat.cast_sub hr_le_b]
        ring
      have hdrift_bd : ((b - r : ℕ) : ℝ) * |mY| ≤ (δ / 4) * x i := by
        have hbr_le : ((b - r : ℕ) : ℝ) ≤ (N i : ℝ) / (M : ℝ) + 2 := by
          have h1 : ((b - r : ℕ) : ℝ) ≤ ((N i / M : ℕ) : ℝ) + 2 := by exact_mod_cast hb_diff
          have h2 : ((N i / M : ℕ) : ℝ) ≤ (N i : ℝ) / (M : ℝ) := by
            rw [le_div_iff₀ hM_real_pos]
            have : N i / M * M ≤ N i := Nat.div_mul_le_self _ _
            exact_mod_cast this
          linarith
        calc ((b - r : ℕ) : ℝ) * |mY|
            ≤ ((N i : ℝ) / (M : ℝ) + 2) * (C_ex * (η * x i) * tail μ (B 0) (η * x i)) :=
              mul_le_mul hbr_le hmY_abs (abs_nonneg _) (by positivity)
          _ ≤ ((N i : ℝ) / (M : ℝ) + 2) * (C_ex * (η * x i) * ((η ^ (-α) + 1) * tail μ (B 0) (x i))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hFη1 (by positivity)) (by positivity)
          _ = (((N i : ℝ) / (M : ℝ) + 2) * tail μ (B 0) (x i)) * (C_ex * η * (η ^ (-α) + 1)) * x i := by ring
          _ ≤ (3 * t / (M : ℝ)) * (C_ex * η * (η ^ (-α) + 1)) * x i :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hblk (by positivity)) hx_pos.le
          _ = (M_drift / (M : ℝ)) * x i := by dsimp only [M_drift]; ring
          _ ≤ (δ / 4) * x i := mul_le_mul_of_nonneg_right hdrift_lim.le hx_pos.le
      have hSb_le_dyad : ∑ a ∈ Finset.range b, netInc k A B (a : ℤ) ω ≤
          dyadicPrefixMax k m (N i) (x i) A B ω * x i :=
        sum_range_block_le_dyadicPrefixMax hx_pos hj₀_le ω
      have hWb := (abs_le.mp (hsm_bd b hb_le_N)).1
      have hWr := (abs_le.mp (hsm_bd r hrN)).2
      have hmY_lo : -(((b - r : ℕ) : ℝ) * |mY|) ≤ ((b - r : ℕ) : ℝ) * mY := by
        have := mul_le_mul_of_nonneg_left (neg_abs_le mY) (Nat.cast_nonneg (α := ℝ) (b - r))
        linarith
      linarith [mul_pos hδ hx_pos]
    have hω' : δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω := hω
    linarith
  have hE_neg_bd : μ.real E_neg ≤ ε / 2 := by
    have h1 : μ E_neg ≤ ∑ a : Fin (N i), μ {ω | netInc k A B (a.1 : ℤ) ω < -(η * x i)} :=
      measure_iUnion_fintype_le _ _
    have h2 : ∀ a : Fin (N i), μ {ω | netInc k A B (a.1 : ℤ) ω < -(η * x i)} =
        ENNReal.ofReal (μ.real {ω | netInc k A B 0 ω < -(η * x i)}) := fun a => by
      have hsame := (hX_id (a.1 : ℤ)).measure_mem_eq (s := Set.Iio (-(η * x i))) measurableSet_Iio
      change μ (netInc k A B (a.1 : ℤ) ⁻¹' Set.Iio (-(η * x i))) = _
      rw [hsame, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal measureReal_nonneg] at hto
    exact hto.trans hneg
  have hE_sm_bd : μ.real E_sm ≤ ε / 2 := by
    have hY_meas : ∀ a : ℤ, Measurable (Y a) := fun a =>
      (hX_meas a).indicator (measurableSet_le (continuous_abs.measurable.comp (hX_meas a)) measurable_const)
    have hY_bd : ∀ a : ℤ, ∀ ω, |Y a ω| ≤ η * x i := fun a ω => by
      dsimp only [Y]; by_cases h : |netInc k A B a ω| ≤ η * x i
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B a ω| ≤ η * x i} from h)]; exact h
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B a ω| ≤ η * x i} from h), abs_zero]; positivity
    have hW_meas : ∀ a : Fin (N i), Measurable (W a) := fun a => (hY_meas _).sub measurable_const
    have hW_int : ∀ a : Fin (N i), Integrable (W a) μ := fun a =>
      Integrable.of_bound (hW_meas a).aestronglyMeasurable (η * x i + |mY|)
        (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add (hY_bd _ ω) le_rfl))
    have hW_int2 : ∀ a : Fin (N i), Integrable (fun ω => (W a ω) ^ (2 : ℕ)) μ := fun a =>
      Integrable.of_bound ((hW_meas a).pow_const 2).aestronglyMeasurable ((η * x i + |mY|) ^ 2)
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hY_bd _ ω) le_rfl)) 2)
    have hY_id : ∀ a : Fin (N i), IdentDistrib (Y (a.1 : ℤ)) (Y 0) μ μ := fun a =>
      (hX_id (a.1 : ℤ)).comp (measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const))
    have hW_mean : ∀ a : Fin (N i), ∫ ω, W a ω ∂μ = 0 := fun a => by
      have hYa_int : Integrable (Y (a.1 : ℤ)) μ :=
        Integrable.of_bound (hY_meas _).aestronglyMeasurable (η * x i)
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
      dsimp only [W]
      rw [integral_sub hYa_int (integrable_const mY), integral_const, probReal_univ, one_smul,
        (hY_id a).integral_eq, sub_self]
    have hW_ind : iIndepFun W μ := by
      have hpairs := queueInput_iIndepFun_pairs hQ (idx := fun a : Fin (N i) => (a.1 : ℤ))
        (fun a b h => Fin.ext (by dsimp only at h; exact_mod_cast h))
      let gW : ℝ × ℝ → ℝ := fun ab =>
        Set.indicator {z : ℝ | |z| ≤ η * x i} id (ab.2 - (k : ℝ) * ab.1) - mY
      have hgW_m : Measurable gW :=
        ((measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)).comp
          (measurable_snd.sub (measurable_const.mul measurable_fst))).sub measurable_const
      have hcomp := hpairs.comp (fun _ => gW) (fun _ => hgW_m)
      refine hcomp.congr fun a => ae_of_all _ fun ω => ?_
      dsimp only [Function.comp_def, gW, W, Y, netInc]
      by_cases h : |B (a.1 : ℤ) ω - (k : ℝ) * A (a.1 : ℤ) ω| ≤ η * x i
      · rw [Set.indicator_of_mem (show (B (a.1 : ℤ) ω - (k : ℝ) * A (a.1 : ℤ) ω) ∈ {z : ℝ | |z| ≤ η * x i} from h),
          Set.indicator_of_mem (show ω ∈ {ω | |B (a.1 : ℤ) ω - (k : ℝ) * A (a.1 : ℤ) ω| ≤ η * x i} from h)]; rfl
      · rw [Set.indicator_of_notMem (show (B (a.1 : ℤ) ω - (k : ℝ) * A (a.1 : ℤ) ω) ∉ {z : ℝ | |z| ≤ η * x i} from h),
          Set.indicator_of_notMem (show ω ∉ {ω | |B (a.1 : ℤ) ω - (k : ℝ) * A (a.1 : ℤ) ω| ≤ η * x i} from h)]
    have hkolm := kolmogorov_maximal_ineq hW_ind hW_meas hW_int hW_int2 hW_mean
      (by positivity : 0 < (δ / 4) * x i)
    dsimp only at hkolm
    have hSN_int : (∫ ω, (∑ a : Fin (N i), if a.1 < N i then W a ω else 0) ^ (2 : ℕ) ∂μ) =
        ∑ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ := by
      have hpt : (fun ω => (∑ a : Fin (N i), if a.1 < N i then W a ω else 0) ^ (2 : ℕ)) =
          fun ω => (∑ a : Fin (N i), W a ω) ^ (2 : ℕ) := by
        ext ω; congr 1; refine Finset.sum_congr rfl fun a _ => by simp [a.2]
      rw [hpt, integral_sq_sum_indep_mean_zero hW_ind hW_meas hW_int2 hW_mean]
    rw [hSN_int] at hkolm
    have hW_sq_le : ∀ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ ≤ V μ (A 0) (B 0) (k : ℝ) (η * x i) := fun a => by
      have hYa_int : Integrable (Y (a.1 : ℤ)) μ :=
        Integrable.of_bound (hY_meas _).aestronglyMeasurable (η * x i)
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
      have hYa2_int : Integrable (fun ω => (Y (a.1 : ℤ) ω) ^ (2 : ℕ)) μ :=
        Integrable.of_bound ((hY_meas _).pow_const 2).aestronglyMeasurable ((η * x i) ^ 2)
          (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd _ ω) 2)
      have hpt : (fun ω => (W a ω) ^ (2 : ℕ)) =
          fun ω => ((Y (a.1 : ℤ) ω) ^ (2 : ℕ) - 2 * mY * Y (a.1 : ℤ) ω) + mY ^ (2 : ℕ) := by
        ext ω; dsimp only [W]; ring
      have h1 := integral_add (hYa2_int.sub (hYa_int.const_mul (2 * mY))) (integrable_const (mY ^ (2 : ℕ)))
      have h2 := integral_sub hYa2_int (hYa_int.const_mul (2 * mY))
      dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
      rw [hpt, h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul, (hY_id a).integral_eq]
      have hsq_eq : ∫ ω, (Y (a.1 : ℤ) ω) ^ (2 : ℕ) ∂μ = V μ (A 0) (B 0) (k : ℝ) (η * x i) := by
        have hid2 : ∫ ω, (Y (a.1 : ℤ) ω) ^ (2 : ℕ) ∂μ = ∫ ω, (Y 0 ω) ^ (2 : ℕ) ∂μ := by
          simpa [Function.comp_def] using ((hY_id a).comp (measurable_id.pow_const 2)).integral_eq
        rw [hid2]
        unfold V; congr 1; ext ω; dsimp only [Y, netInc]
        by_cases h : |B 0 ω - (k : ℝ) * A 0 ω| ≤ η * x i
        · rw [Set.indicator_of_mem (show ω ∈ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ η * x i} from h),
            Set.indicator_of_mem (show ω ∈ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ η * x i} from h)]
          rfl
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ η * x i} from h),
            Set.indicator_of_notMem (show ω ∉ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ η * x i} from h)]; ring
      rw [hsq_eq]; nlinarith [sq_nonneg mY]
    have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkolm
    rw [ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))] at hto
    refine hto.trans ?_
    have hsum_sq : ∑ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ ≤
        (N i : ℝ) * (C_V * (η * x i) ^ (2 : ℕ) * tail μ (B 0) (η * x i)) := by
      calc ∑ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ
          ≤ ∑ _a : Fin (N i), V μ (A 0) (B 0) (k : ℝ) (η * x i) := Finset.sum_le_sum fun a _ => hW_sq_le a
        _ = (N i : ℝ) * V μ (A 0) (B 0) (k : ℝ) (η * x i) := by simp
        _ ≤ (N i : ℝ) * (C_V * (η * x i) ^ (2 : ℕ) * tail μ (B 0) (η * x i)) :=
            mul_le_mul_of_nonneg_left hVη (Nat.cast_nonneg _)
    have hpow_comb : η ^ (2 : ℕ) * η ^ (-α) = η ^ (2 - α) := by
      rw [show η ^ (2 : ℕ) = η ^ (2 : ℝ) from (Real.rpow_natCast η 2).symm, ← Real.rpow_add hη_pos]
      ring_nf
    calc (∑ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ) / ((δ / 4) * x i) ^ (2 : ℕ)
        ≤ ((N i : ℝ) * (C_V * (η * x i) ^ (2 : ℕ) * tail μ (B 0) (η * x i))) / ((δ / 4) * x i) ^ (2 : ℕ) :=
          div_le_div_of_nonneg_right hsum_sq (by positivity)
      _ ≤ ((N i : ℝ) * (C_V * (η * x i) ^ (2 : ℕ) * (2 * η ^ (-α) * tail μ (B 0) (x i)))) / ((δ / 4) * x i) ^ (2 : ℕ) := by
          gcongr
      _ = 16 * C_V * ((N i : ℝ) * tail μ (B 0) (x i)) * (2 * (η ^ (2 : ℕ) * η ^ (-α))) / δ ^ 2 := by
          field_simp; ring
      _ ≤ 16 * C_V * (2 * t) * (2 * η ^ (2 - α)) / δ ^ 2 := by
          rw [hpow_comb]; gcongr
      _ ≤ 64 * t * C_V * (2 * η ^ (2 - α)) / δ ^ 2 := by
          have hnn : 0 ≤ t * C_V * (2 * η ^ (2 - α)) / δ ^ 2 := by positivity
          have h32 : 16 * C_V * (2 * t) * (2 * η ^ (2 - α)) / δ ^ 2 = 32 * (t * C_V * (2 * η ^ (2 - α)) / δ ^ 2) := by ring
          have h64 : 64 * t * C_V * (2 * η ^ (2 - α)) / δ ^ 2 = 64 * (t * C_V * (2 * η ^ (2 - α)) / δ ^ 2) := by ring
          rw [h32, h64]; linarith
      _ ≤ ε / 2 := hη_var
  have htot : μ.real {ω | δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω} ≤
      μ.real E_neg + μ.real E_sm := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  linarith

set_option maxHeartbeats 600000 in
private theorem within_block_osc_small_gaussian {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α t δ ε : ℝ}
    (hk : 0 < k) (hα : 1 < α) (hα_ge2 : 2 ≤ α) (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    {x : ℕ → ℝ} {N : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hN : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 t)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ i in atTop,
      μ.real {ω | δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω} ≤ ε := by
  have hα2 : ¬ α < 2 := not_lt.mpr hα_ge2
  have hX_meas : ∀ j : ℤ, Measurable (netInc k A B j) := fun j =>
    measurable_netInc hQ.measurableA hQ.measurableB j
  have hX_int : Integrable (netInc k A B 0) μ := hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))
  have hX_mean : ∫ ω, netInc k A B 0 ω ∂μ = 0 := by
    unfold netInc
    rw [integral_sub hQ.integrableB (hQ.integrableA.const_mul (k : ℝ)),
      integral_const_mul, hQ.meanB, hQ.meanA, mul_one, sub_self]
  obtain ⟨C_ex, hC_ex, hev_ex⟩ := net_abs_tail_integral_le hk hα hQ hF hlight
  have hT_atTop : Tendsto (fun y => critTime μ A B α k y) atTop atTop :=
    tendsto_atTop_mono' atTop
      (by filter_upwards [challenge_side_conditions hk hα hQ hF hlight] with y hy using hy.2.2.le) tendsto_id
  have hT_pos_ev : ∀ᶠ i in atTop, 0 < critTime μ A B α k (x i) :=
    (hT_atTop.comp hx).eventually (eventually_gt_atTop 0)
  have hN_le_2t : ∀ᶠ i in atTop, (N i : ℝ) ≤ (2 * t) * critTime μ A B α k (x i) := by
    filter_upwards [hN.eventually (gt_mem_nhds (by linarith : t < 2 * t)), hT_pos_ev] with i hi hTi
    exact ((div_lt_iff₀ hTi).mp hi).le
  have hX_id : ∀ j : ℤ, IdentDistrib (netInc k A B j) (netInc k A B 0) μ μ := fun j =>
    (queueInput_identDistrib_pair hQ j).comp (measurable_snd.sub (measurable_const.mul measurable_fst))
  have hV_pos := V_pos_eventually hk hα hQ hF hlight
  have hx2F_oV := V_x_sq_F_littleO hk hα_ge2 hQ hF hlight
  have hnet_tail : ∀ᶠ y in atTop, μ.real {ω | y < |netInc k A B 0 ω|} ≤ 2 * tail μ (B 0) y := by
    have h1 := (net_abs_tail_equiv hk hα hQ hF hlight).2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    filter_upwards [h1, regularServiceTail_pos hF] with y hy hFy
    exact ((div_lt_iff₀ hFy).mp hy).le
  -- Choose m₀ so 3 * 6^4 * 3 * (3 * t)^2 / (δ^4 * 2^m₀) ≤ ε / 4
  set K_g : ℝ := 3 * 1296 * 3 * (3 * t) ^ 2 / δ ^ 4
  have hK_g_pos : 0 < K_g := by positivity
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (4 * K_g / ε)
  refine ⟨m₀, fun m hm => ?_⟩
  set M : ℕ := 2 ^ m
  have hM_pos : 0 < M := Nat.two_pow_pos m
  have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
  have hM_gt : 4 * K_g / ε < (M : ℝ) := by
    have h1 : (m₀ : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    have h2 : (m : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_two_pow_self (n := m)
    linarith
  have hKg_bd : K_g / (M : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hM_real_pos]
    have := mul_lt_mul_of_pos_left hM_gt (by positivity : 0 < ε / 4)
    have hlhs : ε / 4 * (4 * K_g / ε) = K_g := by field_simp
    linarith
  -- Choose η ∈ (0, 1) small enough for 4th-moment term: 3 * 1296 * (2 * t) * (8 * η^2) / δ^4 ≤ ε / 8
  set η : ℝ := min (1 / 2) (Real.sqrt (δ ^ 4 * ε / (8 * (3 * 1296 * 16 * t) + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hη_sq_bd : 3 * 1296 * (2 * t) * (8 * η ^ 2) / δ ^ 4 ≤ ε / 8 := by
    have h1 : η ^ 2 ≤ δ ^ 4 * ε / (8 * (3 * 1296 * 16 * t) + 1) := by
      have hle : η ≤ Real.sqrt (δ ^ 4 * ε / (8 * (3 * 1296 * 16 * t) + 1)) := min_le_right _ _
      calc η ^ 2 ≤ (Real.sqrt _) ^ 2 := pow_le_pow_left₀ hη_pos.le hle 2
        _ = _ := Real.sq_sqrt (by positivity)
    have h2 : 3 * 1296 * (2 * t) * (8 * η ^ 2) / δ ^ 4 =
        (3 * 1296 * 16 * t) * η ^ 2 / δ ^ 4 := by ring
    rw [h2, div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 3 * 1296 * 16 * t)
    have h4 : (3 * 1296 * 16 * t) * (δ ^ 4 * ε / (8 * (3 * 1296 * 16 * t) + 1)) ≤ ε / 8 * δ ^ 4 := by
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [mul_pos (by positivity : 0 < δ ^ 4) hε]
    exact h3.trans h4
  -- Asymptotic bounds as i → ∞
  have hT_eq_ev : ∀ i, critTime μ A B α k (x i) = (x i) ^ (2 : ℕ) / V μ (A 0) (B 0) (k : ℝ) (x i) := fun i => by
    unfold critTime T; simp [hα2]
  have hNF_lim : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) (x i)) atTop (𝓝 0) := by
    have hprod := hN.mul (hx2F_oV.comp hx)
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hx.eventually hV_pos, hx.eventually (eventually_gt_atTop (0 : ℝ))] with i hVi hxi
    dsimp only [Function.comp_def]; rw [hT_eq_ev i]; field_simp
  have hrat_η : ∀ᶠ i in atTop, tail μ (B 0) (η * x i) ≤ (η ^ (-α) + 1) * tail μ (B 0) (x i) := by
    have h1 := ((regularServiceTail_ratio hF hη_pos).comp hx).eventually
      (gt_mem_nhds (lt_add_one (η ^ (-α))))
    filter_upwards [h1, hx.eventually (regularServiceTail_pos hF)] with i hi hFi
    exact ((div_lt_iff₀ hFi).mp hi).le
  have htrunc_ev : ∀ᶠ i in atTop, (N i : ℝ) * μ.real {ω | x i < |netInc k A B 0 ω|} ≤ ε / 4 := by
    have hlim : Tendsto (fun i => 2 * ((N i : ℝ) * tail μ (B 0) (x i))) atTop (𝓝 0) := by
      simpa using hNF_lim.const_mul 2
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 4)),
      hx.eventually hnet_tail] with i hi hnt
    have h1 := mul_le_mul_of_nonneg_left hnt (Nat.cast_nonneg (α := ℝ) (N i))
    linarith
  have hdrift_ev : ∀ᶠ i in atTop, (N i : ℝ) * (C_ex * x i * tail μ (B 0) (x i)) ≤ (δ / 2) * x i := by
    have hlim : Tendsto (fun i => C_ex * ((N i : ℝ) * tail μ (B 0) (x i))) atTop (𝓝 0) := by
      simpa using hNF_lim.const_mul C_ex
    filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < δ / 2)),
      hx.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hxi
    have h1 := mul_le_mul_of_nonneg_right hi.le hxi.le
    linarith
  have h4th_small_ev : ∀ᶠ i in atTop,
      3 * 1296 * ((N i : ℝ) * (16 * tail μ (B 0) (η * x i) + 8 * (C_ex * tail μ (B 0) (x i)) ^ (4 : ℕ))) / δ ^ 4 ≤ ε / 8 := by
    have h1 : Tendsto (fun i => (N i : ℝ) * (16 * ((η ^ (-α) + 1) * tail μ (B 0) (x i)))) atTop (𝓝 0) := by
      have := hNF_lim.const_mul (16 * (η ^ (-α) + 1))
      rw [mul_zero] at this
      exact this.congr fun i => by ring
    have h2 : Tendsto (fun i => (N i : ℝ) * (8 * (C_ex * tail μ (B 0) (x i)) ^ (4 : ℕ))) atTop (𝓝 0) := by
      have hF0 := (regularServiceTail_tendsto_zero (by linarith) (tail_antitone μ (B 0)) hF).comp hx
      have hF3 : Tendsto (fun i => (tail μ (B 0) (x i)) ^ (3 : ℕ)) atTop (𝓝 0) := by
        simpa using hF0.pow 3
      have hprod := (hNF_lim.mul hF3).const_mul (8 * C_ex ^ 4)
      rw [mul_zero, mul_zero] at hprod
      exact hprod.congr fun i => by ring
    have htot_lim : Tendsto (fun i => 3 * 1296 * ((N i : ℝ) *
        (16 * ((η ^ (-α) + 1) * tail μ (B 0) (x i))) +
        (N i : ℝ) * (8 * (C_ex * tail μ (B 0) (x i)) ^ (4 : ℕ))) / δ ^ 4) atTop (𝓝 0) := by
      simpa using ((h1.add h2).const_mul (3 * 1296)).div_const (δ ^ 4)
    filter_upwards [htot_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 8)), hrat_η] with i hi hFη
    refine le_trans ?_ hi.le
    have hsub : (N i : ℝ) * (16 * tail μ (B 0) (η * x i) + 8 * (C_ex * tail μ (B 0) (x i)) ^ (4 : ℕ)) ≤
        (N i : ℝ) * (16 * ((η ^ (-α) + 1) * tail μ (B 0) (x i))) +
        (N i : ℝ) * (8 * (C_ex * tail μ (B 0) (x i)) ^ (4 : ℕ)) := by
      have hstep := mul_le_mul_of_nonneg_left hFη (by norm_num : (0 : ℝ) ≤ 16)
      have hstep2 := mul_le_mul_of_nonneg_left
        (add_le_add hstep (le_refl (8 * (C_ex * tail μ (B 0) (x i)) ^ (4 : ℕ))))
        (Nat.cast_nonneg (α := ℝ) (N i))
      linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsub (by norm_num)) (by positivity)
  have hblk_sq_ev : ∀ᶠ i in atTop,
      ((N i : ℝ) / (M : ℝ) + 2) / critTime μ A B α k (x i) ≤ 3 * t / (M : ℝ) := by
    have hlim : Tendsto (fun i => ((N i : ℝ) / (M : ℝ) + 2) / critTime μ A B α k (x i)) atTop (𝓝 (t / (M : ℝ))) := by
      have h1 := hN.div_const (M : ℝ)
      have h2 := tendsto_const_nhds (x := (2 : ℝ)).div_atTop (hT_atTop.comp hx)
      have hsum := h1.add h2
      rw [add_zero] at hsum
      exact hsum.congr fun i => by dsimp only [Function.comp_def]; ring
    filter_upwards [hlim.eventually (gt_mem_nhds (div_lt_div_of_pos_right (by linarith : t < 3 * t) hM_real_pos))]
      with i hi using hi.le
  filter_upwards [hN_le_2t, hx.eventually hV_pos, hx.eventually hev_ex, htrunc_ev, hdrift_ev,
    h4th_small_ev, hblk_sq_ev, ((tendsto_id.const_mul_atTop hη_pos).comp hx).eventually hnet_tail,
    hx.eventually (eventually_gt_atTop (0 : ℝ)), hx.eventually (regularServiceTail_pos hF)]
    with i hNi hVi hex_i htr hdr h4sm hblksq hntη hx_pos hFx
  -- Truncated variables Y_a = X_a * 1_{|X_a| ≤ x_i}, centered W_a = Y_a - mY
  let Y : ℤ → Ω → ℝ := fun a ω => Set.indicator {ω | |netInc k A B a ω| ≤ x i} (netInc k A B a) ω
  set mY : ℝ := ∫ ω, Y 0 ω ∂μ
  have hmY_abs : |mY| ≤ C_ex * x i * tail μ (B 0) (x i) := by
    have hY0_int : Integrable (Y 0) μ := hX_int.indicator (measurableSet_le (continuous_abs.measurable.comp (hX_meas 0)) measurable_const)
    have hZ0_int : Integrable (Set.indicator {ω | x i < |netInc k A B 0 ω|} (netInc k A B 0)) μ :=
      hX_int.indicator (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX_meas 0)))
    have hsplit : ∀ ω, netInc k A B 0 ω = Y 0 ω + Set.indicator {ω | x i < |netInc k A B 0 ω|} (netInc k A B 0) ω := fun ω => by
      dsimp only [Y]; by_cases h : |netInc k A B 0 ω| ≤ x i
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B 0 ω| ≤ x i} from h),
          Set.indicator_of_notMem (show ω ∉ {ω | x i < |netInc k A B 0 ω|} from not_lt.mpr h), add_zero]
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B 0 ω| ≤ x i} from h),
          Set.indicator_of_mem (show ω ∈ {ω | x i < |netInc k A B 0 ω|} from lt_of_not_ge h), zero_add]
    have hm_eq : mY = -(∫ ω, Set.indicator {ω | x i < |netInc k A B 0 ω|} (netInc k A B 0) ω ∂μ) := by
      have h0 : ∫ ω, (Y 0 ω + Set.indicator {ω | x i < |netInc k A B 0 ω|} (netInc k A B 0) ω) ∂μ = 0 := by
        simp_rw [← hsplit]; exact hX_mean
      rw [integral_add hY0_int hZ0_int] at h0; linarith
    rw [hm_eq, abs_neg]
    calc |∫ ω, Set.indicator {ω | x i < |netInc k A B 0 ω|} (netInc k A B 0) ω ∂μ|
        ≤ ∫ ω, |Set.indicator {ω | x i < |netInc k A B 0 ω|} (netInc k A B 0) ω| ∂μ := abs_integral_le_integral_abs
      _ = ∫ ω, Set.indicator {ω | x i < |netInc k A B 0 ω|} (fun ω => |netInc k A B 0 ω|) ω ∂μ := by
          congr 1; ext ω; by_cases h : x i < |netInc k A B 0 ω|
          · rw [Set.indicator_of_mem (show ω ∈ {ω | x i < |netInc k A B 0 ω|} from h),
              Set.indicator_of_mem (show ω ∈ {ω | x i < |netInc k A B 0 ω|} from h)]
          · rw [Set.indicator_of_notMem (show ω ∉ {ω | x i < |netInc k A B 0 ω|} from h),
              Set.indicator_of_notMem (show ω ∉ {ω | x i < |netInc k A B 0 ω|} from h), abs_zero]
      _ ≤ C_ex * x i * tail μ (B 0) (x i) := hex_i
  let W : ℤ → Ω → ℝ := fun a ω => Y a ω - mY
  let E_tr : Set Ω := ⋃ a : Fin (N i), {ω | x i < |netInc k A B (a.1 : ℤ) ω|}
  let blkLen : Fin M → ℕ := fun j => (j.1 + 1) * N i / M - j.1 * N i / M
  let E_blk : Fin M → Set Ω := fun j =>
    {ω | ∃ r ≤ blkLen j, (δ / 2) * x i <
      |∑ s : Fin (blkLen j), if s.1 < r then W (((j.1 * N i / M + s.1 : ℕ) : ℤ)) ω else 0|}
  have hsub : {ω | δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω} ⊆
      E_tr ∪ ⋃ j : Fin M, E_blk j := by
    intro ω hω
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    have hno_tr : ∀ a < N i, |netInc k A B (a : ℤ) ω| ≤ x i := fun a ha => by
      by_contra hgt; push Not at hgt
      exact hnot.1 (Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hgt⟩)
    have hmax_le : maxPrefix k (N i) A B ω / x i ≤ dyadicPrefixMax k m (N i) (x i) A B ω + δ := by
      rw [div_le_iff₀ hx_pos]
      unfold maxPrefix
      refine Finset.sup'_le _ _ fun r hr => ?_
      have hrN : r ≤ N i := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      by_cases hr_end : r = N i
      · rw [hr_end]
        have hle_d : ∑ a ∈ Finset.range (N i), netInc k A B (a : ℤ) ω ≤
            dyadicPrefixMax k m (N i) (x i) A B ω * x i := by
          have h1 := sum_range_block_le_dyadicPrefixMax (k := k) (m := m) (N := N i) (A := A) (B := B)
            hx_pos (le_rfl : M ≤ M) ω
          rwa [Nat.mul_div_right _ hM_pos] at h1
        linarith [mul_pos hδ hx_pos]
      · -- r < N i: find j : Fin M with j * N i / M ≤ r < (j + 1) * N i / M
        have hr_lt : r < N i := lt_of_le_of_ne hrN hr_end
        have hex_j : ∃ j : Fin M, j.1 * N i / M ≤ r ∧ r ≤ (j.1 + 1) * N i / M := by
          have hex' : ∃ q : ℕ, r < q * N i / M := ⟨M, by rw [Nat.mul_div_right _ hM_pos]; exact hr_lt⟩
          classical
          set q₀ := Nat.find hex'
          have hq₀_gt : r < q₀ * N i / M := Nat.find_spec hex'
          have hq₀_le : q₀ ≤ M := Nat.find_min' hex' (by rw [Nat.mul_div_right _ hM_pos]; exact hr_lt)
          have hq₀_pos : 0 < q₀ := by
            by_contra h0; have hq0 : q₀ = 0 := by omega
            rw [hq0] at hq₀_gt; simp at hq₀_gt
          have hprev : (q₀ - 1) * N i / M ≤ r := not_lt.mp (Nat.find_min hex' (by omega))
          refine ⟨⟨q₀ - 1, by omega⟩, hprev, ?_⟩
          have : q₀ - 1 + 1 = q₀ := Nat.sub_add_cancel hq₀_pos
          rw [this]; exact hq₀_gt.le
        rcases hex_j with ⟨j, hj_lo, hj_hi⟩
        set a₀ : ℕ := j.1 * N i / M
        set r' : ℕ := r - a₀
        have hr'_le : r' ≤ blkLen j := by dsimp only [r', blkLen, a₀]; omega
        have hosc : |∑ s : Fin (blkLen j), if s.1 < r' then W (((a₀ + s.1 : ℕ) : ℤ)) ω else 0| ≤ (δ / 2) * x i := by
          by_contra hgt; push Not at hgt
          exact hnot.2 j ⟨r', hr'_le, hgt⟩
        have hsum_split : ∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω =
            (∑ a ∈ Finset.range a₀, netInc k A B (a : ℤ) ω) +
            (∑ s : Fin (blkLen j), if s.1 < r' then W (((a₀ + s.1 : ℕ) : ℤ)) ω else 0) +
            (r' : ℝ) * mY := by
          rw [← Finset.sum_range_add_sum_Ico _ hj_lo]
          have hIco_eq : ∑ a ∈ Finset.Ico a₀ r, netInc k A B (a : ℤ) ω =
              (∑ s : Fin (blkLen j), if s.1 < r' then W (((a₀ + s.1 : ℕ) : ℤ)) ω else 0) + (r' : ℝ) * mY := by
            rw [Fin.sum_univ_eq_sum_range (fun s => if s < r' then W (((a₀ + s : ℕ) : ℤ)) ω else 0) (blkLen j),
              ← Finset.sum_filter]
            have hf : (Finset.range (blkLen j)).filter (· < r') = Finset.range r' := by
              ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hf]
            have hW_sum : (∑ s ∈ Finset.range r', W (((a₀ + s : ℕ) : ℤ)) ω) + (r' : ℝ) * mY =
                ∑ s ∈ Finset.range r', Y (((a₀ + s : ℕ) : ℤ)) ω := by
              dsimp only [W]
              rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, sub_add_cancel]
            rw [hW_sum]
            refine Finset.sum_nbij' (fun a => a - a₀) (fun s => a₀ + s) ?_ ?_ ?_ ?_ ?_
            · intro a ha; simp only [Finset.mem_Ico] at ha; simp only [Finset.mem_range]; omega
            · intro s hs; simp only [Finset.mem_range] at hs; simp only [Finset.mem_Ico]; omega
            · intro a ha; simp only [Finset.mem_Ico] at ha; omega
            · intro s _; omega
            · intro a ha
              simp only [Finset.mem_Ico] at ha
              have haN : a < N i := lt_of_lt_of_le ha.2 hrN
              have heq_idx : a₀ + (a - a₀) = a := by omega
              rw [heq_idx]
              dsimp only [Y]; rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B (a : ℤ) ω| ≤ x i} from hno_tr a haN)]
          rw [hIco_eq]; ring
        have hSa₀_le : ∑ a ∈ Finset.range a₀, netInc k A B (a : ℤ) ω ≤
            dyadicPrefixMax k m (N i) (x i) A B ω * x i :=
          sum_range_block_le_dyadicPrefixMax hx_pos j.2.le ω
        have hr'_le_N : (r' : ℝ) ≤ (N i : ℝ) := by
          have : r' ≤ N i := (Nat.sub_le r a₀).trans hrN
          exact_mod_cast this
        have hdrift_r' : (r' : ℝ) * mY ≤ (δ / 2) * x i := by
          calc (r' : ℝ) * mY ≤ (r' : ℝ) * |mY| := mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
            _ ≤ (N i : ℝ) * (C_ex * x i * tail μ (B 0) (x i)) :=
                mul_le_mul hr'_le_N hmY_abs (abs_nonneg _) (Nat.cast_nonneg _)
            _ ≤ (δ / 2) * x i := hdr
        have hosc_hi := (abs_le.mp hosc).2
        linarith
    have hω' : δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω := hω
    linarith
  -- Bound μ.real E_tr ≤ ε / 4
  have hE_tr_bd : μ.real E_tr ≤ ε / 4 := by
    have h1 : μ E_tr ≤ ∑ a : Fin (N i), μ {ω | x i < |netInc k A B (a.1 : ℤ) ω|} :=
      measure_iUnion_fintype_le _ _
    have h2 : ∀ a : Fin (N i), μ {ω | x i < |netInc k A B (a.1 : ℤ) ω|} =
        ENNReal.ofReal (μ.real {ω | x i < |netInc k A B 0 ω|}) := fun a => by
      have hsame := ((hX_id (a.1 : ℤ)).comp continuous_abs.measurable).measure_mem_eq
        (s := Set.Ioi (x i)) measurableSet_Ioi
      change μ ((abs ∘ netInc k A B (a.1 : ℤ)) ⁻¹' Set.Ioi (x i)) = _
      rw [hsame, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal measureReal_nonneg] at hto
    exact hto.trans htr
  -- Bound 2nd and 4th moments of W_0
  have hY_meas : ∀ a : ℤ, Measurable (Y a) := fun a =>
    (hX_meas a).indicator (measurableSet_le (continuous_abs.measurable.comp (hX_meas a)) measurable_const)
  have hY_bd : ∀ a : ℤ, ∀ ω, |Y a ω| ≤ x i := fun a ω => by
    dsimp only [Y]; by_cases h : |netInc k A B a ω| ≤ x i
    · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B a ω| ≤ x i} from h)]; exact h
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B a ω| ≤ x i} from h), abs_zero]; exact hx_pos.le
  have hY_id : ∀ a : ℤ, IdentDistrib (Y a) (Y 0) μ μ := fun a =>
    (hX_id a).comp (measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const))
  have hW0_sq : ∫ ω, (W 0 ω) ^ (2 : ℕ) ∂μ ≤ V μ (A 0) (B 0) (k : ℝ) (x i) := by
    have hY0_int : Integrable (Y 0) μ := Integrable.of_bound (hY_meas 0).aestronglyMeasurable (x i)
      (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd 0 ω)
    have hY02_int : Integrable (fun ω => (Y 0 ω) ^ (2 : ℕ)) μ :=
      Integrable.of_bound ((hY_meas 0).pow_const 2).aestronglyMeasurable ((x i) ^ 2)
        (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd 0 ω) 2)
    have hpt : (fun ω => (W 0 ω) ^ (2 : ℕ)) = fun ω => ((Y 0 ω) ^ (2 : ℕ) - 2 * mY * Y 0 ω) + mY ^ (2 : ℕ) := by
      ext ω; dsimp only [W]; ring
    have h1 := integral_add (hY02_int.sub (hY0_int.const_mul (2 * mY))) (integrable_const (mY ^ (2 : ℕ)))
    have h2 := integral_sub hY02_int (hY0_int.const_mul (2 * mY))
    dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
    rw [hpt, h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul]
    have hVeq : ∫ ω, (Y 0 ω) ^ (2 : ℕ) ∂μ = V μ (A 0) (B 0) (k : ℝ) (x i) := by
      unfold V; congr 1; ext ω; dsimp only [Y, netInc]
      by_cases h : |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h),
          Set.indicator_of_mem (show ω ∈ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h)]; rfl
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h),
          Set.indicator_of_notMem (show ω ∉ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h)]; ring
    rw [hVeq]; nlinarith [sq_nonneg mY]
  have hW0_fourth : ∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ ≤
      8 * (η ^ 2 * (x i) ^ 2 * V μ (A 0) (B 0) (k : ℝ) (x i)) +
      16 * (x i) ^ 4 * tail μ (B 0) (η * x i) +
      8 * (C_ex * x i * tail μ (B 0) (x i)) ^ (4 : ℕ) := by
    have hW4_int : Integrable (fun ω => (W 0 ω) ^ (4 : ℕ)) μ :=
      Integrable.of_bound (((hY_meas 0).sub measurable_const).pow_const 4).aestronglyMeasurable ((x i + |mY|) ^ 4)
        (ae_of_all _ fun ω => by
          rw [Real.norm_of_nonneg (by positivity),
            show (W 0 ω) ^ (4 : ℕ) = |W 0 ω| ^ (4 : ℕ) by rw [show (W 0 ω) ^ 4 = ((W 0 ω) ^ 2) ^ 2 by ring, ← sq_abs (W 0 ω)]; ring]
          exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hY_bd 0 ω) le_rfl)) 4)
    have hY2_int : Integrable (fun ω => (Y 0 ω) ^ (2 : ℕ)) μ :=
      Integrable.of_bound ((hY_meas 0).pow_const 2).aestronglyMeasurable ((x i) ^ 2)
        (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd 0 ω) 2)
    have hbig_m : MeasurableSet {ω | η * x i < |netInc k A B 0 ω|} :=
      measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX_meas 0))
    have hind_int : Integrable (Set.indicator {ω | η * x i < |netInc k A B 0 ω|} (fun _ => (x i) ^ (4 : ℕ))) μ :=
      (integrable_const _).indicator hbig_m
    have hpt : ∀ ω, (W 0 ω) ^ (4 : ℕ) ≤
        8 * ((η * x i) ^ (2 : ℕ) * (Y 0 ω) ^ (2 : ℕ) +
          Set.indicator {ω | η * x i < |netInc k A B 0 ω|} (fun _ => (x i) ^ (4 : ℕ)) ω) +
        8 * mY ^ (4 : ℕ) := fun ω => by
      have h1 : (Y 0 ω - mY) ^ (4 : ℕ) ≤ 8 * (Y 0 ω) ^ (4 : ℕ) + 8 * mY ^ (4 : ℕ) := by
        have hsq : 0 ≤ (Y 0 ω + mY) ^ 2 := sq_nonneg _
        have hsq2 : 0 ≤ ((Y 0 ω) ^ 2 - mY ^ 2) ^ 2 := sq_nonneg _
        have hsq3 : (Y 0 ω - mY) ^ 2 ≤ 2 * (Y 0 ω) ^ 2 + 2 * mY ^ 2 := by nlinarith [sq_nonneg (Y 0 ω + mY)]
        have h4a : (Y 0 ω - mY) ^ 4 = ((Y 0 ω - mY) ^ 2) ^ 2 := by ring
        have h4b : (2 * (Y 0 ω) ^ 2 + 2 * mY ^ 2) ^ 2 ≤ 8 * (Y 0 ω) ^ 4 + 8 * mY ^ 4 := by nlinarith [hsq2]
        rw [h4a]
        exact (pow_le_pow_left₀ (sq_nonneg _) hsq3 2).trans h4b
      have hY4 : (Y 0 ω) ^ (4 : ℕ) ≤ (η * x i) ^ (2 : ℕ) * (Y 0 ω) ^ (2 : ℕ) +
          Set.indicator {ω | η * x i < |netInc k A B 0 ω|} (fun _ => (x i) ^ (4 : ℕ)) ω := by
        by_cases h : η * x i < |netInc k A B 0 ω|
        · rw [Set.indicator_of_mem (show ω ∈ {ω | η * x i < |netInc k A B 0 ω|} from h)]
          have hle : (Y 0 ω) ^ (4 : ℕ) ≤ (x i) ^ (4 : ℕ) := by
            rw [show (Y 0 ω) ^ (4 : ℕ) = |Y 0 ω| ^ (4 : ℕ) by rw [show (Y 0 ω) ^ 4 = ((Y 0 ω) ^ 2) ^ 2 by ring, ← sq_abs (Y 0 ω)]; ring]
            exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd 0 ω) 4
          linarith [mul_nonneg (sq_nonneg (η * x i)) (sq_nonneg (Y 0 ω))]
        · rw [Set.indicator_of_notMem (show ω ∉ {ω | η * x i < |netInc k A B 0 ω|} from h), add_zero]
          have hle : |Y 0 ω| ≤ η * x i := by
            dsimp only [Y]; by_cases h1' : |netInc k A B 0 ω| ≤ x i
            · rw [Set.indicator_of_mem (show ω ∈ {ω | |netInc k A B 0 ω| ≤ x i} from h1')]; exact not_lt.mp h
            · rw [Set.indicator_of_notMem (show ω ∉ {ω | |netInc k A B 0 ω| ≤ x i} from h1'), abs_zero]; positivity
          have hsq : (Y 0 ω) ^ (2 : ℕ) ≤ (η * x i) ^ (2 : ℕ) := by
            rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hle 2
          calc (Y 0 ω) ^ (4 : ℕ) = (Y 0 ω) ^ (2 : ℕ) * (Y 0 ω) ^ (2 : ℕ) := by ring
            _ ≤ (η * x i) ^ (2 : ℕ) * (Y 0 ω) ^ (2 : ℕ) := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      dsimp only [W]; linarith
    have hrhs_int : Integrable (fun ω =>
        8 * ((η * x i) ^ (2 : ℕ) * (Y 0 ω) ^ (2 : ℕ) +
          Set.indicator {ω | η * x i < |netInc k A B 0 ω|} (fun _ => (x i) ^ (4 : ℕ)) ω) +
        8 * mY ^ (4 : ℕ)) μ :=
      (((hY2_int.const_mul _).add hind_int).const_mul 8).add (integrable_const _)
    have hint_mono := integral_mono hW4_int hrhs_int hpt
    have h1 := integral_add (((hY2_int.const_mul ((η * x i) ^ (2 : ℕ))).add hind_int).const_mul 8) (integrable_const (8 * mY ^ (4 : ℕ)))
    have h2 := integral_add (hY2_int.const_mul ((η * x i) ^ (2 : ℕ))) hind_int
    dsimp only [Pi.add_apply] at h1 h2
    rw [h1, integral_const_mul, h2, integral_const_mul, integral_indicator_const _ hbig_m,
      integral_const, probReal_univ, one_smul, smul_eq_mul] at hint_mono
    have hVeq : ∫ ω, (Y 0 ω) ^ (2 : ℕ) ∂μ = V μ (A 0) (B 0) (k : ℝ) (x i) := by
      unfold V; congr 1; ext ω; dsimp only [Y, netInc]
      by_cases h : |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i
      · rw [Set.indicator_of_mem (show ω ∈ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h),
          Set.indicator_of_mem (show ω ∈ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h)]; rfl
      · rw [Set.indicator_of_notMem (show ω ∉ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h),
          Set.indicator_of_notMem (show ω ∉ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h)]; ring
    rw [hVeq] at hint_mono
    have hm4 : mY ^ (4 : ℕ) ≤ (C_ex * x i * tail μ (B 0) (x i)) ^ (4 : ℕ) := by
      have : mY ^ (4 : ℕ) = |mY| ^ (4 : ℕ) := by rw [show mY ^ 4 = (mY ^ 2) ^ 2 by ring, ← sq_abs mY]; ring
      rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) hmY_abs 4
    have hnt_mul : μ.real {ω | η * x i < |netInc k A B 0 ω|} * (x i) ^ (4 : ℕ) ≤
        2 * tail μ (B 0) (η * x i) * (x i) ^ (4 : ℕ) :=
      mul_le_mul_of_nonneg_right hntη (by positivity)
    linarith
  -- Bound each block via Etemadi + Markov 4th moment + integral_pow_four_sum_indep_mean_zero
  have hE_blk_bd : ∀ j : Fin M,
      μ.real (E_blk j) ≤
        3 * 1296 / (δ * x i) ^ (4 : ℕ) *
          ((blkLen j : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) +
           3 * ((blkLen j : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ)) := by
    intro j
    set a₀ : ℕ := j.1 * N i / M
    set L : ℕ := blkLen j
    let Wj : Fin L → Ω → ℝ := fun s ω => W (((a₀ + s.1 : ℕ) : ℤ)) ω
    have hWj_meas : ∀ s : Fin L, Measurable (Wj s) := fun s => (hY_meas _).sub measurable_const
    have hWj_ind : iIndepFun Wj μ := by
      have hpairs := queueInput_iIndepFun_pairs hQ (idx := fun s : Fin L => ((a₀ + s.1 : ℕ) : ℤ))
        (fun a b h => Fin.ext (by dsimp only at h; omega))
      let gW : ℝ × ℝ → ℝ := fun ab =>
        Set.indicator {z : ℝ | |z| ≤ x i} id (ab.2 - (k : ℝ) * ab.1) - mY
      have hgW_m : Measurable gW :=
        ((measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)).comp
          (measurable_snd.sub (measurable_const.mul measurable_fst))).sub measurable_const
      have hcomp := hpairs.comp (fun _ => gW) (fun _ => hgW_m)
      refine hcomp.congr fun s => ae_of_all _ fun ω => ?_
      dsimp only [Function.comp_def, gW, Wj, W, Y, netInc]
      by_cases h : |B (((a₀ + s.1 : ℕ) : ℤ)) ω - (k : ℝ) * A (((a₀ + s.1 : ℕ) : ℤ)) ω| ≤ x i
      · rw [Set.indicator_of_mem (show (B (((a₀ + s.1 : ℕ) : ℤ)) ω - (k : ℝ) * A (((a₀ + s.1 : ℕ) : ℤ)) ω) ∈ {z : ℝ | |z| ≤ x i} from h),
          Set.indicator_of_mem (show ω ∈ {ω | |B (((a₀ + s.1 : ℕ) : ℤ)) ω - (k : ℝ) * A (((a₀ + s.1 : ℕ) : ℤ)) ω| ≤ x i} from h)]; rfl
      · rw [Set.indicator_of_notMem (show (B (((a₀ + s.1 : ℕ) : ℤ)) ω - (k : ℝ) * A (((a₀ + s.1 : ℕ) : ℤ)) ω) ∉ {z : ℝ | |z| ≤ x i} from h),
          Set.indicator_of_notMem (show ω ∉ {ω | |B (((a₀ + s.1 : ℕ) : ℤ)) ω - (k : ℝ) * A (((a₀ + s.1 : ℕ) : ℤ)) ω| ≤ x i} from h)]
    have het := etemadi_maximal_ineq hWj_ind hWj_meas (by positivity : 0 < (δ / 6) * x i)
    dsimp only at het
    have h3eq : 3 * (δ / 6 * x i) = (δ / 2) * x i := by ring
    rw [h3eq] at het
    refine het.trans ?_
    have hsup_le : Finset.sup' (Finset.range (L + 1)) (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero L))
        (fun r => μ.real {ω | δ / 6 * x i < |∑ s : Fin L, if s.1 < r then Wj s ω else 0|}) ≤
        1296 / (δ * x i) ^ (4 : ℕ) *
          ((L : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) + 3 * ((L : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ)) := by
      refine Finset.sup'_le _ _ fun r hr => ?_
      have hrL : r ≤ L := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
      -- Markov 4th moment on S_r
      let emb_r : Fin r → Fin L := fun s => ⟨s.1, lt_of_lt_of_le s.2 hrL⟩
      let Wr : Fin r → Ω → ℝ := Wj ∘ emb_r
      have hSr_eq : ∀ ω, (∑ s : Fin L, if s.1 < r then Wj s ω else 0) = ∑ s : Fin r, Wr s ω := fun ω => by
        dsimp only [Wr, Function.comp_def, emb_r, Wj]
        rw [Fin.sum_univ_eq_sum_range (fun s => if s < r then W (((a₀ + s : ℕ) : ℤ)) ω else 0) L,
            Fin.sum_univ_eq_sum_range (fun s => W (((a₀ + s : ℕ) : ℤ)) ω) r, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
      have hWr_ind : iIndepFun Wr μ := hWj_ind.precomp (g := emb_r) (fun a b h => Fin.ext (congrArg (Fin.val : Fin L → ℕ) h))
      have hWr_meas : ∀ s : Fin r, Measurable (Wr s) := fun s => hWj_meas (emb_r s)
      have hWr_bd : ∀ s : Fin r, ∀ ω, |Wr s ω| ≤ x i + |mY| := fun s ω =>
        (abs_sub _ _).trans (add_le_add (hY_bd _ ω) le_rfl)
      have hWr_id : ∀ s : Fin r, IdentDistrib (Wr s) (W 0) μ μ := fun s =>
        (hY_id _).comp (measurable_id.sub measurable_const)
      have hWr_mean : ∀ s : Fin r, ∫ ω, Wr s ω ∂μ = 0 := fun s => by
        have hYs_int : Integrable (Y (((a₀ + s.1 : ℕ) : ℤ))) μ :=
          Integrable.of_bound (hY_meas _).aestronglyMeasurable (x i)
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
        dsimp only [Wr, Function.comp_def, emb_r, Wj, W]
        rw [integral_sub hYs_int (integrable_const mY), integral_const, probReal_univ, one_smul,
          (hY_id _).integral_eq, sub_self]
      have h4th := integral_pow_four_sum_indep_mean_zero (by positivity : 0 ≤ x i + |mY|)
        hWr_ind hWr_meas hWr_bd hWr_mean
      have hmarkov : μ.real {ω | δ / 6 * x i < |∑ s : Fin r, Wr s ω|} ≤
          (∫ ω, (∑ s : Fin r, Wr s ω) ^ (4 : ℕ) ∂μ) / (δ / 6 * x i) ^ (4 : ℕ) := by
        have hS_int4 : Integrable (fun ω => (∑ s : Fin r, Wr s ω) ^ (4 : ℕ)) μ :=
          Integrable.of_bound
            ((Finset.measurable_sum Finset.univ fun s _ => hWr_meas s).pow_const 4).aestronglyMeasurable
            (((r : ℝ) * (x i + |mY|)) ^ 4)
            (ae_of_all _ fun ω => by
              rw [Real.norm_of_nonneg (by positivity),
                show (∑ s : Fin r, Wr s ω) ^ (4 : ℕ) = |∑ s : Fin r, Wr s ω| ^ (4 : ℕ) by
                  rw [show (∑ s : Fin r, Wr s ω) ^ 4 = ((∑ s : Fin r, Wr s ω) ^ 2) ^ 2 by ring,
                    ← sq_abs (∑ s : Fin r, Wr s ω)]; ring]
              refine pow_le_pow_left₀ (abs_nonneg _) ?_ 4
              calc |∑ s : Fin r, Wr s ω| ≤ ∑ s : Fin r, |Wr s ω| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _s : Fin r, (x i + |mY|) := Finset.sum_le_sum fun s _ => hWr_bd s ω
                _ = (r : ℝ) * (x i + |mY|) := by simp; ring)
        have hset_m : MeasurableSet {ω | δ / 6 * x i < |∑ s : Fin r, Wr s ω|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp
            (Finset.measurable_sum Finset.univ fun s _ => hWr_meas s))
        have hlb : (δ / 6 * x i) ^ (4 : ℕ) * μ.real {ω | δ / 6 * x i < |∑ s : Fin r, Wr s ω|} ≤
            ∫ ω, (∑ s : Fin r, Wr s ω) ^ (4 : ℕ) ∂μ := by
          calc (δ / 6 * x i) ^ (4 : ℕ) * μ.real {ω | δ / 6 * x i < |∑ s : Fin r, Wr s ω|}
              = ∫ _ in {ω | δ / 6 * x i < |∑ s : Fin r, Wr s ω|}, (δ / 6 * x i) ^ (4 : ℕ) ∂μ := by
                rw [setIntegral_const, smul_eq_mul, mul_comm]
            _ ≤ ∫ ω in {ω | δ / 6 * x i < |∑ s : Fin r, Wr s ω|}, (∑ s : Fin r, Wr s ω) ^ (4 : ℕ) ∂μ := by
                refine setIntegral_mono_on (integrableOn_const (by simp)) hS_int4.integrableOn hset_m fun ω hω => ?_
                have h4abs : (∑ s : Fin r, Wr s ω) ^ (4 : ℕ) = |∑ s : Fin r, Wr s ω| ^ (4 : ℕ) := by
                  rw [show (∑ s : Fin r, Wr s ω) ^ 4 = ((∑ s : Fin r, Wr s ω) ^ 2) ^ 2 by ring,
                    ← sq_abs (∑ s : Fin r, Wr s ω)]; ring
                rw [h4abs]
                exact pow_le_pow_left₀ (by positivity) hω.le 4
            _ ≤ ∫ ω, (∑ s : Fin r, Wr s ω) ^ (4 : ℕ) ∂μ :=
                setIntegral_le_integral hS_int4 (ae_of_all _ fun _ => by positivity)
        rwa [le_div_iff₀ (by positivity), mul_comm]
      simp_rw [hSr_eq]
      refine hmarkov.trans ?_
      have hsum4 : ∑ s : Fin r, ∫ ω, (Wr s ω) ^ (4 : ℕ) ∂μ ≤ (L : ℝ) * ∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ := by
        have heq : ∀ s : Fin r, ∫ ω, (Wr s ω) ^ (4 : ℕ) ∂μ = ∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ := fun s => by
          simpa [Function.comp_def] using ((hWr_id s).comp (measurable_id.pow_const 4)).integral_eq
        simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hrL) (integral_nonneg fun _ => by positivity)
      have hsum2 : ∑ s : Fin r, ∫ ω, (Wr s ω) ^ (2 : ℕ) ∂μ ≤ (L : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i) := by
        have heq : ∀ s : Fin r, ∫ ω, (Wr s ω) ^ (2 : ℕ) ∂μ = ∫ ω, (W 0 ω) ^ (2 : ℕ) ∂μ := fun s => by
          simpa [Function.comp_def] using ((hWr_id s).comp (measurable_id.pow_const 2)).integral_eq
        simp_rw [heq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_le_mul (by exact_mod_cast hrL) hW0_sq (integral_nonneg fun _ => sq_nonneg _) (Nat.cast_nonneg _)
      have hnum_le : ∫ ω, (∑ s : Fin r, Wr s ω) ^ (4 : ℕ) ∂μ ≤
          (L : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) + 3 * ((L : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ) :=
        h4th.trans (add_le_add hsum4 (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) hsum2 2)
          (by norm_num)))
      calc (∫ ω, (∑ s : Fin r, Wr s ω) ^ (4 : ℕ) ∂μ) / (δ / 6 * x i) ^ (4 : ℕ)
          ≤ ((L : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) + 3 * ((L : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ)) /
              (δ / 6 * x i) ^ (4 : ℕ) := div_le_div_of_nonneg_right hnum_le (by positivity)
        _ = 1296 / (δ * x i) ^ (4 : ℕ) *
              ((L : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) + 3 * ((L : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ)) := by
            field_simp; ring
    have hmul := mul_le_mul_of_nonneg_left hsup_le (by norm_num : (0 : ℝ) ≤ 3)
    exact hmul.trans_eq (by ring)
  -- Sum E_blk over j : Fin M
  have hsum_blkLen : ∑ j : Fin M, (blkLen j : ℝ) = (N i : ℝ) := by
    have hnat : ∑ j : Fin M, blkLen j = N i := by
      rw [Fin.sum_univ_eq_sum_range (fun j => (j + 1) * N i / M - j * N i / M) M]
      have haux : ∀ q : ℕ, ∑ j ∈ Finset.range q, ((j + 1) * N i / M - j * N i / M) = q * N i / M := fun q => by
        induction q with
        | zero => simp
        | succ s ih =>
          rw [Finset.sum_range_succ, ih]
          have hle : s * N i / M ≤ (s + 1) * N i / M := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ s))
          omega
      simpa [Nat.mul_div_right _ hM_pos] using haux M
    exact_mod_cast hnat
  have hblkLen_le : ∀ j : Fin M, (blkLen j : ℝ) ≤ (N i : ℝ) / (M : ℝ) + 2 := fun j => by
    dsimp only [blkLen]
    have ha_le : j.1 * N i / M ≤ (j.1 + 1) * N i / M :=
      Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j.1))
    rw [Nat.cast_sub ha_le]
    have h1 : (((j.1 + 1) * N i / M : ℕ) : ℝ) ≤ (((j.1 + 1) * N i : ℕ) : ℝ) / (M : ℝ) := by
      rw [le_div_iff₀ hM_real_pos]; exact_mod_cast Nat.div_mul_le_self _ _
    have h2 : ((j.1 * N i : ℕ) : ℝ) / (M : ℝ) - 1 ≤ ((j.1 * N i / M : ℕ) : ℝ) := by
      have hmod := Nat.div_add_mod (j.1 * N i) M
      have hlt : (((j.1 * N i) % M : ℕ) : ℝ) < (M : ℝ) := by exact_mod_cast Nat.mod_lt _ hM_pos
      have hcast2 : (M : ℝ) * ((j.1 * N i / M : ℕ) : ℝ) + (((j.1 * N i) % M : ℕ) : ℝ) = ((j.1 * N i : ℕ) : ℝ) := by
        exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ hM_real_pos]; linarith
    have hnum : (((j.1 + 1) * N i : ℕ) : ℝ) / (M : ℝ) - ((j.1 * N i : ℕ) : ℝ) / (M : ℝ) = (N i : ℝ) / (M : ℝ) := by
      push_cast; ring
    linarith
  have hE_blk_union : μ.real (⋃ j : Fin M, E_blk j) ≤ ε / 2 := by
    have h1 : μ (⋃ j : Fin M, E_blk j) ≤ ∑ j : Fin M, μ (E_blk j) := measure_iUnion_fintype_le _ _
    have hto := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _) h1
    rw [ENNReal.toReal_sum (fun _ _ => measure_ne_top μ _)] at hto
    have hsum_le : ∑ j : Fin M, μ.real (E_blk j) ≤
        3 * 1296 / (δ * x i) ^ (4 : ℕ) *
          ((N i : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) +
           (M : ℝ) * (3 * (((N i : ℝ) / (M : ℝ) + 2) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ))) := by
      calc ∑ j : Fin M, μ.real (E_blk j)
          ≤ ∑ j : Fin M, (3 * 1296 / (δ * x i) ^ (4 : ℕ) *
              ((blkLen j : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) +
               3 * ((blkLen j : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ))) :=
            Finset.sum_le_sum fun j _ => hE_blk_bd j
        _ ≤ ∑ j : Fin M, (3 * 1296 / (δ * x i) ^ (4 : ℕ) *
              ((blkLen j : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) +
               3 * (((N i : ℝ) / (M : ℝ) + 2) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ))) := by
            refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (add_le_add le_rfl
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                (mul_le_mul_of_nonneg_right (hblkLen_le j) hVi.le) 2) (by norm_num))) (by positivity)
        _ = 3 * 1296 / (δ * x i) ^ (4 : ℕ) *
              ((∑ j : Fin M, (blkLen j : ℝ)) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ) +
               (M : ℝ) * (3 * (((N i : ℝ) / (M : ℝ) + 2) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ))) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ = _ := by rw [hsum_blkLen]
    refine hto.trans (hsum_le.trans ?_)
    have hterm1 : 3 * 1296 / (δ * x i) ^ (4 : ℕ) * ((N i : ℝ) * (∫ ω, (W 0 ω) ^ (4 : ℕ) ∂μ)) ≤ ε / 4 := by
      have hstep1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW0_fourth (Nat.cast_nonneg (α := ℝ) (N i)))
        (by positivity : 0 ≤ 3 * 1296 / (δ * x i) ^ (4 : ℕ))
      have hNV_le : (N i : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i) / (x i) ^ (2 : ℕ) ≤ 2 * t := by
        rw [hT_eq_ev i] at hNi
        have := mul_le_mul_of_nonneg_right hNi hVi.le
        rw [mul_div_assoc', div_mul_cancel₀ _ hVi.ne'] at this
        exact (div_le_iff₀ (pow_pos hx_pos 2)).mpr (by linarith)
      have hrew : 3 * 1296 / (δ * x i) ^ (4 : ℕ) * ((N i : ℝ) *
          (8 * (η ^ 2 * (x i) ^ 2 * V μ (A 0) (B 0) (k : ℝ) (x i)) +
           16 * (x i) ^ 4 * tail μ (B 0) (η * x i) +
           8 * (C_ex * x i * tail μ (B 0) (x i)) ^ (4 : ℕ))) =
          3 * 1296 * ((N i : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i) / (x i) ^ (2 : ℕ)) * (8 * η ^ 2) / δ ^ 4 +
          3 * 1296 * ((N i : ℝ) * (16 * tail μ (B 0) (η * x i) + 8 * (C_ex * tail μ (B 0) (x i)) ^ (4 : ℕ))) / δ ^ 4 := by
        field_simp; ring
      rw [hrew] at hstep1
      have hp1 : 3 * 1296 * ((N i : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i) / (x i) ^ (2 : ℕ)) * (8 * η ^ 2) / δ ^ 4 ≤
          3 * 1296 * (2 * t) * (8 * η ^ 2) / δ ^ 4 := by gcongr
      linarith
    have hterm2 : 3 * 1296 / (δ * x i) ^ (4 : ℕ) *
        ((M : ℝ) * (3 * (((N i : ℝ) / (M : ℝ) + 2) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ))) ≤ ε / 4 := by
      have hrew : 3 * 1296 / (δ * x i) ^ (4 : ℕ) *
          ((M : ℝ) * (3 * (((N i : ℝ) / (M : ℝ) + 2) * V μ (A 0) (B 0) (k : ℝ) (x i)) ^ (2 : ℕ))) =
          3 * 1296 * 3 * (M : ℝ) * (((N i : ℝ) / (M : ℝ) + 2) / critTime μ A B α k (x i)) ^ (2 : ℕ) / δ ^ 4 := by
        rw [hT_eq_ev i]; field_simp
      rw [hrew]
      calc 3 * 1296 * 3 * (M : ℝ) * (((N i : ℝ) / (M : ℝ) + 2) / critTime μ A B α k (x i)) ^ (2 : ℕ) / δ ^ 4
          ≤ 3 * 1296 * 3 * (M : ℝ) * (3 * t / (M : ℝ)) ^ (2 : ℕ) / δ ^ 4 := by
            have hnn : 0 ≤ ((N i : ℝ) / (M : ℝ) + 2) / critTime μ A B α k (x i) := by
              rw [hT_eq_ev i]; positivity
            gcongr
        _ = K_g / (M : ℝ) := by dsimp only [K_g]; field_simp
        _ ≤ ε / 4 := hKg_bd.le
    rw [mul_add]; linarith
  have htot : μ.real {ω | δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω} ≤
      μ.real E_tr + μ.real (⋃ j : Fin M, E_blk j) := by
    rw [measureReal_def, measureReal_def, measureReal_def,
      ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
      ((measure_mono hsub).trans (measure_union_le _ _))
  linarith

/-- Within-block oscillation upper bound for all `α > 1`:
  for every `δ > 0` and `ε > 0`, choosing `m` large makes
  `P(maxPrefix / x - dyadicPrefixMax m > δ) ≤ ε` eventually along `N / T(x) → t`. -/
theorem within_block_osc_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α t δ ε : ℝ}
    (hk : 0 < k) (hα : 1 < α) (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    {x : ℕ → ℝ} {N : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hN : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 t)) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ i in atTop,
      μ.real {ω | δ < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m (N i) (x i) A B ω} ≤ ε := by
  by_cases hα2 : α < 2
  · exact within_block_osc_small_stable hk hα hα2 ht hδ hε hQ hF hlight hx hN
  · exact within_block_osc_small_gaussian hk hα (not_lt.mp hα2) ht hδ hε hQ hF hlight hx hN

/-- Weak limit sandwich for `maxSuffix k (N i) / x i ⇒ t^{1/d} * supOnUnit` for all `α > 1`. -/
theorem maxSuffix_weak_limit_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α t a : ℝ} {ν : Measure Path}
    (hk : 0 < k) (hα : 1 < α) (ht : 0 < t)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (hCrit : CriticalLaw α ν)
    {x : ℕ → ℝ} {N : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hN : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 t))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ i in atTop,
      ν.real {f | a + ε < t ^ (1 / min α 2) * supOnUnit f} - ε ≤
        μ.real {ω | a * x i < maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)}) ∧
    (∀ᶠ i in atTop,
      μ.real {ω | a * x i < maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)} ≤
        ν.real {f | a - ε < t ^ (1 / min α 2) * supOnUnit f} + ε) := by
  letI : IsProbabilityMeasure ν := hCrit.1
  -- Time reversal reduces maxSuffix to maxPrefix
  have hrev_eq : ∀ i,
      μ.real {ω | a * x i < maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)} =
        μ.real {ω | a * x i < maxPrefix k (N i) A B ω} := fun i => by
    rw [measureReal_def, measureReal_def]
    exact congrArg ENNReal.toReal
      ((maxSuffix_identDistrib_maxPrefix (N := N i) hQ).measure_mem_eq (s := Set.Ioi (a * x i)) measurableSet_Ioi)
  simp_rw [hrev_eq]
  have hsup_eq_dyad : ∀ᵐ f ∂ν, supOnUnit f = ⨆ m : ℕ, dyadicMax m f := by
    by_cases hα2 : α < 2
    · exact supOnUnit_eq_iSup_dyadic_ae_stable hα hα2 hCrit
    · exact supOnUnit_eq_iSup_dyadic_ae_gaussian (not_lt.mp hα2) hCrit
  have hc_pos : 0 < t ^ (1 / min α 2) := Real.rpow_pos_of_pos ht _
  constructor
  · -- LOWER BOUND: choose m large so ν {a + ε < c * dyadicMax m} ≥ ν {a + ε < c * supOnUnit} - ε / 2
    let E_dy : ℕ → Set Path := fun m => {f | a + ε < t ^ (1 / min α 2) * dyadicMax m f}
    have hE_mono : Monotone E_dy := fun m₁ m₂ hm f hf =>
      lt_of_lt_of_le hf (mul_le_mul_of_nonneg_left (dyadicMax_mono f hm) hc_pos.le)
    have hE_meas : ∀ m, MeasurableSet (E_dy m) := fun m =>
      measurableSet_lt measurable_const (measurable_const.mul (dyadicMax_measurable m))
    have hUnion_eq : ν (⋃ m : ℕ, E_dy m) = ν {f | a + ε < t ^ (1 / min α 2) * supOnUnit f} := by
      refine measure_congr ?_
      filter_upwards [hsup_eq_dyad, hCrit.2.1] with f hf ⟨_, hbdd⟩
      change (f ∈ ⋃ m : ℕ, E_dy m) = (f ∈ {f | a + ε < t ^ (1 / min α 2) * supOnUnit f})
      rw [eq_iff_iff]
      simp only [Set.mem_iUnion, E_dy, Set.mem_setOf_eq, hf]
      have hbd_dy : BddAbove (Set.range fun m => dyadicMax m f) :=
        ⟨supOnUnit f, by rintro _ ⟨m, rfl⟩; exact dyadicMax_le_supOnUnit hbdd m⟩
      constructor
      · rintro ⟨m, hm⟩
        exact lt_of_lt_of_le hm (mul_le_mul_of_nonneg_left (le_ciSup hbd_dy m) hc_pos.le)
      · intro hlt
        have hlt' : (a + ε) / t ^ (1 / min α 2) < ⨆ m : ℕ, dyadicMax m f := (div_lt_iff₀' hc_pos).mpr hlt
        rcases exists_lt_of_lt_ciSup hlt' with ⟨m, hm⟩
        exact ⟨m, (div_lt_iff₀' hc_pos).mp hm⟩
    have hlim_dy : Tendsto (fun m => ν (E_dy m)) atTop (𝓝 (ν {f | a + ε < t ^ (1 / min α 2) * supOnUnit f})) := by
      rw [← hUnion_eq]; exact tendsto_measure_iUnion_atTop hE_mono
    have hlim_real : Tendsto (fun m => ν.real (E_dy m)) atTop
        (𝓝 (ν.real {f | a + ε < t ^ (1 / min α 2) * supOnUnit f})) :=
      (ENNReal.continuousAt_toReal (measure_ne_top ν _)).tendsto.comp hlim_dy
    rcases eventually_atTop.mp (hlim_real.eventually (lt_mem_nhds (by linarith :
      ν.real {f | a + ε < t ^ (1 / min α 2) * supOnUnit f} - ε / 2 <
        ν.real {f | a + ε < t ^ (1 / min α 2) * supOnUnit f}))) with ⟨m, hm⟩
    have hm_val := hm m le_rfl
    have hweak := dyadicPrefixMax_weak_limit (m := m) hk hα ht hQ hF hlight hCrit hx hN
    have hopen := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hweak (isOpen_Ioi (a := a + ε))
    have hm_dy : Measurable (fun f : Path => t ^ (1 / min α 2) * dyadicMax m f) :=
      measurable_const.mul (dyadicMax_measurable m)
    have hev_open : ∀ᶠ i in atTop,
        ν.real (E_dy m) - ε / 2 ≤ μ.real {ω | a + ε < dyadicPrefixMax k m (N i) (x i) A B ω} := by
      by_cases hle : ν.real (E_dy m) ≤ ε / 2
      · exact Filter.Eventually.of_forall fun i => (by linarith : ν.real (E_dy m) - ε / 2 ≤ 0).trans measureReal_nonneg
      · push Not at hle
        have hlt_liminf : ENNReal.ofReal (ν.real (E_dy m) - ε / 2) <
            liminf (fun i => (μ.map (dyadicPrefixMax k m (N i) (x i) A B)) (Set.Ioi (a + ε))) atTop :=
          lt_of_lt_of_le (by
            change ENNReal.ofReal (ν.real (E_dy m) - ε / 2) <
              (ν.map (fun f : Path => t ^ (1 / min α 2) * dyadicMax m f)) (Set.Ioi (a + ε))
            rw [Measure.map_apply hm_dy measurableSet_Ioi]
            have hpre : (fun f : Path => t ^ (1 / min α 2) * dyadicMax m f) ⁻¹' Set.Ioi (a + ε) = E_dy m := rfl
            rw [hpre, ← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def]
            exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hopen
        have hev_lt := eventually_lt_of_lt_liminf hlt_liminf
        filter_upwards [hev_lt] with i hi
        have hmeas_d : Measurable (dyadicPrefixMax k m (N i) (x i) A B) :=
          measurable_dyadicPrefixMax hQ.measurableA hQ.measurableB k m (N i) (x i)
        rw [Measure.map_apply hmeas_d measurableSet_Ioi] at hi
        have hto := ENNReal.toReal_mono (measure_ne_top μ _) hi.le
        rw [ENNReal.toReal_ofReal (by linarith)] at hto
        exact hto
    filter_upwards [hev_open, hx.eventually (eventually_gt_atTop (0 : ℝ))] with i hi hxi
    have hmono : μ.real {ω | a + ε < dyadicPrefixMax k m (N i) (x i) A B ω} ≤
        μ.real {ω | a * x i < maxPrefix k (N i) A B ω} :=
      ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => by
        have hω' : a + ε < dyadicPrefixMax k m (N i) (x i) A B ω := hω
        have h1 := dyadicPrefixMax_le_maxPrefix_div (k := k) (m := m) (N := N i) (A := A) (B := B) hxi ω
        have h2 : a < maxPrefix k (N i) A B ω / x i := by linarith
        exact (lt_div_iff₀ hxi).mp h2)
    linarith
  · -- UPPER BOUND: choose m large from within_block_osc_small + Portmanteau for closed set Ici (a - ε / 2)!
    obtain ⟨m₀, hm₀⟩ := within_block_osc_small hk hα ht (by positivity : 0 < ε / 2) (by positivity : 0 < ε / 2)
      hQ hF hlight hx hN
    have hosc := hm₀ m₀ le_rfl
    have hweak := dyadicPrefixMax_weak_limit (m := m₀) hk hα ht hQ hF hlight hCrit hx hN
    have hclosed := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hweak (isClosed_Ici (a := a - ε / 2))
    have hm_dy₀ : Measurable (fun f : Path => t ^ (1 / min α 2) * dyadicMax m₀ f) :=
      measurable_const.mul (dyadicMax_measurable m₀)
    have hdy_le_sup : (ν.map (fun f : Path => t ^ (1 / min α 2) * dyadicMax m₀ f)) (Set.Ici (a - ε / 2)) ≤
        ν {f | a - ε < t ^ (1 / min α 2) * supOnUnit f} := by
      rw [Measure.map_apply hm_dy₀ measurableSet_Ici]
      refine measure_mono_ae ?_
      filter_upwards [hCrit.2.1] with f ⟨_, hbdd⟩ hf
      have hle : dyadicMax m₀ f ≤ supOnUnit f := dyadicMax_le_supOnUnit hbdd m₀
      have h1 : a - ε / 2 ≤ t ^ (1 / min α 2) * dyadicMax m₀ f := hf
      have h2 := mul_le_mul_of_nonneg_left hle hc_pos.le
      show a - ε < t ^ (1 / min α 2) * supOnUnit f
      linarith
    have hlt_limsup : limsup (fun i => (μ.map (dyadicPrefixMax k m₀ (N i) (x i) A B)) (Set.Ici (a - ε / 2))) atTop <
        ENNReal.ofReal (ν.real {f | a - ε < t ^ (1 / min α 2) * supOnUnit f} + ε / 2) := by
      refine lt_of_le_of_lt (hclosed.trans hdy_le_sup) ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top ν _), ← measureReal_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith [measureReal_nonneg (μ := ν) (s := {f | a - ε < t ^ (1 / min α 2) * supOnUnit f})])).mpr (by linarith)
    have hev_closed := eventually_lt_of_limsup_lt hlt_limsup
    filter_upwards [hev_closed, hosc, hx.eventually (eventually_gt_atTop (0 : ℝ))] with i hcl hosc_i hxi
    have hmeas_d : Measurable (dyadicPrefixMax k m₀ (N i) (x i) A B) :=
      measurable_dyadicPrefixMax hQ.measurableA hQ.measurableB k m₀ (N i) (x i)
    rw [Measure.map_apply hmeas_d measurableSet_Ici] at hcl
    have hcl_real : μ.real {ω | a - ε / 2 ≤ dyadicPrefixMax k m₀ (N i) (x i) A B ω} ≤
        ν.real {f | a - ε < t ^ (1 / min α 2) * supOnUnit f} + ε / 2 := by
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hcl.le
      rw [ENNReal.toReal_ofReal (by linarith [measureReal_nonneg (μ := ν) (s := {f | a - ε < t ^ (1 / min α 2) * supOnUnit f})])] at hto
      exact hto
    have hcov : {ω | a * x i < maxPrefix k (N i) A B ω} ⊆
        {ω | a - ε / 2 ≤ dyadicPrefixMax k m₀ (N i) (x i) A B ω} ∪
        {ω | ε / 2 < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m₀ (N i) (x i) A B ω} := by
      intro ω hω
      by_contra hnot; simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le, not_lt] at hnot
      have h1 : a < maxPrefix k (N i) A B ω / x i := (lt_div_iff₀ hxi).mpr hω
      linarith
    have htot : μ.real {ω | a * x i < maxPrefix k (N i) A B ω} ≤
        μ.real {ω | a - ε / 2 ≤ dyadicPrefixMax k m₀ (N i) (x i) A B ω} +
        μ.real {ω | ε / 2 < maxPrefix k (N i) A B ω / x i - dyadicPrefixMax k m₀ (N i) (x i) A B ω} := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        ((measure_mono hcov).trans (measure_union_le _ _))
    linarith

end WithinBlockAndInputLimit

section FromTotalWorkToMin

/-- One step of the `k`-server queue tracking the last-assignment step index of each server. -/
def trackedStep (step : ℕ) (b a : ℝ) : List (ℝ × Option ℕ) → List (ℝ × Option ℕ)
  | [] => []
  | (x, _) :: xs =>
      (((x + b, some step) :: xs).map (fun p => (max 0 (p.1 - a), p.2))).insertionSort (fun p q => p.1 ≤ q.1)

/-- Run the tracked `k`-server queue from empty for `N` steps. -/
def trackedRun (A B : ℕ → ℝ) (k : ℕ) : ℕ → List (ℝ × Option ℕ)
  | 0 => List.replicate k (0, none)
  | n + 1 => trackedStep n (B n) (A n) (trackedRun A B k n)

lemma orderedInsert_map_fst (p : ℝ × Option ℕ) (l : List (ℝ × Option ℕ)) :
    (List.orderedInsert (fun u v : ℝ × Option ℕ => u.1 ≤ v.1) p l).map Prod.fst =
      List.orderedInsert (· ≤ ·) p.1 (l.map Prod.fst) := by
  induction l with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.orderedInsert, List.map_cons]
    by_cases h : p.1 ≤ q.1
    · simp [h]
    · simp [h, ih]

lemma insertionSort_map_fst (l : List (ℝ × Option ℕ)) :
    (l.insertionSort (fun u v : ℝ × Option ℕ => u.1 ≤ v.1)).map Prod.fst =
      (l.map Prod.fst).insertionSort (· ≤ ·) := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
    change (List.orderedInsert (fun u v : ℝ × Option ℕ => u.1 ≤ v.1) p
      (ps.insertionSort (fun u v : ℝ × Option ℕ => u.1 ≤ v.1))).map Prod.fst =
      List.orderedInsert (· ≤ ·) p.1 ((ps.map Prod.fst).insertionSort (· ≤ ·))
    rw [orderedInsert_map_fst, ih]

lemma trackedStep_map_fst (step : ℕ) (b a : ℝ) (v : List (ℝ × Option ℕ)) :
    (trackedStep step b a v).map Prod.fst = queueStep b a (v.map Prod.fst) := by
  cases v with
  | nil => rfl
  | cons p ps =>
    simp only [trackedStep, queueStep, List.map_cons, insertionSort_map_fst, List.map_map]
    rfl

lemma trackedRun_map_fst (A B : ℕ → ℝ) (k N : ℕ) :
    (trackedRun A B k N).map Prod.fst = runFrom A B (List.replicate k 0) N := by
  induction N with
  | zero => simp [trackedRun, runFrom]
  | succ m ih =>
    simp only [trackedRun, runFrom, trackedStep_map_fst, ih]

lemma trackedRun_length (A B : ℕ → ℝ) (k N : ℕ) : (trackedRun A B k N).length = k := by
  have h := congrArg List.length (trackedRun_map_fst A B k N)
  rw [List.length_map, runFrom_length, List.length_replicate] at h
  exact h

/-- All tags `some i` in `trackedRun A B k N` satisfy `i < N` and are pairwise distinct. -/
lemma trackedRun_tags_lt_and_nodup (A B : ℕ → ℝ) (k N : ℕ) :
    (∀ p ∈ trackedRun A B k N, ∀ i, p.2 = some i → i < N) ∧
    ((trackedRun A B k N).filterMap Prod.snd).Nodup := by
  induction N with
  | zero =>
    refine ⟨fun p hp i hi => ?_, ?_⟩
    · rw [trackedRun, List.mem_replicate] at hp
      rw [hp.2] at hi; cases hi
    · simp [trackedRun]
  | succ m ih =>
    rcases ih with ⟨hlt, hnodup⟩
    simp only [trackedRun]
    cases htr : trackedRun A B k m with
    | nil => simp [trackedStep]
    | cons p₀ ps =>
      rw [htr] at hlt hnodup
      have hperm : (trackedStep m (B m) (A m) (p₀ :: ps)).Perm
          (((p₀.1 + B m, some m) :: ps).map (fun p => (max 0 (p.1 - A m), p.2))) :=
        List.perm_insertionSort _ _
      refine ⟨?_, ?_⟩
      · intro q hq i hi
        have hmem := hperm.subset hq
        rcases List.mem_map.mp hmem with ⟨r, hr, rfl⟩
        rcases List.mem_cons.mp hr with rfl | hps
        · simp only at hi; cases hi; exact Nat.lt_succ_self m
        · exact Nat.lt_succ_of_lt (hlt r (List.mem_cons_of_mem p₀ hps) i hi)
      · have hfm_perm : ((trackedStep m (B m) (A m) (p₀ :: ps)).filterMap Prod.snd).Perm
            (m :: ps.filterMap Prod.snd) := by
          have h1 := hperm.filterMap Prod.snd
          have h2 : ((((p₀.1 + B m, some m) :: ps).map (fun p => (max 0 (p.1 - A m), p.2))).filterMap Prod.snd) =
              m :: ps.filterMap Prod.snd := by
            rw [List.filterMap_map]
            rfl
          rwa [h2] at h1
        rw [hfm_perm.nodup_iff, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · intro hm_mem
          rcases List.mem_filterMap.mp hm_mem with ⟨r, hr, hrm⟩
          exact lt_irrefl m (hlt r (List.mem_cons_of_mem p₀ hr) m hrm)
        · have hsub : (ps.filterMap Prod.snd).Sublist ((p₀ :: ps).filterMap Prod.snd) :=
            (List.sublist_cons_self p₀ ps).filterMap _
          exact hnodup.sublist hsub

/-- Last-assignment residual upper bounds on every positive coordinate of `trackedRun A B k N`. -/
lemma trackedRun_pos_bound (A B : ℕ → ℝ) (k : ℕ) (hA : ∀ j, 0 ≤ A j) (N : ℕ) :
    ∀ p ∈ trackedRun A B k N, 0 < p.1 →
      ∃ i < N, p.2 = some i ∧
        p.1 ≤ (runFrom A B (List.replicate k 0) i).headD 0 + B i - ∑ a ∈ Finset.Ico i N, A a ∧
        p.1 ≤ (runFrom A B (List.replicate k 0) (i + 1)).sum - ∑ a ∈ Finset.Ico (i + 1) N, A a := by
  induction N with
  | zero =>
    intro p hp hpos
    rw [trackedRun, List.mem_replicate] at hp
    rw [hp.2] at hpos; linarith
  | succ m ih =>
    intro q hq hpos
    simp only [trackedRun] at hq
    cases htr : trackedRun A B k m with
    | nil => rw [htr] at hq; simp [trackedStep] at hq
    | cons p₀ ps =>
      rw [htr] at hq
      have hperm : (trackedStep m (B m) (A m) (p₀ :: ps)).Perm
          (((p₀.1 + B m, some m) :: ps).map (fun p => (max 0 (p.1 - A m), p.2))) :=
        List.perm_insertionSort _ _
      rcases List.mem_map.mp (hperm.subset hq) with ⟨r, hr, rfl⟩
      have hpos' : 0 < r.1 - A m := by
        by_contra hle; push Not at hle
        rw [max_eq_left hle] at hpos; linarith
      have hval : max 0 (r.1 - A m) = r.1 - A m := max_eq_right hpos'.le
      rcases List.mem_cons.mp hr with rfl | hps
      · refine ⟨m, Nat.lt_succ_self m, rfl, ?_, ?_⟩
        · have hp0_eq : p₀.1 = (runFrom A B (List.replicate k 0) m).headD 0 := by
            have hf := trackedRun_map_fst A B k m
            rw [htr, List.map_cons] at hf
            rw [← hf]; rfl
          rw [hval, hp0_eq]
          simp [Nat.Ico_succ_singleton]
        · rw [Finset.Ico_self, Finset.sum_empty, sub_zero]
          have hmem_next : max 0 (p₀.1 + B m - A m) ∈ runFrom A B (List.replicate k 0) (m + 1) := by
            rw [← trackedRun_map_fst A B k (m + 1)]
            simp only [trackedRun, htr]
            exact List.mem_map_of_mem (f := Prod.fst) hq
          exact List.single_le_sum (fun u hu => queueStep_nonnegative _ _ _ hu) _ hmem_next
      · have hr_pos : 0 < r.1 := by linarith [hA m]
        have hr_mem : r ∈ trackedRun A B k m := by rw [htr]; exact List.mem_cons_of_mem p₀ hps
        rcases ih r hr_mem hr_pos with ⟨i, him, htag, hbd1, hbd2⟩
        refine ⟨i, Nat.lt_succ_of_lt him, htag, ?_, ?_⟩
        · rw [hval]
          have hsum_add : ∑ a ∈ Finset.Ico i (m + 1), A a = (∑ a ∈ Finset.Ico i m, A a) + A m := by
            rw [Finset.sum_Ico_succ_top him.le]
          linarith
        · rw [hval]
          have hsum_add : ∑ a ∈ Finset.Ico (i + 1) (m + 1), A a = (∑ a ∈ Finset.Ico (i + 1) m, A a) + A m := by
            rw [Finset.sum_Ico_succ_top him]
          linarith

/-- Deterministic comparison `|k D_N - R_N| ≤ (2 k + 1) η x` on the Subsection 2.4 good event. -/
lemma det_critical_total_to_min {k N l : ℕ} (hk : 0 < k) {K η x : ℝ}
    (_hK : 0 < K) (hη : 0 < η) (hx : 0 < x)
    (A B : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) (hB : ∀ j, 0 ≤ B j)
    (htot : ∀ j ≤ N, (runFrom A B (List.replicate k 0) j).sum ≤ K * x)
    (hgap : ∀ i, i + l ≤ N → K * x < ∑ a ∈ Finset.Ico i (i + l), A a)
    (hsep : ∀ i₁ < N, ∀ i₂ < N, i₁ ≠ i₂ → η * x < B i₁ → η * x < B i₂ → ¬ (i₁ ≤ i₂ + l ∧ i₂ ≤ i₁ + l))
    (hlast : ∀ i < N, N ≤ i + l → B i ≤ η * x)
    (hjump : ∀ i < N, η * x < B i → ∀ j ≤ N, i < j → j ≤ i + l → |suffixSum k A B i j - B i| ≤ η * x) :
    |(k : ℝ) * (runFrom A B (List.replicate k 0) N).headD 0 - maxSuffix k A B N| ≤
      (2 * (k : ℝ) + 1) * η * x := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  -- Key age & service bound for any positive coordinate at any epoch j ≤ N
  have hage_and_B : ∀ j ≤ N, ∀ p ∈ trackedRun A B k j, 0 < p.1 →
      ∃ i < j, p.2 = some i ∧ j ≤ i + l ∧
        p.1 - (runFrom A B (List.replicate k 0) j).headD 0 ≤ B i := by
    intro j hjN p hp hpos
    rcases trackedRun_pos_bound A B k hA j p hp hpos with ⟨i, hij, htag, hbd1, hbd2⟩
    have hj_le_il : j ≤ i + l := by
      by_contra hgt; push Not at hgt
      have hi1l : i + 1 + l ≤ j := by omega
      have hgap_ge : K * x < ∑ a ∈ Finset.Ico (i + 1) j, A a := by
        have h1 := hgap (i + 1) (hi1l.trans hjN)
        have hsub : Finset.Ico (i + 1) (i + 1 + l) ⊆ Finset.Ico (i + 1) j :=
          Finset.Ico_subset_Ico le_rfl hi1l
        have h2 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a _ _ => hA a
        linarith
      have hsum_le : (runFrom A B (List.replicate k 0) (i + 1)).sum ≤ K * x := htot (i + 1) (by omega)
      linarith
    have hhead_ge : (runFrom A B (List.replicate k 0) i).headD 0 - ∑ a ∈ Finset.Ico i j, A a ≤
        (runFrom A B (List.replicate k 0) j).headD 0 := by
      have hsplit : j = i + (j - i) := (Nat.add_sub_cancel' hij.le).symm
      have hadd := runFrom_add A B (List.replicate k 0) i (j - i)
      rw [← hsplit] at hadd
      have hwi_pw : (runFrom A B (List.replicate k 0) i).Pairwise (· ≤ ·) := by
        cases i with
        | zero => exact List.pairwise_replicate.mpr (Or.inr le_rfl)
        | succ r => exact queueStep_pairwise _ _ _
      have hwi_nn : ∀ u ∈ runFrom A B (List.replicate k 0) i, 0 ≤ u :=
        runFrom_nonneg_of_nonneg A B (List.replicate k 0)
          (fun u hu => by rw [List.mem_replicate] at hu; linarith [hu.2]) i
      have hge := runFrom_ge_zero_service (fun r => A (i + r)) (fun r => B (i + r))
        (runFrom A B (List.replicate k 0) i) hwi_pw hwi_nn (fun r => hA _) (fun r => hB _) (j - i)
      rw [← hadd] at hge
      have hwi_ne : runFrom A B (List.replicate k 0) i ≠ [] := by
        intro hnil; have := runFrom_length A B (List.replicate k 0) i
        rw [hnil, List.length_replicate] at this; simp at this; omega
      have hhd_ge := headD_le_of_forall₂ hge
      have hmap_hd : ((runFrom A B (List.replicate k 0) i).map
          (fun u => max 0 (u - ∑ r ∈ Finset.range (j - i), A (i + r)))).headD 0 =
          max 0 ((runFrom A B (List.replicate k 0) i).headD 0 - ∑ r ∈ Finset.range (j - i), A (i + r)) := by
        cases hwi : runFrom A B (List.replicate k 0) i with
        | nil => exact absurd hwi hwi_ne
        | cons a tl => simp
      rw [hmap_hd] at hhd_ge
      have hsum_eq : ∑ r ∈ Finset.range (j - i), A (i + r) = ∑ a ∈ Finset.Ico i j, A a := by
        refine Finset.sum_nbij' (fun r => i + r) (fun a => a - i) ?_ ?_ ?_ ?_ ?_
        · intro r hr; simp only [Finset.mem_range] at hr; simp only [Finset.mem_Ico]; omega
        · intro a ha; simp only [Finset.mem_Ico] at ha; simp only [Finset.mem_range]; omega
        · intro r _; omega
        · intro a ha; simp only [Finset.mem_Ico] at ha; omega
        · intro _ _; rfl
      rw [hsum_eq] at hhd_ge
      exact (le_max_right 0 _).trans hhd_ge
    exact ⟨i, hij, htag, hj_le_il, by linarith⟩
  -- Step 1: spread at N is at most η * x
  set wN := runFrom A B (List.replicate k 0) N
  have hwN_len : wN.length = k := by dsimp only [wN]; rw [runFrom_length, List.length_replicate]
  have hwN_ne : wN ≠ [] := by intro h; rw [h] at hwN_len; simp at hwN_len; omega
  have hwN_pw : wN.Pairwise (· ≤ ·) := by
    dsimp only [wN]; cases N with
    | zero => exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    | succ r => exact queueStep_pairwise _ _ _
  have hwN_spread : wN.getLastD 0 - wN.headD 0 ≤ η * x := by
    have hmem : wN.getLastD 0 ∈ (trackedRun A B k N).map Prod.fst := by
      rw [trackedRun_map_fst]; exact getLastD_mem_of_ne_nil hwN_ne
    rcases List.mem_map.mp hmem with ⟨p, hp, hp1⟩
    by_cases hpos : 0 < p.1
    · rcases hage_and_B N le_rfl p hp hpos with ⟨i, hiN, _, hNil, hdiff⟩
      rw [hp1] at hdiff
      exact hdiff.trans (hlast i hiN hNil)
    · have hp0 : p.1 ≤ 0 := not_lt.mp hpos
      have hhd_nn : 0 ≤ wN.headD 0 :=
        runFrom_nonneg_of_nonneg A B (List.replicate k 0)
          (fun u hu => by rw [List.mem_replicate] at hu; linarith [hu.2]) N _ (headD_mem_of_ne_nil hwN_ne)
      rw [← hp1]; linarith [mul_pos hη hx]
  have hwN_sum_lo : (k : ℝ) * wN.headD 0 ≤ wN.sum := by
    have := length_mul_headD_le_sum_sorted hwN_pw; rwa [hwN_len] at this
  have hwN_sum_hi : wN.sum ≤ (k : ℝ) * wN.getLastD 0 := by
    have := sum_le_length_mul_getLastD hwN_pw; rwa [hwN_len] at this
  have hwN_ge_R : maxSuffix k A B N ≤ wN.sum := runFrom_empty_sum_ge_maxSuffix A B k hk N
  -- Step 2: upper bound wN.sum ≤ maxSuffix + (k + 1) * η * x via exists_last_zero_conservation!
  have hwN_le_R : wN.sum ≤ maxSuffix k A B N + ((k : ℝ) + 1) * η * x := by
    rcases exists_last_zero_conservation A B (List.replicate k 0)
      (fun u hu => by rw [List.mem_replicate] at hu; linarith [hu.2]) N with ⟨j, hjN, hzero, hcons⟩
    rw [List.length_replicate] at hcons
    have hsuf_eq : (∑ i ∈ Finset.range N, B i - ∑ i ∈ Finset.range j, B i) -
        (k : ℝ) * (∑ i ∈ Finset.range N, A i - ∑ i ∈ Finset.range j, A i) = suffixSum k A B j N := by
      unfold suffixSum
      rw [← Finset.sum_Ico_eq_sub B hjN, ← Finset.sum_Ico_eq_sub A hjN, Finset.sum_sub_distrib, Finset.mul_sum]
    have hwN_cons : wN.sum = (runFrom A B (List.replicate k 0) j).sum + suffixSum k A B j N := by
      dsimp only [wN]; linarith
    rcases hzero with rfl | hhd0
    · have hw0 : (runFrom A B (List.replicate k 0) 0).sum = 0 := by simp [runFrom]
      rw [hwN_cons, hw0, zero_add]
      have hle : suffixSum k A B 0 N ≤ maxSuffix k A B N :=
        Finset.le_sup' (fun r => suffixSum k A B r N) (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.zero_le N)))
      linarith [mul_pos (by positivity : 0 < ((k : ℝ) + 1) * η) hx]
    · -- At zero minimum j, every positive (u, some i) ∈ trackedRun j has u ≤ B i and i < j ≤ i + l!
      set vj := trackedRun A B k j
      have hvj_sum : (runFrom A B (List.replicate k 0) j).sum = (vj.map Prod.fst).sum := by
        rw [trackedRun_map_fst]
      have hvj_len : vj.length = k := trackedRun_length A B k j
      have hvj_nodup : (vj.filterMap Prod.snd).Nodup := (trackedRun_tags_lt_and_nodup A B k j).2
      -- Case split: is there any positive p ∈ vj with tag = some i and B i > η x?
      by_cases hex_big : ∃ p ∈ vj, 0 < p.1 ∧ ∃ i, p.2 = some i ∧ η * x < B i
      · rcases hex_big with ⟨p₀, hp₀_mem, hp₀_pos, i₀, hp₀_tag, hBi₀_gt⟩
        rcases hage_and_B j hjN p₀ hp₀_mem hp₀_pos with ⟨i', hi'j, hp₀_tag', hj_le_il, hp₀_le_B⟩
        rw [hp₀_tag] at hp₀_tag'; cases hp₀_tag'
        rw [hhd0, sub_zero] at hp₀_le_B
        -- Split vj around p₀: every other element has q.1 ≤ η * x!
        rcases List.append_of_mem hp₀_mem with ⟨l₁, l₂, hvj_eq⟩
        have hother_le : ∀ q ∈ l₁ ++ l₂, q.1 ≤ η * x := by
          intro q hq
          by_cases hq_pos : 0 < q.1
          · have hq_mem : q ∈ vj := by
              rw [hvj_eq]
              rcases List.mem_append.mp hq with h1 | h2
              · exact List.mem_append_left _ h1
              · exact List.mem_append_right _ (List.mem_cons_of_mem p₀ h2)
            rcases hage_and_B j hjN q hq_mem hq_pos with ⟨iq, hiqj, hq_tag, hj_le_iql, hq_le_B⟩
            rw [hhd0, sub_zero] at hq_le_B
            have hne_i : iq ≠ i₀ := by
              intro heq; subst heq
              rw [hvj_eq, List.filterMap_append, List.filterMap_cons, hp₀_tag] at hvj_nodup
              have hnodup' := (List.nodup_append.mp hvj_nodup)
              have hmem_other : iq ∈ (l₁ ++ l₂).filterMap Prod.snd :=
                List.mem_filterMap.mpr ⟨q, hq, hq_tag⟩
              rw [List.filterMap_append] at hmem_other
              rcases List.mem_append.mp hmem_other with h1 | h2
              · exact hnodup'.2.2 iq h1 iq List.mem_cons_self rfl
              · exact (List.nodup_cons.mp hnodup'.2.1).1 h2
            by_contra hbig_q; push Not at hbig_q
            have hB_gt : η * x < B iq := lt_of_lt_of_le hbig_q hq_le_B
            exact hsep iq (lt_of_lt_of_le hiqj hjN) i₀ (lt_of_lt_of_le hi'j hjN) hne_i hB_gt hBi₀_gt
              ⟨by omega, by omega⟩
          · exact (not_lt.mp hq_pos).trans (by positivity)
        have hvj_sum_le : (vj.map Prod.fst).sum ≤ B i₀ + (k : ℝ) * η * x := by
          rw [hvj_eq, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
          have hsum_rest : ((l₁ ++ l₂).map Prod.fst).sum ≤ ((l₁ ++ l₂).length : ℝ) * (η * x) := by
            have haux : ∀ l : List (ℝ × Option ℕ), (∀ q ∈ l, q.1 ≤ η * x) →
                (l.map Prod.fst).sum ≤ (l.length : ℝ) * (η * x) := fun l hl => by
              induction l with
              | nil => simp
              | cons a tl ih =>
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
                linarith [hl a List.mem_cons_self, ih fun q hq => hl q (List.mem_cons_of_mem a hq)]
            exact haux (l₁ ++ l₂) hother_le
          have hlen_rest : ((l₁ ++ l₂).length : ℝ) ≤ (k : ℝ) := by
            have : (l₁ ++ l₂).length ≤ vj.length := by rw [hvj_eq]; simp
            rw [hvj_len] at this; exact_mod_cast this
          rw [List.map_append, List.sum_append] at hsum_rest
          have hrest_le_k : (l₁.map Prod.fst).sum + (l₂.map Prod.fst).sum ≤ (k : ℝ) * η * x := by
            calc (l₁.map Prod.fst).sum + (l₂.map Prod.fst).sum
                ≤ ((l₁ ++ l₂).length : ℝ) * (η * x) := hsum_rest
              _ ≤ (k : ℝ) * (η * x) := mul_le_mul_of_nonneg_right hlen_rest (by positivity)
              _ = (k : ℝ) * η * x := by ring
          linarith
        have hjmp := (abs_le.mp (hjump i₀ (lt_of_lt_of_le hi'j hjN) hBi₀_gt j hjN hi'j hj_le_il)).1
        have hsuf_add : suffixSum k A B i₀ N = suffixSum k A B i₀ j + suffixSum k A B j N := by
          unfold suffixSum
          exact (Finset.sum_Ico_consecutive (fun a => B a - (k : ℝ) * A a) hi'j.le hjN).symm
        have hsuf_le_R : suffixSum k A B i₀ N ≤ maxSuffix k A B N :=
          Finset.le_sup' (fun r => suffixSum k A B r N) (Finset.mem_range.mpr (by omega))
        rw [hwN_cons, hvj_sum]
        linarith
      · -- No big service tag at j: every coordinate in vj is ≤ η * x!
        have hall_le : ∀ q ∈ vj, q.1 ≤ η * x := by
          intro q hq
          by_cases hq_pos : 0 < q.1
          · rcases hage_and_B j hjN q hq hq_pos with ⟨iq, _, hq_tag, _, hq_le_B⟩
            rw [hhd0, sub_zero] at hq_le_B
            have hB_le : B iq ≤ η * x := by
              by_contra hgt; push Not at hgt
              exact hex_big ⟨q, hq, hq_pos, iq, hq_tag, hgt⟩
            exact hq_le_B.trans hB_le
          · exact (not_lt.mp hq_pos).trans (by positivity)
        have hvj_sum_le : (vj.map Prod.fst).sum ≤ (k : ℝ) * η * x := by
          have haux : ∀ l : List (ℝ × Option ℕ), (∀ q ∈ l, q.1 ≤ η * x) →
              (l.map Prod.fst).sum ≤ (l.length : ℝ) * (η * x) := fun l hl => by
            induction l with
            | nil => simp
            | cons a tl ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
              linarith [hl a List.mem_cons_self, ih fun q hq => hl q (List.mem_cons_of_mem a hq)]
          have h1 := haux vj hall_le
          rw [hvj_len] at h1; linarith
        have hsuf_le_R : suffixSum k A B j N ≤ maxSuffix k A B N :=
          Finset.le_sup' (fun r => suffixSum k A B r N) (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN))
        rw [hwN_cons, hvj_sum]
        linarith [mul_pos hη hx]
  have hsp_mul : (k : ℝ) * (wN.getLastD 0 - wN.headD 0) ≤ (k : ℝ) * (η * x) :=
    mul_le_mul_of_nonneg_left hwN_spread hk_pos.le
  rw [abs_le]
  constructor <;> linarith [mul_pos hη hx]

/-- Short-horizon (`O(x) = o(T(x))`) prefix sums of `X_j` are `o_P(x)` for all `α > 1`. -/
lemma short_horizon_prefix_small {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α C δ : ℝ}
    (hk : 0 < k) (hα : 1 < α) (hC : 0 < C) (hδ : 0 < δ)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    Tendsto (fun x : ℝ =>
        μ.real {ω | ∃ r ≤ ⌊C * x⌋₊, δ * x < |∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω|})
      atTop (𝓝 0) := by
  obtain ⟨C_m, hC_m, hev_m⟩ := truncated_net_abs_mean_le hk hα hQ hF hlight
  obtain ⟨C_V, hC_V, hev_V⟩ := truncated_net_sq_le hk hα hQ hF hlight
  have hnet_half : ∀ᶠ x in atTop,
      μ.real {ω | x / 2 < |netInc k A B 0 ω|} ≤ 2 * ((1 / 2 : ℝ) ^ (-α) + 1) * tail μ (B 0) x := by
    have h1 := (net_abs_tail_equiv hk hα hQ hF hlight).2.eventually (gt_mem_nhds (by norm_num : (1 : ℝ) < 2))
    have h1h := (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually h1
    have hFh : ∀ᶠ x in atTop, tail μ (B 0) (x / 2) ≤ ((1 / 2 : ℝ) ^ (-α) + 1) * tail μ (B 0) x := by
      have h2 := (regularServiceTail_ratio hF (by norm_num : (0 : ℝ) < 1 / 2)).eventually
        (gt_mem_nhds (lt_add_one ((1 / 2 : ℝ) ^ (-α))))
      filter_upwards [h2, regularServiceTail_pos hF] with x hx hFx
      have hmul : (1 / 2 : ℝ) * x = x / 2 := by ring
      rw [hmul] at hx; exact ((div_lt_iff₀ hFx).mp hx).le
    filter_upwards [h1h, hFh, (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 2)).eventually (regularServiceTail_pos hF)]
      with x h1x h2x h3x
    dsimp only [Function.comp_def, id_eq] at h1x h3x
    unfold netInc
    simp only [measureReal_def] at *
    linarith [((div_lt_iff₀ h3x).mp h1x).le, mul_le_mul_of_nonneg_left h2x (by norm_num : (0 : ℝ) ≤ 2)]
  -- x / T(x) → 0 and H(x) = x F(x) → 0
  have hx_div_T : Tendsto (fun x => x / critTime μ A B α k x) atTop (𝓝 0) := by
    by_cases hα2 : α < 2
    · have hH0 := regularServiceTail_H_tendsto_zero hα (tail_antitone μ (B 0)) hF
      refine hH0.congr' ?_
      filter_upwards [regularServiceTail_pos hF] with x hFx
      unfold critTime T H; simp [hα2, one_div, div_inv_eq_mul]
    · have hV0 := V_div_x_tendsto_zero hk hα hQ hF hlight
      refine hV0.congr' ?_
      filter_upwards [V_pos_eventually hk hα hQ hF hlight, eventually_gt_atTop (0 : ℝ)] with x hVx hx_pos
      unfold critTime T; simp [hα2]; field_simp
  have hH0 := regularServiceTail_H_tendsto_zero hα (tail_antitone μ (B 0)) hF
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev_all : ∀ᶠ x in atTop,
      μ.real {ω | ∃ r ≤ ⌊C * x⌋₊, δ * x < |∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω|} < ε := by
    have hev1 : ∀ᶠ x in atTop, C * (2 * ((1 / 2 : ℝ) ^ (-α) + 1)) * H (tail μ (B 0)) x < ε / 2 := by
      have := hH0.const_mul (C * (2 * ((1 / 2 : ℝ) ^ (-α) + 1)))
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    have hev2 : ∀ᶠ x in atTop, C * C_m * H (tail μ (B 0)) x < δ / 2 := by
      have := hH0.const_mul (C * C_m)
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    have hev3 : ∀ᶠ x in atTop, (4 * C * C_V / δ ^ 2) * (x / critTime μ A B α k x) < ε / 2 := by
      have := hx_div_T.const_mul (4 * C * C_V / δ ^ 2)
      rw [mul_zero] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [hev_m, hev_V, hnet_half, hev1, hev2, hev3, eventually_gt_atTop (0 : ℝ)]
      with x hmean ⟨hT_pos, _, hsq⟩ hnt h1 h2 h3 hx_pos
    set l : ℕ := ⌊C * x⌋₊
    have hl_le : (l : ℝ) ≤ C * x := Nat.floor_le (by positivity)
    let Y : ℤ → Ω → ℝ := truncNetInc k A B (1 / 2) x
    set mY : ℝ := ∫ ω, Y 0 ω ∂μ
    let W : Fin l → Ω → ℝ := fun a ω => Y (a.1 : ℤ) ω - mY
    let E₁ : Set Ω := ⋃ a : Fin l, {ω | x / 2 < |netInc k A B (a.1 : ℤ) ω|}
    let E₂ : Set Ω := {ω | ∃ r ≤ l, (δ / 2) * x < |∑ a : Fin l, if a.1 < r then W a ω else 0|}
    have hsub : {ω | ∃ r ≤ l, δ * x < |∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω|} ⊆ E₁ ∪ E₂ := by
      intro ω ⟨r, hrl, hgt⟩
      by_cases hbig : ω ∈ E₁
      · exact Or.inl hbig
      · right
        refine ⟨r, hrl, ?_⟩
        have hY_eq : ∀ a : Fin l, a.1 < r → Y (a.1 : ℤ) ω = netInc k A B (a.1 : ℤ) ω := fun a _ => by
          have habs : |netInc k A B (a.1 : ℤ) ω| ≤ x / 2 := by
            by_contra hlt; push Not at hlt; exact hbig (Set.mem_iUnion.mpr ⟨a, hlt⟩)
          have hbd := abs_le.mp habs
          dsimp only [Y, truncNetInc]; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        have hsum_eq : ∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω =
            (∑ a : Fin l, if a.1 < r then W a ω else 0) + (r : ℝ) * mY := by
          have h1' : (∑ a : Fin l, if a.1 < r then W a ω else 0) =
              (∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω) - (r : ℝ) * mY := by
            have hpt : ∀ a : Fin l, (if a.1 < r then W a ω else 0) =
                (if a.1 < r then netInc k A B (a.1 : ℤ) ω - mY else 0) := fun a => by
              by_cases har : a.1 < r
              · simp [har, W, hY_eq a har]
              · simp [har]
            simp_rw [hpt]
            rw [Fin.sum_univ_eq_sum_range (fun a => if a < r then netInc k A B (a : ℤ) ω - mY else 0) l,
              ← Finset.sum_filter]
            have hf : (Finset.range l).filter (· < r) = Finset.range r := by
              ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega
            rw [hf, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          linarith
        have hdrift : |(r : ℝ) * mY| ≤ (δ / 2) * x := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg r)]
          have hr_le : (r : ℝ) ≤ C * x := (by exact_mod_cast hrl : (r : ℝ) ≤ (l : ℝ)).trans hl_le
          calc (r : ℝ) * |mY| ≤ (C * x) * (C_m * x * tail μ (B 0) x) :=
                mul_le_mul hr_le hmean (abs_nonneg _) (by positivity)
            _ = (C * C_m * H (tail μ (B 0)) x) * x := by unfold H; ring
            _ ≤ (δ / 2) * x := mul_le_mul_of_nonneg_right h2.le hx_pos.le
        rw [hsum_eq] at hgt
        linarith [abs_add_le (∑ a : Fin l, if a.1 < r then W a ω else 0) ((r : ℝ) * mY)]
    have hE₁_bd : μ.real E₁ < ε / 2 := by
      have h1' : μ E₁ ≤ ∑ a : Fin l, μ {ω | x / 2 < |netInc k A B (a.1 : ℤ) ω|} :=
        measure_iUnion_fintype_le _ _
      have h2' : ∀ a : Fin l, μ {ω | x / 2 < |netInc k A B (a.1 : ℤ) ω|} =
          ENNReal.ofReal (μ.real {ω | x / 2 < |netInc k A B 0 ω|}) := fun a => by
        have hsame := ((queueInput_identDistrib_pair hQ (a.1 : ℤ)).comp
          (u := fun p : ℝ × ℝ => |p.2 - (k : ℝ) * p.1|)
          (continuous_abs.measurable.comp
            (measurable_snd.sub (measurable_const.mul measurable_fst)))).measure_mem_eq
          (s := Set.Ioi (x / 2)) measurableSet_Ioi
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact hsame
      simp_rw [h2', Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1'
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1'
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal measureReal_nonneg] at hto
      calc μ.real E₁ ≤ (l : ℝ) * μ.real {ω | x / 2 < |netInc k A B 0 ω|} := hto
        _ ≤ (C * x) * (2 * ((1 / 2 : ℝ) ^ (-α) + 1) * tail μ (B 0) x) :=
            mul_le_mul hl_le hnt measureReal_nonneg (by positivity)
        _ = C * (2 * ((1 / 2 : ℝ) ^ (-α) + 1)) * H (tail μ (B 0)) x := by unfold H; ring
        _ < ε / 2 := h1
    have hE₂_bd : μ.real E₂ < ε / 2 := by
      have hY_meas : ∀ a : ℤ, Measurable (Y a) := fun a =>
        measurable_truncNetInc hQ.measurableA hQ.measurableB (1 / 2) x a
      have hY_bd : ∀ a : ℤ, ∀ ω, |Y a ω| ≤ x := fun a ω => by
        rw [abs_le]; exact ⟨le_max_left _ _, max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩
      have hW_meas : ∀ a : Fin l, Measurable (W a) := fun a => (hY_meas _).sub measurable_const
      have hW_int : ∀ a : Fin l, Integrable (W a) μ := fun a =>
        Integrable.of_bound (hW_meas a).aestronglyMeasurable (x + |mY|)
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add (hY_bd _ ω) le_rfl))
      have hW_int2 : ∀ a : Fin l, Integrable (fun ω => (W a ω) ^ (2 : ℕ)) μ := fun a =>
        Integrable.of_bound ((hW_meas a).pow_const 2).aestronglyMeasurable ((x + |mY|) ^ 2)
          (ae_of_all _ fun ω => by
            rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hY_bd _ ω) le_rfl)) 2)
      have hY_id : ∀ a : Fin l, IdentDistrib (Y (a.1 : ℤ)) (Y 0) μ μ := fun a => by
        have hi1 := hQ.independent.indepFun (show (Sum.inl (a.1 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (a.1 : ℤ) by simp)
        have hi0 := hQ.independent.indepFun (show (Sum.inl (0 : ℤ) : ℤ ⊕ ℤ) ≠ Sum.inr (0 : ℤ) by simp)
        have hpair : IdentDistrib (fun ω => (A (a.1 : ℤ) ω, B (a.1 : ℤ) ω)) (fun ω => (A 0 ω, B 0 ω)) μ μ :=
          ⟨((hQ.measurableA _).prodMk (hQ.measurableB _)).aemeasurable,
           ((hQ.measurableA 0).prodMk (hQ.measurableB 0)).aemeasurable,
           by rw [(indepFun_iff_map_prod_eq_prod_map_map (hQ.measurableA _).aemeasurable (hQ.measurableB _).aemeasurable).mp hi1,
                  (indepFun_iff_map_prod_eq_prod_map_map (hQ.measurableA 0).aemeasurable (hQ.measurableB 0).aemeasurable).mp hi0,
                  hQ.sameA _, hQ.sameB _]⟩
        exact hpair.comp (measurable_const.max
          ((measurable_snd.sub (measurable_const.mul measurable_fst)).min measurable_const))
      have hW_mean : ∀ a : Fin l, ∫ ω, W a ω ∂μ = 0 := fun a => by
        have hYa_int : Integrable (Y (a.1 : ℤ)) μ :=
          Integrable.of_bound (hY_meas _).aestronglyMeasurable x
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
        dsimp only [W]
        rw [integral_sub hYa_int (integrable_const mY), integral_const, probReal_univ, one_smul,
          (hY_id a).integral_eq, sub_self]
      have hW_ind : iIndepFun W μ := by
        have hpairs := queueInput_iIndepFun_pairs hQ (idx := fun a : Fin l => (a.1 : ℤ))
          (fun a b h => Fin.ext (by dsimp only at h; exact_mod_cast h))
        let gW : ℝ × ℝ → ℝ := fun ab => max (-x) (min (ab.2 - (k : ℝ) * ab.1) (1 / 2 * x)) - mY
        have hgW_m : Measurable gW :=
          (measurable_const.max ((measurable_snd.sub (measurable_const.mul measurable_fst)).min measurable_const)).sub
            measurable_const
        simpa [Function.comp_def, gW, W, Y, truncNetInc, netInc] using hpairs.comp (fun _ => gW) (fun _ => hgW_m)
      have hkolm := kolmogorov_maximal_ineq hW_ind hW_meas hW_int hW_int2 hW_mean (by positivity : 0 < (δ / 2) * x)
      dsimp only at hkolm
      have hSN_int : (∫ ω, (∑ a : Fin l, if a.1 < l then W a ω else 0) ^ (2 : ℕ) ∂μ) =
          ∑ a : Fin l, ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ := by
        have hpt : (fun ω => (∑ a : Fin l, if a.1 < l then W a ω else 0) ^ (2 : ℕ)) =
            fun ω => (∑ a : Fin l, W a ω) ^ (2 : ℕ) := by
          ext ω; congr 1; refine Finset.sum_congr rfl fun a _ => by simp [a.2]
        rw [hpt, integral_sq_sum_indep_mean_zero hW_ind hW_meas hW_int2 hW_mean]
      rw [hSN_int] at hkolm
      have hW_sq_le : ∀ a : Fin l, ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ ≤ C_V * x ^ 2 / critTime μ A B α k x := fun a => by
        have hYa_int : Integrable (Y (a.1 : ℤ)) μ :=
          Integrable.of_bound (hY_meas _).aestronglyMeasurable x
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
        have hYa2_int : Integrable (fun ω => (Y (a.1 : ℤ) ω) ^ (2 : ℕ)) μ :=
          Integrable.of_bound ((hY_meas _).pow_const 2).aestronglyMeasurable (x ^ 2)
            (ae_of_all _ fun ω => by rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd _ ω) 2)
        have hpt : (fun ω => (W a ω) ^ (2 : ℕ)) =
            fun ω => ((Y (a.1 : ℤ) ω) ^ (2 : ℕ) - 2 * mY * Y (a.1 : ℤ) ω) + mY ^ (2 : ℕ) := by
          ext ω; dsimp only [W]; ring
        have h1' := integral_add (hYa2_int.sub (hYa_int.const_mul (2 * mY))) (integrable_const (mY ^ (2 : ℕ)))
        have h2' := integral_sub hYa2_int (hYa_int.const_mul (2 * mY))
        dsimp only [Pi.add_apply, Pi.sub_apply] at h1' h2'
        have hid2 : ∫ ω, (Y (a.1 : ℤ) ω) ^ (2 : ℕ) ∂μ = ∫ ω, (Y 0 ω) ^ (2 : ℕ) ∂μ := by
          simpa [Function.comp_def] using ((hY_id a).comp (measurable_id.pow_const 2)).integral_eq
        rw [hpt, h1', h2', integral_const_mul, integral_const, probReal_univ, one_smul, (hY_id a).integral_eq, hid2]
        nlinarith [sq_nonneg mY, hsq (1 / 2) (by norm_num) (by norm_num)]
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkolm
      rw [ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun _ _ => integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))] at hto
      calc μ.real E₂ ≤ (∑ a : Fin l, ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ) / ((δ / 2) * x) ^ (2 : ℕ) := hto
        _ ≤ ((l : ℝ) * (C_V * x ^ 2 / critTime μ A B α k x)) / ((δ / 2) * x) ^ (2 : ℕ) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            calc ∑ a : Fin l, ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ
                ≤ ∑ _a : Fin l, (C_V * x ^ 2 / critTime μ A B α k x) := Finset.sum_le_sum fun a _ => hW_sq_le a
              _ = (l : ℝ) * (C_V * x ^ 2 / critTime μ A B α k x) := by simp
        _ ≤ ((C * x) * (C_V * x ^ 2 / critTime μ A B α k x)) / ((δ / 2) * x) ^ (2 : ℕ) := by
            gcongr
        _ = (4 * C * C_V / δ ^ 2) * (x / critTime μ A B α k x) := by field_simp; ring
        _ < ε / 2 := h3
    have htot : μ.real {ω | ∃ r ≤ l, δ * x < |∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω|} ≤
        μ.real E₁ + μ.real E₂ := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
    linarith
  rcases eventually_atTop.mp hev_all with ⟨M, hM⟩
  exact ⟨M, fun x hx => by simpa [Real.dist_eq, abs_of_nonneg measureReal_nonneg] using hM x hx⟩

set_option maxHeartbeats 600000 in
/-- Convergence in probability `|k D_N - R_N| / x → 0` along `N / T(x) → t > 0` (`paper/critical.tex`,
    Subsection 2.4). -/
theorem critWait_sub_maxSuffix_tendsto_zero_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α t δ ε : ℝ} {ν : Measure Path}
    (hk : 0 < k) (hα : 1 < α) (ht : 0 < t) (hδ : 0 < δ) (hε : 0 < ε)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (hCrit : CriticalLaw α ν)
    {x : ℕ → ℝ} {N : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hN : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 t)) :
    ∀ᶠ i in atTop,
      μ.real {ω | δ * x i < |(k : ℝ) * critWait k (N i) A B ω -
        maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} ≤ ε := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 := ae_iff.mp hAB_nn
  by_cases hα2 : α < 2
  · -- Case 1 < α < 2: Subsection 2.4 tracked last-assignment + 3-item good event!
    letI : IsProbabilityMeasure ν := hCrit.1
    set η : ℝ := δ / (2 * (k : ℝ) + 1)
    have hη : 0 < η := by positivity
    have hX_meas : ∀ a : ℤ, Measurable (netInc k A B a) := fun a =>
      measurable_netInc hQ.measurableA hQ.measurableB a
    have hX_id : ∀ a : ℤ, IdentDistrib (netInc k A B a) (netInc k A B 0) μ μ := fun a =>
      (queueInput_identDistrib_pair hQ a).comp (measurable_snd.sub (measurable_const.mul measurable_fst))
    have hX_int : Integrable (netInc k A B 0) μ := hQ.integrableB.sub (hQ.integrableA.const_mul (k : ℝ))
    have hX_mean : ∫ ω, netInc k A B 0 ω ∂μ = 0 := by
      unfold netInc
      rw [integral_sub hQ.integrableB (hQ.integrableA.const_mul (k : ℝ)),
        integral_const_mul, hQ.meanB, hQ.meanA, mul_one, sub_self]
    have hT_eq : ∀ y : ℝ, critTime μ A B α k y = 1 / tail μ (B 0) y := fun y => by
      unfold critTime T; simp [hα2]
    have hNF_lim : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) (x i)) atTop (𝓝 t) := by
      refine hN.congr' ?_
      filter_upwards [hx.eventually (regularServiceTail_pos hF)] with i hFi
      rw [hT_eq, one_div, div_inv_eq_mul]
    -- Step A: choose K > 0 so P(∃ j ≤ N i, (runFrom ... j).sum > K * x i) ≤ ε / 2 eventually
    -- Piece 1a: K₁ for maxPrefix via supOnUnit_tail_le_stable + maxSuffix_weak_limit_sandwich
    obtain ⟨C_sup, hC_sup, y₀_sup, hy₀_sup, hsup_tail⟩ := supOnUnit_tail_le_stable hα hα2 hCrit
    have hy1_ex : ∃ y₁ : ℝ, y₀_sup ≤ y₁ ∧ C_sup * y₁ ^ (-α) < ε / 12 := by
      have hlim : Tendsto (fun y : ℝ => C_sup * y ^ (-α)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < α)).const_mul C_sup
      obtain ⟨y₁, hy₁_ge, hy₁_lt⟩ :=
        ((eventually_ge_atTop y₀_sup).and (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 12)))).exists
      exact ⟨y₁, hy₁_ge, hy₁_lt⟩
    obtain ⟨y₁, hy₁_ge, hy₁_lt⟩ := hy1_ex
    have hy₁_pos : 0 < y₁ := lt_of_lt_of_le hy₀_sup hy₁_ge
    set ε₁ : ℝ := min (ε / 12) 1
    have hε₁_pos : 0 < ε₁ := lt_min (by positivity) one_pos
    set K₁ : ℝ := 3 * t ^ (1 / min α 2) * y₁ + ε₁ + 1
    have hK₁_pos : 0 < K₁ := by positivity
    have hP1a_ev : ∀ᶠ i in atTop, μ.real {ω | K₁ * x i < maxPrefix k (N i) A B ω} ≤ ε / 6 := by
      have hsand := (maxSuffix_weak_limit_sandwich hk hα ht hQ hF hlight hCrit hx hN hε₁_pos (a := K₁)).2
      filter_upwards [hsand] with i hi
      have hid := maxSuffix_identDistrib_maxPrefix (N := N i) hQ
      have heq_m : μ.real {ω | K₁ * x i < maxPrefix k (N i) A B ω} =
          μ.real {ω | K₁ * x i < maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)} := by
        have h1 := hid.measure_mem_eq (s := Set.Ioi (K₁ * x i)) measurableSet_Ioi
        simp only [measureReal_def]; congr 1
        exact h1.symm
      rw [heq_m]
      have hν_sub : {f : Path | K₁ - ε₁ < t ^ (1 / min α 2) * supOnUnit f} ⊆
          {f : Path | 3 * y₁ < supOnUnit f} := by
        intro f hf
        have htd_pos : 0 < t ^ (1 / min α 2) := Real.rpow_pos_of_pos ht _
        have h1 : 3 * t ^ (1 / min α 2) * y₁ < t ^ (1 / min α 2) * supOnUnit f := by
          dsimp only [K₁] at hf; linarith [Set.mem_setOf_eq.mp hf]
        have h2 : t ^ (1 / min α 2) * (3 * y₁) < t ^ (1 / min α 2) * supOnUnit f := by linarith
        exact lt_of_mul_lt_mul_left h2 htd_pos.le
      have hν_bd : ν.real {f | K₁ - ε₁ < t ^ (1 / min α 2) * supOnUnit f} ≤ C_sup * y₁ ^ (-α) := by
        have hm := (measure_mono hν_sub).trans (hsup_tail y₁ hy₁_ge)
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
        rwa [ENNReal.toReal_ofReal (by positivity)] at hto
      have hε₁_le : ε₁ ≤ ε / 12 := min_le_left _ _
      linarith
    -- Piece 1b: K₂ for max_{r ≤ N} (-S_r) via truncation at x + kolmogorov_maximal_ineq + net_neg_tail_littleO
    obtain ⟨C_ex, hC_ex, hev_ex⟩ := net_abs_tail_integral_le hk hα hQ hF hlight
    obtain ⟨C_V, hC_V, hev_V⟩ := V_le_mul_sq_tail_stable hk hα hα2 hQ hF hlight
    set K₂' : ℝ := Real.sqrt (24 * t * C_V / ε) + 1
    have hK₂'_pos : 0 < K₂' := by positivity
    set K₂ : ℝ := 2 * t * C_ex + K₂'
    have hK₂_pos : 0 < K₂ := by positivity
    have hneg_ev : ∀ᶠ i in atTop, (N i : ℝ) * μ.real {ω | netInc k A B 0 ω < -(x i)} ≤ ε / 12 := by
      have hlim : Tendsto (fun i => (N i : ℝ) * μ.real {ω | netInc k A B 0 ω < -(x i)}) atTop (𝓝 0) := by
        have h1 := hNF_lim.mul ((net_neg_tail_littleO hk hα hQ hF hlight).comp hx)
        rw [mul_zero] at h1
        refine h1.congr' ?_
        filter_upwards [hx.eventually (regularServiceTail_pos hF)] with i hFi
        simp only [Function.comp_def, measureReal_def, netInc]
        field_simp [hFi.ne']
      exact (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 12))).mono fun _ h => h.le
    have hP1b_ev : ∀ᶠ i in atTop,
        μ.real {ω | ∃ r ≤ N i, K₂ * x i < -(∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω)} ≤ ε / 6 := by
      filter_upwards [hx.eventually (eventually_gt_atTop (0 : ℝ)), hx.eventually hev_ex, hx.eventually hev_V,
        hNF_lim.eventually (gt_mem_nhds (by linarith : t < 2 * t)), hneg_ev] with i hxi hex hVi hNFi hnegi
      let Y : ℤ → Ω → ℝ := fun a ω => Set.indicator {ω' | |netInc k A B a ω'| ≤ x i} (netInc k A B a) ω
      set mY : ℝ := ∫ ω, Y 0 ω ∂μ
      let W : Fin (N i) → Ω → ℝ := fun a ω => Y (a.1 : ℤ) ω - mY
      have hY_meas : ∀ a : ℤ, Measurable (Y a) := fun a =>
        (hX_meas a).indicator (measurableSet_le (continuous_abs.measurable.comp (hX_meas a)) measurable_const)
      have hY_bd : ∀ a : ℤ, ∀ ω, |Y a ω| ≤ x i := fun a ω => by
        dsimp only [Y]; by_cases h : |netInc k A B a ω| ≤ x i
        · rw [Set.indicator_of_mem (show ω ∈ {ω' | |netInc k A B a ω'| ≤ x i} from h)]; exact h
        · rw [Set.indicator_of_notMem (show ω ∉ {ω' | |netInc k A B a ω'| ≤ x i} from h), abs_zero]; positivity
      have hY0_int : Integrable (Y 0) μ :=
        Integrable.of_bound (hY_meas 0).aestronglyMeasurable (x i)
          (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd 0 ω)
      have hmY_bd : |mY| ≤ C_ex * x i * tail μ (B 0) (x i) := by
        have hgt_m : MeasurableSet {ω | x i < |netInc k A B 0 ω|} :=
          measurableSet_lt measurable_const (continuous_abs.measurable.comp (hX_meas 0))
        have hsplit : ∀ ω, netInc k A B 0 ω = Y 0 ω +
            Set.indicator {ω' | x i < |netInc k A B 0 ω'|} (netInc k A B 0) ω := fun ω => by
          dsimp only [Y]; by_cases h : |netInc k A B 0 ω| ≤ x i
          · rw [Set.indicator_of_mem (show ω ∈ {ω' | |netInc k A B 0 ω'| ≤ x i} from h),
              Set.indicator_of_notMem (show ω ∉ {ω' | x i < |netInc k A B 0 ω'|} from not_lt.mpr h), add_zero]
          · rw [Set.indicator_of_notMem (show ω ∉ {ω' | |netInc k A B 0 ω'| ≤ x i} from h),
              Set.indicator_of_mem (show ω ∈ {ω' | x i < |netInc k A B 0 ω'|} from lt_of_not_ge h), zero_add]
        have hsum_eq : (0 : ℝ) = mY + ∫ ω, Set.indicator {ω' | x i < |netInc k A B 0 ω'|} (netInc k A B 0) ω ∂μ := by
          rw [← hX_mean, ← integral_add hY0_int (hX_int.indicator hgt_m)]
          exact integral_congr_ae (ae_of_all _ hsplit)
        have hmY_eq : mY = -(∫ ω, Set.indicator {ω' | x i < |netInc k A B 0 ω'|} (netInc k A B 0) ω ∂μ) := by
          linarith
        rw [hmY_eq, abs_neg]
        calc |∫ ω, Set.indicator {ω' | x i < |netInc k A B 0 ω'|} (netInc k A B 0) ω ∂μ|
            ≤ ∫ ω, |Set.indicator {ω' | x i < |netInc k A B 0 ω'|} (netInc k A B 0) ω| ∂μ :=
              abs_integral_le_integral_abs
          _ = ∫ ω, Set.indicator {ω' | x i < |netInc k A B 0 ω'|} (fun ω' => |netInc k A B 0 ω'|) ω ∂μ := by
              refine integral_congr_ae (ae_of_all _ fun ω => ?_)
              dsimp only
              by_cases h : x i < |netInc k A B 0 ω|
              · rw [Set.indicator_of_mem (show ω ∈ {ω' | x i < |netInc k A B 0 ω'|} from h),
                  Set.indicator_of_mem (show ω ∈ {ω' | x i < |netInc k A B 0 ω'|} from h)]
              · rw [Set.indicator_of_notMem (show ω ∉ {ω' | x i < |netInc k A B 0 ω'|} from h),
                  Set.indicator_of_notMem (show ω ∉ {ω' | x i < |netInc k A B 0 ω'|} from h), abs_zero]
          _ ≤ C_ex * x i * tail μ (B 0) (x i) := hex
      have hNmY : (N i : ℝ) * |mY| ≤ 2 * t * C_ex * x i := by
        calc (N i : ℝ) * |mY|
            ≤ (N i : ℝ) * (C_ex * x i * tail μ (B 0) (x i)) :=
              mul_le_mul_of_nonneg_left hmY_bd (Nat.cast_nonneg _)
          _ = ((N i : ℝ) * tail μ (B 0) (x i)) * (C_ex * x i) := by ring
          _ ≤ (2 * t) * (C_ex * x i) := mul_le_mul_of_nonneg_right hNFi.le (by positivity)
          _ = 2 * t * C_ex * x i := by ring
      let E_neg : Set Ω := ⋃ a : Fin (N i), {ω | netInc k A B (a.1 : ℤ) ω < -(x i)}
      let E_sm : Set Ω := {ω | ∃ r ≤ N i, K₂' * x i < |∑ a : Fin (N i), if a.1 < r then W a ω else 0|}
      have hsub : {ω | ∃ r ≤ N i, K₂ * x i < -(∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω)} ⊆ E_neg ∪ E_sm := by
        intro ω hω
        by_cases hneg : ω ∈ E_neg
        · exact Or.inl hneg
        · right
          simp only [E_neg, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hneg
          rcases hω with ⟨r, hrN, hrgt⟩
          refine ⟨r, hrN, ?_⟩
          have hYX : ∀ a ∈ Finset.range r, Y (a : ℤ) ω ≤ netInc k A B (a : ℤ) ω := fun a ha => by
            have haN : a < N i := lt_of_lt_of_le (Finset.mem_range.mp ha) hrN
            have hge := hneg ⟨a, haN⟩
            dsimp only [Y]; by_cases habs : |netInc k A B (a : ℤ) ω| ≤ x i
            · rw [Set.indicator_of_mem (show ω ∈ {ω' | |netInc k A B (a : ℤ) ω'| ≤ x i} from habs)]
            · rw [Set.indicator_of_notMem (show ω ∉ {ω' | |netInc k A B (a : ℤ) ω'| ≤ x i} from habs)]
              have hlt : x i < |netInc k A B (a : ℤ) ω| := lt_of_not_ge habs
              rcases lt_or_ge (netInc k A B (a : ℤ) ω) 0 with hlt0 | hge0
              · rw [abs_of_neg hlt0] at hlt; linarith
              · exact hge0
          have hsum_le : ∑ a ∈ Finset.range r, Y (a : ℤ) ω ≤ ∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω :=
            Finset.sum_le_sum hYX
          have hW_eq : (∑ a : Fin (N i), if a.1 < r then W a ω else 0) =
              (∑ a ∈ Finset.range r, Y (a : ℤ) ω) - (r : ℝ) * mY := by
            have h1 : (∑ a : Fin (N i), if a.1 < r then W a ω else 0) =
                ∑ a ∈ Finset.range r, (Y (a : ℤ) ω - mY) := by
              have hfilter : (∑ a : Fin (N i), if a.1 < r then W a ω else 0) =
                  ∑ a ∈ Finset.univ.filter (fun a : Fin (N i) => a.1 < r), W a ω := by
                rw [Finset.sum_filter]
              rw [hfilter]
              refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
              · intro a ha; exact Finset.mem_range.mpr (Finset.mem_filter.mp ha).2
              · intro a₁ _ a₂ _ h; exact Fin.ext h
              · intro a ha; exact ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.mp ha) hrN⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp ha⟩, rfl⟩
              · intro a _; rfl
            rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hrmY : (r : ℝ) * |mY| ≤ 2 * t * C_ex * x i :=
            (mul_le_mul_of_nonneg_right (by exact_mod_cast hrN) (abs_nonneg _)).trans hNmY
          have hrmY_le : -(r : ℝ) * mY ≤ 2 * t * C_ex * x i := by
            have h1 : -(r : ℝ) * mY ≤ (r : ℝ) * |mY| := by
              have := mul_le_mul_of_nonneg_left (neg_le_abs mY) (Nat.cast_nonneg (α := ℝ) r); linarith
            linarith
          have hW_neg : -(∑ a : Fin (N i), if a.1 < r then W a ω else 0) ≤
              |∑ a : Fin (N i), if a.1 < r then W a ω else 0| := neg_le_abs _
          dsimp only [K₂] at hrgt
          linarith
      have hE_neg_bd : μ.real E_neg ≤ ε / 12 := by
        have h1 : μ E_neg ≤ ∑ a : Fin (N i), μ {ω | netInc k A B (a.1 : ℤ) ω < -(x i)} :=
          measure_iUnion_fintype_le _ _
        have h2 : ∀ a : Fin (N i), μ {ω | netInc k A B (a.1 : ℤ) ω < -(x i)} =
            ENNReal.ofReal (μ.real {ω | netInc k A B 0 ω < -(x i)}) := fun a => by
          have hsame := (hX_id (a.1 : ℤ)).measure_mem_eq (s := Set.Iio (-(x i))) measurableSet_Iio
          change μ (netInc k A B (a.1 : ℤ) ⁻¹' Set.Iio (-(x i))) = _
          rw [hsame, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
        simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
        have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
        rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal measureReal_nonneg] at hto
        exact hto.trans hnegi
      have hE_sm_bd : μ.real E_sm ≤ ε / 12 := by
        have hW_meas : ∀ a : Fin (N i), Measurable (W a) := fun a => (hY_meas _).sub measurable_const
        have hW_int : ∀ a : Fin (N i), Integrable (W a) μ := fun a =>
          Integrable.of_bound (hW_meas a).aestronglyMeasurable (x i + |mY|)
            (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact (abs_sub _ _).trans (add_le_add (hY_bd _ ω) le_rfl))
        have hW_int2 : ∀ a : Fin (N i), Integrable (fun ω => (W a ω) ^ (2 : ℕ)) μ := fun a =>
          Integrable.of_bound ((hW_meas a).pow_const 2).aestronglyMeasurable ((x i + |mY|) ^ 2)
            (ae_of_all _ fun ω => by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
              exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hY_bd _ ω) le_rfl)) 2)
        have hY_id : ∀ a : Fin (N i), IdentDistrib (Y (a.1 : ℤ)) (Y 0) μ μ := fun a =>
          (hX_id (a.1 : ℤ)).comp (measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const))
        have hW_mean : ∀ a : Fin (N i), ∫ ω, W a ω ∂μ = 0 := fun a => by
          have hYa_int : Integrable (Y (a.1 : ℤ)) μ :=
            Integrable.of_bound (hY_meas _).aestronglyMeasurable (x i)
              (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
          dsimp only [W]
          rw [integral_sub hYa_int (integrable_const mY), integral_const, probReal_univ, one_smul,
            (hY_id a).integral_eq, sub_self]
        have hW_ind : iIndepFun W μ := by
          have hpairs := queueInput_iIndepFun_pairs hQ (idx := fun a : Fin (N i) => (a.1 : ℤ))
            (fun a b h => Fin.ext (by dsimp only at h; exact_mod_cast h))
          let gW : ℝ × ℝ → ℝ := fun ab =>
            Set.indicator {z : ℝ | |z| ≤ x i} id (ab.2 - (k : ℝ) * ab.1) - mY
          have hgW_m : Measurable gW :=
            ((measurable_id.indicator (measurableSet_le continuous_abs.measurable measurable_const)).comp
              (measurable_snd.sub (measurable_const.mul measurable_fst))).sub measurable_const
          refine (hpairs.comp (fun _ => gW) (fun _ => hgW_m)).congr fun a => ae_of_all _ fun ω => ?_
          dsimp only [Function.comp_def, gW, W, Y, netInc]
          by_cases h : |B (a.1 : ℤ) ω - (k : ℝ) * A (a.1 : ℤ) ω| ≤ x i
          · rw [Set.indicator_of_mem (show (B (a.1 : ℤ) ω - (k : ℝ) * A (a.1 : ℤ) ω) ∈ {z : ℝ | |z| ≤ x i} from h),
              Set.indicator_of_mem (show ω ∈ {ω' | |B (a.1 : ℤ) ω' - (k : ℝ) * A (a.1 : ℤ) ω'| ≤ x i} from h)]; rfl
          · rw [Set.indicator_of_notMem (show (B (a.1 : ℤ) ω - (k : ℝ) * A (a.1 : ℤ) ω) ∉ {z : ℝ | |z| ≤ x i} from h),
              Set.indicator_of_notMem (show ω ∉ {ω' | |B (a.1 : ℤ) ω' - (k : ℝ) * A (a.1 : ℤ) ω'| ≤ x i} from h)]
        have hkolm := kolmogorov_maximal_ineq hW_ind hW_meas hW_int hW_int2 hW_mean
          (by positivity : 0 < K₂' * x i)
        dsimp only at hkolm
        have hSN_int : (∫ ω, (∑ a : Fin (N i), if a.1 < N i then W a ω else 0) ^ (2 : ℕ) ∂μ) =
            ∑ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ := by
          have hpt : (fun ω => (∑ a : Fin (N i), if a.1 < N i then W a ω else 0) ^ (2 : ℕ)) =
              fun ω => (∑ a : Fin (N i), W a ω) ^ (2 : ℕ) := by
            ext ω; congr 1; refine Finset.sum_congr rfl fun a _ => by simp [a.2]
          rw [hpt, integral_sq_sum_indep_mean_zero hW_ind hW_meas hW_int2 hW_mean]
        rw [hSN_int] at hkolm
        have hW_sq_le : ∀ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ ≤ V μ (A 0) (B 0) (k : ℝ) (x i) := fun a => by
          have hYa_int : Integrable (Y (a.1 : ℤ)) μ :=
            Integrable.of_bound (hY_meas _).aestronglyMeasurable (x i)
              (ae_of_all _ fun ω => by rw [Real.norm_eq_abs]; exact hY_bd _ ω)
          have hYa2_int : Integrable (fun ω => (Y (a.1 : ℤ) ω) ^ (2 : ℕ)) μ :=
            Integrable.of_bound ((hY_meas _).pow_const 2).aestronglyMeasurable ((x i) ^ 2)
              (ae_of_all _ fun ω => by
                rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs]
                exact pow_le_pow_left₀ (abs_nonneg _) (hY_bd _ ω) 2)
          have hpt : (fun ω => (W a ω) ^ (2 : ℕ)) =
              fun ω => ((Y (a.1 : ℤ) ω) ^ (2 : ℕ) - 2 * mY * Y (a.1 : ℤ) ω) + mY ^ (2 : ℕ) := by
            ext ω; dsimp only [W]; ring
          have h1 := integral_add (hYa2_int.sub (hYa_int.const_mul (2 * mY))) (integrable_const (mY ^ (2 : ℕ)))
          have h2 := integral_sub hYa2_int (hYa_int.const_mul (2 * mY))
          dsimp only [Pi.add_apply, Pi.sub_apply] at h1 h2
          rw [hpt, h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul, (hY_id a).integral_eq]
          have hsq_eq : ∫ ω, (Y (a.1 : ℤ) ω) ^ (2 : ℕ) ∂μ = V μ (A 0) (B 0) (k : ℝ) (x i) := by
            have hid2 : ∫ ω, (Y (a.1 : ℤ) ω) ^ (2 : ℕ) ∂μ = ∫ ω, (Y 0 ω) ^ (2 : ℕ) ∂μ := by
              simpa [Function.comp_def] using ((hY_id a).comp (measurable_id.pow_const 2)).integral_eq
            rw [hid2]
            unfold V; congr 1; ext ω; dsimp only [Y, netInc]
            by_cases h : |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i
            · rw [Set.indicator_of_mem (show ω ∈ {ω' | |B 0 ω' - (k : ℝ) * A 0 ω'| ≤ x i} from h),
                Set.indicator_of_mem (show ω ∈ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h)]; rfl
            · rw [Set.indicator_of_notMem (show ω ∉ {ω' | |B 0 ω' - (k : ℝ) * A 0 ω'| ≤ x i} from h),
                Set.indicator_of_notMem (show ω ∉ {ω | |B 0 ω - (k : ℝ) * A 0 ω| ≤ x i} from h)]; ring
          rw [hsq_eq]; nlinarith [sq_nonneg mY]
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkolm
        rw [ENNReal.toReal_ofReal (div_nonneg (Finset.sum_nonneg fun a _ => integral_nonneg fun _ => sq_nonneg _) (sq_nonneg _))] at hto
        have hK₂'_sq : 24 * t * C_V / ε ≤ K₂' ^ (2 : ℕ) := by
          have h1 : Real.sqrt (24 * t * C_V / ε) ≤ K₂' := by dsimp only [K₂']; linarith
          calc 24 * t * C_V / ε = (Real.sqrt (24 * t * C_V / ε)) ^ (2 : ℕ) := (Real.sq_sqrt (by positivity)).symm
            _ ≤ K₂' ^ (2 : ℕ) := pow_le_pow_left₀ (Real.sqrt_nonneg _) h1 2
        refine hto.trans ?_
        have hsum_sq : ∑ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ ≤
            (N i : ℝ) * (C_V * (x i) ^ (2 : ℕ) * tail μ (B 0) (x i)) := by
          calc ∑ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ
              ≤ ∑ _a : Fin (N i), V μ (A 0) (B 0) (k : ℝ) (x i) := Finset.sum_le_sum fun a _ => hW_sq_le a
            _ = (N i : ℝ) * V μ (A 0) (B 0) (k : ℝ) (x i) := by simp
            _ ≤ (N i : ℝ) * (C_V * (x i) ^ (2 : ℕ) * tail μ (B 0) (x i)) :=
                mul_le_mul_of_nonneg_left hVi (Nat.cast_nonneg _)
        calc (∑ a : Fin (N i), ∫ ω, (W a ω) ^ (2 : ℕ) ∂μ) / (K₂' * x i) ^ (2 : ℕ)
            ≤ ((N i : ℝ) * (C_V * (x i) ^ (2 : ℕ) * tail μ (B 0) (x i))) / (K₂' * x i) ^ (2 : ℕ) :=
              div_le_div_of_nonneg_right hsum_sq (by positivity)
          _ = ((N i : ℝ) * tail μ (B 0) (x i)) * C_V / K₂' ^ (2 : ℕ) := by field_simp
          _ ≤ (2 * t) * C_V / K₂' ^ (2 : ℕ) := by gcongr
          _ ≤ (2 * t) * C_V / (24 * t * C_V / ε) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hK₂'_sq
          _ = ε / 12 := by field_simp; ring
      have htot : μ.real {ω | ∃ r ≤ N i, K₂ * x i < -(∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω)} ≤
          μ.real E_neg + μ.real E_sm := by
        rw [measureReal_def, measureReal_def, measureReal_def,
          ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
        exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
          ((measure_mono hsub).trans (measure_union_le _ _))
      linarith
    -- Piece 1c: K₃ for maxService B N via N * F(K₃ x) → t * K₃^(-α) < ε / 6
    have hK₃_ex : ∃ K₃ : ℝ, 0 < K₃ ∧ t * K₃ ^ (-α) < ε / 6 := by
      have hlim : Tendsto (fun z : ℝ => t * z ^ (-α)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop (by linarith : 0 < α)).const_mul t
      obtain ⟨K₃, hK₃_pos, hK₃_lt⟩ :=
        ((eventually_gt_atTop (0 : ℝ)).and (hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 6)))).exists
      exact ⟨K₃, hK₃_pos, hK₃_lt⟩
    obtain ⟨K₃, hK₃_pos, hK₃_lt⟩ := hK₃_ex
    have hP1c_ev : ∀ᶠ i in atTop, μ.real (⋃ j : Fin (N i), {ω | K₃ * x i < B (j.1 : ℤ) ω}) ≤ ε / 6 := by
      have hlim : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) (K₃ * x i)) atTop (𝓝 (t * K₃ ^ (-α))) := by
        have h1 := hNF_lim.mul ((regularServiceTail_ratio hF hK₃_pos).comp hx)
        refine h1.congr' ?_
        filter_upwards [hx.eventually (regularServiceTail_pos hF)] with i hFi
        simp only [Function.comp_def]
        field_simp [hFi.ne']
      filter_upwards [hlim.eventually (gt_mem_nhds hK₃_lt)] with i hi
      have h1 : μ (⋃ j : Fin (N i), {ω | K₃ * x i < B (j.1 : ℤ) ω}) ≤
          ∑ j : Fin (N i), μ {ω | K₃ * x i < B (j.1 : ℤ) ω} := measure_iUnion_fintype_le _ _
      have h2 : ∀ j : Fin (N i), μ {ω | K₃ * x i < B (j.1 : ℤ) ω} =
          ENNReal.ofReal (tail μ (B 0) (K₃ * x i)) := fun j => by
        have hsame := (hQ.identDistribB (j.1 : ℤ)).measure_mem_eq (s := Set.Ioi (K₃ * x i)) measurableSet_Ioi
        change μ (B (j.1 : ℤ) ⁻¹' Set.Ioi (K₃ * x i)) = _
        rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tail_nonneg _ _ _)] at hto
      exact hto.trans hi.le
    -- Combine K = K₁ + K₂ + k * K₃ and set l(i) = ⌊(2 * K + 4) * x i⌋₊
    set K : ℝ := K₁ + K₂ + (k : ℝ) * K₃
    have hK_pos : 0 < K := by positivity
    set C_l : ℝ := 2 * K + 4
    have hC_l_pos : 0 < C_l := by positivity
    let l_of : ℕ → ℕ := fun i => ⌊C_l * x i⌋₊
    -- Useful asymptotic facts for Items 1-3:
    -- (a) x * F(x) → 0 and x * F(η x) → 0
    have hxF_lim : Tendsto (fun y : ℝ => y * tail μ (B 0) y) atTop (𝓝 0) := by
      set ζ : ℝ := (α - 1) / 2
      have hζ : 0 < ζ := by dsimp only [ζ]; linarith
      obtain ⟨y₀, hy₀_pos, _, _, C₂, hC₂_pos, hpot⟩ :=
        regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF hζ
      have hlim0 : Tendsto (fun y : ℝ => (tail μ (B 0) y₀ * C₂ * y₀ ^ (α - ζ)) * y ^ (-ζ)) atTop (𝓝 0) := by
        simpa using (tendsto_rpow_neg_atTop hζ).const_mul (tail μ (B 0) y₀ * C₂ * y₀ ^ (α - ζ))
      refine squeeze_zero_norm' ?_ hlim0
      filter_upwards [eventually_ge_atTop y₀, regularServiceTail_pos hF] with y hy hFy
      have hy_pos : 0 < y := lt_of_lt_of_le hy₀_pos hy
      have hu1 : 1 ≤ y / y₀ := (one_le_div hy₀_pos).mpr hy
      have hFy₀_pos : 0 ≤ tail μ (B 0) y₀ := tail_nonneg _ _ _
      have hbd := (hpot y₀ le_rfl (y / y₀) hu1).2
      rw [div_mul_cancel₀ _ hy₀_pos.ne'] at hbd
      have hFy_le : tail μ (B 0) y ≤ tail μ (B 0) y₀ * (C₂ * (y / y₀) ^ (-α + ζ)) := by
        by_cases h0 : tail μ (B 0) y₀ = 0
        · rw [h0, zero_mul]; exact (tail_antitone μ (B 0) hy).trans_eq h0
        · have hpos0 : 0 < tail μ (B 0) y₀ := lt_of_le_of_ne hFy₀_pos (Ne.symm h0)
          linarith [(div_le_iff₀ hpos0).mp hbd]
      rw [Real.norm_of_nonneg (mul_nonneg hy_pos.le (tail_nonneg _ _ _))]
      have hpow_split : (y / y₀) ^ (-α + ζ) = y ^ (-α + ζ) * y₀ ^ (α - ζ) := by
        rw [Real.div_rpow hy_pos.le hy₀_pos.le, div_eq_mul_inv, ← Real.rpow_neg hy₀_pos.le]
        congr 2; ring
      have hpow_y : y * y ^ (-α + ζ) = y ^ (-ζ) := by
        rw [← Real.rpow_one_add' hy_pos.le (by dsimp only [ζ]; linarith)]
        congr 1; dsimp only [ζ]; ring
      calc y * tail μ (B 0) y
          ≤ y * (tail μ (B 0) y₀ * (C₂ * (y / y₀) ^ (-α + ζ))) :=
            mul_le_mul_of_nonneg_left hFy_le hy_pos.le
        _ = (tail μ (B 0) y₀ * C₂ * y₀ ^ (α - ζ)) * (y * y ^ (-α + ζ)) := by rw [hpow_split]; ring
        _ = (tail μ (B 0) y₀ * C₂ * y₀ ^ (α - ζ)) * y ^ (-ζ) := by rw [hpow_y]
    have hlFη_lim : Tendsto (fun i => (l_of i : ℝ) * tail μ (B 0) (η * x i)) atTop (𝓝 0) := by
      have hupper : Tendsto (fun i => (C_l / η) * ((η * x i) * tail μ (B 0) (η * x i))) atTop (𝓝 0) := by
        simpa using (hxF_lim.comp (hx.const_mul_atTop hη)).const_mul (C_l / η)
      refine squeeze_zero_norm' ?_ hupper
      filter_upwards [hx.eventually (eventually_gt_atTop (0 : ℝ))] with i hxi
      rw [Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg _ _ _))]
      have hl_le : (l_of i : ℝ) ≤ C_l * x i := Nat.floor_le (by positivity)
      calc (l_of i : ℝ) * tail μ (B 0) (η * x i)
          ≤ (C_l * x i) * tail μ (B 0) (η * x i) := mul_le_mul_of_nonneg_right hl_le (tail_nonneg _ _ _)
        _ = (C_l / η) * ((η * x i) * tail μ (B 0) (η * x i)) := by field_simp
    have hNFη_lim : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) (η * x i)) atTop (𝓝 (t * η ^ (-α))) := by
      have h1 := hNF_lim.mul ((regularServiceTail_ratio hF hη).comp hx)
      refine h1.congr' ?_
      filter_upwards [hx.eventually (regularServiceTail_pos hF)] with i hFi
      simp only [Function.comp_def]; field_simp [hFi.ne']
    -- Item 1: Chernoff bound on every l-gap interval exceeding K * x
    obtain ⟨lam, hlam_pos, hmgf⟩ := exists_gap_neg_mgf (e := 1 / 2) (by norm_num) hQ
    have hgap_exp_lim : Tendsto (fun i => ((N i : ℝ) + 1) * Real.exp (-(lam / 2) * x i)) atTop (𝓝 0) := by
      -- T(x) = 1 / F(x) ≤ C_p * x^3 eventually (since α < 2, Potter lower with ζ = 1/2 gives α + 1/2 < 3)
      obtain ⟨y₀, hy₀_pos, C₁, hC₁_pos, _, _, hpot⟩ :=
        regularServiceTail_potter_ge_one (by linarith) (tail_antitone μ (B 0)) hF (by norm_num : (0 : ℝ) < 1 / 2)
      obtain ⟨y₁, hy₁_ge, hy₁_Fpos⟩ := ((eventually_ge_atTop y₀).and (regularServiceTail_pos hF)).exists
      have hy₁_pos : 0 < y₁ := lt_of_lt_of_le hy₀_pos hy₁_ge
      set C_T : ℝ := (tail μ (B 0) y₁ * C₁)⁻¹ * y₁ ^ (-α - 1 / 2)
      have hC_T_pos : 0 < C_T := by positivity
      have hpow_exp : Tendsto (fun y : ℝ => (2 * t * C_T + 1) * y ^ (3 : ℕ) * Real.exp (-(lam / 2) * y))
          atTop (𝓝 0) := by
        have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
          (tendsto_id.const_mul_atTop (by positivity : 0 < lam / 2))
        have h2 := h1.const_mul ((2 * t * C_T + 1) / (lam / 2) ^ (3 : ℕ))
        rw [mul_zero] at h2
        refine h2.congr fun y => ?_
        simp only [Function.comp_def, id_eq]
        have heq1 : -(lam / 2 * y) = -(lam / 2) * y := by ring
        rw [heq1, mul_pow]
        field_simp
      refine squeeze_zero_norm' ?_ (hpow_exp.comp hx)
      filter_upwards [hx.eventually (eventually_ge_atTop (max y₁ 1)),
        hN.eventually (gt_mem_nhds (by linarith : t < 2 * t))] with i hxi hNi
      have hxi1 : 1 ≤ x i := le_trans (le_max_right _ _) hxi
      have hxi_y1 : y₁ ≤ x i := le_trans (le_max_left _ _) hxi
      have hxi_pos : 0 < x i := lt_of_lt_of_le zero_lt_one hxi1
      have hbd := (hpot y₁ hy₁_ge (x i / y₁) ((one_le_div hy₁_pos).mpr hxi_y1)).1
      rw [div_mul_cancel₀ _ hy₁_pos.ne'] at hbd
      have hF_lo : tail μ (B 0) y₁ * C₁ * (x i / y₁) ^ (-α - 1 / 2) ≤ tail μ (B 0) (x i) := by
        have := (le_div_iff₀ hy₁_Fpos).mp hbd; linarith
      have hF_pos : 0 < tail μ (B 0) (x i) := lt_of_lt_of_le (by positivity) hF_lo
      have hT_le : critTime μ A B α k (x i) ≤ C_T * (x i) ^ (3 : ℕ) := by
        rw [hT_eq, one_div]
        have hpow_le : (x i) ^ (α + 1 / 2) ≤ (x i) ^ (3 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hxi1 (by norm_num; linarith)
        have hinv_eq : (tail μ (B 0) y₁ * C₁ * (x i / y₁) ^ (-α - 1 / 2))⁻¹ =
            C_T * (x i) ^ (α + 1 / 2) := by
          rw [mul_inv, Real.div_rpow hxi_pos.le hy₁_pos.le, inv_div, div_eq_mul_inv,
            ← Real.rpow_neg hxi_pos.le]
          dsimp only [C_T]
          have h1 : -(-α - 1 / 2) = α + 1 / 2 := by ring
          rw [h1]; ring
        calc (tail μ (B 0) (x i))⁻¹
            ≤ (tail μ (B 0) y₁ * C₁ * (x i / y₁) ^ (-α - 1 / 2))⁻¹ :=
              inv_anti₀ (by positivity) hF_lo
          _ = C_T * (x i) ^ (α + 1 / 2) := hinv_eq
          _ ≤ C_T * (x i) ^ (3 : ℕ) := mul_le_mul_of_nonneg_left hpow_le hC_T_pos.le
      have hT_pos : 0 < critTime μ A B α k (x i) := by rw [hT_eq]; positivity
      have hNi_le : (N i : ℝ) + 1 ≤ (2 * t * C_T + 1) * (x i) ^ (3 : ℕ) := by
        have hN_le : (N i : ℝ) ≤ 2 * t * critTime μ A B α k (x i) := (div_lt_iff₀ hT_pos).mp hNi |>.le
        have h1_le : (1 : ℝ) ≤ (x i) ^ (3 : ℕ) := one_le_pow₀ hxi1
        calc (N i : ℝ) + 1
            ≤ 2 * t * (C_T * (x i) ^ (3 : ℕ)) + (x i) ^ (3 : ℕ) :=
              add_le_add (hN_le.trans (mul_le_mul_of_nonneg_left hT_le (by positivity))) h1_le
          _ = (2 * t * C_T + 1) * (x i) ^ (3 : ℕ) := by ring
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_right hNi_le (Real.exp_pos _).le
    have hPgap_ev : ∀ᶠ i in atTop,
        μ.real (⋃ j : Fin (N i + 1), {ω | ∑ a ∈ Finset.Ico j.1 (j.1 + l_of i), A (a : ℤ) ω ≤ K * x i}) ≤ ε / 10 := by
      filter_upwards [hx.eventually (eventually_ge_atTop (1 : ℝ)),
        hgap_exp_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 10))] with i hxi hexp
      have h1 : μ (⋃ j : Fin (N i + 1), {ω | ∑ a ∈ Finset.Ico j.1 (j.1 + l_of i), A (a : ℤ) ω ≤ K * x i}) ≤
          ∑ j : Fin (N i + 1), μ {ω | ∑ a ∈ Finset.Ico j.1 (j.1 + l_of i), A (a : ℤ) ω ≤ K * x i} :=
        measure_iUnion_fintype_le _ _
      have h2 : ∀ j : Fin (N i + 1),
          μ {ω | ∑ a ∈ Finset.Ico j.1 (j.1 + l_of i), A (a : ℤ) ω ≤ K * x i} ≤
            ENNReal.ofReal (Real.exp (-(lam / 2) * x i)) := fun j => by
        let S : Finset ℤ := (Finset.Ico j.1 (j.1 + l_of i)).map ⟨fun a : ℕ => (a : ℤ), Nat.cast_injective⟩
        have hS_sum : ∀ ω, ∑ a ∈ S, A a ω = ∑ a ∈ Finset.Ico j.1 (j.1 + l_of i), A (a : ℤ) ω := fun ω => by
          dsimp only [S]; rw [Finset.sum_map]; rfl
        have hS_card : S.card = l_of i := by
          dsimp only [S]; rw [Finset.card_map, Nat.card_Ico, Nat.add_sub_cancel_left]
        have hsub_lt : {ω | ∑ a ∈ Finset.Ico j.1 (j.1 + l_of i), A (a : ℤ) ω ≤ K * x i} ⊆
            {ω | ∑ a ∈ S, A a ω < K * x i + 1} := fun ω hω => by
          rw [Set.mem_setOf_eq, hS_sum]; linarith [Set.mem_setOf_eq.mp hω]
        have hch := (measure_mono hsub_lt).trans (chernoff_interval_gaps hlam_pos hQ hmgf S (t := K * x i + 1))
        rw [hS_card] at hch
        refine hch.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_))
        have hl_gt : (2 * K + 3) * x i ≤ (l_of i : ℝ) := by
          have hfl : C_l * x i - 1 < (l_of i : ℝ) := Nat.sub_one_lt_floor _
          dsimp only [C_l] at hfl; linarith
        have hcoef : -lam + 1 / 2 * lam / 2 = -(3 / 4) * lam := by ring
        rw [hcoef]
        have hmul_le : (l_of i : ℝ) * (-(3 / 4) * lam) ≤ ((2 * K + 3) * x i) * (-(3 / 4) * lam) :=
          mul_le_mul_of_nonpos_right hl_gt (by linarith)
        have hfinal : lam * (K * x i + 1) + ((2 * K + 3) * x i) * (-(3 / 4) * lam) ≤ -(lam / 2) * x i := by
          have hident : lam * (K * x i + 1) + ((2 * K + 3) * x i) * (-(3 / 4) * lam) - (-(lam / 2) * x i) =
              -lam * ((K / 2 + 3 / 4) * x i + (x i - 1)) := by ring
          have hinner : 0 ≤ (K / 2 + 3 / 4) * x i + (x i - 1) := by nlinarith
          have hpos_rhs : 0 ≤ lam * ((K / 2 + 3 / 4) * x i + (x i - 1)) := mul_nonneg hlam_pos.le hinner
          linarith
        linarith
      have h3 := h1.trans (Finset.sum_le_sum fun j _ => h2 j)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h3
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hto
      push_cast at hto
      exact hto.trans hexp.le
    -- Item 2a: no two services > η x within l_of i steps
    have hPsep_ev : ∀ᶠ i in atTop,
        μ.real (⋃ i₁ : Fin (N i), ⋃ d : Fin (l_of i),
          {ω | η * x i < B (i₁.1 : ℤ) ω ∧ η * x i < B ((i₁.1 + 1 + d.1 : ℕ) : ℤ) ω}) ≤ ε / 10 := by
      have hprod_lim : Tendsto (fun i => ((N i : ℝ) * tail μ (B 0) (η * x i)) *
          ((l_of i : ℝ) * tail μ (B 0) (η * x i))) atTop (𝓝 0) := by
        simpa using hNFη_lim.mul hlFη_lim
      filter_upwards [hprod_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 10))] with i hi
      have h1 : μ (⋃ i₁ : Fin (N i), ⋃ d : Fin (l_of i),
            {ω | η * x i < B (i₁.1 : ℤ) ω ∧ η * x i < B ((i₁.1 + 1 + d.1 : ℕ) : ℤ) ω}) ≤
          ∑ i₁ : Fin (N i), ∑ d : Fin (l_of i),
            μ {ω | η * x i < B (i₁.1 : ℤ) ω ∧ η * x i < B ((i₁.1 + 1 + d.1 : ℕ) : ℤ) ω} :=
        (measure_iUnion_fintype_le _ _).trans (Finset.sum_le_sum fun _ _ => measure_iUnion_fintype_le _ _)
      have h2 : ∀ (i₁ : Fin (N i)) (d : Fin (l_of i)),
          μ {ω | η * x i < B (i₁.1 : ℤ) ω ∧ η * x i < B ((i₁.1 + 1 + d.1 : ℕ) : ℤ) ω} =
            ENNReal.ofReal (tail μ (B 0) (η * x i) * tail μ (B 0) (η * x i)) := fun i₁ d => by
        have hne : (i₁.1 : ℤ) ≠ ((i₁.1 + 1 + d.1 : ℕ) : ℤ) := by omega
        have hind := (hQ.independent.precomp (g := Sum.inr) Sum.inr_injective).indepFun hne
        have hm := hind.measure_inter_preimage_eq_mul (Set.Ioi (η * x i)) (Set.Ioi (η * x i))
          measurableSet_Ioi measurableSet_Ioi
        dsimp only [Function.comp_def, Sum.elim_inr] at hm
        have hset : {ω | η * x i < B (i₁.1 : ℤ) ω ∧ η * x i < B ((i₁.1 + 1 + d.1 : ℕ) : ℤ) ω} =
            (B (i₁.1 : ℤ) ⁻¹' Set.Ioi (η * x i)) ∩ (B ((i₁.1 + 1 + d.1 : ℕ) : ℤ) ⁻¹' Set.Ioi (η * x i)) := rfl
        rw [hset, hm,
          (hQ.identDistribB (i₁.1 : ℤ)).measure_mem_eq measurableSet_Ioi,
          (hQ.identDistribB ((i₁.1 + 1 + d.1 : ℕ) : ℤ)).measure_mem_eq measurableSet_Ioi]
        unfold tail
        rw [ENNReal.ofReal_mul (ENNReal.toReal_nonneg),
          ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top)) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (mul_nonneg (tail_nonneg _ _ _) (tail_nonneg _ _ _))] at hto
      have heq : (N i : ℝ) * ((l_of i : ℝ) * (tail μ (B 0) (η * x i) * tail μ (B 0) (η * x i))) =
          ((N i : ℝ) * tail μ (B 0) (η * x i)) * ((l_of i : ℝ) * tail μ (B 0) (η * x i)) := by ring
      rw [heq] at hto
      exact hto.trans hi.le
    -- Item 2b: no service > η x in the last l_of i steps
    have hPlast_ev : ∀ᶠ i in atTop,
        μ.real (⋃ j ∈ Finset.Ico (N i - l_of i) (N i), {ω | η * x i < B (j : ℤ) ω}) ≤ ε / 10 := by
      filter_upwards [hlFη_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 10))] with i hi
      have h1 : μ (⋃ j ∈ Finset.Ico (N i - l_of i) (N i), {ω | η * x i < B (j : ℤ) ω}) ≤
          ∑ j ∈ Finset.Ico (N i - l_of i) (N i), μ {ω | η * x i < B (j : ℤ) ω} :=
        measure_biUnion_finset_le _ _
      have h2 : ∀ j ∈ Finset.Ico (N i - l_of i) (N i),
          μ {ω | η * x i < B (j : ℤ) ω} = ENNReal.ofReal (tail μ (B 0) (η * x i)) := fun j _ => by
        have hsame := (hQ.identDistribB (j : ℤ)).measure_mem_eq (s := Set.Ioi (η * x i)) measurableSet_Ioi
        change μ (B (j : ℤ) ⁻¹' Set.Ioi (η * x i)) = _
        rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul] at h1
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tail_nonneg _ _ _)] at hto
      have hcard : ((Finset.Ico (N i - l_of i) (N i)).card : ℝ) ≤ (l_of i : ℝ) := by
        rw [Nat.card_Ico]; exact_mod_cast (by omega : N i - (N i - l_of i) ≤ l_of i)
      exact (hto.trans (mul_le_mul_of_nonneg_right hcard (tail_nonneg _ _ _))).trans hi.le
    -- Item 3a: no gap A_i > (η / (2 k)) * x in [0, N i)
    have hPA_ev : ∀ᶠ i in atTop,
        μ.real (⋃ j : Fin (N i), {ω | (η / 2) * x i < (k : ℝ) * A (j.1 : ℤ) ω}) ≤ ε / 10 := by
      have hηk_pos : 0 < η / (2 * (k : ℝ)) := by positivity
      have hlim : Tendsto (fun i => (N i : ℝ) * tail μ (A 0) ((η / (2 * (k : ℝ))) * x i)) atTop (𝓝 0) := by
        have hNFηk : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) ((η / (2 * (k : ℝ))) * x i))
            atTop (𝓝 (t * (η / (2 * (k : ℝ))) ^ (-α))) := by
          have h1 := hNF_lim.mul ((regularServiceTail_ratio hF hηk_pos).comp hx)
          refine h1.congr' ?_
          filter_upwards [hx.eventually (regularServiceTail_pos hF)] with i hFi
          simp only [Function.comp_def]; field_simp [hFi.ne']
        have hmul := hNFηk.mul (hlight.comp (hx.const_mul_atTop hηk_pos))
        rw [mul_zero] at hmul
        refine hmul.congr' ?_
        filter_upwards [(hx.const_mul_atTop hηk_pos).eventually (regularServiceTail_pos hF)] with i hFi
        have hFi' : 0 < tail μ (B 0) (η * x i / (2 * (k : ℝ))) := by
          have heq : η / (2 * (k : ℝ)) * x i = η * x i / (2 * (k : ℝ)) := by ring
          simpa only [Function.comp_def, heq] using hFi
        simp only [Function.comp_def]
        have heq2 : η / (2 * (k : ℝ)) * x i = η * x i / (2 * (k : ℝ)) := by ring
        rw [heq2]; field_simp [hFi'.ne']
      filter_upwards [hlim.eventually (gt_mem_nhds (by positivity : 0 < ε / 10))] with i hi
      have h1 : μ (⋃ j : Fin (N i), {ω | (η / 2) * x i < (k : ℝ) * A (j.1 : ℤ) ω}) ≤
          ∑ j : Fin (N i), μ {ω | (η / 2) * x i < (k : ℝ) * A (j.1 : ℤ) ω} := measure_iUnion_fintype_le _ _
      have h2 : ∀ j : Fin (N i), μ {ω | (η / 2) * x i < (k : ℝ) * A (j.1 : ℤ) ω} =
          ENNReal.ofReal (tail μ (A 0) ((η / (2 * (k : ℝ))) * x i)) := fun j => by
        have hset : {ω | (η / 2) * x i < (k : ℝ) * A (j.1 : ℤ) ω} =
            A (j.1 : ℤ) ⁻¹' Set.Ioi ((η / (2 * (k : ℝ))) * x i) := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]
          rw [show (η / (2 * (k : ℝ))) * x i = ((η / 2) * x i) / (k : ℝ) by ring, div_lt_iff₀ hk_pos, mul_comm (A _ ω)]
        rw [hset, (hQ.identDistribA (j.1 : ℤ)).measure_mem_eq measurableSet_Ioi]
        unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tail_nonneg _ _ _)] at hto
      exact hto.trans hi.le
    -- Item 3b: for each j < N i with B_j > η x, no prefix sum of length ≤ l_of i after j exceeds (η / 2) x
    have hPjump_ev : ∀ᶠ i in atTop,
        μ.real (⋃ j : Fin (N i),
          {ω | η * x i < B (j.1 : ℤ) ω ∧
            ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B ((j.1 + 1 + a : ℕ) : ℤ) ω|}) ≤
          ε / 10 := by
      have hsh := short_horizon_prefix_small hk hα hC_l_pos (by positivity : 0 < η / 2) hQ hF hlight
      have hprod_lim : Tendsto (fun i => ((N i : ℝ) * tail μ (B 0) (η * x i)) *
          μ.real {ω | ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω|})
          atTop (𝓝 0) := by
        simpa using hNFη_lim.mul (hsh.comp hx)
      filter_upwards [hprod_lim.eventually (gt_mem_nhds (by positivity : 0 < ε / 10))] with i hi
      have h1 : μ (⋃ j : Fin (N i),
            {ω | η * x i < B (j.1 : ℤ) ω ∧
              ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B ((j.1 + 1 + a : ℕ) : ℤ) ω|}) ≤
          ∑ j : Fin (N i), μ {ω | η * x i < B (j.1 : ℤ) ω ∧
              ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B ((j.1 + 1 + a : ℕ) : ℤ) ω|} :=
        measure_iUnion_fintype_le _ _
      have h2 : ∀ j : Fin (N i),
          μ {ω | η * x i < B (j.1 : ℤ) ω ∧
              ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B ((j.1 + 1 + a : ℕ) : ℤ) ω|} =
            ENNReal.ofReal (tail μ (B 0) (η * x i) *
              μ.real {ω | ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω|}) := fun j => by
        -- Pair `(A j, B j)` is independent of `{(A (j+1+a), B (j+1+a)) : a < l_of i}`!
        let idx : Fin (l_of i + 1) → ℤ := fun u => ((j.1 + u.1 : ℕ) : ℤ)
        have hidx_inj : Function.Injective idx := fun u₁ u₂ h => Fin.ext (by dsimp only [idx] at h; omega)
        have hpairs := queueInput_iIndepFun_pairs hQ (idx := idx) hidx_inj
        let S₀ : Finset (Fin (l_of i + 1)) := {0}
        let S₁ : Finset (Fin (l_of i + 1)) := Finset.univ.erase 0
        have hdisj : Disjoint S₀ S₁ := by simp [S₀, S₁]
        have hpair_meas : ∀ u : Fin (l_of i + 1), Measurable (fun ω => (A (idx u) ω, B (idx u) ω)) := fun u =>
          (hQ.measurableA _).prodMk (hQ.measurableB _)
        have hind_fin := hpairs.indepFun_finset S₀ S₁ hdisj hpair_meas
        -- Project S₀ to B j and S₁ to the tuple of l_of i pairs
        let φ₀ : (∀ u : S₀, ℝ × ℝ) → ℝ := fun f => (f ⟨0, by simp [S₀]⟩).2
        let φ₁ : (∀ u : S₁, ℝ × ℝ) → (Fin (l_of i) → ℝ × ℝ) := fun f a =>
          f ⟨⟨a.1 + 1, by omega⟩, by simp [S₁]⟩
        have hφ₀_m : Measurable φ₀ := measurable_snd.comp (measurable_pi_apply _)
        have hφ₁_m : Measurable φ₁ := measurable_pi_lambda _ fun a => measurable_pi_apply _
        have hind_B_blk : IndepFun (B (j.1 : ℤ))
            (fun ω => (fun a : Fin (l_of i) => (A ((j.1 + 1 + a.1 : ℕ) : ℤ) ω, B ((j.1 + 1 + a.1 : ℕ) : ℤ) ω))) μ := by
          refine (hind_fin.comp hφ₀_m hφ₁_m).congr (ae_of_all _ fun ω => ?_) (ae_of_all _ fun ω => ?_)
          · simp [φ₀, idx]
          · funext a; simp only [Function.comp_def, φ₁, idx]; congr 2 <;> omega
        let E_blk : Set (Fin (l_of i) → ℝ × ℝ) :=
          {v | ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r,
            if ha : a < l_of i then (v ⟨a, ha⟩).2 - (k : ℝ) * (v ⟨a, ha⟩).1 else 0|}
        have hE_blk_m : MeasurableSet E_blk := by
          have hrew : E_blk = ⋃ r : Fin (l_of i + 1),
              {v : Fin (l_of i) → ℝ × ℝ | (η / 2) * x i < |∑ a ∈ Finset.range r.1,
                if ha : a < l_of i then (v ⟨a, ha⟩).2 - (k : ℝ) * (v ⟨a, ha⟩).1 else 0|} := by
            ext v; simp only [E_blk, Set.mem_setOf_eq, Set.mem_iUnion]
            exact ⟨fun ⟨r, hr, h⟩ => ⟨⟨r, Nat.lt_succ_of_le hr⟩, h⟩, fun ⟨r, h⟩ => ⟨r.1, Nat.le_of_lt_succ r.2, h⟩⟩
          rw [hrew]
          refine MeasurableSet.iUnion fun r => measurableSet_lt measurable_const ?_
          refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun a _ => ?_)
          by_cases ha : a < l_of i
          · simp only [ha, ↓reduceDIte]
            exact (measurable_snd.comp (measurable_pi_apply _)).sub
              (measurable_const.mul (measurable_fst.comp (measurable_pi_apply _)))
          · simp only [ha, ↓reduceDIte]; exact measurable_const
        have hset : {ω | η * x i < B (j.1 : ℤ) ω ∧
              ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B ((j.1 + 1 + a : ℕ) : ℤ) ω|} =
            (B (j.1 : ℤ) ⁻¹' Set.Ioi (η * x i)) ∩
            ((fun ω => fun a : Fin (l_of i) => (A ((j.1 + 1 + a.1 : ℕ) : ℤ) ω, B ((j.1 + 1 + a.1 : ℕ) : ℤ) ω)) ⁻¹' E_blk) := by
          ext ω; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi, E_blk]
          constructor <;> rintro ⟨hB, r, hr, hgt⟩ <;> refine ⟨hB, r, hr, ?_⟩
          · convert hgt using 2; refine Finset.sum_congr rfl fun a ha => ?_
            have ha' : a < l_of i := lt_of_lt_of_le (Finset.mem_range.mp ha) hr
            simp [ha', netInc]
          · convert hgt using 2; refine Finset.sum_congr rfl fun a ha => ?_
            have ha' : a < l_of i := lt_of_lt_of_le (Finset.mem_range.mp ha) hr
            simp [ha', netInc]
        rw [hset, hind_B_blk.measure_inter_preimage_eq_mul _ _ measurableSet_Ioi hE_blk_m,
          (hQ.identDistribB (j.1 : ℤ)).measure_mem_eq measurableSet_Ioi]
        -- Shift invariance of the l_of i-tuple of pairs
        have hshift_id : IdentDistrib
            (fun ω => fun a : Fin (l_of i) => (A ((j.1 + 1 + a.1 : ℕ) : ℤ) ω, B ((j.1 + 1 + a.1 : ℕ) : ℤ) ω))
            (fun ω => fun a : Fin (l_of i) => (A (a.1 : ℤ) ω, B (a.1 : ℤ) ω)) μ μ := by
          have h1 := queueInput_iIndepFun_pairs hQ (idx := fun a : Fin (l_of i) => ((j.1 + 1 + a.1 : ℕ) : ℤ))
            (fun a b h => Fin.ext (by dsimp only at h; omega))
          have h2 := queueInput_iIndepFun_pairs hQ (idx := fun a : Fin (l_of i) => (a.1 : ℤ))
            (fun a b h => Fin.ext (by dsimp only at h; omega))
          have hm1 : ∀ a : Fin (l_of i), Measurable (fun ω => (A ((j.1 + 1 + a.1 : ℕ) : ℤ) ω, B ((j.1 + 1 + a.1 : ℕ) : ℤ) ω)) :=
            fun a => (hQ.measurableA _).prodMk (hQ.measurableB _)
          have hm2 : ∀ a : Fin (l_of i), Measurable (fun ω => (A (a.1 : ℤ) ω, B (a.1 : ℤ) ω)) :=
            fun a => (hQ.measurableA _).prodMk (hQ.measurableB _)
          refine ⟨(measurable_pi_lambda _ hm1).aemeasurable, (measurable_pi_lambda _ hm2).aemeasurable, ?_⟩
          rw [(iIndepFun_iff_map_fun_eq_pi_map (fun a => (hm1 a).aemeasurable)).mp h1,
              (iIndepFun_iff_map_fun_eq_pi_map (fun a => (hm2 a).aemeasurable)).mp h2]
          congr 1; funext a
          exact ((queueInput_identDistrib_pair hQ _).trans (queueInput_identDistrib_pair hQ _).symm).map_eq
        rw [hshift_id.measure_mem_eq hE_blk_m]
        have hset0 : ((fun ω => fun a : Fin (l_of i) => (A (a.1 : ℤ) ω, B (a.1 : ℤ) ω)) ⁻¹' E_blk) =
            {ω | ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω|} := by
          ext ω; simp only [Set.mem_preimage, Set.mem_setOf_eq, E_blk]
          constructor <;> rintro ⟨r, hr, hgt⟩ <;> refine ⟨r, hr, ?_⟩
          · convert hgt using 2; refine Finset.sum_congr rfl fun a ha => ?_
            have ha' : a < l_of i := lt_of_lt_of_le (Finset.mem_range.mp ha) hr
            simp [ha', netInc]
          · convert hgt using 2; refine Finset.sum_congr rfl fun a ha => ?_
            have ha' : a < l_of i := lt_of_lt_of_le (Finset.mem_range.mp ha) hr
            simp [ha', netInc]
        rw [hset0]
        unfold tail
        rw [ENNReal.ofReal_mul (ENNReal.toReal_nonneg),
          ENNReal.ofReal_toReal (measure_ne_top μ _),
          measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
      simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
      have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
        ENNReal.toReal_ofReal (mul_nonneg (tail_nonneg _ _ _) measureReal_nonneg), ← mul_assoc] at hto
      exact hto.trans hi.le
    -- Combine all 7 bad events via det_critical_total_to_min!
    filter_upwards [hx.eventually (eventually_gt_atTop (0 : ℝ)), hP1a_ev, hP1b_ev, hP1c_ev,
      hPgap_ev, hPsep_ev, hPlast_ev, hPA_ev, hPjump_ev]
      with i hxi h1a h1b h1c hgap hsep hlast hA hjump
    let B1a : Set Ω := {ω | K₁ * x i < maxPrefix k (N i) A B ω}
    let B1b : Set Ω := {ω | ∃ r ≤ N i, K₂ * x i < -(∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω)}
    let B1c : Set Ω := ⋃ j : Fin (N i), {ω | K₃ * x i < B (j.1 : ℤ) ω}
    let Bgap : Set Ω := ⋃ j : Fin (N i + 1), {ω | ∑ a ∈ Finset.Ico j.1 (j.1 + l_of i), A (a : ℤ) ω ≤ K * x i}
    let Bsep : Set Ω := ⋃ i₁ : Fin (N i), ⋃ d : Fin (l_of i),
      {ω | η * x i < B (i₁.1 : ℤ) ω ∧ η * x i < B ((i₁.1 + 1 + d.1 : ℕ) : ℤ) ω}
    let Blast : Set Ω := ⋃ j ∈ Finset.Ico (N i - l_of i) (N i), {ω | η * x i < B (j : ℤ) ω}
    let BA : Set Ω := ⋃ j : Fin (N i), {ω | (η / 2) * x i < (k : ℝ) * A (j.1 : ℤ) ω}
    let Bjump : Set Ω := ⋃ j : Fin (N i),
      {ω | η * x i < B (j.1 : ℤ) ω ∧
        ∃ r ≤ l_of i, (η / 2) * x i < |∑ a ∈ Finset.range r, netInc k A B ((j.1 + 1 + a : ℕ) : ℤ) ω|}
    let Bnn : Set Ω := {ω | ¬ ((∀ j : ℤ, 0 ≤ A j ω) ∧ (∀ j : ℤ, 0 ≤ B j ω))}
    have hsub : {ω | δ * x i < |(k : ℝ) * critWait k (N i) A B ω -
        maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} ⊆
        B1a ∪ B1b ∪ B1c ∪ Bgap ∪ Bsep ∪ Blast ∪ BA ∪ Bjump ∪ Bnn := by
      intro ω hω
      by_contra hnot
      simp only [Set.mem_union, not_or] at hnot
      rcases hnot with ⟨⟨⟨⟨⟨⟨⟨⟨hn1a, hn1b⟩, hn1c⟩, hngap⟩, hnsep⟩, hnlast⟩, hnA⟩, hnjump⟩, hnnn⟩
      have hnn : (∀ j : ℤ, 0 ≤ A j ω) ∧ (∀ j : ℤ, 0 ≤ B j ω) := by
        by_contra hbad; exact hnnn hbad
      -- Verify the 5 hypotheses of det_critical_total_to_min!
      have htot_ω : ∀ j ≤ N i, (runFrom (fun a => A (a : ℤ) ω) (fun a => B (a : ℤ) ω) (List.replicate k 0) j).sum ≤ K * x i := by
        intro j hjN
        have hhi := runFrom_empty_sum_le_maxSuffix_add (fun a => A (a : ℤ) ω) (fun a => B (a : ℤ) ω) k hk
          (fun a => hnn.1 (a : ℤ)) (fun a => hnn.2 (a : ℤ)) j
        have hmaxB_j : maxService (fun a => B (a : ℤ) ω) j ≤ K₃ * x i := by
          simp only [B1c, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hn1c
          have haux : ∀ r ≤ N i, maxService (fun a => B (a : ℤ) ω) r ≤ K₃ * x i := fun r hr => by
            induction r with
            | zero => simp [maxService]; positivity
            | succ t iht => simp only [maxService]; exact max_le (iht (by omega)) (hn1c ⟨t, by omega⟩)
          exact haux j hjN
        have hR_le : maxSuffix k (fun a => A (a : ℤ) ω) (fun a => B (a : ℤ) ω) j ≤ K₁ * x i + K₂ * x i := by
          unfold maxSuffix
          refine Finset.sup'_le _ _ fun r hr => ?_
          have hrj : r ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hr)
          have hrN : r ≤ N i := hrj.trans hjN
          have hsuf_eq : suffixSum k (fun a => A (a : ℤ) ω) (fun a => B (a : ℤ) ω) r j =
              (∑ a ∈ Finset.range j, netInc k A B (a : ℤ) ω) - ∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω := by
            unfold suffixSum netInc
            have h1 := Finset.sum_range_add_sum_Ico (fun a => B (a : ℤ) ω - (k : ℝ) * A (a : ℤ) ω) hrj
            linarith
          have hSj_le : ∑ a ∈ Finset.range j, netInc k A B (a : ℤ) ω ≤ K₁ * x i := by
            have h1 : ∑ a ∈ Finset.range j, netInc k A B (a : ℤ) ω ≤ maxPrefix k (N i) A B ω := by
              unfold maxPrefix
              exact Finset.le_sup' (fun q => ∑ a ∈ Finset.range q, netInc k A B (a : ℤ) ω)
                (Finset.mem_range.mpr (Nat.lt_succ_of_le hjN))
            have h2 : maxPrefix k (N i) A B ω ≤ K₁ * x i := not_lt.mp hn1a
            exact h1.trans h2
          have hSr_ge : -(∑ a ∈ Finset.range r, netInc k A B (a : ℤ) ω) ≤ K₂ * x i := by
            simp only [B1b, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hn1b
            exact hn1b r hrN
          linarith
        have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hterm : ((k - 1 : ℕ) : ℝ) * maxService (fun a => B (a : ℤ) ω) j ≤ (k : ℝ) * (K₃ * x i) :=
          (mul_le_mul_of_nonneg_left hmaxB_j (Nat.cast_nonneg _)).trans
            (mul_le_mul_of_nonneg_right hk1_le (by positivity))
        dsimp only [K]; linarith
      have hgap_ω : ∀ j, j + l_of i ≤ N i → K * x i < ∑ a ∈ Finset.Ico j (j + l_of i), A (a : ℤ) ω := by
        intro j hj
        simp only [Bgap, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_le] at hngap
        exact hngap ⟨j, by omega⟩
      have hsep_ω : ∀ i₁ < N i, ∀ i₂ < N i, i₁ ≠ i₂ → η * x i < B (i₁ : ℤ) ω → η * x i < B (i₂ : ℤ) ω →
          ¬ (i₁ ≤ i₂ + l_of i ∧ i₂ ≤ i₁ + l_of i) := by
        intro i₁ hi₁ i₂ hi₂ hne hB1 hB2 ⟨h12, h21⟩
        simp only [Bsep, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and] at hnsep
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hd : i₂ - i₁ - 1 < l_of i := by omega
          have heq : i₁ + 1 + (i₂ - i₁ - 1) = i₂ := by omega
          exact hnsep ⟨i₁, hi₁⟩ ⟨i₂ - i₁ - 1, hd⟩ hB1 (by rwa [heq])
        · have hd : i₁ - i₂ - 1 < l_of i := by omega
          have heq : i₂ + 1 + (i₁ - i₂ - 1) = i₁ := by omega
          exact hnsep ⟨i₂, hi₂⟩ ⟨i₁ - i₂ - 1, hd⟩ hB2 (by rwa [heq])
      have hlast_ω : ∀ j < N i, N i ≤ j + l_of i → B (j : ℤ) ω ≤ η * x i := by
        intro j hj hjl
        simp only [Blast, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnlast
        exact hnlast j (Finset.mem_Ico.mpr ⟨by omega, hj⟩)
      have hjump_ω : ∀ j < N i, η * x i < B (j : ℤ) ω → ∀ m ≤ N i, j < m → m ≤ j + l_of i →
          |suffixSum k (fun a => A (a : ℤ) ω) (fun a => B (a : ℤ) ω) j m - B (j : ℤ) ω| ≤ η * x i := by
        intro j hj hBj m hmN hjm hmj
        simp only [BA, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnA
        simp only [Bjump, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_and, not_lt] at hnjump
        have hAj : (k : ℝ) * A (j : ℤ) ω ≤ (η / 2) * x i := hnA ⟨j, hj⟩
        have hr_le : m - (j + 1) ≤ l_of i := by omega
        have hsum_bd := hnjump ⟨j, hj⟩ hBj (m - (j + 1)) hr_le
        have hsuf_decomp : suffixSum k (fun a => A (a : ℤ) ω) (fun a => B (a : ℤ) ω) j m - B (j : ℤ) ω =
            -((k : ℝ) * A (j : ℤ) ω) +
              ∑ a ∈ Finset.range (m - (j + 1)), netInc k A B ((j + 1 + a : ℕ) : ℤ) ω := by
          unfold suffixSum
          have hIco : Finset.Ico j m = insert j (Finset.Ico (j + 1) m) := by
            ext a; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp)]
          have hshift : ∑ a ∈ Finset.Ico (j + 1) m, (B (a : ℤ) ω - (k : ℝ) * A (a : ℤ) ω) =
              ∑ a ∈ Finset.range (m - (j + 1)), netInc k A B ((j + 1 + a : ℕ) : ℤ) ω := by
            refine Finset.sum_bij (fun a _ => a - (j + 1)) ?_ ?_ ?_ ?_
            · intro a ha; rw [Finset.mem_range]; have := Finset.mem_Ico.mp ha; omega
            · intro a₁ ha₁ a₂ ha₂ h; have h1 := Finset.mem_Ico.mp ha₁; have h2 := Finset.mem_Ico.mp ha₂; omega
            · intro a ha; refine ⟨j + 1 + a, Finset.mem_Ico.mpr ⟨by omega, by have := Finset.mem_range.mp ha; omega⟩, by omega⟩
            · intro a ha; have h1 := Finset.mem_Ico.mp ha; unfold netInc
              have heq_a : ((j + 1 + (a - (j + 1)) : ℕ) : ℤ) = (a : ℤ) := by exact_mod_cast (by omega : j + 1 + (a - (j + 1)) = a)
              rw [heq_a]
          rw [hshift]; ring
        rw [hsuf_decomp]
        calc |-((k : ℝ) * A (j : ℤ) ω) + ∑ a ∈ Finset.range (m - (j + 1)), netInc k A B ((j + 1 + a : ℕ) : ℤ) ω|
            ≤ |-((k : ℝ) * A (j : ℤ) ω)| + |∑ a ∈ Finset.range (m - (j + 1)), netInc k A B ((j + 1 + a : ℕ) : ℤ) ω| :=
              abs_add_le _ _
          _ = (k : ℝ) * A (j : ℤ) ω + |∑ a ∈ Finset.range (m - (j + 1)), netInc k A B ((j + 1 + a : ℕ) : ℤ) ω| := by
              rw [abs_neg, abs_of_nonneg (mul_nonneg hk_pos.le (hnn.1 (j : ℤ)))]
          _ ≤ (η / 2) * x i + (η / 2) * x i := add_le_add hAj hsum_bd
          _ = η * x i := by ring
      have hdet := det_critical_total_to_min hk hK_pos hη hxi
        (fun a => A (a : ℤ) ω) (fun a => B (a : ℤ) ω) (fun a => hnn.1 (a : ℤ)) (fun a => hnn.2 (a : ℤ))
        htot_ω hgap_ω hsep_ω hlast_ω hjump_ω
      have hδη : (2 * (k : ℝ) + 1) * η * x i = δ * x i := by dsimp only [η]; field_simp
      rw [hδη] at hdet
      have hω' : δ * x i < |(k : ℝ) * critWait k (N i) A B ω -
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)| := hω
      unfold critWait critVec at hω'
      linarith
    have hμ_le : μ {ω | δ * x i < |(k : ℝ) * critWait k (N i) A B ω -
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} ≤
        μ B1a + μ B1b + μ B1c + μ Bgap + μ Bsep + μ Blast + μ BA + μ Bjump + μ Bnn := by
      have hstep := measure_mono (μ := μ) hsub
      calc _ ≤ μ (B1a ∪ B1b ∪ B1c ∪ Bgap ∪ Bsep ∪ Blast ∪ BA ∪ Bjump) + μ Bnn :=
            hstep.trans (measure_union_le _ _)
        _ ≤ μ (B1a ∪ B1b ∪ B1c ∪ Bgap ∪ Bsep ∪ Blast ∪ BA) + μ Bjump + μ Bnn := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ (B1a ∪ B1b ∪ B1c ∪ Bgap ∪ Bsep ∪ Blast) + μ BA + μ Bjump + μ Bnn := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ (B1a ∪ B1b ∪ B1c ∪ Bgap ∪ Bsep) + μ Blast + μ BA + μ Bjump + μ Bnn := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ (B1a ∪ B1b ∪ B1c ∪ Bgap) + μ Bsep + μ Blast + μ BA + μ Bjump + μ Bnn := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ (B1a ∪ B1b ∪ B1c) + μ Bgap + μ Bsep + μ Blast + μ BA + μ Bjump + μ Bnn := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ (B1a ∪ B1b) + μ B1c + μ Bgap + μ Bsep + μ Blast + μ BA + μ Bjump + μ Bnn := by
            gcongr; exact measure_union_le _ _
        _ ≤ μ B1a + μ B1b + μ B1c + μ Bgap + μ Bsep + μ Blast + μ BA + μ Bjump + μ Bnn := by
            gcongr; exact measure_union_le _ _
    rw [show μ Bnn = 0 from hnull, add_zero] at hμ_le
    have hne : ∀ s : Set Ω, μ s ≠ ∞ := fun s => measure_ne_top μ s
    have hto := ENNReal.toReal_mono (by simp [ENNReal.add_eq_top, hne]) hμ_le
    repeat rw [ENNReal.toReal_add (by simp [ENNReal.add_eq_top, hne]) (hne _)] at hto
    simp only [measureReal_def] at h1a h1b h1c hgap hsep hlast hA hjump ⊢
    linarith
  · -- Case α ≥ 2: |k D_N - R_N| ≤ k * maxService B N, and N * F(δ x / k) → 0!
    have hα_ge2 : 2 ≤ α := not_lt.mp hα2
    have hV_pos := V_pos_eventually hk hα hQ hF hlight
    have hx2F_oV := V_x_sq_F_littleO hk hα_ge2 hQ hF hlight
    have hNF_lim : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) ((δ / (k : ℝ)) * x i)) atTop (𝓝 0) := by
      have hNF0 : Tendsto (fun i => (N i : ℝ) * tail μ (B 0) (x i)) atTop (𝓝 0) := by
        have hprod := hN.mul (hx2F_oV.comp hx)
        rw [mul_zero] at hprod
        refine hprod.congr' ?_
        filter_upwards [hx.eventually hV_pos, hx.eventually (eventually_gt_atTop (0 : ℝ))] with i hVi hxi
        dsimp only [Function.comp_def]; unfold critTime T; simp [hα2]; field_simp
      have hrat := (regularServiceTail_ratio hF (div_pos hδ hk_pos)).comp hx
      have hmul := hNF0.mul hrat
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hx.eventually (regularServiceTail_pos hF)] with i hFi
      dsimp only [Function.comp_def]; field_simp [hFi.ne']
    filter_upwards [hNF_lim.eventually (gt_mem_nhds hε), hx.eventually (eventually_gt_atTop (0 : ℝ))]
      with i hi hxi
    have hsub : {ω | δ * x i < |(k : ℝ) * critWait k (N i) A B ω -
        maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} ⊆
        (⋃ j : Fin (N i), {ω | (δ / (k : ℝ)) * x i < B (j.1 : ℤ) ω}) ∪
        {ω | ¬ ((∀ j : ℤ, 0 ≤ A j ω) ∧ (∀ j : ℤ, 0 ≤ B j ω))} := by
      intro ω hω
      by_cases hnn : (∀ j : ℤ, 0 ≤ A j ω) ∧ (∀ j : ℤ, 0 ≤ B j ω)
      · left
        by_contra hnot; simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hnot
        have hmaxB : maxService (fun j => B (j : ℤ) ω) (N i) ≤ (δ / (k : ℝ)) * x i := by
          have haux : ∀ r ≤ N i, maxService (fun j => B (j : ℤ) ω) r ≤ (δ / (k : ℝ)) * x i := fun r hr => by
            induction r with
            | zero => simp [maxService]; positivity
            | succ m' ihm' =>
              simp only [maxService]
              exact max_le (ihm' (by omega)) (hnot ⟨m', by omega⟩)
          exact haux (N i) le_rfl
        set wN := critVec k (N i) A B ω
        have hwN_len : wN.length = k := by dsimp only [wN, critVec]; rw [runFrom_length, List.length_replicate]
        have hwN_pw : wN.Pairwise (· ≤ ·) := by
          dsimp only [wN, critVec]; cases N i with
          | zero => exact List.pairwise_replicate.mpr (Or.inr le_rfl)
          | succ r => exact queueStep_pairwise _ _ _
        have hlo : maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i) ≤ wN.sum :=
          runFrom_empty_sum_ge_maxSuffix _ _ k hk (N i)
        have hhi : wN.sum ≤ maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i) +
            ((k - 1 : ℕ) : ℝ) * maxService (fun j => B (j : ℤ) ω) (N i) :=
          runFrom_empty_sum_le_maxSuffix_add _ _ k hk (fun j => hnn.1 (j : ℤ)) (fun j => hnn.2 (j : ℤ)) (N i)
        have hsp : wN.getLastD 0 - wN.headD 0 ≤ maxService (fun j => B (j : ℤ) ω) (N i) := by
          have h1 := runFrom_spread_le (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (List.replicate k 0)
            (List.pairwise_replicate.mpr (Or.inr le_rfl)) (by simp; omega) (fun j => hnn.2 (j : ℤ)) (N i)
          have hrep_sp : (List.replicate k (0 : ℝ)).getLastD 0 - (List.replicate k (0 : ℝ)).headD 0 = 0 := by
            cases k with
            | zero => omega
            | succ r =>
              have hgl : ∀ n : ℕ, (List.replicate (n + 1) (0 : ℝ)).getLastD 0 = 0 := fun n => by
                induction n with
                | zero => simp
                | succ m' ihm' => exact ihm'
              rw [hgl r]; simp [List.replicate_succ]
          rw [hrep_sp, max_eq_right (maxService_nonneg _ _)] at h1
          exact h1
        have hsum_lo : (k : ℝ) * wN.headD 0 ≤ wN.sum := by
          have := length_mul_headD_le_sum_sorted hwN_pw; rwa [hwN_len] at this
        have hsum_hi : wN.sum ≤ (k : ℝ) * wN.getLastD 0 := by
          have := sum_le_length_mul_getLastD hwN_pw; rwa [hwN_len] at this
        have hk1_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
        have hkB_le : (k : ℝ) * maxService (fun j => B (j : ℤ) ω) (N i) ≤ δ * x i := by
          have := mul_le_mul_of_nonneg_left hmaxB hk_pos.le
          have heq : (k : ℝ) * ((δ / (k : ℝ)) * x i) = δ * x i := by field_simp
          linarith
        have hsp_mul : (k : ℝ) * (wN.getLastD 0 - wN.headD 0) ≤ δ * x i :=
          (mul_le_mul_of_nonneg_left hsp hk_pos.le).trans hkB_le
        have hk1B_le : ((k - 1 : ℕ) : ℝ) * maxService (fun j => B (j : ℤ) ω) (N i) ≤ δ * x i :=
          (mul_le_mul_of_nonneg_right hk1_le (maxService_nonneg _ _)).trans hkB_le
        have habs_le : |(k : ℝ) * wN.headD 0 -
            maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)| ≤ δ * x i := by
          rw [abs_le]; constructor <;> linarith
        have hω' : δ * x i < |(k : ℝ) * wN.headD 0 -
            maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)| := hω
        linarith
      · exact Or.inr hnn
    have h1 : μ {ω | δ * x i < |(k : ℝ) * critWait k (N i) A B ω -
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} ≤
        ∑ j : Fin (N i), μ {ω | (δ / (k : ℝ)) * x i < B (j.1 : ℤ) ω} := by
      calc _ ≤ μ ((⋃ j : Fin (N i), {ω | (δ / (k : ℝ)) * x i < B (j.1 : ℤ) ω}) ∪
              {ω | ¬ ((∀ j : ℤ, 0 ≤ A j ω) ∧ (∀ j : ℤ, 0 ≤ B j ω))}) := measure_mono hsub
        _ ≤ μ (⋃ j : Fin (N i), {ω | (δ / (k : ℝ)) * x i < B (j.1 : ℤ) ω}) +
            μ {ω | ¬ ((∀ j : ℤ, 0 ≤ A j ω) ∧ (∀ j : ℤ, 0 ≤ B j ω))} := measure_union_le _ _
        _ = μ (⋃ j : Fin (N i), {ω | (δ / (k : ℝ)) * x i < B (j.1 : ℤ) ω}) := by rw [hnull, add_zero]
        _ ≤ _ := measure_iUnion_fintype_le _ _
    have h2 : ∀ j : Fin (N i), μ {ω | (δ / (k : ℝ)) * x i < B (j.1 : ℤ) ω} =
        ENNReal.ofReal (tail μ (B 0) ((δ / (k : ℝ)) * x i)) := fun j => by
      have hsame := (hQ.identDistribB (j.1 : ℤ)).measure_mem_eq
        (s := Set.Ioi ((δ / (k : ℝ)) * x i)) measurableSet_Ioi
      change μ (B (j.1 : ℤ) ⁻¹' Set.Ioi ((δ / (k : ℝ)) * x i)) = _
      rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
    simp_rw [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.ofReal_ne_top) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (tail_nonneg _ _ _)] at hto
    exact hto.trans hi.le

end FromTotalWorkToMin

section CriticalWeakLimit

/-- Weak-limit tail sandwich for the scaled critical queue wait `D_{N(i)} / x(i)`
    along `N(i) / T(x(i)) → t > 0` (`paper/critical.tex`, Lemma 2.1, `\eqref{eq:weak}`). -/
theorem critical_weak_limit_sandwich {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α t a : ℝ} {ν : Measure Path}
    (hk : 0 < k) (hα : 1 < α) (ht : 0 < t)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (hCrit : CriticalLaw α ν)
    {x : ℕ → ℝ} {N : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hN : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 t))
    {ε : ℝ} (hε : 0 < ε) :
    (∀ᶠ i in atTop,
      ν.real {f | (k : ℝ) * a + ε < t ^ (1 / min α 2) * supOnUnit f} - ε ≤
        μ.real {ω | a * x i < critWait k (N i) A B ω}) ∧
    (∀ᶠ i in atTop,
      μ.real {ω | a * x i < critWait k (N i) A B ω} ≤
        ν.real {f | (k : ℝ) * a - ε < t ^ (1 / min α 2) * supOnUnit f} + ε) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hε2 : 0 < ε / 2 := by positivity
  have hsand_hi := (maxSuffix_weak_limit_sandwich hk hα ht hQ hF hlight hCrit hx hN hε2
    (a := (k : ℝ) * a + ε / 2)).1
  have hsand_lo := (maxSuffix_weak_limit_sandwich hk hα ht hQ hF hlight hCrit hx hN hε2
    (a := (k : ℝ) * a - ε / 2)).2
  have hdiff := critWait_sub_maxSuffix_tendsto_zero_prob hk hα ht hε2 hε2 hQ hF hlight hCrit hx hN
  constructor
  · filter_upwards [hsand_hi, hdiff] with i hsi hdi
    have hsub : {ω | ((k : ℝ) * a + ε / 2) * x i <
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)} ⊆
        {ω | a * x i < critWait k (N i) A B ω} ∪
        {ω | (ε / 2) * x i < |(k : ℝ) * critWait k (N i) A B ω -
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} := by
      intro ω hω
      by_cases hD : a * x i < critWait k (N i) A B ω
      · exact Or.inl hD
      · right
        push Not at hD
        have h1 : (k : ℝ) * critWait k (N i) A B ω ≤ (k : ℝ) * (a * x i) :=
          mul_le_mul_of_nonneg_left hD hk_pos.le
        have h2 : ((k : ℝ) * a + ε / 2) * x i <
            maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i) := hω
        have h3 : (ε / 2) * x i < maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i) -
            (k : ℝ) * critWait k (N i) A B ω := by linarith
        exact h3.trans_le (by rw [abs_sub_comm]; exact le_abs_self _)
    have hμ : μ.real {ω | ((k : ℝ) * a + ε / 2) * x i <
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)} ≤
        μ.real {ω | a * x i < critWait k (N i) A B ω} +
        μ.real {ω | (ε / 2) * x i < |(k : ℝ) * critWait k (N i) A B ω -
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
    have hring : (k : ℝ) * a + ε / 2 + ε / 2 = (k : ℝ) * a + ε := by ring
    rw [hring] at hsi
    linarith
  · filter_upwards [hsand_lo, hdiff] with i hsi hdi
    have hsub : {ω | a * x i < critWait k (N i) A B ω} ⊆
        {ω | ((k : ℝ) * a - ε / 2) * x i <
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)} ∪
        {ω | (ε / 2) * x i < |(k : ℝ) * critWait k (N i) A B ω -
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} := by
      intro ω hω
      by_cases hR : ((k : ℝ) * a - ε / 2) * x i <
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)
      · exact Or.inl hR
      · right
        push Not at hR
        have h1 : (k : ℝ) * (a * x i) < (k : ℝ) * critWait k (N i) A B ω :=
          mul_lt_mul_of_pos_left hω hk_pos
        have h2 : (ε / 2) * x i < (k : ℝ) * critWait k (N i) A B ω -
            maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i) := by linarith
        exact h2.trans_le (le_abs_self _)
    have hμ : μ.real {ω | a * x i < critWait k (N i) A B ω} ≤
        μ.real {ω | ((k : ℝ) * a - ε / 2) * x i <
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)} +
        μ.real {ω | (ε / 2) * x i < |(k : ℝ) * critWait k (N i) A B ω -
          maxSuffix k (fun j => A (j : ℤ) ω) (fun j => B (j : ℤ) ω) (N i)|} := by
      rw [measureReal_def, measureReal_def, measureReal_def,
        ← ENNReal.toReal_add (measure_ne_top μ _) (measure_ne_top μ _)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, measure_ne_top μ _⟩)
        ((measure_mono hsub).trans (measure_union_le _ _))
    have hring : (k : ℝ) * a - ε / 2 - ε / 2 = (k : ℝ) * a - ε := by ring
    rw [hring] at hsi
    linarith

/-- Convergence of `P(D_{N(i)} > a x(i))` at every continuity point of the limiting tail
    (`paper/critical.tex`, Lemma 2.1, `\eqref{eq:weak}`). -/
theorem critical_weak_limit_at_cont {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {k : ℕ} {α t a : ℝ} {ν : Measure Path}
    (hk : 0 < k) (hα : 1 < α) (ht : 0 < t)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0))
    (hCrit : CriticalLaw α ν)
    {x : ℕ → ℝ} {N : ℕ → ℕ}
    (hx : Tendsto x atTop atTop)
    (hN : Tendsto (fun i => (N i : ℝ) / critTime μ A B α k (x i)) atTop (𝓝 t))
    (hcont : ContinuousAt (fun z : ℝ => ν.real {f | z < t ^ (1 / min α 2) * supOnUnit f}) ((k : ℝ) * a)) :
    Tendsto (fun i => μ.real {ω | a * x i < critWait k (N i) A B ω})
      atTop (𝓝 (ν.real {f | (k : ℝ) * a < t ^ (1 / min α 2) * supOnUnit f})) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont (ε / 2) (by positivity)
  set η : ℝ := min (ε / 2) (δ / 2)
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hsand := critical_weak_limit_sandwich hk hα ht hQ hF hlight hCrit hx hN hη_pos (a := a)
  have hhi_close : |ν.real {f | (k : ℝ) * a + η < t ^ (1 / min α 2) * supOnUnit f} -
      ν.real {f | (k : ℝ) * a < t ^ (1 / min α 2) * supOnUnit f}| < ε / 2 := by
    have hdist : dist ((k : ℝ) * a + η) ((k : ℝ) * a) < δ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    simpa [Real.dist_eq] using hδ hdist
  have hlo_close : |ν.real {f | (k : ℝ) * a - η < t ^ (1 / min α 2) * supOnUnit f} -
      ν.real {f | (k : ℝ) * a < t ^ (1 / min α 2) * supOnUnit f}| < ε / 2 := by
    have hdist : dist ((k : ℝ) * a - η) ((k : ℝ) * a) < δ := by
      rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hη_pos]
      exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
    simpa [Real.dist_eq] using hδ hdist
  rcases eventually_atTop.mp (hsand.1.and hsand.2) with ⟨M, hM⟩
  refine ⟨M, fun i hi => ?_⟩
  rcases hM i hi with ⟨h1, h2⟩
  have hη_le : η ≤ ε / 2 := min_le_left _ _
  rw [Real.dist_eq, abs_lt]
  have h1' := (abs_lt.mp hhi_close).1
  have h2' := (abs_lt.mp hlo_close).2
  constructor <;> linarith

end CriticalWeakLimit

end

end FossHalfLoad

#print axioms FossHalfLoad.maxSuffix_weak_limit_sandwich
#print axioms FossHalfLoad.critWait_sub_maxSuffix_tendsto_zero_prob
#print axioms FossHalfLoad.critical_weak_limit_sandwich
#print axioms FossHalfLoad.critical_weak_limit_at_cont
