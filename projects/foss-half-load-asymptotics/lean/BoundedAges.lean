import NonintegerTails
import QueueError

/-!
# Integer-Load Bounded-Age Asymptotics (`paper/bounded.tex`, Subsection 3.2)

Proves:
1. Extra-fine-mark necessity (`extra_fine_mark_necessity`): at integer load `ρ = k`,
   on `{D > x}` with the `m`-th oldest coarse mark at age `n ≤ L * x`, a further
   fine mark at threshold `δ_L ≤ δ` is necessary up to `O(x ^ (-Q))`.
2. Bounded-age limit (`integer_bounded_ages_limit`, `\eqref{eq:bounded}`):
   `P(D > x, n ≤ L * x) / H(x)^(m+1) → C(δ, L)` and `C(δ, L) ↑ C_{m+1}` as `L → ∞`.
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section IntegerCoarseEvents

/-- At integer load (`m = s - k ≥ 1`), the event that at least `m` coarse marks at threshold `δ`
    exist and the `m`-th oldest coarse mark has age `≤ L * x`. -/
def mthOldestCoarseLe (δ x L : ℝ) {m : ℕ} (hm : 0 < m) {Ω : Type*} (B : ℤ → Ω → ℝ) (ω : Ω) : Prop :=
  ∃ n : OrderedAges m,
    (∀ i : Fin m, δ * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω) ∧
    (∀ l : ℕ, n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l →
      (∀ i : Fin m, l ≠ n.1 i) → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))) ∧
    (n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) ≤ L * x

lemma measurableSet_mthOldestCoarseLe {Ω : Type*} [MeasurableSpace Ω] {B : ℤ → Ω → ℝ}
    (hB : ∀ i : ℤ, Measurable (B i)) (δ x L : ℝ) {m : ℕ} (hm : 0 < m) :
    MeasurableSet {ω | mthOldestCoarseLe δ x L hm B ω} := by
  have heq : {ω | mthOldestCoarseLe δ x L hm B ω} =
      ⋃ n : OrderedAges m,
        ((⋂ i : Fin m, {ω | δ * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) ∩
         (⋂ l : ℕ, ⋂ (_ : n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l),
           ⋂ (_ : ∀ i : Fin m, l ≠ n.1 i),
             {ω | B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))}) ∩
         {ω | (n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ) ≤ L * x}) := by
    ext ω; simp [mthOldestCoarseLe, and_assoc]
  rw [heq]
  haveI : Countable (OrderedAges m) :=
    inferInstanceAs (Countable {n : Fin m → ℕ // StrictAnti n ∧ ∀ i, 1 ≤ n i})
  refine MeasurableSet.iUnion fun n => ?_
  refine ((MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hB _)).inter ?_).inter
    (measurableSet_le measurable_const measurable_const)
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (hB _) measurable_const

/-- Test set on `MarkVector (m + 1)` corresponding to at least `m` coarse marks at threshold `δ`. -/
def atLeastMCoarseSet (δ : ℝ) {m : ℕ} : Set (MarkVector (m + 1)) :=
  {v : MarkVector (m + 1) |
    (∀ i : Fin m, δ * (1 + (v i.castSucc).1) < (v i.castSucc).2) ∨
    (∃ i_miss : Fin m,
      (v i_miss.castSucc).2 ≤ δ * (1 + (v i_miss.castSucc).1) ∧
      ∀ i : Fin (m + 1), i ≠ i_miss.castSucc → δ * (1 + (v i).1) < (v i).2)}

/-- Test set on `MarkVector (m + 1)` corresponding to at least `m` coarse marks at threshold `δ`
    whose `m`-th oldest coarse mark has scaled age `≤ L`. -/
def coarseBoundedSet (δ L : ℝ) {m : ℕ} (hm : 0 < m) : Set (MarkVector (m + 1)) :=
  {v : MarkVector (m + 1) |
    ((∀ i : Fin m, δ * (1 + (v i.castSucc).1) < (v i.castSucc).2) ∧
      (v ⟨m - 1, by omega⟩).1 ≤ L) ∨
    (∃ i_miss : Fin m,
      (v i_miss.castSucc).2 ≤ δ * (1 + (v i_miss.castSucc).1) ∧
      (∀ i : Fin (m + 1), i ≠ i_miss.castSucc → δ * (1 + (v i).1) < (v i).2) ∧
      (v ⟨m, Nat.lt_succ_self m⟩).1 ≤ L)}

lemma measurableSet_atLeastMCoarseSet (δ : ℝ) (m : ℕ) :
    MeasurableSet (atLeastMCoarseSet δ (m := m)) := by
  have hlt : ∀ i : Fin (m + 1), MeasurableSet {v : MarkVector (m + 1) | δ * (1 + (v i).1) < (v i).2} := fun i =>
    measurableSet_lt (measurable_const.mul (measurable_const.add (measurable_fst.comp (measurable_pi_apply i))))
      (measurable_snd.comp (measurable_pi_apply i))
  have hle : ∀ i : Fin (m + 1), MeasurableSet {v : MarkVector (m + 1) | (v i).2 ≤ δ * (1 + (v i).1)} := fun i =>
    measurableSet_le (measurable_snd.comp (measurable_pi_apply i))
      (measurable_const.mul (measurable_const.add (measurable_fst.comp (measurable_pi_apply i))))
  have heq : atLeastMCoarseSet δ (m := m) =
      (⋂ i : Fin m, {v : MarkVector (m + 1) | δ * (1 + (v i.castSucc).1) < (v i.castSucc).2}) ∪
      ⋃ i_miss : Fin m,
        ({v : MarkVector (m + 1) | (v i_miss.castSucc).2 ≤ δ * (1 + (v i_miss.castSucc).1)} ∩
          ⋂ i : Fin (m + 1), ⋂ (_ : i ≠ i_miss.castSucc),
            {v : MarkVector (m + 1) | δ * (1 + (v i).1) < (v i).2}) := by
    ext v; simp [atLeastMCoarseSet]
  rw [heq]
  exact (MeasurableSet.iInter fun i : Fin m => hlt i.castSucc).union
    (MeasurableSet.iUnion fun i_miss : Fin m => (hle i_miss.castSucc).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hlt i))

lemma measurableSet_coarseBoundedSet (δ L : ℝ) {m : ℕ} (hm : 0 < m) :
    MeasurableSet (coarseBoundedSet δ L hm) := by
  have hlt : ∀ i : Fin (m + 1), MeasurableSet {v : MarkVector (m + 1) | δ * (1 + (v i).1) < (v i).2} := fun i =>
    measurableSet_lt (measurable_const.mul (measurable_const.add (measurable_fst.comp (measurable_pi_apply i))))
      (measurable_snd.comp (measurable_pi_apply i))
  have hle : ∀ i : Fin (m + 1), MeasurableSet {v : MarkVector (m + 1) | (v i).2 ≤ δ * (1 + (v i).1)} := fun i =>
    measurableSet_le (measurable_snd.comp (measurable_pi_apply i))
      (measurable_const.mul (measurable_const.add (measurable_fst.comp (measurable_pi_apply i))))
  have hage : ∀ i : Fin (m + 1), MeasurableSet {v : MarkVector (m + 1) | (v i).1 ≤ L} := fun i =>
    measurableSet_le (measurable_fst.comp (measurable_pi_apply i)) measurable_const
  have heq : coarseBoundedSet δ L hm =
      ((⋂ i : Fin m, {v : MarkVector (m + 1) | δ * (1 + (v i.castSucc).1) < (v i.castSucc).2}) ∩
        {v : MarkVector (m + 1) | (v ⟨m - 1, by omega⟩).1 ≤ L}) ∪
      ⋃ i_miss : Fin m,
        (({v : MarkVector (m + 1) | (v i_miss.castSucc).2 ≤ δ * (1 + (v i_miss.castSucc).1)} ∩
          ⋂ i : Fin (m + 1), ⋂ (_ : i ≠ i_miss.castSucc),
            {v : MarkVector (m + 1) | δ * (1 + (v i).1) < (v i).2}) ∩
          {v : MarkVector (m + 1) | (v ⟨m, Nat.lt_succ_self m⟩).1 ≤ L}) := by
    ext v
    simp only [coarseBoundedSet, Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_iUnion, and_assoc]
  rw [heq]
  exact ((MeasurableSet.iInter fun i : Fin m => hlt i.castSucc).inter (hage _)).union
    (MeasurableSet.iUnion fun i_miss : Fin m =>
      ((hle i_miss.castSucc).inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => hlt i)).inter
        (hage _))

/-- Frontier of any half-space `{v | f v < g v}` or `{v | f v ≤ g v}` is contained in `{v | f v = g v}`. -/
private lemma frontier_lt_subset_eq {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    frontier {x : X | f x < g x} ⊆ {x : X | f x = g x} := by
  intro x ⟨hxcl, hxint⟩
  have hle : f x ≤ g x :=
    (isClosed_le hf hg).closure_subset (closure_mono (fun _ (h : f _ < g _) => le_of_lt h) hxcl)
  have hnot_lt : ¬ f x < g x := fun hlt =>
    hxint (by rw [(isOpen_lt hf hg).interior_eq]; exact hlt)
  exact le_antisymm hle (not_lt.mp hnot_lt)

private lemma frontier_le_subset_eq {X : Type*} [TopologicalSpace X] {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) :
    frontier {x : X | f x ≤ g x} ⊆ {x : X | f x = g x} := by
  intro x ⟨hxcl, hxint⟩
  have hle : f x ≤ g x := (isClosed_le hf hg).closure_subset hxcl
  have hnot_lt : ¬ f x < g x := fun hlt =>
    hxint (interior_maximal (fun _ h => le_of_lt h) (isOpen_lt hf hg) hlt)
  exact le_antisymm hle (not_lt.mp hnot_lt)

/-- Frontier of `atLeastMCoarseSet δ` has Lebesgue measure zero. -/
lemma volume_frontier_atLeastMCoarseSet_zero (δ : ℝ) (m : ℕ) :
    (volume : Measure (MarkVector (m + 1))) (frontier (atLeastMCoarseSet δ (m := m))) = 0 := by
  have hsub : frontier (atLeastMCoarseSet δ (m := m)) ⊆
      ⋃ i : Fin (m + 1), {v : MarkVector (m + 1) | (v i).2 = δ * (1 + (v i).1)} := by
    intro v hv
    by_contra hnot
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, not_exists] at hnot
    -- On the open neighborhood where every coordinate has strict inequality, membership in atLeastMCoarseSet is constant!
    let U : Set (MarkVector (m + 1)) := ⋂ i : Fin (m + 1),
      if δ * (1 + (v i).1) < (v i).2 then {u | δ * (1 + (u i).1) < (u i).2}
      else {u | (u i).2 < δ * (1 + (u i).1)}
    have hU_open : IsOpen U := isOpen_iInter_of_finite fun i => by
      split_ifs
      · exact isOpen_lt (continuous_const.mul (continuous_const.add (continuous_fst.comp (continuous_apply i))))
          (continuous_snd.comp (continuous_apply i))
      · exact isOpen_lt (continuous_snd.comp (continuous_apply i))
          (continuous_const.mul (continuous_const.add (continuous_fst.comp (continuous_apply i))))
    have hvU : v ∈ U := Set.mem_iInter.mpr fun i => by
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) (hnot i)
    have hconst : ∀ u ∈ U, (u ∈ atLeastMCoarseSet δ (m := m) ↔ v ∈ atLeastMCoarseSet δ (m := m)) := by
      intro u hu
      have hsame : ∀ i : Fin (m + 1),
          (δ * (1 + (u i).1) < (u i).2 ↔ δ * (1 + (v i).1) < (v i).2) ∧
          ((u i).2 ≤ δ * (1 + (u i).1) ↔ (v i).2 ≤ δ * (1 + (v i).1)) := fun i => by
        have hui := Set.mem_iInter.mp hu i
        split_ifs at hui with hlt
        · exact ⟨⟨fun _ => hlt, fun _ => hui⟩, ⟨fun h => absurd h (not_le.mpr hui), fun h => absurd h (not_le.mpr hlt)⟩⟩
        · exact ⟨⟨fun h => absurd h (not_lt.mpr hui.le), fun h => absurd h hlt⟩,
            ⟨fun _ => not_lt.mp hlt, fun _ => hui.le⟩⟩
      simp only [atLeastMCoarseSet, Set.mem_setOf_eq]
      exact or_congr (forall_congr' fun i => (hsame i.castSucc).1)
        (exists_congr fun i_miss => and_congr (hsame i_miss.castSucc).2
          (forall_congr' fun i => imp_congr_right fun _ => (hsame i).1))
    by_cases hv_in : v ∈ atLeastMCoarseSet δ (m := m)
    · exact hv.2 (interior_maximal (fun u hu => (hconst u hu).mpr hv_in) hU_open hvU)
    · rcases mem_closure_iff.mp hv.1 U hU_open hvU with ⟨u, huU, huS⟩
      exact hv_in ((hconst u huU).mp huS)
  exact measure_mono_null hsub (measure_iUnion_null fun i => volume_threshold_line_zero i δ)

/-- Frontier of `coarseBoundedSet δ L hm` has Lebesgue measure zero. -/
lemma volume_frontier_coarseBoundedSet_zero (δ L : ℝ) {m : ℕ} (hm : 0 < m) :
    (volume : Measure (MarkVector (m + 1))) (frontier (coarseBoundedSet δ L hm)) = 0 := by
  have hsub : frontier (coarseBoundedSet δ L hm) ⊆
      (⋃ i : Fin (m + 1), {v : MarkVector (m + 1) | (v i).2 = δ * (1 + (v i).1)}) ∪
      (⋃ i : Fin (m + 1), {v : MarkVector (m + 1) | (v i).1 = L}) := by
    intro v hv
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, not_or, not_exists] at hnot
    rcases hnot with ⟨hnot_z, hnot_a⟩
    let U : Set (MarkVector (m + 1)) :=
      (⋂ i : Fin (m + 1),
        if δ * (1 + (v i).1) < (v i).2 then {u | δ * (1 + (u i).1) < (u i).2}
        else {u | (u i).2 < δ * (1 + (u i).1)}) ∩
      (⋂ i : Fin (m + 1),
        if (v i).1 < L then {u | (u i).1 < L} else {u | L < (u i).1})
    have hU_open : IsOpen U := (isOpen_iInter_of_finite fun i => by
      split_ifs
      · exact isOpen_lt (continuous_const.mul (continuous_const.add (continuous_fst.comp (continuous_apply i))))
          (continuous_snd.comp (continuous_apply i))
      · exact isOpen_lt (continuous_snd.comp (continuous_apply i))
          (continuous_const.mul (continuous_const.add (continuous_fst.comp (continuous_apply i))))).inter
      (isOpen_iInter_of_finite fun i => by
        split_ifs
        · exact isOpen_lt (continuous_fst.comp (continuous_apply i)) continuous_const
        · exact isOpen_lt continuous_const (continuous_fst.comp (continuous_apply i)))
    have hvU : v ∈ U := ⟨Set.mem_iInter.mpr fun i => by
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) (hnot_z i),
      Set.mem_iInter.mpr fun i => by
      split_ifs with hlt
      · exact hlt
      · exact lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnot_a i))⟩
    have hconst : ∀ u ∈ U, (u ∈ coarseBoundedSet δ L hm ↔ v ∈ coarseBoundedSet δ L hm) := by
      intro u ⟨huz, hua⟩
      have hsame_z : ∀ i : Fin (m + 1),
          (δ * (1 + (u i).1) < (u i).2 ↔ δ * (1 + (v i).1) < (v i).2) ∧
          ((u i).2 ≤ δ * (1 + (u i).1) ↔ (v i).2 ≤ δ * (1 + (v i).1)) := fun i => by
        have hui := Set.mem_iInter.mp huz i
        split_ifs at hui with hlt
        · exact ⟨⟨fun _ => hlt, fun _ => hui⟩, ⟨fun h => absurd h (not_le.mpr hui), fun h => absurd h (not_le.mpr hlt)⟩⟩
        · exact ⟨⟨fun h => absurd h (not_lt.mpr hui.le), fun h => absurd h hlt⟩,
            ⟨fun _ => not_lt.mp hlt, fun _ => hui.le⟩⟩
      have hsame_a : ∀ i : Fin (m + 1), ((u i).1 ≤ L ↔ (v i).1 ≤ L) := fun i => by
        have hui := Set.mem_iInter.mp hua i
        split_ifs at hui with hlt
        · exact ⟨fun _ => hlt.le, fun _ => hui.le⟩
        · exact ⟨fun h => absurd h (not_le.mpr hui), fun h => absurd h (not_le.mpr (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm (hnot_a i))))⟩
      simp only [coarseBoundedSet, Set.mem_setOf_eq]
      exact or_congr
        (and_congr (forall_congr' fun i => (hsame_z i.castSucc).1) (hsame_a _))
        (exists_congr fun i_miss => and_congr (hsame_z i_miss.castSucc).2
          (and_congr (forall_congr' fun i => imp_congr_right fun _ => (hsame_z i).1) (hsame_a _)))
    by_cases hv_in : v ∈ coarseBoundedSet δ L hm
    · exact hv.2 (interior_maximal (fun u hu => (hconst u hu).mpr hv_in) hU_open hvU)
    · rcases mem_closure_iff.mp hv.1 U hU_open hvU with ⟨u, huU, huS⟩
      exact hv_in ((hconst u huU).mp huS)
  exact measure_mono_null hsub (measure_union_null
    (measure_iUnion_null fun i => volume_threshold_line_zero i δ)
    (measure_iUnion_null fun i => volume_const_age_zero i L))

/-- On exact `m + 1` fine marks at threshold `δ' ≤ δ`, `mthOldestCoarseLe δ x L hm B ω`
    is equivalent to `(n / x, B(-n) / x) ∈ coarseBoundedSet δ L hm`. -/
lemma exactMarks_mthOldestCoarseLe_iff {Ω : Type*} {B : ℤ → Ω → ℝ}
    {m : ℕ} (hm : 0 < m) {δ δ' x L : ℝ} (hδ' : δ' ≤ δ) (hx : 0 < x)
    {n : OrderedAges (m + 1)} {ω : Ω}
    (hex : exactMarks (m + 1) δ' x B n ω) :
    mthOldestCoarseLe δ x L hm B ω ↔
      (fun i : Fin (m + 1) => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm := by
  have hscale : ∀ i : Fin (m + 1),
      δ * (1 + (n.1 i : ℝ) / x) < B (-(n.1 i : ℤ)) ω / x ↔
      δ * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω := fun i => by
    rw [lt_div_iff₀ hx]
    have hrew : δ * (1 + (n.1 i : ℝ) / x) * x = δ * (x + (n.1 i : ℝ)) := by field_simp [hx.ne']
    rw [hrew]
  have hscale_le : ∀ i : Fin (m + 1),
      B (-(n.1 i : ℤ)) ω / x ≤ δ * (1 + (n.1 i : ℝ) / x) ↔
      B (-(n.1 i : ℤ)) ω ≤ δ * (x + (n.1 i : ℝ)) := fun i => by
    rw [div_le_iff₀ hx]
    have hrew : δ * (1 + (n.1 i : ℝ) / x) * x = δ * (x + (n.1 i : ℝ)) := by field_simp [hx.ne']
    rw [hrew]
  have hno_other_coarse : ∀ l : ℕ, 1 ≤ l → (∀ i : Fin (m + 1), l ≠ n.1 i) →
      B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ)) := fun l hl1 hlne =>
    (hex.2 l hl1 hlne).trans (mul_le_mul_of_nonneg_right hδ' (by positivity))
  constructor
  · rintro ⟨n₀, hn₀_coarse, hn₀_oldest, hn₀_le⟩
    -- Every n₀.1 r must be some n.1 i (since it is coarse, hence a fine mark!)
    have hin_range : ∀ r : Fin m, ∃ i : Fin (m + 1), n₀.1 r = n.1 i := by
      intro r
      by_contra hno; push Not at hno
      exact not_lt_of_ge (hno_other_coarse (n₀.1 r) (n₀.2.2 r) hno) (hn₀_coarse r)
    -- Every coarse index i < j among n.1 with n.1 i > n₀.1 (m - 1) must be in range n₀.1!
    by_cases hcase1 : ∀ i : Fin m, δ * (x + (n.1 i.castSucc : ℝ)) < B (-(n.1 i.castSucc : ℤ)) ω
    · -- Then n₀.1 r = n.1 r.castSucc for all r : Fin m!
      have heq_r : ∀ r : Fin m, n₀.1 r = n.1 r.castSucc := by
        -- Strong induction on r.1
        have hstrong : ∀ k : ℕ, ∀ hk : k < m, n₀.1 ⟨k, hk⟩ = n.1 ⟨k, Nat.lt_succ_of_lt hk⟩ := by
          intro k
          induction k using Nat.strong_induction_on with
          | h k ih =>
            intro hk
            obtain ⟨i, hi⟩ := hin_range ⟨k, hk⟩
            -- Can't have i.1 < k (else n₀.1 k = n.1 i = n₀.1 i, violating StrictAnti n₀)
            have hik : k ≤ i.1 := by
              by_contra hlt
              have hlt' : i.1 < k := not_le.mp hlt
              have hprev := ih i.1 hlt' (lt_trans hlt' hk)
              have hsame : n₀.1 ⟨k, hk⟩ = n₀.1 ⟨i.1, lt_trans hlt' hk⟩ := hi.trans hprev.symm
              exact absurd hsame (ne_of_lt (n₀.2.1 (show (⟨i.1, lt_trans hlt' hk⟩ : Fin m) < ⟨k, hk⟩ from hlt')))
            have hle1 : n₀.1 ⟨k, hk⟩ ≤ n.1 ⟨k, Nat.lt_succ_of_lt hk⟩ := by
              rw [hi]; exact n.2.1.antitone (show (⟨k, Nat.lt_succ_of_lt hk⟩ : Fin (m + 1)) ≤ i from hik)
            -- Can't have n₀.1 k < n.1 k (else n.1 k > n₀.1 k ≥ n₀.1 (m-1), and n.1 k is coarse, so n.1 k must be some n₀.1 q!)
            by_contra hne
            have hlt1 : n₀.1 ⟨k, hk⟩ < n.1 ⟨k, Nat.lt_succ_of_lt hk⟩ := lt_of_le_of_ne hle1 hne
            have hgt_last : n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < n.1 ⟨k, Nat.lt_succ_of_lt hk⟩ :=
              lt_of_le_of_lt (n₀.2.1.antitone (show (⟨k, hk⟩ : Fin m) ≤ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ by
                change k ≤ m - 1; omega)) hlt1
            have hex_q : ∃ q : Fin m, n.1 ⟨k, Nat.lt_succ_of_lt hk⟩ = n₀.1 q := by
              by_contra hno; push Not at hno
              exact not_lt_of_ge (hn₀_oldest _ hgt_last hno) (hcase1 ⟨k, hk⟩)
            rcases hex_q with ⟨q, hq⟩
            by_cases hqk : q.1 < k
            · have hprev := ih q.1 hqk q.2
              have hsame : n.1 ⟨k, Nat.lt_succ_of_lt hk⟩ = n.1 ⟨q.1, Nat.lt_succ_of_lt q.2⟩ := hq.trans hprev
              exact absurd hsame (ne_of_lt (n.2.1 (show (⟨q.1, Nat.lt_succ_of_lt q.2⟩ : Fin (m + 1)) < ⟨k, Nat.lt_succ_of_lt hk⟩ from hqk)))
            · have hge_q : n₀.1 q ≤ n₀.1 ⟨k, hk⟩ := n₀.2.1.antitone (show (⟨k, hk⟩ : Fin m) ≤ q from not_lt.mp hqk)
              omega
        exact fun r => hstrong r.1 r.2
      left
      refine ⟨fun i => (hscale i.castSucc).mpr (hcase1 i), ?_⟩
      rw [div_le_iff₀ hx]
      have hlast : n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = n.1 ⟨m - 1, by omega⟩ :=
        heq_r ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      rwa [← hlast]
    · -- Some i_miss : Fin m is NOT coarse! Since m distinct elements of range n.1 are in range n₀.1 (all coarse!),
      -- EVERY OTHER index i ≠ i_miss.castSucc MUST be coarse, and range n₀.1 = {n.1 i | i ≠ i_miss.castSucc}!
      push Not at hcase1
      rcases hcase1 with ⟨i_miss, hi_miss⟩
      have hnot_eq_miss : ∀ r : Fin m, n₀.1 r ≠ n.1 i_miss.castSucc := fun r heq =>
        not_lt_of_ge hi_miss (heq ▸ hn₀_coarse r)
      -- Define injective map φ : Fin m → Fin (m + 1) \ {i_miss.castSucc} via hin_range!
      choose φ hφ using hin_range
      have hφ_inj : Function.Injective φ := fun r₁ r₂ heq =>
        n₀.2.1.injective ((hφ r₁).trans (heq ▸ (hφ r₂).symm))
      have hφ_ne : ∀ r : Fin m, φ r ≠ i_miss.castSucc := fun r heq =>
        hnot_eq_miss r ((hφ r).trans (congrArg n.1 heq))
      -- Image of φ has card m inside Finset.univ.erase i_miss.castSucc (which also has card m), so it equals it!
      have himg_eq : Finset.univ.image φ = Finset.univ.erase i_miss.castSucc := by
        refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
        · rcases Finset.mem_image.mp hx with ⟨r, _, rfl⟩
          exact Finset.mem_erase.mpr ⟨hφ_ne r, Finset.mem_univ _⟩
        · rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
            Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
          omega
      have hall_other_coarse : ∀ i : Fin (m + 1), i ≠ i_miss.castSucc →
          δ * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω := by
        intro i hi
        have hmem : i ∈ Finset.univ.image φ := himg_eq.symm ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
        rcases Finset.mem_image.mp hmem with ⟨r, _, rfl⟩
        exact (hφ r) ▸ hn₀_coarse r
      -- The minimum value in range n₀.1 is n₀.1 (m - 1), and in {n.1 i | i ≠ i_miss.castSucc} is n.1 ⟨m, _⟩!
      have hlast_eq : n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = n.1 ⟨m, Nat.lt_succ_self m⟩ := by
        have hmem_m : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)) ∈ Finset.univ.image φ :=
          himg_eq.symm ▸ Finset.mem_erase.mpr ⟨by intro heq; have := congrArg Fin.val heq; simp at this; omega, Finset.mem_univ _⟩
        rcases Finset.mem_image.mp hmem_m with ⟨r_m, _, hr_m⟩
        have hle1 : n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ n.1 ⟨m, Nat.lt_succ_self m⟩ := by
          rw [← hr_m, ← hφ r_m]
          exact n₀.2.1.antitone (show r_m ≤ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ by change r_m.1 ≤ m - 1; omega)
        have hle2 : n.1 ⟨m, Nat.lt_succ_self m⟩ ≤ n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
          rw [hφ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩]
          exact n.2.1.antitone (show φ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ ⟨m, Nat.lt_succ_self m⟩ by
            change (φ _).1 ≤ m; omega)
        exact le_antisymm hle1 hle2
      right
      refine ⟨i_miss, (hscale_le i_miss.castSucc).mpr hi_miss,
        fun i hi => (hscale i).mpr (hall_other_coarse i hi), ?_⟩
      rw [div_le_iff₀ hx, ← hlast_eq]
      exact hn₀_le
  · -- Reverse direction: from coarseBoundedSet to mthOldestCoarseLe!
    rintro (⟨hcoarse, hle_L⟩ | ⟨i_miss, hmiss_le, hother_coarse, hle_L⟩)
    · let n₀ : OrderedAges m := ⟨fun i => n.1 i.castSucc,
        fun i₁ i₂ hlt => n.2.1 (Fin.castSucc_lt_castSucc_iff.mpr hlt),
        fun i => n.2.2 i.castSucc⟩
      refine ⟨n₀, fun i => (hscale i.castSucc).mp (hcoarse i), ?_, ?_⟩
      · intro l hl_gt hl_ne
        have hnot_in_n : ∀ i : Fin (m + 1), l ≠ n.1 i := by
          intro i
          by_cases hi : i.1 < m
          · exact hl_ne ⟨i.1, hi⟩
          · have him : i = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (show i.1 = m by have := i.2; omega)
            subst him
            have hlt_last : n.1 ⟨m, Nat.lt_succ_self m⟩ < n.1 ⟨m - 1, by omega⟩ :=
              n.2.1 (show (⟨m - 1, by omega⟩ : Fin (m + 1)) < ⟨m, Nat.lt_succ_self m⟩ by change m - 1 < m; omega)
            have : n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = n.1 ⟨m - 1, by omega⟩ := rfl
            omega
        exact hno_other_coarse l (by have := n₀.2.2 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩; omega) hnot_in_n
      · exact (div_le_iff₀ hx).mp hle_L
    · let n₀ : OrderedAges m := ⟨fun i => n.1 (i_miss.castSucc.succAbove i),
        fun i₁ i₂ hlt => n.2.1 (Fin.strictMono_succAbove i_miss.castSucc hlt),
        fun i => n.2.2 _⟩
      have hlast_eq : n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = n.1 ⟨m, Nat.lt_succ_self m⟩ := by
        have hfin : i_miss.castSucc.succAbove ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = ⟨m, Nat.lt_succ_self m⟩ := by
          have hle : i_miss.castSucc ≤ (⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : Fin m).castSucc := by
            change i_miss.1 ≤ m - 1; have := i_miss.2; omega
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
          exact Fin.ext (by change m - 1 + 1 = m; omega)
        exact congrArg n.1 hfin
      refine ⟨n₀, fun i => (hscale _).mp (hother_coarse _ (Fin.succAbove_ne i_miss.castSucc i)), ?_, ?_⟩
      · intro l hl_gt hl_ne
        by_cases hl_miss : l = n.1 i_miss.castSucc
        · rw [hl_miss]; exact (hscale_le i_miss.castSucc).mp hmiss_le
        · have hnot_in_n : ∀ i : Fin (m + 1), l ≠ n.1 i := by
            intro i
            by_cases hi : i = i_miss.castSucc
            · subst hi; exact hl_miss
            · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hi
              exact hl_ne r
          exact hno_other_coarse l (by have := n₀.2.2 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩; omega) hnot_in_n
      · rw [hlast_eq]; exact (div_le_iff₀ hx).mp hle_L

end IntegerCoarseEvents

section ExtraFineMarkNecessity

/-- Shifting `EnvelopeGoodEvent` by `shift : ℕ` into the past adds `shift` to `x`. -/
private lemma envelopeGoodEvent_shift {Ω : Type*} {A B : ℤ → Ω → ℝ} {ρ δ e x : ℝ} {ω : Ω}
    (hgood : ω ∈ EnvelopeGoodEvent A B ρ δ e x) (shift : ℕ) :
    ω ∈ EnvelopeGoodEvent (fun z => A (z - (shift : ℤ))) (fun z => B (z - (shift : ℤ)))
      ρ δ e (x + (shift : ℝ)) := by
  refine ⟨fun i a ha => ?_, fun i a ha => ?_⟩
  · have h1 := hgood.1 (i + shift) (a + shift) (by omega)
    have hsum : ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)),
        Set.indicator {ω' | B (z - (shift : ℤ)) ω' ≤ δ * (x + (shift : ℝ) + ((-z : ℤ) : ℝ))}
          (B (z - (shift : ℤ))) ω =
        ∑ z' ∈ Finset.Ico (-((i + shift : ℕ) : ℤ)) (-((a + shift : ℕ) : ℤ)),
          Set.indicator {ω' | B z' ω' ≤ δ * (x + ((-z' : ℤ) : ℝ))} (B z') ω := by
      refine Finset.sum_nbij' (fun z => z - (shift : ℤ)) (fun z' => z' + (shift : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro z hz; simp only [Finset.mem_Ico] at hz ⊢; omega
      · intro z' hz'; simp only [Finset.mem_Ico] at hz' ⊢; omega
      · intro z _; ring
      · intro z' _; ring
      · intro z _
        have harg : x + (shift : ℝ) + ((-z : ℤ) : ℝ) = x + ((-(z - (shift : ℤ)) : ℤ) : ℝ) := by
          push_cast; ring
        simp only [harg]
    rw [hsum]
    have hcast : ρ * ((i : ℝ) - a) + e * (x + (shift : ℝ) + i) =
        ρ * (((i + shift : ℕ) : ℝ) - ((a + shift : ℕ) : ℝ)) + e * (x + ((i + shift : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hcast]; exact h1
  · have h2 := hgood.2 (i + shift) (a + shift) (by omega)
    have hsum : ∑ z ∈ Finset.Ico (-(i : ℤ)) (-(a : ℤ)), A (z - (shift : ℤ)) ω =
        ∑ z' ∈ Finset.Ico (-((i + shift : ℕ) : ℤ)) (-((a + shift : ℕ) : ℤ)), A z' ω := by
      refine Finset.sum_nbij' (fun z => z - (shift : ℤ)) (fun z' => z' + (shift : ℤ)) ?_ ?_ ?_ ?_ ?_
      · intro z hz; simp only [Finset.mem_Ico] at hz ⊢; omega
      · intro z' hz'; simp only [Finset.mem_Ico] at hz' ⊢; omega
      · intro z _; ring
      · intro z' _; ring
      · intro _ _; rfl
    rw [hsum]
    have hcast : ((i : ℝ) - a) - e * (x + (shift : ℝ) + i) =
        (((i + shift : ℕ) : ℝ) - ((a + shift : ℕ) : ℝ)) - e * (x + ((i + shift : ℕ) : ℝ)) := by
      push_cast; ring
    rw [hcast]; exact h2

/-- Zeroing out any subset of services preserves `EnvelopeGoodEvent` when `B ≥ 0`. -/
private lemma envelopeGoodEvent_zero_subset {Ω : Type*} {A B : ℤ → Ω → ℝ} {ρ δ e x : ℝ} {ω : Ω}
    (hB_nn : ∀ z : ℤ, 0 ≤ B z ω) (hgood : ω ∈ EnvelopeGoodEvent A B ρ δ e x)
    (P : ℤ → Prop) [DecidablePred P] :
    ω ∈ EnvelopeGoodEvent A (fun z ω' => if P z then 0 else B z ω') ρ δ e x := by
  refine ⟨fun i a ha => ?_, hgood.2⟩
  refine (Finset.sum_le_sum fun z _ => ?_).trans (hgood.1 i a ha)
  by_cases hPz : P z
  · simp only [hPz, ↓reduceIte]
    have h0 : Set.indicator {ω' | (0 : ℝ) ≤ δ * (x + ((-z : ℤ) : ℝ))} (fun _ : Ω => (0 : ℝ)) ω = 0 := by
      simp [Set.indicator]
    rw [h0]
    exact Set.indicator_nonneg (fun _ _ => hB_nn z) _
  · simp only [hPz, ↓reduceIte]; exact le_rfl

private lemma forall₂_of_getElem {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (hlen : l₁.length = l₂.length)
    (h : ∀ i (h₁ : i < l₁.length) (h₂ : i < l₂.length), R (l₁[i]'h₁) (l₂[i]'h₂)) :
    List.Forall₂ R l₁ l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => exact List.Forall₂.nil
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases l₂ with
    | nil => simp at hlen
    | cons b bs =>
      refine List.Forall₂.cons (h 0 (by simp) (by simp)) (ih (by simp at hlen; exact hlen) fun i h₁ h₂ => ?_)
      exact h (i + 1) (by simp; omega) (by simp; omega)

private lemma forall₂_le_refl (l : List ℝ) : List.Forall₂ (· ≤ ·) l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a as ih => exact List.Forall₂.cons le_rfl ih

private lemma forall₂_le_trans {l₁ l₂ l₃ : List ℝ}
    (h1 : List.Forall₂ (· ≤ ·) l₁ l₂) (h2 : List.Forall₂ (· ≤ ·) l₂ l₃) :
    List.Forall₂ (· ≤ ·) l₁ l₃ := by
  induction h1 generalizing l₃ with
  | nil => cases h2; exact List.Forall₂.nil
  | cons hab _ ih =>
    cases h2 with
    | cons hbc h2' => exact List.Forall₂.cons (hab.trans hbc) (ih h2')

private lemma forall₂_headD_le {l₁ l₂ : List ℝ} (h : List.Forall₂ (· ≤ ·) l₁ l₂) :
    l₁.headD 0 ≤ l₂.headD 0 := by
  cases h with
  | nil => exact le_rfl
  | cons h1 _ => exact h1

private lemma forall₂_headD_abs_le {e : ℝ} (he : 0 ≤ e) {l₁ l₂ : List ℝ}
    (h : List.Forall₂ (fun a b => |a - b| ≤ e) l₁ l₂) :
    l₁.headD 0 ≤ l₂.headD 0 + e := by
  cases h with
  | nil => simp [he]
  | cons h1 _ =>
    simp only [List.headD_cons]
    linarith [(abs_le.mp h1).2]

private lemma delCount_eq_card_filter (isDel : ℕ → Bool) (n : ℕ) :
    delCount isDel n = ((Finset.range n).filter (fun j => isDel j = true)).card := by
  induction n with
  | zero => simp [delCount]
  | succ n ih =>
    rw [delCount_succ, Finset.range_add_one, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), ih]
    · rw [ih]; simp

/-- Coordinatewise monotonicity of `take r` under `tracked r v` for sorted lists. -/
private lemma take_le_tracked_of_sorted {r v : ℕ} {w : List ℝ} (hw : w.Pairwise (· ≤ ·))
    (hrv : r ≤ v) (hvs : v ≤ w.length) :
    List.Forall₂ (· ≤ ·) (w.take r) (tracked r v w) := by
  have hlen1 : (w.take r).length = r := by rw [List.length_take, min_eq_left (hrv.trans hvs)]
  have hlen2 : (tracked r v w).length = r := tracked_length hrv hvs
  refine forall₂_of_getElem (by rw [hlen1, hlen2]) fun i hi₁ hi₂ => ?_
  have hi_r : i < r := by rwa [hlen1] at hi₁
  have hget1 : (w.take r)[i]'hi₁ = w[i]'(by omega) := List.getElem_take
  have hget2 : (tracked r v w)[i]'hi₂ = w[v - r + i]'(by omega) := by
    change ((w.take v).drop (v - r))[i]'hi₂ = _
    rw [List.getElem_drop, List.getElem_take]
  rw [hget1, hget2]
  by_cases heq : i = v - r + i
  · exact le_of_eq (by congr 1)
  · exact (List.pairwise_iff_getElem.mp hw) i (v - r + i) (by omega) (by omega) (by omega)

/-- Multi-step ordinary comparison on the lowest `k` coordinates (`r = v = k`, zero deletions). -/
private lemma take_runFrom_le_of_ordinary {k : ℕ} (hk : 0 < k) (A B : ℕ → ℝ) (w u : List ℝ)
    (hw : w.Pairwise (· ≤ ·)) (hws : k ≤ w.length) (hu_len : u.length = k)
    (hB : ∀ i, 0 ≤ B i) (h0 : List.Forall₂ (· ≤ ·) (w.take k) u) :
    ∀ t : ℕ, List.Forall₂ (· ≤ ·) ((runFrom A B w t).take k) (runFrom A B u t) := by
  intro t
  induction t with
  | zero => exact h0
  | succ t ih =>
    have hwk_sorted : (runFrom A B w t).Pairwise (· ≤ ·) := runFrom_sorted A B w hw t
    have hwk_len : (runFrom A B w t).length = w.length := runFrom_length A B w t
    have huk_len : (runFrom A B u t).length = k := (runFrom_length A B u t).trans hu_len
    have htr_eq : ∀ l : List ℝ, tracked k k l = l.take k := fun l => by
      unfold tracked; simp
    have hstep := tracked_queueStep_ordinary hwk_sorted hk le_rfl (by omega) huk_len (hB t) (A t)
      (by rwa [htr_eq])
    simpa only [runFrom, htr_eq] using hstep

/-- Every coordinate of `runFrom A B (List.replicate r 0) t` is nonnegative. -/
private lemma runFrom_nonneg_of_mem (A B : ℕ → ℝ) (r : ℕ) :
    ∀ t : ℕ, ∀ y ∈ runFrom A B (List.replicate r 0) t, 0 ≤ y := by
  intro t
  induction t with
  | zero =>
    intro y hy
    simp only [runFrom, List.mem_replicate] at hy
    linarith [hy.2]
  | succ t _ =>
    intro y hy
    cases hrun : runFrom A B (List.replicate r 0) t with
    | nil => simp [runFrom, hrun, queueStep] at hy
    | cons hd tl =>
      simp only [runFrom, hrun, queueStep, List.mem_insertionSort, List.mem_map] at hy
      rcases hy with ⟨z, _, rfl⟩
      exact le_max_left 0 _

/-- Splitting `runFrom` across `a + b` steps. -/
private lemma runFrom_add (A B : ℕ → ℝ) (w : List ℝ) (a b : ℕ) :
    runFrom A B w (a + b) =
      runFrom (fun j => A (a + j)) (fun j => B (a + j)) (runFrom A B w a) b := by
  induction b with
  | zero => simp [runFrom]
  | succ b ih =>
    rw [← Nat.add_assoc, runFrom, runFrom, ih]

/-- Relating `runFrom` to `List.foldl` so `QueueError.queueFold_abs_bound` applies directly. -/
private lemma runFrom_eq_foldl (A B : ℕ → ℝ) (w : List ℝ) :
    ∀ t : ℕ, runFrom A B w t =
      ((List.range t).map fun i => (B i, A i)).foldl (fun v p => queueStep p.1 p.2 v) w := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [runFrom, List.range_succ, List.map_append, List.foldl_append, ← ih]
    simp

/-- Deterministic extra-fine-mark necessity (`paper/bounded.tex`, Subsection 3.2):
    At integer load `ρ = k`, if `ω ∈ EnvelopeGoodEvent A B k δ_L e x` has `m` oldest coarse
    marks with `m`-th oldest at age `n ≤ L * x` and NO other fine marks at threshold `δ_L ≤ δ`,
    then for every finite horizon `N`, `(fromEmpty s N).headD 0 ≤ (3 / 4) * x`. -/
private lemma fromEmpty_headD_le_of_only_m_coarse_marks {Ω : Type*} {A B : ℤ → Ω → ℝ}
    {s k : ℕ} {c c' δ δ_L e x L : ℝ} {ω : Ω}
    (hk : 0 < k) (hks : k < s) (hx : 0 < x) (_hL : 1 ≤ L)
    (hδ_le : δ_L ≤ δ) (hδ_pos : 0 < δ_L) (he_pos : 0 < e) (hc_pos : 0 < c)
    (hA : ∀ i : ℤ, 0 ≤ A i ω) (hB : ∀ i : ℤ, 0 ≤ B i ω)
    (hslope : 0 ≤ c / ((k + 1 : ℕ) : ℝ) + δ_L + e)
    (hslope' : c / ((k + 1 : ℕ) : ℝ) + δ_L + e ≤ 1)
    (hstart' : c / (2 * ((k + 1 : ℕ) : ℝ)) ≤ c / ((k + 1 : ℕ) : ℝ) + δ_L)
    (hc' : c / 2 ≤ c')
    (hzero : (((k + 1 : ℕ) : ℝ) - 1) * (c / ((k + 1 : ℕ) : ℝ) + δ_L + e) ≤ c')
    (hsmall : c' + (1 + ((k + 1 : ℕ) : ℝ)) * e ≤ c)
    (hdrift : c ≤ ((k + 1 : ℕ) : ℝ) - (k : ℝ))
    (hc_small : c * (1 + L) ≤ 1 / 4)
    (hδ_small : ((k - 1 : ℕ) : ℝ) * δ_L * (1 + L) ≤ 1 / 4)
    (he_small : (1 + (k : ℝ)) * e * (1 + L) ≤ 1 / 4)
    (hgood : ω ∈ EnvelopeGoodEvent A B (k : ℝ) δ_L e x)
    (hcoarse : mthOldestCoarseLe δ x L (show 0 < s - k by omega) B ω)
    (hno_extra : ¬ hasAtLeastMarks (s - k + 1) δ_L x B ω)
    (N : ℕ) :
    (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0 ≤ (3 / 4) * x := by
  set m : ℕ := s - k
  have hm : 0 < m := by dsimp only [m]; omega
  rcases hcoarse with ⟨n₀, hn₀_coarse, hn₀_oldest, hn₀_le⟩
  set n_m : ℕ := n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
  have hn_m_pos : 1 ≤ n_m := n₀.2.2 _
  -- Step 0: Show every l ≥ 1 outside range n₀.1 has B(-l) ω ≤ δ_L * (x + l)!
  have hno_fine_outside : ∀ l : ℕ, 1 ≤ l → (∀ i : Fin m, l ≠ n₀.1 i) →
      B (-(l : ℤ)) ω ≤ δ_L * (x + (l : ℝ)) := by
    intro l hl1 hlne
    by_contra hgt
    push Not at hgt
    -- Insert l into the sorted Finset (image n₀.1) to get m + 1 ordered fine marks!
    let S : Finset ℕ := insert l (Finset.univ.image n₀.1)
    have hcard_S : S.card = m + 1 := by
      rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ n₀.2.1.injective,
        Finset.card_univ, Fintype.card_fin]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      exact hlne i hi.symm
    set L_sort : List ℕ := S.sort (· ≥ ·)
    have hL_len : L_sort.length = m + 1 := (Finset.length_sort (· ≥ ·)).trans hcard_S
    have hL_strict : L_sort.Pairwise (· > ·) := by
      have h1 := Finset.pairwise_sort S (· ≥ ·)
      have h2 : L_sort.Pairwise (· ≠ ·) := List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≥ ·))
      exact (h1.and h2).imp fun ⟨hge, hne⟩ => lt_of_le_of_ne hge (Ne.symm hne)
    let n₁ : Fin (m + 1) → ℕ := fun i => L_sort[i.1]'(by omega)
    have hn₁_anti : StrictAnti n₁ := fun i₁ i₂ hlt =>
      (List.pairwise_iff_getElem.mp hL_strict) i₁.1 i₂.1 (by omega) (by omega) hlt
    have hn₁_mem : ∀ i : Fin (m + 1), n₁ i ∈ S := fun i =>
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (l := L_sort) (n := i.1) (by omega))
    have hn₁_pos : ∀ i : Fin (m + 1), 1 ≤ n₁ i := fun i => by
      rcases Finset.mem_insert.mp (hn₁_mem i) with heq | hmem
      · omega
      · rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩; rw [← hr]; exact n₀.2.2 r
    have hn₁_fine : ∀ i : Fin (m + 1), δ_L * (x + (n₁ i : ℝ)) < B (-(n₁ i : ℤ)) ω := fun i => by
      rcases Finset.mem_insert.mp (hn₁_mem i) with heq | hmem
      · rw [heq]; exact hgt
      · rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩
        rw [← hr]
        exact (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans_lt (hn₀_coarse r)
    exact hno_extra ⟨⟨n₁, hn₁_anti, hn₁_pos⟩, hn₁_fine⟩
  -- Handle case N < n_m first: then NO fine marks at all in [1, N]!
  by_cases hN_lt : N < n_m
  · -- Zero fine marks in [1, N], so fromEmpty s N has head ≤ (fromEmpty k N).head ≤ sum ≤ ...
    have hno_in_N : ∀ l : ℕ, 1 ≤ l → l ≤ N → B (-(l : ℤ)) ω ≤ δ_L * (x + (l : ℝ)) := by
      intro l hl1 hlN
      refine hno_fine_outside l hl1 fun i heq => ?_
      have hge_nm : n_m ≤ n₀.1 i := n₀.2.1.antitone (show i ≤ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ by
        change i.1 ≤ m - 1; omega)
      omega
    -- Compare s-server queue to k-server queue directly (zero deletions!)
    have hrep_sorted : (List.replicate s (0 : ℝ)).Pairwise (· ≤ ·) :=
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    have htake0 : List.Forall₂ (· ≤ ·) ((List.replicate s (0 : ℝ)).take k) (List.replicate k (0 : ℝ)) := by
      rw [List.take_replicate, min_eq_left hks.le]
      exact forall₂_le_refl _
    have hle_k := take_runFrom_le_of_ordinary hk
      (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω)
      (List.replicate s 0) (List.replicate k 0) hrep_sorted (by simp; omega) (by simp)
      (fun j => hB _) htake0 N
    have hhead_le : (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0 ≤
        (runFrom (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω)
          (List.replicate k 0) N).headD 0 := by
      rw [fromEmpty_eq_runFrom]
      have htr_hd : (runFrom (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω)
          (List.replicate s 0) N).headD 0 ≤
          ((runFrom (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω)
            (List.replicate s 0) N).take k).headD 0 := by
        cases hrun : runFrom (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω)
            (List.replicate s 0) N with
        | nil => simp
        | cons hd tl => cases k with | zero => omega | succ k' => simp
      exact htr_hd.trans (forall₂_headD_le hle_k)
    have hhead_le_sum : (runFrom (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω)
        (List.replicate k 0) N).headD 0 ≤
        (runFrom (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω)
          (List.replicate k 0) N).sum := by
      cases hrun : runFrom (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω)
          (List.replicate k 0) N with
      | nil => simp
      | cons hd tl =>
        simp only [List.headD_cons, List.sum_cons]
        have htl_nn : 0 ≤ tl.sum := List.sum_nonneg fun y hy => by
          have : y ∈ hd :: tl := List.mem_cons_of_mem hd hy
          rw [← hrun] at this
          exact runFrom_nonneg_of_mem _ _ k N y this
        linarith
    have hsum_le := runFrom_empty_sum_le_maxSuffix_add
      (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω) k hk
      (fun _ => hA _) (fun _ => hB _) N
    -- Bound maxService and maxSuffix on [1, N] (where N < n_m ≤ L * x)!
    have hmaxB : maxService (fun j => B ((j : ℤ) - (N : ℤ)) ω) N ≤ δ_L * (x + (n_m : ℝ)) := by
      have hbd : ∀ t ≤ N, maxService (fun j => B ((j : ℤ) - (N : ℤ)) ω) t ≤ δ_L * (x + (n_m : ℝ)) := by
        intro t; induction t with
        | zero => intro _; simp [maxService]; positivity
        | succ t iht =>
          intro ht
          refine max_le (iht (by omega)) ?_
          dsimp only
          have hidx : (t : ℤ) - (N : ℤ) = -((N - t : ℕ) : ℤ) := by omega
          rw [hidx]
          refine (hno_in_N (N - t) (by omega) (by omega)).trans ?_
          have hle_nm : N - t ≤ n_m := by omega
          have hcast_le : ((N - t : ℕ) : ℝ) ≤ (n_m : ℝ) := Nat.cast_le.mpr hle_nm
          exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      exact hbd N le_rfl
    have hmaxSuf : maxSuffix k (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω) N ≤
        (1 + (k : ℝ)) * e * (x + (n_m : ℝ)) := by
      have hsuf : ∀ j ≤ N, suffixSum k (fun j => A ((j : ℤ) - (N : ℤ)) ω) (fun j => B ((j : ℤ) - (N : ℤ)) ω) j N ≤
          (1 + (k : ℝ)) * e * (x + (n_m : ℝ)) := by
        intro j hj
        unfold suffixSum
        by_cases heq : j = N
        · subst heq; simp; positivity
        · have hB_sum : ∑ t ∈ Finset.Ico j N, B ((t : ℤ) - (N : ℤ)) ω =
              ∑ z ∈ Finset.Ico (-((N - j : ℕ) : ℤ)) (-(0 : ℕ) : ℤ),
                Set.indicator {ω' | B z ω' ≤ δ_L * (x + ((-z : ℤ) : ℝ))} (B z) ω := by
            refine Finset.sum_nbij' (fun t => (t : ℤ) - (N : ℤ)) (fun z => (N : ℕ) - (-z).toNat) ?_ ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
            · intro z hz; simp only [Finset.mem_Ico] at hz ⊢; omega
            · intro t ht; simp only [Finset.mem_Ico] at ht; omega
            · intro z hz; simp only [Finset.mem_Ico] at hz; omega
            · intro t ht; simp only [Finset.mem_Ico] at ht
              have hidx : (t : ℤ) - (N : ℤ) = -((N - t : ℕ) : ℤ) := by omega
              have hle_ind : ω ∈ {ω' | B ((t : ℤ) - (N : ℤ)) ω' ≤ δ_L * (x + ((-((t : ℤ) - (N : ℤ)) : ℤ) : ℝ))} := by
                show B ((t : ℤ) - (N : ℤ)) ω ≤ _
                rw [hidx]; simpa using hno_in_N (N - t) (by omega) (by omega)
              exact (Set.indicator_of_mem hle_ind (B ((t : ℤ) - (N : ℤ)))).symm
          have hA_sum : ∑ t ∈ Finset.Ico j N, A ((t : ℤ) - (N : ℤ)) ω =
              ∑ z ∈ Finset.Ico (-((N - j : ℕ) : ℤ)) (-(0 : ℕ) : ℤ), A z ω := by
            refine Finset.sum_nbij' (fun t => (t : ℤ) - (N : ℤ)) (fun z => (N : ℕ) - (-z).toNat) ?_ ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
            · intro z hz; simp only [Finset.mem_Ico] at hz ⊢; omega
            · intro t ht; simp only [Finset.mem_Ico] at ht; omega
            · intro z hz; simp only [Finset.mem_Ico] at hz; omega
            · intro _ _; rfl
          have hg1 := hgood.1 (N - j) 0 (by omega)
          have hg2 := hgood.2 (N - j) 0 (by omega)
          simp only [Nat.cast_zero, sub_zero, neg_zero] at hg1 hg2 hB_sum hA_sum
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hB_sum, hA_sum]
          have hNj_le : ((N - j : ℕ) : ℝ) ≤ (n_m : ℝ) := by exact_mod_cast (show N - j ≤ n_m by omega)
          have hkg2 := mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg (α := ℝ) k)
          have he_nj : e * (x + ((N - j : ℕ) : ℝ)) ≤ e * (x + (n_m : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) he_pos.le
          have hke_nj : (k : ℝ) * (e * (x + ((N - j : ℕ) : ℝ))) ≤ (k : ℝ) * (e * (x + (n_m : ℝ))) :=
            mul_le_mul_of_nonneg_left he_nj (Nat.cast_nonneg k)
          linarith
      unfold maxSuffix
      rw [Finset.sup'_le_iff]
      intro j hj
      exact hsuf j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hxm_le : x + (n_m : ℝ) ≤ (1 + L) * x := by linarith
    have htot : (fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0 ≤
        ((1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * ((1 + L) * x) := by
      calc _ ≤ maxSuffix k _ _ N + ((k - 1 : ℕ) : ℝ) * maxService _ N := hhead_le.trans (hhead_le_sum.trans hsum_le)
        _ ≤ (1 + (k : ℝ)) * e * (x + (n_m : ℝ)) + ((k - 1 : ℕ) : ℝ) * (δ_L * (x + (n_m : ℝ))) := by
              gcongr
        _ = ((1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * (x + (n_m : ℝ)) := by ring
        _ ≤ ((1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * ((1 + L) * x) :=
              mul_le_mul_of_nonneg_left hxm_le (by positivity)
    nlinarith
  · -- Main case: n_m ≤ N! Split N = (N - n_m) + 1 + (n_m - 1)!
    have hn_m_le_N : n_m ≤ N := not_lt.mp hN_lt
    let A_fwd : ℕ → ℝ := fun j => A ((j : ℤ) - (N : ℤ)) ω
    let B_fwd : ℕ → ℝ := fun j => B ((j : ℤ) - (N : ℤ)) ω
    have hsplit_N : N = (N - n_m) + 1 + (n_m - 1) := by omega
    rw [fromEmpty_eq_runFrom]
    change (runFrom A_fwd B_fwd (List.replicate s 0) N).headD 0 ≤ _
    rw [hsplit_N, runFrom_add, runFrom_add]
    set w_pre : List ℝ := runFrom A_fwd B_fwd (List.replicate s 0) (N - n_m)
    -- Phase A: bound w_pre.take (k + 1) by c * (x + n_m) using (k + 1)-server deletion!
    let isDel : ℕ → Bool := fun j => decide (∃ i : Fin m, i.1 < m - 1 ∧ N - j = n₀.1 i)
    have hdel_le : delCount isDel (N - n_m) ≤ m - 1 := by
      rw [delCount_eq_card_filter]
      by_cases hm1 : m = 1
      · have hemp : ((Finset.range (N - n_m)).filter (fun j => isDel j = true)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro j _
          simp only [isDel, decide_eq_true_eq, not_exists, not_and]
          intro i hi; omega
        rw [hemp, Finset.card_empty]; omega
      · have hm2 : 0 < m - 1 := by omega
        let f : ℕ → Fin (m - 1) := fun j =>
          if h : ∃ i : Fin m, i.1 < m - 1 ∧ N - j = n₀.1 i then
            ⟨(Classical.choose h).1, (Classical.choose_spec h).1⟩
          else ⟨0, hm2⟩
        have hcard_le : ((Finset.range (N - n_m)).filter (fun j => isDel j = true)).card ≤
            (Finset.univ : Finset (Fin (m - 1))).card := by
          refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
          intro j₁ hj₁ j₂ hj₂ heq
          have hj1_lt : j₁ < N - n_m := Finset.mem_range.mp (Finset.mem_filter.mp hj₁).1
          have hj2_lt : j₂ < N - n_m := Finset.mem_range.mp (Finset.mem_filter.mp hj₂).1
          have hex1 : ∃ i : Fin m, i.1 < m - 1 ∧ N - j₁ = n₀.1 i :=
            decide_eq_true_eq.mp (Finset.mem_filter.mp hj₁).2
          have hex2 : ∃ i : Fin m, i.1 < m - 1 ∧ N - j₂ = n₀.1 i :=
            decide_eq_true_eq.mp (Finset.mem_filter.mp hj₂).2
          dsimp only [f] at heq
          rw [dif_pos hex1, dif_pos hex2] at heq
          have hval_eq : (Classical.choose hex1).1 = (Classical.choose hex2).1 :=
            congrArg (Fin.val (n := m - 1)) heq
          have hfin : Classical.choose hex1 = Classical.choose hex2 := Fin.ext hval_eq
          have h1 := (Classical.choose_spec hex1).2
          have h2 := (Classical.choose_spec hex2).2
          rw [hfin] at h1
          omega
        simpa using hcard_le
    set u_pre : List ℝ :=
      runFrom A_fwd (fun j => if isDel j then 0 else B_fwd j) (List.replicate (k + 1) 0) (N - n_m)
    have hrep_s_sorted : (List.replicate s (0 : ℝ)).Pairwise (· ≤ ·) :=
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    have hrep_k1_sorted : (List.replicate (k + 1) (0 : ℝ)).Pairwise (· ≤ ·) :=
      List.pairwise_replicate.mpr (Or.inr le_rfl)
    have htr0 : List.Forall₂ (· ≤ ·)
        (tracked (List.replicate (k + 1) (0 : ℝ)).length (List.replicate s (0 : ℝ)).length
          (List.replicate s (0 : ℝ)))
        (List.replicate (k + 1) (0 : ℝ)) := by
      have hsub : tracked (k + 1) s (List.replicate s (0 : ℝ)) = List.replicate (k + 1) (0 : ℝ) := by
        unfold tracked
        rw [List.take_replicate, min_eq_left le_rfl, List.drop_replicate]
        congr 1; omega
      simp only [List.length_replicate]
      rw [hsub]
      exact forall₂_le_refl _
    have htracked := tracked_runFrom_le A_fwd B_fwd isDel (List.replicate s 0) (List.replicate (k + 1) 0)
      hrep_s_sorted hrep_k1_sorted (by simp) (fun j _ => hB _) htr0 (N - n_m) (by simp; omega)
    have hw_pre_sorted : w_pre.Pairwise (· ≤ ·) := runFrom_sorted A_fwd B_fwd _ hrep_s_sorted (N - n_m)
    have hw_pre_len : w_pre.length = s := (runFrom_length A_fwd B_fwd _ (N - n_m)).trans (by simp)
    have hw_pre_le_u : List.Forall₂ (· ≤ ·) (w_pre.take (k + 1)) u_pre := by
      have h1 := take_le_tracked_of_sorted (r := k + 1) (v := s - delCount isDel (N - n_m))
        hw_pre_sorted (by omega) (by rw [hw_pre_len]; omega)
      simp only [List.length_replicate] at htracked
      exact forall₂_le_trans h1 htracked
    -- Identify u_pre with fromEmpty (k + 1) (N - n_m) on shifted & zeroed inputs!
    let A_sh : ℤ → Ω → ℝ := fun z ω' => A (z - (n_m : ℤ)) ω'
    let P_del : ℤ → Prop := fun z => ∃ i : Fin m, i.1 < m - 1 ∧ z = -(n₀.1 i : ℤ) + (n_m : ℤ)
    letI : DecidablePred P_del := fun _ => Classical.dec _
    let B_sh : ℤ → Ω → ℝ := fun z ω' => if P_del z then 0 else B (z - (n_m : ℤ)) ω'
    have hu_pre_eq : u_pre = fromEmpty (k + 1) (N - n_m) (fun z => A_sh z ω) (fun z => B_sh z ω) := by
      rw [fromEmpty_eq_runFrom]
      have hcongr : ∀ t ≤ N - n_m,
          runFrom A_fwd (fun j => if isDel j then 0 else B_fwd j) (List.replicate (k + 1) 0) t =
          runFrom (fun j => A_sh ((j : ℤ) - ((N - n_m : ℕ) : ℤ)) ω)
            (fun j => B_sh ((j : ℤ) - ((N - n_m : ℕ) : ℤ)) ω) (List.replicate (k + 1) 0) t := by
        intro t
        induction t with
        | zero => intro _; rfl
        | succ t iht =>
          intro ht
          rw [runFrom, runFrom, iht (by omega)]
          have hAeq : A_fwd t = A_sh ((t : ℤ) - ((N - n_m : ℕ) : ℤ)) ω := by
            dsimp only [A_fwd, A_sh]
            congr 1; omega
          have hBeq : (if isDel t then 0 else B_fwd t) = B_sh ((t : ℤ) - ((N - n_m : ℕ) : ℤ)) ω := by
            dsimp only [isDel, B_fwd, B_sh, P_del]
            have hiff : (∃ i : Fin m, i.1 < m - 1 ∧ N - t = n₀.1 i) ↔
                (∃ i : Fin m, i.1 < m - 1 ∧ (t : ℤ) - ((N - n_m : ℕ) : ℤ) = -(n₀.1 i : ℤ) + (n_m : ℤ)) := by
              constructor <;> rintro ⟨i, hi, hEq⟩ <;> refine ⟨i, hi, ?_⟩ <;> omega
            by_cases hcond : ∃ i : Fin m, i.1 < m - 1 ∧ N - t = n₀.1 i
            · rw [if_pos (decide_eq_true hcond), if_pos (hiff.mp hcond)]
            · rw [if_neg (by simpa using hcond), if_neg (fun h => hcond (hiff.mpr h))]
              have hsub_z : ((N - n_m : ℕ) : ℤ) = (N : ℤ) - (n_m : ℤ) := Nat.cast_sub hn_m_le_N
              exact congrArg (fun z : ℤ => B z ω) (by linarith)
          rw [hAeq, hBeq]
      exact hcongr (N - n_m) le_rfl
    have hgood_sh : ω ∈ EnvelopeGoodEvent A_sh B_sh (k : ℝ) δ_L e (x + (n_m : ℝ)) :=
      envelopeGoodEvent_zero_subset (fun z => hB (z - (n_m : ℤ))) (envelopeGoodEvent_shift hgood n_m) P_del
    have hno_sh : ∀ l : ℕ, 1 ≤ l → l ≤ N - n_m →
        B_sh (-(l : ℤ)) ω ≤ δ_L * ((x + (n_m : ℝ)) + (l : ℝ)) := by
      intro l hl1 hlN
      dsimp only [B_sh, P_del]
      by_cases hdel : ∃ i : Fin m, i.1 < m - 1 ∧ -(l : ℤ) = -(n₀.1 i : ℤ) + (n_m : ℤ)
      · rw [if_pos hdel]; positivity
      · rw [if_neg hdel]
        have hidx : -(l : ℤ) - (n_m : ℤ) = -((l + n_m : ℕ) : ℤ) := by push_cast; ring
        rw [hidx]
        have hnot_in : ∀ i : Fin m, l + n_m ≠ n₀.1 i := by
          intro i heq
          by_cases hilt : i.1 < m - 1
          · exact hdel ⟨i, hilt, by omega⟩
          · have hi_eq : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext (show i.1 = m - 1 by have := i.2; omega)
            rw [hi_eq] at heq
            have hnm_def : n₀.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = n_m := rfl
            omega
        have hbd := hno_fine_outside (l + n_m) (by omega) hnot_in
        convert hbd using 2
        push_cast; ring
    have hu_pre_sum : u_pre.sum ≤ c * (x + (n_m : ℝ)) := by
      rw [hu_pre_eq]
      exact fromEmpty_sum_le_of_no_coarse_marks (Nat.succ_pos k) (by positivity) hc_pos.le he_pos.le
        (fun z => hA (z - (n_m : ℤ))) hslope hslope' hstart' hc' hzero hsmall hdrift hgood_sh
        (N - n_m) hno_sh
    set M_pre : ℝ := c * (x + (n_m : ℝ))
    have hM_pre_nn : 0 ≤ M_pre := by dsimp only [M_pre]; positivity
    have hu_pre_le_M : List.Forall₂ (· ≤ ·) u_pre (List.replicate (k + 1) M_pre) := by
      have hlen_u : u_pre.length = k + 1 :=
        (runFrom_length _ _ _ (N - n_m)).trans (by simp)
      refine forall₂_of_getElem (by rw [hlen_u, List.length_replicate]) fun i hi₁ hi₂ => ?_
      rw [List.getElem_replicate]
      have hmem : u_pre[i]'hi₁ ∈ u_pre := List.getElem_mem hi₁
      have hle_sum : u_pre[i]'hi₁ ≤ u_pre.sum :=
        List.single_le_sum (fun y hy => runFrom_nonneg_of_mem _ _ (k + 1) (N - n_m) y hy) _ hmem
      exact hle_sum.trans hu_pre_sum
    have hw_pre_le_M : List.Forall₂ (· ≤ ·) (w_pre.take (k + 1)) (List.replicate (k + 1) M_pre) :=
      forall₂_le_trans hw_pre_le_u hu_pre_le_M
    -- Phase B: single step at -n_m (deletion via take_queueStep_delete_drop)!
    set w_after : List ℝ :=
      runFrom (fun j => A_fwd (N - n_m + j)) (fun j => B_fwd (N - n_m + j)) w_pre 1
    have hw_after_eq : w_after = queueStep (B_fwd (N - n_m)) (A_fwd (N - n_m)) w_pre := by
      simp [w_after, runFrom]
    have hw_after_sorted : w_after.Pairwise (· ≤ ·) :=
      runFrom_sorted _ _ w_pre hw_pre_sorted 1
    have hw_after_len : w_after.length = s := (runFrom_length _ _ w_pre 1).trans hw_pre_len
    have hw_after_le_M : List.Forall₂ (· ≤ ·) (w_after.take k) (List.replicate k M_pre) := by
      rw [hw_after_eq]
      have hdrop := take_queueStep_delete_drop hw_pre_sorted (by omega) (by rw [hw_pre_len]; omega)
        (B_fwd (N - n_m)) (A_fwd (N - n_m)) hw_pre_le_M
      have hsub_eq : k + 1 - 1 = k := by omega
      rw [hsub_eq] at hdrop
      have hmap_le : List.Forall₂ (· ≤ ·)
          ((List.replicate (k + 1) M_pre).tail.map (fun y => max 0 (y - A_fwd (N - n_m))))
          (List.replicate k M_pre) := by
        rw [List.replicate_succ, List.tail_cons, List.map_replicate]
        refine forall₂_of_getElem (by simp) fun i _ _ => ?_
        simp only [List.getElem_replicate]
        have hAn : 0 ≤ A_fwd (N - n_m) := hA _
        exact max_le hM_pre_nn (by linarith)
      exact forall₂_le_trans hdrop hmap_le
    -- Phase C: n_m - 1 ordinary steps from -(n_m - 1) to 0!
    let A_tail : ℕ → ℝ := fun j => A_fwd (N - n_m + 1 + j)
    let B_tail : ℕ → ℝ := fun j => B_fwd (N - n_m + 1 + j)
    have htail_le := take_runFrom_le_of_ordinary hk A_tail B_tail w_after (List.replicate k M_pre)
      hw_after_sorted (by rw [hw_after_len]; omega) (by simp) (fun j => hB _) hw_after_le_M (n_m - 1)
    have hhead_le_M : (runFrom A_tail B_tail w_after (n_m - 1)).headD 0 ≤
        (runFrom A_tail B_tail (List.replicate k M_pre) (n_m - 1)).headD 0 := by
      have htr_hd : (runFrom A_tail B_tail w_after (n_m - 1)).headD 0 ≤
          ((runFrom A_tail B_tail w_after (n_m - 1)).take k).headD 0 := by
        cases hrun : runFrom A_tail B_tail w_after (n_m - 1) with
        | nil => simp
        | cons hd tl => cases k with | zero => omega | succ k' => simp
      exact htr_hd.trans (forall₂_headD_le htail_le)
    -- Compare runFrom from M_pre vs runFrom from 0 via QueueError.queueFold_abs_bound!
    have hinit_abs : List.Forall₂ (fun a b => |a - b| ≤ M_pre)
        (List.replicate k M_pre) (List.replicate k 0) := by
      refine forall₂_of_getElem (by simp) fun i _ _ => ?_
      simp [abs_of_nonneg hM_pre_nn]
    have hfold_abs := queueFold_abs_bound M_pre hM_pre_nn
      ((List.range (n_m - 1)).map fun j => (B_tail j, A_tail j)) hinit_abs
    rw [← runFrom_eq_foldl, ← runFrom_eq_foldl] at hfold_abs
    have hhead_diff : (runFrom A_tail B_tail (List.replicate k M_pre) (n_m - 1)).headD 0 ≤
        (runFrom A_tail B_tail (List.replicate k 0) (n_m - 1)).headD 0 + M_pre :=
      forall₂_headD_abs_le hM_pre_nn hfold_abs
    -- Bound the empty-start k-server queue over the n_m - 1 ordinary steps!
    have hhead0_le_sum : (runFrom A_tail B_tail (List.replicate k 0) (n_m - 1)).headD 0 ≤
        (runFrom A_tail B_tail (List.replicate k 0) (n_m - 1)).sum := by
      cases hrun : runFrom A_tail B_tail (List.replicate k 0) (n_m - 1) with
      | nil => simp
      | cons hd tl =>
        simp only [List.headD_cons, List.sum_cons]
        have htl_nn : 0 ≤ tl.sum := List.sum_nonneg fun y hy => by
          have : y ∈ hd :: tl := List.mem_cons_of_mem hd hy
          rw [← hrun] at this
          exact runFrom_nonneg_of_mem _ _ k (n_m - 1) y this
        linarith
    have hsum0_le := runFrom_empty_sum_le_maxSuffix_add A_tail B_tail k hk
      (fun _ => hA _) (fun _ => hB _) (n_m - 1)
    have hno_tail : ∀ l : ℕ, 1 ≤ l → l ≤ n_m - 1 → B (-(l : ℤ)) ω ≤ δ_L * (x + (l : ℝ)) := by
      intro l hl1 hl_lt
      refine hno_fine_outside l hl1 fun i heq => ?_
      have hge_nm : n_m ≤ n₀.1 i := n₀.2.1.antitone (show i ≤ ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ by
        change i.1 ≤ m - 1; omega)
      omega
    have hA_tail_idx : ∀ j : ℕ, A_tail j = A ((j : ℤ) - ((n_m - 1 : ℕ) : ℤ)) ω := fun j => by
      dsimp only [A_tail, A_fwd]; congr 1; omega
    have hB_tail_idx : ∀ j : ℕ, B_tail j = B ((j : ℤ) - ((n_m - 1 : ℕ) : ℤ)) ω := fun j => by
      dsimp only [B_tail, B_fwd]; congr 1; omega
    have hmaxB_tail : maxService B_tail (n_m - 1) ≤ δ_L * (x + (n_m : ℝ)) := by
      have hbd : ∀ t ≤ n_m - 1, maxService B_tail t ≤ δ_L * (x + (n_m : ℝ)) := by
        intro t; induction t with
        | zero => intro _; simp [maxService]; positivity
        | succ t iht =>
          intro ht
          refine max_le (iht (by omega)) ?_
          rw [hB_tail_idx t]
          have hidx : (t : ℤ) - ((n_m - 1 : ℕ) : ℤ) = -(((n_m - 1) - t : ℕ) : ℤ) := by omega
          rw [hidx]
          refine (hno_tail ((n_m - 1) - t) (by omega) (by omega)).trans ?_
          have hle_nm : ((n_m - 1) - t : ℕ) ≤ n_m := by omega
          have hcast_le : (((n_m - 1) - t : ℕ) : ℝ) ≤ (n_m : ℝ) := Nat.cast_le.mpr hle_nm
          exact mul_le_mul_of_nonneg_left (by linarith) hδ_pos.le
      exact hbd (n_m - 1) le_rfl
    have hmaxSuf_tail : maxSuffix k A_tail B_tail (n_m - 1) ≤ (1 + (k : ℝ)) * e * (x + (n_m : ℝ)) := by
      have hsuf : ∀ j ≤ n_m - 1, suffixSum k A_tail B_tail j (n_m - 1) ≤
          (1 + (k : ℝ)) * e * (x + (n_m : ℝ)) := by
        intro j hj
        unfold suffixSum
        by_cases heq : j = n_m - 1
        · subst heq; simp; positivity
        · have hB_sum : ∑ t ∈ Finset.Ico j (n_m - 1), B_tail t =
              ∑ z ∈ Finset.Ico (-(((n_m - 1) - j : ℕ) : ℤ)) (-(0 : ℕ) : ℤ),
                Set.indicator {ω' | B z ω' ≤ δ_L * (x + ((-z : ℤ) : ℝ))} (B z) ω := by
            refine Finset.sum_nbij' (fun t => (t : ℤ) - ((n_m - 1 : ℕ) : ℤ))
              (fun z => (n_m - 1) - (-z).toNat) ?_ ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
            · intro z hz; simp only [Finset.mem_Ico] at hz ⊢; omega
            · intro t ht; simp only [Finset.mem_Ico] at ht; omega
            · intro z hz; simp only [Finset.mem_Ico] at hz; omega
            · intro t ht; simp only [Finset.mem_Ico] at ht
              rw [hB_tail_idx t]
              have hidx : (t : ℤ) - ((n_m - 1 : ℕ) : ℤ) = -(((n_m - 1) - t : ℕ) : ℤ) := by omega
              have hle_ind : ω ∈ {ω' | B ((t : ℤ) - ((n_m - 1 : ℕ) : ℤ)) ω' ≤
                  δ_L * (x + ((-((t : ℤ) - ((n_m - 1 : ℕ) : ℤ)) : ℤ) : ℝ))} := by
                show B ((t : ℤ) - ((n_m - 1 : ℕ) : ℤ)) ω ≤ _
                rw [hidx]; simpa using hno_tail ((n_m - 1) - t) (by omega) (by omega)
              exact (Set.indicator_of_mem hle_ind (B ((t : ℤ) - ((n_m - 1 : ℕ) : ℤ)))).symm
          have hA_sum : ∑ t ∈ Finset.Ico j (n_m - 1), A_tail t =
              ∑ z ∈ Finset.Ico (-(((n_m - 1) - j : ℕ) : ℤ)) (-(0 : ℕ) : ℤ), A z ω := by
            refine Finset.sum_nbij' (fun t => (t : ℤ) - ((n_m - 1 : ℕ) : ℤ))
              (fun z => (n_m - 1) - (-z).toNat) ?_ ?_ ?_ ?_ ?_
            · intro t ht; simp only [Finset.mem_Ico] at ht ⊢; omega
            · intro z hz; simp only [Finset.mem_Ico] at hz ⊢; omega
            · intro t ht; simp only [Finset.mem_Ico] at ht; omega
            · intro z hz; simp only [Finset.mem_Ico] at hz; omega
            · intro t _; exact hA_tail_idx t
          have hg1 := hgood.1 ((n_m - 1) - j) 0 (by omega)
          have hg2 := hgood.2 ((n_m - 1) - j) 0 (by omega)
          simp only [Nat.cast_zero, sub_zero, neg_zero] at hg1 hg2 hB_sum hA_sum
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hB_sum, hA_sum]
          have hNj_le : (((n_m - 1) - j : ℕ) : ℝ) ≤ (n_m : ℝ) := by
            exact_mod_cast (show (n_m - 1) - j ≤ n_m by omega)
          have hkg2 := mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg (α := ℝ) k)
          have he_nj : e * (x + (((n_m - 1) - j : ℕ) : ℝ)) ≤ e * (x + (n_m : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith) he_pos.le
          have hke_nj : (k : ℝ) * (e * (x + (((n_m - 1) - j : ℕ) : ℝ))) ≤ (k : ℝ) * (e * (x + (n_m : ℝ))) :=
            mul_le_mul_of_nonneg_left he_nj (Nat.cast_nonneg k)
          linarith
      unfold maxSuffix
      rw [Finset.sup'_le_iff]
      intro j hj
      exact hsuf j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
    have hxm_le : x + (n_m : ℝ) ≤ (1 + L) * x := by linarith
    have hstep_bd : maxSuffix k A_tail B_tail (n_m - 1) +
        ((k - 1 : ℕ) : ℝ) * maxService B_tail (n_m - 1) + M_pre ≤
        (c + (1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * ((1 + L) * x) := by
      have h1 : ((k - 1 : ℕ) : ℝ) * maxService B_tail (n_m - 1) ≤
          ((k - 1 : ℕ) : ℝ) * (δ_L * (x + (n_m : ℝ))) :=
        mul_le_mul_of_nonneg_left hmaxB_tail (Nat.cast_nonneg _)
      have h2 : (1 + (k : ℝ)) * e * (x + (n_m : ℝ)) + ((k - 1 : ℕ) : ℝ) * (δ_L * (x + (n_m : ℝ))) + M_pre =
          (c + (1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * (x + (n_m : ℝ)) := by
        dsimp only [M_pre]; ring
      have h3 : (c + (1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * (x + (n_m : ℝ)) ≤
          (c + (1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * ((1 + L) * x) :=
        mul_le_mul_of_nonneg_left hxm_le (by positivity)
      linarith
    have htot : (runFrom A_tail B_tail w_after (n_m - 1)).headD 0 ≤
        (c + (1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * ((1 + L) * x) :=
      (hhead_le_M.trans hhead_diff).trans ((add_le_add (hhead0_le_sum.trans hsum0_le) le_rfl).trans hstep_bd)
    have hfin_bd : (c + (1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * ((1 + L) * x) ≤ (3 / 4 : ℝ) * x := by
      have hsum_coeff : (c + (1 + (k : ℝ)) * e + ((k - 1 : ℕ) : ℝ) * δ_L) * (1 + L) ≤ 3 / 4 := by
        linarith
      nlinarith
    exact htot.trans hfin_bd

/-- Probabilistic extra-fine-mark necessity (`paper/bounded.tex`, Subsection 3.2):
    for any fixed `δ > 0`, `L ≥ 1`, and `Q > 0`, there exists `δ_L ∈ (0, δ]` such that
    for every `δ' ∈ (0, δ_L]`, having `D > x`, `m`-th oldest `δ`-coarse mark at age `≤ L * x`,
    and fewer than `m + 1` marks at threshold `δ'` has probability `O(x ^ (-Q))`. -/
theorem extra_fine_mark_necessity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s k : ℕ} {α δ L Q : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α) (hδ : 0 < δ) (hL : 1 ≤ L) (hQ_pos : 0 < Q)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    ∃ δ_L > 0, δ_L ≤ δ ∧ ∃ C > 0, ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ_L →
      ∀ᶠ x in atTop,
        μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩
           {ω | mthOldestCoarseLe δ x L (show 0 < s - k by omega) B ω} ∩
           {ω | ¬ hasAtLeastMarks (s - k + 1) δ' x B ω}) ≤
          ENNReal.ofReal (C * x ^ (-Q)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hL_pos : (0 : ℝ) < 1 + L := by linarith
  let c : ℝ := min (1 / (4 * (1 + L))) (1 / 2)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  have hc_drift : c < ((k + 1 : ℕ) : ℝ) - (k : ℝ) := by
    have h1 : c ≤ 1 / 2 := min_le_right _ _
    push_cast; linarith
  have hc_small : c * (1 + L) ≤ 1 / 4 := by
    have h1 : c ≤ 1 / (4 * (1 + L)) := min_le_left _ _
    have h2 := mul_le_mul_of_nonneg_right h1 hL_pos.le
    have h3 : 1 / (4 * (1 + L)) * (1 + L) = 1 / 4 := by field_simp
    linarith
  obtain ⟨c', δ₀, e₀, hδ₀, he₀, hparams⟩ := envelope_params_exist (Nat.succ_pos k) hk_pos hc_pos hc_drift
  let e : ℝ := min e₀ (1 / (4 * (1 + (k : ℝ)) * (1 + L)))
  have he_pos : 0 < e := lt_min he₀ (by positivity)
  have he_le0 : e ≤ e₀ := min_le_left _ _
  have he_small : (1 + (k : ℝ)) * e * (1 + L) ≤ 1 / 4 := by
    have h1 : e ≤ 1 / (4 * (1 + (k : ℝ)) * (1 + L)) := min_le_right _ _
    have h2 : (1 + (k : ℝ)) * (1 / (4 * (1 + (k : ℝ)) * (1 + L))) * (1 + L) = 1 / 4 := by field_simp
    nlinarith [mul_pos (show (0 : ℝ) < 1 + (k : ℝ) by positivity) hL_pos]
  obtain ⟨δ_prob, hδ_prob, C, hC, hev_prob⟩ := envelope_good_event_prob hα he_pos hQ_pos hQ hF
  let δ_L : ℝ := min δ (min δ₀ (min δ_prob (1 / (4 * (1 + (k : ℝ)) * (1 + L)))))
  have hδ_L_pos : 0 < δ_L := lt_min hδ (lt_min hδ₀ (lt_min hδ_prob (by positivity)))
  have hδ_L_le_δ : δ_L ≤ δ := min_le_left _ _
  have hδ_L_le_δ₀ : δ_L ≤ δ₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_L_le_prob : δ_L ≤ δ_prob := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_L_le_small : δ_L ≤ 1 / (4 * (1 + (k : ℝ)) * (1 + L)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 :=
    ae_iff.mp hAB_nn
  refine ⟨δ_L, hδ_L_pos, hδ_L_le_δ, C, hC, fun δ' hδ'_pos hδ'_le => ?_⟩
  have hδ'_le_δ : δ' ≤ δ := hδ'_le.trans hδ_L_le_δ
  have hδ'_le_δ₀ : δ' ≤ δ₀ := hδ'_le.trans hδ_L_le_δ₀
  have hδ'_le_prob : δ' ≤ δ_prob := hδ'_le.trans hδ_L_le_prob
  have hδ'_small : ((k - 1 : ℕ) : ℝ) * δ' * (1 + L) ≤ 1 / 4 := by
    have h1 : δ' ≤ 1 / (4 * (1 + (k : ℝ)) * (1 + L)) := hδ'_le.trans hδ_L_le_small
    have h2 : ((k - 1 : ℕ) : ℝ) ≤ 1 + (k : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
      linarith
    have h3 : (1 + (k : ℝ)) * (1 / (4 * (1 + (k : ℝ)) * (1 + L))) * (1 + L) = 1 / 4 := by field_simp
    calc ((k - 1 : ℕ) : ℝ) * δ' * (1 + L)
        ≤ (1 + (k : ℝ)) * δ' * (1 + L) := by gcongr
      _ ≤ (1 + (k : ℝ)) * (1 / (4 * (1 + (k : ℝ)) * (1 + L))) * (1 + L) := by gcongr
      _ = 1 / 4 := h3
  have hp := hparams δ' e hδ'_pos hδ'_le_δ₀ he_pos he_le0
  filter_upwards [hev_prob δ' hδ'_pos hδ'_le_prob, eventually_gt_atTop (0 : ℝ)] with x hx_prob hx_pos
  have hsub :
      ({ω | ENNReal.ofReal x < wait s A B ω} ∩
       {ω | mthOldestCoarseLe δ x L (show 0 < s - k by omega) B ω} ∩
       {ω | ¬ hasAtLeastMarks (s - k + 1) δ' x B ω}) ⊆
      (EnvelopeGoodEvent A B (k : ℝ) δ' e x)ᶜ ∪
      {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} := by
    rintro ω ⟨⟨hwait, hcoarse⟩, hno_extra⟩
    by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
    · left
      intro hgood
      have hle_all : ∀ N : ℕ,
          ENNReal.ofReal ((fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0) ≤
            ENNReal.ofReal ((3 / 4 : ℝ) * x) := fun N =>
        ENNReal.ofReal_le_ofReal
          (fromEmpty_headD_le_of_only_m_coarse_marks hk hks hx_pos hL hδ'_le_δ hδ'_pos he_pos hc_pos
            hnn.1 hnn.2 hp.1 hp.2.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2.1 hp.2.2.2.2.2.2
            hc_small hδ'_small he_small hgood hcoarse hno_extra N)
      have hwait_le : wait s A B ω ≤ ENNReal.ofReal ((3 / 4 : ℝ) * x) := iSup_le hle_all
      have hlt_enn : ENNReal.ofReal ((3 / 4 : ℝ) * x) < ENNReal.ofReal x :=
        (ENNReal.ofReal_lt_ofReal_iff hx_pos).mpr (by linarith)
      exact not_lt_of_ge hwait_le (hlt_enn.trans hwait)
    · right; exact hnn
  calc
    μ _ ≤ μ ((EnvelopeGoodEvent A B (k : ℝ) δ' e x)ᶜ ∪
          {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}) := measure_mono hsub
    _ ≤ μ (EnvelopeGoodEvent A B (k : ℝ) δ' e x)ᶜ +
          μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} := measure_union_le _ _
    _ = μ (EnvelopeGoodEvent A B (k : ℝ) δ' e x)ᶜ := by rw [hnull, add_zero]
    _ ≤ ENNReal.ofReal (C * x ^ (-Q)) := hx_prob

end ExtraFineMarkNecessity

section BoundedAgesLimit

/-- Monotone union of `coarseBoundedSet δ (n + 1)` equals `atLeastMCoarseSet δ`. -/
lemma iUnion_coarseBoundedSet_eq_atLeastMCoarseSet (δ : ℝ) {m : ℕ} (hm : 0 < m) :
    (⋃ n : ℕ, coarseBoundedSet δ ((n : ℝ) + 1) hm) = atLeastMCoarseSet δ (m := m) := by
  ext v
  simp only [Set.mem_iUnion, coarseBoundedSet, atLeastMCoarseSet, Set.mem_setOf_eq]
  constructor
  · rintro ⟨n, (⟨hcoarse, _⟩ | ⟨i_miss, hmiss, hother, _⟩)⟩
    · exact Or.inl hcoarse
    · exact Or.inr ⟨i_miss, hmiss, hother⟩
  · rintro (hcoarse | ⟨i_miss, hmiss, hother⟩)
    · obtain ⟨N, hN⟩ := exists_nat_gt (v ⟨m - 1, by omega⟩).1
      exact ⟨N, Or.inl ⟨hcoarse, by linarith⟩⟩
    · obtain ⟨N, hN⟩ := exists_nat_gt (v ⟨m, Nat.lt_succ_self m⟩).1
      exact ⟨N, Or.inr ⟨i_miss, hmiss, hother, by linarith⟩⟩

/-- Monotonicity of `coarseBoundedSet δ L hm` in `L`. -/
lemma coarseBoundedSet_mono {δ L₁ L₂ : ℝ} (hL : L₁ ≤ L₂) {m : ℕ} (hm : 0 < m) :
    coarseBoundedSet δ L₁ hm ⊆ coarseBoundedSet δ L₂ hm := by
  rintro v (⟨h1, h2⟩ | ⟨i, h1, h2, h3⟩)
  · exact Or.inl ⟨h1, h2.trans hL⟩
  · exact Or.inr ⟨i, h1, h2, h3.trans hL⟩

/-- Helper: on `exactMarks (m + 1) δ' x B n` with `δ' ≤ δ`, being outside `atLeastMCoarseSet δ`
    implies `¬ hasAtLeastMarks m δ x B ω`. -/
private lemma exactMarks_not_atLeastMCoarse_imp_not_hasAtLeast {m : ℕ}
    {δ δ' x : ℝ} (hx : 0 < x) (hδ_le : δ' ≤ δ) {Ω : Type*} {B : ℤ → Ω → ℝ} {ω : Ω}
    {n : OrderedAges (m + 1)}
    (hex : exactMarks (m + 1) δ' x B n ω)
    (hnot : (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∉ atLeastMCoarseSet δ (m := m)) :
    ¬ hasAtLeastMarks m δ x B ω := by
  rintro ⟨n₀, hn₀⟩
  have hscale : ∀ i : Fin (m + 1),
      δ * (1 + (n.1 i : ℝ) / x) < B (-(n.1 i : ℤ)) ω / x ↔
      δ * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω := fun i => by
    rw [lt_div_iff₀ hx, show δ * (1 + (n.1 i : ℝ) / x) * x = δ * (x + (n.1 i : ℝ)) by field_simp]
  have hscale_le : ∀ i : Fin (m + 1),
      B (-(n.1 i : ℤ)) ω / x ≤ δ * (1 + (n.1 i : ℝ) / x) ↔
      B (-(n.1 i : ℤ)) ω ≤ δ * (x + (n.1 i : ℝ)) := fun i => by
    rw [div_le_iff₀ hx, show δ * (1 + (n.1 i : ℝ) / x) * x = δ * (x + (n.1 i : ℝ)) by field_simp]
  have hin : ∀ r : Fin m, ∃ i : Fin (m + 1), n₀.1 r = n.1 i := fun r => by
    by_contra hno; push Not at hno
    have hfine : δ' * (x + (n₀.1 r : ℝ)) < B (-(n₀.1 r : ℤ)) ω :=
      (mul_le_mul_of_nonneg_right hδ_le (by positivity)).trans_lt (hn₀ r)
    exact not_lt_of_ge (hex.2 (n₀.1 r) (n₀.2.2 r) hno) hfine
  choose φ hφ using hin
  have hφ_inj : Function.Injective φ := fun r₁ r₂ heq =>
    n₀.2.1.injective ((hφ r₁).trans (heq ▸ (hφ r₂).symm))
  apply hnot
  by_cases hall : ∀ i : Fin m, δ * (x + (n.1 i.castSucc : ℝ)) < B (-(n.1 i.castSucc : ℤ)) ω
  · exact Or.inl fun i => (hscale i.castSucc).mpr (hall i)
  · push Not at hall
    rcases hall with ⟨i_miss, hi_miss⟩
    have hφ_ne : ∀ r : Fin m, φ r ≠ i_miss.castSucc := fun r heq =>
      not_lt_of_ge hi_miss ((heq ▸ (hφ r)) ▸ hn₀ r)
    have himg_eq : Finset.univ.image φ = Finset.univ.erase i_miss.castSucc := by
      refine Finset.eq_of_subset_of_card_le (fun i hi => ?_) ?_
      · rcases Finset.mem_image.mp hi with ⟨r, _, rfl⟩
        exact Finset.mem_erase.mpr ⟨hφ_ne r, Finset.mem_univ _⟩
      · rw [Finset.card_image_of_injective _ hφ_inj, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Finset.card_univ, Fintype.card_fin, Fintype.card_fin]
        omega
    refine Or.inr ⟨i_miss, (hscale_le i_miss.castSucc).mpr hi_miss, fun i hi => ?_⟩
    have hmem : i ∈ Finset.univ.image φ := himg_eq.symm ▸ Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩
    rcases Finset.mem_image.mp hmem with ⟨r, _, rfl⟩
    exact (hscale _).mpr ((hφ r) ▸ hn₀ r)

/-- Helper: product of countable sums in `ℝ≥0∞` over `Fin k → ℕ`. -/
private lemma ennreal_tsum_pi_prod (g : ℕ → ℝ≥0∞) :
    ∀ k : ℕ, (∑' p : Fin k → ℕ, ∏ i : Fin k, g (p i)) = (∑' r : ℕ, g r) ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let e : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
      { toFun := fun n => (n 0, fun i => n i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun n => funext fun i => Fin.cases rfl (fun _ => rfl) i
        right_inv := fun p => by ext <;> rfl }
    rw [← e.symm.tsum_eq]
    have hsp : ∀ p : ℕ × (Fin k → ℕ),
        (∏ i : Fin (k + 1), g ((e.symm p) i)) = g p.1 * ∏ i : Fin k, g (p.2 i) := fun p => by
      rw [Fin.prod_univ_succ]; rfl
    simp_rw [hsp]
    rw [ENNReal.tsum_prod', pow_succ']
    simp_rw [ENNReal.tsum_mul_left, ih]
    rw [ENNReal.tsum_mul_right]

/-- Integer-load bounded-age asymptotics (`paper/bounded.tex`, Subsection 3.2, `\eqref{eq:bounded}`):
    For any `δ > 0` and `L ≥ 1`, letting `m = s - k ≥ 1`, the restricted Pareto integral
    `C(δ, L) := paretoMeasure α (m + 1) ({v | admissibleMarks v ∧ 1 < fluidDelay s k v} ∩ coarseBoundedSet δ L)`
    is finite, and `P(D > x, mthOldestCoarseLe δ x L) / H(x)^(m + 1) → C(δ, L).toReal`. -/
theorem integer_bounded_ages_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s k : ℕ} {α δ L : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α) (hδ : 0 < δ) (hL : 1 ≤ L)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0))) :
    let hm : 0 < s - k := by omega
    let Target := {v : MarkVector (s - k + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩
      coarseBoundedSet δ L hm
    paretoMeasure α (s - k + 1) Target < ∞ ∧
    Tendsto (fun x => μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩
        {ω | mthOldestCoarseLe δ x L hm B ω}) /
        (H (tail μ (B 0)) x) ^ (s - k + 1))
      atTop (𝓝 ((paretoMeasure α (s - k + 1) Target).toReal)) := by
  set m : ℕ := s - k
  have hm : 0 < m := by dsimp only [m]; omega
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  have hs_pos : 0 < s := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hks_real : (k : ℝ) < (s : ℝ) := by exact_mod_cast hks
  set Target : Set (MarkVector (m + 1)) :=
    {v : MarkVector (m + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩ coarseBoundedSet δ L hm
  set Q : ℝ := ((m + 2 : ℕ) : ℝ) * α + 1
  have hQ_pos : 0 < Q := by positivity
  have hQ_gt : ((m + 1 : ℕ) : ℝ) * α < Q := by
    dsimp only [Q]; push_cast; nlinarith
  obtain ⟨δ_L, hδ_L_pos, hδ_L_le_δ, C_env, hC_env, hev_excl⟩ :=
    extra_fine_mark_necessity hk hks hα hδ hL hQ_pos hQ hF
  -- For EVERY 0 < δ' ≤ δ_L, the ratio converges to paretoMeasure(Target ∩ {∀ i, δ'(1+a_i) < z_i}).toReal!
  have hlim_δ' : ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ_L →
      Tendsto (fun x => μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩
          {ω | mthOldestCoarseLe δ x L hm B ω}) /
          (H (tail μ (B 0)) x) ^ (m + 1))
        atTop (𝓝 ((paretoMeasure α (m + 1)
          (Target ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2})).toReal)) := by
    intro δ' hδ'_pos hδ'_le
    have hδ'_le_δ : δ' ≤ δ := hδ'_le.trans hδ_L_le_δ
    have hpmi := prescribed_marks_sum_limit (j := m + 1) (δ' := δ') (G := coarseBoundedSet δ L hm)
      hs_pos hm1 hk_pos hks_real hα hδ'_pos hQ hF
      (measurableSet_coarseBoundedSet δ L hm)
      (volume_frontier_coarseBoundedSet_zero δ L hm)
    obtain ⟨C_tail, hC_tail, hev_tail⟩ :=
      riemann_tail_sum_O_H hα hδ'_pos (tail_antitone μ (B 0)) (fun _ => tail_nonneg μ (B 0) _) hF
    have hH_zero : Tendsto (H (tail μ (B 0))) atTop (𝓝 0) :=
      regularServiceTail_H_tendsto_zero hα (tail_antitone μ (B 0)) hF
    have herr_lo : Tendsto (fun x => C_tail ^ (m + 2) * H (tail μ (B 0)) x) atTop (𝓝 0) := by
      simpa using hH_zero.const_mul (C_tail ^ (m + 2))
    have herr_poly : Tendsto (fun x => C_env * x ^ (-Q) / H (tail μ (B 0)) x ^ (m + 1)) atTop (𝓝 0) := by
      have h1 := poly_div_H_pow_tendsto_zero hα (tail_antitone μ (B 0)) hF (m + 1) hQ_gt
      simpa only [mul_div_assoc, mul_zero] using h1.const_mul C_env
    have hSet_eq : {v : MarkVector (m + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v ∧
          ∀ i : Fin (m + 1), δ' * (1 + (v i).1) < (v i).2} ∩ coarseBoundedSet δ L hm =
        Target ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2} := by
      ext v; simp only [Target, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
    rw [hSet_eq] at hpmi
    set L_lim : ℝ := (paretoMeasure α (m + 1)
      (Target ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2})).toReal
    have hlo_lim : Tendsto (fun x =>
        (∑' n : OrderedAges (m + 1), μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
          ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) /
          H (tail μ (B 0)) x ^ (m + 1) - C_tail ^ (m + 2) * H (tail μ (B 0)) x)
        atTop (𝓝 L_lim) := by
      simpa using hpmi.sub herr_lo
    have hhi_lim : Tendsto (fun x =>
        (∑' n : OrderedAges (m + 1), μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
          ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) /
          H (tail μ (B 0)) x ^ (m + 1) +
        C_env * x ^ (-Q) / H (tail μ (B 0)) x ^ (m + 1) +
        C_tail ^ (m + 2) * H (tail μ (B 0)) x)
        atTop (𝓝 L_lim) := by
      simpa using (hpmi.add herr_poly).add herr_lo
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · -- Lower bound via bonferroni_exactMarks_lower!
      filter_upwards [hev_tail, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
        with x htail hx hFx
      have hHx : 0 < H (tail μ (B 0)) x := mul_pos hx hFx
      have hsum1_ne_top : (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ≠ ∞ :=
        (htail.trans_lt ENNReal.ofReal_lt_top).ne
      let E : OrderedAges (m + 1) → Set Ω := fun n =>
        {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
          ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}
      have hE_meas : ∀ n : OrderedAges (m + 1), MeasurableSet (E n) := fun n => by
        have hmap : Measurable (fun ω => (fun i : Fin (m + 1) => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x))) :=
          measurable_pi_lambda _ fun i => measurable_const.prodMk ((hQ.measurableB _).div_const x)
        have hfine : MeasurableSet {ω | ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by
          have : {ω | ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} =
              ⋂ i : Fin (m + 1), {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by ext ω; simp
          rw [this]; exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hQ.measurableB _)
        exact (measurableSet_lt measurable_const
          (measurable_wait s A B (fun i _ => hQ.measurableA i) (fun i _ => hQ.measurableB i))).inter
          ((hmap (measurableSet_coarseBoundedSet δ L hm)).inter hfine)
      have hbonf := bonferroni_exactMarks_lower hQ δ' x E hE_meas (fun n ω hω => hω.2.2) hsum1_ne_top
      have hsub_ev : (⋃ n : OrderedAges (m + 1), E n ∩ {ω | exactMarks (m + 1) δ' x B n ω}) ⊆
          ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) := by
        intro ω hω
        rcases Set.mem_iUnion.mp hω with ⟨n, hnE, hnex⟩
        exact ⟨hnE.1, (exactMarks_mthOldestCoarseLe_iff hm hδ'_le_δ hx hnex).mpr hnE.2.1⟩
      have hge : μ.real (⋃ n : OrderedAges (m + 1), E n ∩ {ω | exactMarks (m + 1) δ' x B n ω}) ≤
          μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) := by
        rw [measureReal_def, measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_ev)
      have herr_le : ((∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 2)).toReal ≤
          C_tail ^ (m + 2) * H (tail μ (B 0)) x ^ (m + 2) := by
        have hpow : (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 2) ≤
            ENNReal.ofReal ((C_tail * H (tail μ (B 0)) x) ^ (m + 2)) := by
          rw [ENNReal.ofReal_pow (mul_nonneg hC_tail.le hHx.le)]
          exact pow_le_pow_left' htail (m + 2)
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
        rwa [ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hC_tail.le hHx.le) _), mul_pow] at hto
      have hdiv_err : ((∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 2)).toReal /
          H (tail μ (B 0)) x ^ (m + 1) ≤ C_tail ^ (m + 2) * H (tail μ (B 0)) x := by
        rw [div_le_iff₀ (pow_pos hHx (m + 1))]
        calc _ ≤ C_tail ^ (m + 2) * H (tail μ (B 0)) x ^ (m + 2) := herr_le
          _ = C_tail ^ (m + 2) * H (tail μ (B 0)) x * H (tail μ (B 0)) x ^ (m + 1) := by rw [pow_succ']; ring
      have hsub_div := div_le_div_of_nonneg_right (hbonf.trans hge) (pow_pos hHx (m + 1)).le
      rw [sub_div] at hsub_div
      linarith
    · -- Upper bound via extra_fine_mark_necessity + (m + 2) marks bound!
      filter_upwards [hev_excl δ' hδ'_pos hδ'_le, hev_tail, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
        with x hexcl htail hx hFx
      have hHx : 0 < H (tail μ (B 0)) x := mul_pos hx hFx
      have h1_lt : (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) < ∞ :=
        htail.trans_lt ENNReal.ofReal_lt_top
      have hcov : ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ⊆
          ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω} ∩
            {ω | ¬ hasAtLeastMarks (m + 1) δ' x B ω}) ∪
          {ω | hasAtLeastMarks (m + 2) δ' x B ω} ∪
          ⋃ n : OrderedAges (m + 1), {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
            ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by
        intro ω ⟨hwait, hcoarse⟩
        by_cases hhas1 : hasAtLeastMarks (m + 1) δ' x B ω
        · by_cases hhas2 : hasAtLeastMarks (m + 2) δ' x B ω
          · exact Or.inl (Or.inr hhas2)
          · -- Exactly m + 1 marks at threshold δ'!
            rcases hhas1 with ⟨n, hn⟩
            have hex : exactMarks (m + 1) δ' x B n ω := by
              refine ⟨hn, fun l hl1 hlne => ?_⟩
              by_contra hgt; push Not at hgt
              -- Insert l into image n.1 to get m + 2 ordered marks!
              let S : Finset ℕ := insert l (Finset.univ.image n.1)
              have hcard_S : S.card = m + 2 := by
                rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ n.2.1.injective,
                  Finset.card_univ, Fintype.card_fin]
                intro hmem; rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩; exact hlne i hi.symm
              set L_sort : List ℕ := S.sort (· ≥ ·)
              have hL_len : L_sort.length = m + 2 := (Finset.length_sort (· ≥ ·)).trans hcard_S
              have hL_strict : L_sort.Pairwise (· > ·) :=
                ((Finset.pairwise_sort S (· ≥ ·)).and
                  (List.nodup_iff_pairwise_ne.mp (Finset.sort_nodup S (· ≥ ·)))).imp
                  fun ⟨hge, hne⟩ => lt_of_le_of_ne hge (Ne.symm hne)
              let n₂ : Fin (m + 2) → ℕ := fun i => L_sort[i.1]'(by omega)
              have hn₂_mem : ∀ i : Fin (m + 2), n₂ i ∈ S := fun i =>
                (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (l := L_sort) (n := i.1) (by omega))
              have hn₂_fine : ∀ i : Fin (m + 2), δ' * (x + (n₂ i : ℝ)) < B (-(n₂ i : ℤ)) ω := fun i => by
                rcases Finset.mem_insert.mp (hn₂_mem i) with heq | hmem
                · rw [heq]; exact hgt
                · rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩; rw [← hr]; exact hn r
              have hn₂_pos : ∀ i : Fin (m + 2), 1 ≤ n₂ i := fun i => by
                rcases Finset.mem_insert.mp (hn₂_mem i) with heq | hmem
                · omega
                · rcases Finset.mem_image.mp hmem with ⟨r, _, hr⟩; rw [← hr]; exact n.2.2 r
              refine hhas2 ⟨⟨n₂, fun i₁ i₂ hlt =>
                  (List.pairwise_iff_getElem.mp hL_strict) i₁.1 i₂.1 (by omega) (by omega) hlt,
                hn₂_pos⟩, hn₂_fine⟩
            exact Or.inr (Set.mem_iUnion.mpr ⟨n, hwait,
              (exactMarks_mthOldestCoarseLe_iff hm hδ'_le_δ hx hex).mp hcoarse, hn⟩)
        · exact Or.inl (Or.inl ⟨⟨hwait, hcoarse⟩, hhas1⟩)
      -- Bound μ {hasAtLeastMarks (m + 2) δ' x B} ≤ (∑' r, tail)^{m + 2}
      haveI : Countable (OrderedAges (m + 1)) :=
        inferInstanceAs (Countable {n : Fin (m + 1) → ℕ // StrictAnti n ∧ ∀ i, 1 ≤ n i})
      haveI : Countable (OrderedAges (m + 2)) :=
        inferInstanceAs (Countable {n : Fin (m + 2) → ℕ // StrictAnti n ∧ ∀ i, 1 ≤ n i})
      have hhas2_le : μ {ω | hasAtLeastMarks (m + 2) δ' x B ω} ≤
          (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 2) := by
        have hsub2 : {ω | hasAtLeastMarks (m + 2) δ' x B ω} ⊆
            ⋃ n : OrderedAges (m + 2), ⋂ i : Fin (m + 2),
              {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by
          intro ω ⟨n, hn⟩; exact Set.mem_iUnion.mpr ⟨n, Set.mem_iInter.mpr hn⟩
        refine (measure_mono hsub2).trans ((measure_iUnion_le _).trans ?_)
        have hterm : ∀ n : OrderedAges (m + 2),
            μ (⋂ i : Fin (m + 2), {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) =
            ∏ i : Fin (m + 2), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))) := fun n => by
          have hidx_inj : Function.Injective (fun i : Fin (m + 2) => (Sum.inr (-(n.1 i : ℤ)) : ℤ ⊕ ℤ)) :=
            fun i₁ i₂ heq => n.2.1.injective (by simp at heq; exact heq)
          have hpre : (⋂ i : Fin (m + 2), {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) =
              ⋂ i : Fin (m + 2), (fun ω => Sum.elim A B (Sum.inr (-(n.1 i : ℤ))) ω) ⁻¹'
                Set.Ioi (δ' * (x + (n.1 i : ℝ))) := by ext ω; simp
          rw [hpre, iIndepFun.meas_iInter (hQ.independent.precomp hidx_inj)
            (fun i => ⟨Set.Ioi (δ' * (x + (n.1 i : ℝ))), measurableSet_Ioi, rfl⟩)]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hsame := (hQ.identDistribB (-(n.1 i : ℤ))).measure_mem_eq
            (s := Set.Ioi (δ' * (x + (n.1 i : ℝ)))) measurableSet_Ioi
          change μ (B (-(n.1 i : ℤ)) ⁻¹' Set.Ioi (δ' * (x + (n.1 i : ℝ)))) = _
          rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
        simp_rw [hterm]
        let f_n : OrderedAges (m + 2) → (Fin (m + 2) → ℕ) := fun n i => n.1 i - 1
        have hf_n : Function.Injective f_n := fun n₁ n₂ heq => Subtype.ext (funext fun i => by
          have h1 := n₁.2.2 i; have h2 := n₂.2.2 i
          have hi := congrFun heq i; dsimp only [f_n] at hi; omega)
        calc ∑' n : OrderedAges (m + 2),
                ∏ i : Fin (m + 2), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))
            = ∑' n : OrderedAges (m + 2),
                ∏ i : Fin (m + 2), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (((f_n n i + 1 : ℕ) : ℝ))))) :=
              tsum_congr fun n => Finset.prod_congr rfl fun i _ => by
                have hsub : f_n n i + 1 = n.1 i := Nat.sub_add_cancel (n.2.2 i)
                rw [hsub]
          _ ≤ ∑' a : Fin (m + 2) → ℕ,
                ∏ i : Fin (m + 2), ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((a i + 1 : ℕ) : ℝ)))) :=
              ennreal_tsum_comp_le_of_inj hf_n
          _ = (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 2) :=
              ennreal_tsum_pi_prod (fun r => ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) (m + 2)
      have hhas2_ofReal : μ {ω | hasAtLeastMarks (m + 2) δ' x B ω} ≤
          ENNReal.ofReal (C_tail ^ (m + 2) * H (tail μ (B 0)) x ^ (m + 2)) := by
        refine hhas2_le.trans ?_
        rw [← mul_pow, ENNReal.ofReal_pow (mul_nonneg hC_tail.le hHx.le)]
        exact pow_le_pow_left' htail (m + 2)
      -- Finiteness of the tsum over OrderedAges (m + 1)
      have htsum_ne_top : (∑' n : OrderedAges (m + 1),
          μ {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
            ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) ≠ ∞ := by
        have hdom : ∀ n : OrderedAges (m + 1),
            μ {ω | ENNReal.ofReal x < wait s A B ω ∧
              (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
              ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} ≤
            ∏ i : Fin (m + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))) := fun n => by
          have hsub_m : {ω | ENNReal.ofReal x < wait s A B ω ∧
              (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
              ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} ⊆
              ⋂ i : Fin (m + 1), {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := fun ω hω =>
            Set.mem_iInter.mpr hω.2.2
          refine (measure_mono hsub_m).trans_eq ?_
          have hidx_inj : Function.Injective (fun i : Fin (m + 1) => (Sum.inr (-(n.1 i : ℤ)) : ℤ ⊕ ℤ)) :=
            fun i₁ i₂ heq => n.2.1.injective (by simp at heq; exact heq)
          have hpre : (⋂ i : Fin (m + 1), {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) =
              ⋂ i : Fin (m + 1), (fun ω => Sum.elim A B (Sum.inr (-(n.1 i : ℤ))) ω) ⁻¹'
                Set.Ioi (δ' * (x + (n.1 i : ℝ))) := by ext ω; simp
          rw [hpre, iIndepFun.meas_iInter (hQ.independent.precomp hidx_inj)
            (fun i => ⟨Set.Ioi (δ' * (x + (n.1 i : ℝ))), measurableSet_Ioi, rfl⟩)]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hsame := (hQ.identDistribB (-(n.1 i : ℤ))).measure_mem_eq
            (s := Set.Ioi (δ' * (x + (n.1 i : ℝ)))) measurableSet_Ioi
          change μ (B (-(n.1 i : ℤ)) ⁻¹' Set.Ioi (δ' * (x + (n.1 i : ℝ)))) = _
          rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
        have hfin_prod : (∑' n : OrderedAges (m + 1),
            ∏ i : Fin (m + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) < ∞ := by
          let f_n : OrderedAges (m + 1) → (Fin (m + 1) → ℕ) := fun n i => n.1 i - 1
          have hf_n : Function.Injective f_n := fun n₁ n₂ heq => Subtype.ext (funext fun i => by
            have h1 := n₁.2.2 i; have h2 := n₂.2.2 i
            have hi := congrFun heq i; dsimp only [f_n] at hi; omega)
          calc ∑' n : OrderedAges (m + 1),
                  ∏ i : Fin (m + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))
              = ∑' n : OrderedAges (m + 1),
                  ∏ i : Fin (m + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (((f_n n i + 1 : ℕ) : ℝ))))) :=
                tsum_congr fun n => Finset.prod_congr rfl fun i _ => by
                  have hsub : f_n n i + 1 = n.1 i := Nat.sub_add_cancel (n.2.2 i)
                  rw [hsub]
            _ ≤ ∑' a : Fin (m + 1) → ℕ,
                  ∏ i : Fin (m + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((a i + 1 : ℕ) : ℝ)))) :=
                ennreal_tsum_comp_le_of_inj hf_n
            _ = (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 1) :=
                ennreal_tsum_pi_prod (fun r => ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) (m + 1)
            _ < ∞ := ENNReal.pow_lt_top h1_lt
        exact ((ENNReal.tsum_le_tsum hdom).trans_lt hfin_prod).ne
      have hmeas_le : μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ≤
          ENNReal.ofReal (C_env * x ^ (-Q)) +
          ENNReal.ofReal (C_tail ^ (m + 2) * H (tail μ (B 0)) x ^ (m + 2)) +
          ∑' n : OrderedAges (m + 1), μ {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
            ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} :=
        (measure_mono hcov).trans ((measure_union_le _ _).trans
          (add_le_add ((measure_union_le _ _).trans (add_le_add hexcl hhas2_ofReal)) (measure_iUnion_le _)))
      have hne1 : ENNReal.ofReal (C_env * x ^ (-Q)) +
          ENNReal.ofReal (C_tail ^ (m + 2) * H (tail μ (B 0)) x ^ (m + 2)) ≠ ∞ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩
      have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hne1, htsum_ne_top⟩) hmeas_le
      have htsum_real : (∑' n : OrderedAges (m + 1), μ {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
          ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}).toReal =
          ∑' n : OrderedAges (m + 1), μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ coarseBoundedSet δ L hm ∧
            ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by
        have hsr := ENNReal.summable_toReal htsum_ne_top
        rw [← ENNReal.toReal_ofReal (tsum_nonneg fun _ => measureReal_nonneg),
          ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsr]
        congr 1; refine tsum_congr fun n => ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rw [ENNReal.toReal_add hne1 htsum_ne_top,
        ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
        ENNReal.toReal_ofReal (by positivity),
        ENNReal.toReal_ofReal (by positivity), htsum_real] at htoReal
      change μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseLe δ x L hm B ω}) ≤ _ at htoReal
      have hdiv := div_le_div_of_nonneg_right htoReal (pow_pos hHx (m + 1)).le
      have hpow_div : C_tail ^ (m + 2) * H (tail μ (B 0)) x ^ (m + 2) / H (tail μ (B 0)) x ^ (m + 1) =
          C_tail ^ (m + 2) * H (tail μ (B 0)) x := by
        rw [pow_succ (H (tail μ (B 0)) x) (m + 1)]
        have hne : H (tail μ (B 0)) x ^ (m + 1) ≠ 0 := (pow_pos hHx (m + 1)).ne'
        field_simp
      rw [add_div, add_div, hpow_div] at hdiv
      linarith
  -- Now remove δ' by monotone convergence along δ_n = δ_L / (n + 1)!
  let S_n : ℕ → Set (MarkVector (m + 1)) := fun n =>
    Target ∩ {v | ∀ i, (δ_L / ((n : ℝ) + 1)) * (1 + (v i).1) < (v i).2}
  have hS_mono : Monotone S_n := by
    intro a b hab v ⟨hvT, hvb⟩
    refine ⟨hvT, fun i => lt_of_le_of_lt ?_ (hvb i)⟩
    have ha_pos : (0 : ℝ) < (a : ℝ) + 1 := by positivity
    have h1a : 0 ≤ 1 + (v i).1 := by linarith [(hvT.1.1.2 i).1]
    have hdiv : δ_L / ((b : ℝ) + 1) ≤ δ_L / ((a : ℝ) + 1) :=
      div_le_div_of_nonneg_left hδ_L_pos.le ha_pos (by exact_mod_cast Nat.add_le_add_right hab 1)
    exact mul_le_mul_of_nonneg_right hdiv h1a
  have hS_iUnion : (⋃ n : ℕ, S_n n) = Target := by
    ext v; simp only [Set.mem_iUnion, S_n, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hvT, _⟩; exact hvT
    · intro hvT
      have hpos : ∀ i : Fin (m + 1), 0 < (v i).2 / (1 + (v i).1) := fun i =>
        div_pos (hvT.1.1.2 i).2 (by linarith [(hvT.1.1.2 i).1])
      let m_val : ℝ := (Finset.univ : Finset (Fin (m + 1))).inf' ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
        (fun i => (v i).2 / (1 + (v i).1))
      have hm_val_pos : 0 < m_val := (Finset.lt_inf'_iff _).mpr fun i _ => hpos i
      obtain ⟨N, hN⟩ := exists_nat_gt (δ_L / m_val)
      refine ⟨N, hvT, fun i => ?_⟩
      have hi_ge : m_val ≤ (v i).2 / (1 + (v i).1) := Finset.inf'_le _ (Finset.mem_univ i)
      have h1a : 0 < 1 + (v i).1 := by linarith [(hvT.1.1.2 i).1]
      have hdiv_lt : δ_L / ((N : ℝ) + 1) < m_val := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : δ_L < (N : ℝ) * m_val := (div_lt_iff₀ hm_val_pos).mp hN
        nlinarith
      exact (lt_div_iff₀ h1a).mp (hdiv_lt.trans_le hi_ge)
  have hS_lt_top : ∀ n : ℕ, paretoMeasure α (m + 1) (S_n n) < ∞ := fun n => by
    have hsub_S : S_n n ⊆ {v : MarkVector (m + 1) | ∀ i, 0 < (v i).1 ∧ (δ_L / ((n : ℝ) + 1)) * (1 + (v i).1) < (v i).2} :=
      fun v hv i => ⟨(hv.1.1.1.2 i).1, hv.2 i⟩
    exact (measure_mono hsub_S).trans_lt (paretoMeasure_above_threshold_lt_top hα (by positivity) (m + 1))
  have hS_const : ∀ n : ℕ, paretoMeasure α (m + 1) (S_n n) = paretoMeasure α (m + 1) (S_n 0) := fun n => by
    have hδn_pos : 0 < δ_L / ((n : ℝ) + 1) := by positivity
    have hδn_le : δ_L / ((n : ℝ) + 1) ≤ δ_L := div_le_self hδ_L_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hlim_n := hlim_δ' (δ_L / ((n : ℝ) + 1)) hδn_pos hδn_le
    have hlim_0 := hlim_δ' (δ_L / (((0 : ℕ) : ℝ) + 1)) (by simp [hδ_L_pos]) (by simp)
    have htoReal_eq : (paretoMeasure α (m + 1) (S_n n)).toReal = (paretoMeasure α (m + 1) (S_n 0)).toReal :=
      tendsto_nhds_unique hlim_n hlim_0
    exact (ENNReal.toReal_eq_toReal_iff' (hS_lt_top n).ne (hS_lt_top 0).ne).mp htoReal_eq
  have hTarget_eq : paretoMeasure α (m + 1) Target = paretoMeasure α (m + 1) (S_n 0) := by
    rw [← hS_iUnion]
    have ht := tendsto_measure_iUnion_atTop (μ := paretoMeasure α (m + 1)) hS_mono
    have ht' : Tendsto (fun _ : ℕ => paretoMeasure α (m + 1) (S_n 0)) atTop
        (𝓝 (paretoMeasure α (m + 1) (⋃ n, S_n n))) := ht.congr fun n => hS_const n
    exact tendsto_nhds_unique ht' tendsto_const_nhds
  refine ⟨hTarget_eq ▸ hS_lt_top 0, ?_⟩
  rw [hTarget_eq]
  exact hlim_δ' (δ_L / (((0 : ℕ) : ℝ) + 1)) (by simp [hδ_L_pos]) (by simp)

/-- Under the coarse-mark exclusion bound at threshold `δ > 0`, configurations giving
    `fluidDelay s k v > 1` with fewer than `m = s - k` coarse marks have `paretoMeasure = 0`. -/
theorem paretoMeasure_not_atLeastMCoarse_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s k : ℕ} {α δ Q C_env : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α) (hδ : 0 < δ)
    (hQ_gt : ((s - k + 1 : ℕ) : ℝ) * α < Q) (hC_env : 0 < C_env)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hev_excl : ∀ᶠ x in atTop,
      μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩
         {ω | ¬ hasAtLeastMarks (s - k) δ x B ω}) ≤ ENNReal.ofReal (C_env * x ^ (-Q))) :
    paretoMeasure α (s - k + 1)
      ({v : MarkVector (s - k + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩
        (atLeastMCoarseSet δ (m := s - k))ᶜ) = 0 := by
  set m : ℕ := s - k
  have hm1 : 0 < m + 1 := Nat.succ_pos m
  have hs_pos : 0 < s := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hks_real : (k : ℝ) < (s : ℝ) := by exact_mod_cast hks
  set Bad : Set (MarkVector (m + 1)) :=
    {v : MarkVector (m + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩ (atLeastMCoarseSet δ (m := m))ᶜ
  -- Show for every 0 < δ' ≤ δ, paretoMeasure (Bad ∩ {∀ i, δ'(1+a_i) < z_i}) = 0!
  have hzero_δ' : ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ →
      paretoMeasure α (m + 1) (Bad ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2}) = 0 := by
    intro δ' hδ'_pos hδ'_le
    have hpmi := prescribed_marks_sum_limit (j := m + 1) (δ' := δ') (G := (atLeastMCoarseSet δ (m := m))ᶜ)
      hs_pos hm1 hk_pos hks_real hα hδ'_pos hQ hF
      (measurableSet_atLeastMCoarseSet δ m).compl
      (by rw [frontier_compl]; exact volume_frontier_atLeastMCoarseSet_zero δ m)
    obtain ⟨C_tail, hC_tail, hev_tail⟩ :=
      riemann_tail_sum_O_H hα hδ'_pos (tail_antitone μ (B 0)) (fun _ => tail_nonneg μ (B 0) _) hF
    have hH_zero : Tendsto (H (tail μ (B 0))) atTop (𝓝 0) :=
      regularServiceTail_H_tendsto_zero hα (tail_antitone μ (B 0)) hF
    have herr_lo : Tendsto (fun x => C_tail ^ (m + 2) * H (tail μ (B 0)) x) atTop (𝓝 0) := by
      simpa using hH_zero.const_mul (C_tail ^ (m + 2))
    have herr_poly : Tendsto (fun x => C_env * x ^ (-Q) / H (tail μ (B 0)) x ^ (m + 1)) atTop (𝓝 0) := by
      have h1 := poly_div_H_pow_tendsto_zero hα (tail_antitone μ (B 0)) hF (m + 1) hQ_gt
      simpa only [mul_div_assoc, mul_zero] using h1.const_mul C_env
    have hSet_eq : {v : MarkVector (m + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v ∧
          ∀ i : Fin (m + 1), δ' * (1 + (v i).1) < (v i).2} ∩ (atLeastMCoarseSet δ (m := m))ᶜ =
        Bad ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2} := by
      ext v; simp only [Bad, Set.mem_inter_iff, Set.mem_setOf_eq]; tauto
    rw [hSet_eq] at hpmi
    have hle_ev : ∀ᶠ x in atTop,
        (∑' n : OrderedAges (m + 1), μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (atLeastMCoarseSet δ (m := m))ᶜ ∧
          ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) /
          H (tail μ (B 0)) x ^ (m + 1) - C_tail ^ (m + 2) * H (tail μ (B 0)) x ≤
        C_env * x ^ (-Q) / H (tail μ (B 0)) x ^ (m + 1) := by
      filter_upwards [hev_excl, hev_tail, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
        with x hexcl htail hx hFx
      have hHx : 0 < H (tail μ (B 0)) x := mul_pos hx hFx
      have hsum1_ne_top : (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ≠ ∞ :=
        (htail.trans_lt ENNReal.ofReal_lt_top).ne
      let E : OrderedAges (m + 1) → Set Ω := fun n =>
        {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (atLeastMCoarseSet δ (m := m))ᶜ ∧
          ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}
      have hE_meas : ∀ n : OrderedAges (m + 1), MeasurableSet (E n) := fun n => by
        have hmap : Measurable (fun ω => (fun i : Fin (m + 1) => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x))) :=
          measurable_pi_lambda _ fun i => measurable_const.prodMk ((hQ.measurableB _).div_const x)
        have hfine : MeasurableSet {ω | ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by
          have : {ω | ∀ i : Fin (m + 1), δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} =
              ⋂ i : Fin (m + 1), {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by ext ω; simp
          rw [this]; exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hQ.measurableB _)
        exact (measurableSet_lt measurable_const
          (measurable_wait s A B (fun i _ => hQ.measurableA i) (fun i _ => hQ.measurableB i))).inter
          ((hmap (measurableSet_atLeastMCoarseSet δ m).compl).inter hfine)
      have hbonf := bonferroni_exactMarks_lower hQ δ' x E hE_meas (fun n ω hω => hω.2.2) hsum1_ne_top
      have hsub_ex : (⋃ n : OrderedAges (m + 1), E n ∩ {ω | exactMarks (m + 1) δ' x B n ω}) ⊆
          ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | ¬ hasAtLeastMarks m δ x B ω}) := by
        intro ω hω
        rcases Set.mem_iUnion.mp hω with ⟨n, hnE, hnex⟩
        exact ⟨hnE.1, exactMarks_not_atLeastMCoarse_imp_not_hasAtLeast hx hδ'_le hnex hnE.2.1⟩
      have hle_real : μ.real (⋃ n : OrderedAges (m + 1), E n ∩ {ω | exactMarks (m + 1) δ' x B n ω}) ≤
          C_env * x ^ (-Q) := by
        rw [measureReal_def]
        have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((measure_mono hsub_ex).trans hexcl)
        rwa [ENNReal.toReal_ofReal (by positivity)] at h1
      have herr_le : ((∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 2)).toReal ≤
          C_tail ^ (m + 2) * H (tail μ (B 0)) x ^ (m + 2) := by
        have hpow : (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 2) ≤
            ENNReal.ofReal ((C_tail * H (tail μ (B 0)) x) ^ (m + 2)) := by
          rw [ENNReal.ofReal_pow (mul_nonneg hC_tail.le hHx.le)]
          exact pow_le_pow_left' htail (m + 2)
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
        rwa [ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hC_tail.le hHx.le) _), mul_pow] at hto
      have hdiv_err : ((∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 2)).toReal /
          H (tail μ (B 0)) x ^ (m + 1) ≤ C_tail ^ (m + 2) * H (tail μ (B 0)) x := by
        rw [div_le_iff₀ (pow_pos hHx (m + 1))]
        calc _ ≤ C_tail ^ (m + 2) * H (tail μ (B 0)) x ^ (m + 2) := herr_le
          _ = C_tail ^ (m + 2) * H (tail μ (B 0)) x * H (tail μ (B 0)) x ^ (m + 1) := by rw [pow_succ']; ring
      have hsub_div := div_le_div_of_nonneg_right (hbonf.trans hle_real) (pow_pos hHx (m + 1)).le
      rw [sub_div] at hsub_div
      linarith
    have hlim_le : (paretoMeasure α (m + 1) (Bad ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2})).toReal ≤ 0 :=
      le_of_tendsto_of_tendsto (by simpa using hpmi.sub herr_lo) herr_poly hle_ev
    have htoReal_zero : (paretoMeasure α (m + 1) (Bad ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2})).toReal = 0 :=
      le_antisymm hlim_le ENNReal.toReal_nonneg
    have hsub_B : Bad ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2} ⊆
        {v : MarkVector (m + 1) | ∀ i, 0 < (v i).1 ∧ δ' * (1 + (v i).1) < (v i).2} :=
      fun v hv i => ⟨(hv.1.1.1.2 i).1, hv.2 i⟩
    have hfin : paretoMeasure α (m + 1) (Bad ∩ {v | ∀ i, δ' * (1 + (v i).1) < (v i).2}) < ∞ :=
      (measure_mono hsub_B).trans_lt (paretoMeasure_above_threshold_lt_top hα hδ'_pos (m + 1))
    exact (ENNReal.toReal_eq_zero_iff _).mp htoReal_zero |>.resolve_right hfin.ne
  -- Take monotone union over δ_n = δ / (n + 1)!
  let S_n : ℕ → Set (MarkVector (m + 1)) := fun n =>
    Bad ∩ {v | ∀ i, (δ / ((n : ℝ) + 1)) * (1 + (v i).1) < (v i).2}
  have hS_iUnion : (⋃ n : ℕ, S_n n) = Bad := by
    ext v; simp only [Set.mem_iUnion, S_n, Set.mem_inter_iff]
    constructor
    · rintro ⟨_, hvB, _⟩; exact hvB
    · intro hvB
      have hpos : ∀ i : Fin (m + 1), 0 < (v i).2 / (1 + (v i).1) := fun i =>
        div_pos (hvB.1.1.2 i).2 (by linarith [(hvB.1.1.2 i).1])
      let m_val : ℝ := (Finset.univ : Finset (Fin (m + 1))).inf' ⟨⟨0, hm1⟩, Finset.mem_univ _⟩
        (fun i => (v i).2 / (1 + (v i).1))
      have hm_val_pos : 0 < m_val := (Finset.lt_inf'_iff _).mpr fun i _ => hpos i
      obtain ⟨N, hN⟩ := exists_nat_gt (δ / m_val)
      refine ⟨N, hvB, fun i => ?_⟩
      have hi_ge : m_val ≤ (v i).2 / (1 + (v i).1) := Finset.inf'_le _ (Finset.mem_univ i)
      have h1a : 0 < 1 + (v i).1 := by linarith [(hvB.1.1.2 i).1]
      have hdiv_lt : δ / ((N : ℝ) + 1) < m_val := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 : δ < (N : ℝ) * m_val := (div_lt_iff₀ hm_val_pos).mp hN
        nlinarith
      exact (lt_div_iff₀ h1a).mp (hdiv_lt.trans_le hi_ge)
  rw [← hS_iUnion]
  refine le_antisymm ?_ zero_le
  refine (measure_iUnion_le _).trans ?_
  have hall_zero : ∀ n : ℕ, paretoMeasure α (m + 1) (S_n n) = 0 := fun n =>
    hzero_δ' (δ / ((n : ℝ) + 1)) (by positivity)
      (div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  simp [hall_zero]

/-- Monotone convergence of the bounded-age integral `C(δ, L)` up to `fluidCoefficient s k α (m + 1)`
    (in `ℝ≥0∞`, valid whether `fluidCoefficient` is finite or `∞`). -/
theorem coarseBounded_tendsto_fluidCoefficient {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s k : ℕ} {α δ Q C_env : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α) (hδ : 0 < δ)
    (hQ_gt : ((s - k + 1 : ℕ) : ℝ) * α < Q) (hC_env : 0 < C_env)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hev_excl : ∀ᶠ x in atTop,
      μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩
         {ω | ¬ hasAtLeastMarks (s - k) δ x B ω}) ≤ ENNReal.ofReal (C_env * x ^ (-Q))) :
    Tendsto (fun L : ℝ => paretoMeasure α (s - k + 1)
        ({v : MarkVector (s - k + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v} ∩
          coarseBoundedSet δ L (show 0 < s - k by omega)))
      atTop (𝓝 (fluidCoefficient s (k : ℝ) α (s - k + 1))) := by
  set m : ℕ := s - k
  have hm : 0 < m := by dsimp only [m]; omega
  have hs_pos : 0 < s := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  set Base : Set (MarkVector (m + 1)) :=
    {v : MarkVector (m + 1) | admissibleMarks v ∧ 1 < fluidDelay s (k : ℝ) v}
  have hBad_zero : paretoMeasure α (m + 1) (Base ∩ (atLeastMCoarseSet δ (m := m))ᶜ) = 0 :=
    paretoMeasure_not_atLeastMCoarse_zero hk hks hα hδ hQ_gt hC_env hQ hF hev_excl
  have hBase_eq : paretoMeasure α (m + 1) (Base ∩ atLeastMCoarseSet δ (m := m)) =
      fluidCoefficient s (k : ℝ) α (m + 1) := by
    rw [fluidCoefficient_eq_paretoMeasure s (k : ℝ) α (m + 1) hs_pos hk_pos]
    have hsplit : Base = (Base ∩ atLeastMCoarseSet δ (m := m)) ∪ (Base ∩ (atLeastMCoarseSet δ (m := m))ᶜ) := by
      ext v; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]; tauto
    have hle1 : paretoMeasure α (m + 1) (Base ∩ atLeastMCoarseSet δ (m := m)) ≤
        paretoMeasure α (m + 1) Base := measure_mono Set.inter_subset_left
    have hle2 : paretoMeasure α (m + 1) Base ≤ paretoMeasure α (m + 1) (Base ∩ atLeastMCoarseSet δ (m := m)) := by
      calc paretoMeasure α (m + 1) Base
          = paretoMeasure α (m + 1) ((Base ∩ atLeastMCoarseSet δ (m := m)) ∪ (Base ∩ (atLeastMCoarseSet δ (m := m))ᶜ)) := by
            rw [← hsplit]
        _ ≤ paretoMeasure α (m + 1) (Base ∩ atLeastMCoarseSet δ (m := m)) +
              paretoMeasure α (m + 1) (Base ∩ (atLeastMCoarseSet δ (m := m))ᶜ) := measure_union_le _ _
        _ = paretoMeasure α (m + 1) (Base ∩ atLeastMCoarseSet δ (m := m)) := by rw [hBad_zero, add_zero]
    exact le_antisymm hle1 hle2
  have hmono_L : Monotone (fun L : ℝ => paretoMeasure α (m + 1) (Base ∩ coarseBoundedSet δ L hm)) :=
    fun L₁ L₂ hL => measure_mono (Set.inter_subset_inter_right Base (coarseBoundedSet_mono hL hm))
  have hseq : Tendsto (fun n : ℕ => paretoMeasure α (m + 1) (Base ∩ coarseBoundedSet δ ((n : ℝ) + 1) hm))
      atTop (𝓝 (paretoMeasure α (m + 1) (Base ∩ atLeastMCoarseSet δ (m := m)))) := by
    have hmono_n : Monotone (fun n : ℕ => Base ∩ coarseBoundedSet δ ((n : ℝ) + 1) hm) :=
      fun a b hab => Set.inter_subset_inter_right Base
        (coarseBoundedSet_mono (by exact_mod_cast Nat.add_le_add_right hab 1) hm)
    have hunion : (⋃ n : ℕ, Base ∩ coarseBoundedSet δ ((n : ℝ) + 1) hm) = Base ∩ atLeastMCoarseSet δ (m := m) := by
      rw [← Set.inter_iUnion, iUnion_coarseBoundedSet_eq_atLeastMCoarseSet δ hm]
    rw [← hunion]
    exact tendsto_measure_iUnion_atTop hmono_n
  rw [hBase_eq] at hseq
  -- Extend monotone Tendsto along ℕ → ℝ!
  have hsup_eq : (⨆ L : ℝ, paretoMeasure α (m + 1) (Base ∩ coarseBoundedSet δ L hm)) =
      fluidCoefficient s (k : ℝ) α (m + 1) := by
    have hsup_n : (⨆ n : ℕ, paretoMeasure α (m + 1) (Base ∩ coarseBoundedSet δ ((n : ℝ) + 1) hm)) =
        fluidCoefficient s (k : ℝ) α (m + 1) :=
      tendsto_nhds_unique (tendsto_atTop_iSup fun a b hab => hmono_L (by exact_mod_cast Nat.add_le_add_right hab 1)) hseq
    refine le_antisymm (iSup_le fun L => ?_)
      (hsup_n ▸ iSup_le fun n =>
        le_iSup (fun L : ℝ => paretoMeasure α (m + 1) (Base ∩ coarseBoundedSet δ L hm)) ((n : ℝ) + 1))
    obtain ⟨N, hN⟩ := exists_nat_gt L
    exact (hmono_L (by linarith)).trans (hsup_n ▸ le_iSup (fun n : ℕ =>
      paretoMeasure α (m + 1) (Base ∩ coarseBoundedSet δ ((n : ℝ) + 1) hm)) N)
  rw [← hsup_eq]
  exact tendsto_atTop_iSup hmono_L

end BoundedAgesLimit

#print axioms extra_fine_mark_necessity
#print axioms integer_bounded_ages_limit
#print axioms paretoMeasure_not_atLeastMCoarse_zero
#print axioms coarseBounded_tendsto_fluidCoefficient

end

end FossHalfLoad
