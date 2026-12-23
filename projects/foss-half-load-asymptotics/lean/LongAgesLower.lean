import LongAgesWeights
import BoundedAges
import CriticalQueue

/-!
# Long Blockages: Shared Infrastructure and Lower Bound (`paper/long-ages.tex`, Subsection 3.2)

Proves:
1. Shared age-tuple and band definitions (`fullAge`, `mthOldestCoarseIn`, `mthOldestCoarseGt`,
   `Sband`, `Slong`), uniqueness/partition of the `m`-th oldest coarse mark, and shift-invariance
   of `fromEmpty` / `critProb`.
2. Deterministic persistence comparison (`det_long_lower_comparison`) via a `List.Perm` free/occupied
   server invariant and `RankComparison.min_abs_avail_mono`.
3. Long-age lower bound (`long_ages_lower`, `paper/long-ages.tex` `\eqref{eq:long-lower}`).
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section SharedDefinitions

/-- Extend a strictly decreasing `(m - 1)`-tuple above `n` to a full `m`-tuple ending at `n`. -/
def fullAge {m : ℕ} (_hm : 0 < m) (n : ℕ) (v : OrderedAbove (m - 1) n) (j : Fin m) : ℕ :=
  if h : j.1 < m - 1 then v.1 ⟨j.1, h⟩ else n

lemma fullAge_last {m : ℕ} (hm : 0 < m) (n : ℕ) (v : OrderedAbove (m - 1) n) :
    fullAge hm n v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = n := by
  simp [fullAge]

lemma fullAge_strictAnti {m : ℕ} (hm : 0 < m) (n : ℕ) (v : OrderedAbove (m - 1) n) :
    StrictAnti (fullAge hm n v) := by
  intro a b hab
  dsimp only [fullAge]
  have ha : a.1 < m - 1 := by omega
  rw [dif_pos ha]
  by_cases hb : b.1 < m - 1
  · rw [dif_pos hb]
    exact v.2.1 (show (⟨a.1, ha⟩ : Fin (m - 1)) < ⟨b.1, hb⟩ from hab)
  · rw [dif_neg hb]
    exact v.2.2 ⟨a.1, ha⟩

lemma fullAge_ge_n {m : ℕ} (hm : 0 < m) (n : ℕ) (v : OrderedAbove (m - 1) n) (j : Fin m) :
    n ≤ fullAge hm n v j := by
  dsimp only [fullAge]
  split_ifs with h
  · exact (v.2.2 ⟨j.1, h⟩).le
  · exact le_rfl

lemma fullAge_pos {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (v : OrderedAbove (m - 1) n)
    (j : Fin m) : 1 ≤ fullAge hm n v j :=
  hn.trans (fullAge_ge_n hm n v j)

/-- Convert `(n, v)` with `1 ≤ n` to an `OrderedAges m`. -/
def toOrderedAges {m : ℕ} (hm : 0 < m) {n : ℕ} (hn : 1 ≤ n) (v : OrderedAbove (m - 1) n) :
    OrderedAges m :=
  ⟨fullAge hm n v, fullAge_strictAnti hm n v, fullAge_pos hm hn v⟩

/-- The `m`-th oldest coarse mark at threshold `δ` exists and its age satisfies `P`. -/
def mthOldestCoarseIn (δ x : ℝ) (P : ℕ → Prop) {m : ℕ} (hm : 0 < m)
    {Ω : Type*} (B : ℤ → Ω → ℝ) (ω : Ω) : Prop :=
  ∃ n : OrderedAges m,
    (∀ i : Fin m, δ * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω) ∧
    (∀ l : ℕ, n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l →
      (∀ i : Fin m, l ≠ n.1 i) → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))) ∧
    P (n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)

/-- The event `\mathcal D_L`'s age predicate: `m`-th oldest coarse mark has age `> L * x`. -/
def mthOldestCoarseGt (δ x L : ℝ) {m : ℕ} (hm : 0 < m)
    {Ω : Type*} (B : ℤ → Ω → ℝ) (ω : Ω) : Prop :=
  mthOldestCoarseIn δ x (fun n => L * x < (n : ℝ)) hm B ω

/-- Weighted critical-queue sum over any age predicate `P : ℕ → Prop`. -/
def Sband {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k m : ℕ)
    (A B : ℤ → Ω → ℝ) (P : ℕ → Prop) (h x : ℝ) : ℝ := by
  classical
  exact ∑' n : ℕ, if P n then (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B h x else 0

/-- Long-age weighted critical-queue sum `S_L(h)` from `paper/long-ages.tex`. -/
def Slong {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (k m : ℕ)
    (A B : ℤ → Ω → ℝ) (L h x : ℝ) : ℝ :=
  Sband μ k m A B (fun n => L * x < (n : ℝ)) h x

lemma mthOldestCoarseLe_iff_in (δ x L : ℝ) {m : ℕ} (hm : 0 < m)
    {Ω : Type*} (B : ℤ → Ω → ℝ) (ω : Ω) :
    mthOldestCoarseLe δ x L hm B ω ↔ mthOldestCoarseIn δ x (fun n => (n : ℝ) ≤ L * x) hm B ω :=
  Iff.rfl

/-- Uniqueness of the `m` oldest coarse marks whenever they exist. -/
lemma mthOldestCoarse_unique {δ x : ℝ} {m : ℕ} (hm : 0 < m)
    {Ω : Type*} {B : ℤ → Ω → ℝ} {ω : Ω}
    {n₁ n₂ : OrderedAges m}
    (h1a : ∀ i : Fin m, δ * (x + (n₁.1 i : ℝ)) < B (-(n₁.1 i : ℤ)) ω)
    (h1b : ∀ l : ℕ, n₁.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l →
      (∀ i : Fin m, l ≠ n₁.1 i) → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ)))
    (h2a : ∀ i : Fin m, δ * (x + (n₂.1 i : ℝ)) < B (-(n₂.1 i : ℤ)) ω)
    (h2b : ∀ l : ℕ, n₂.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l →
      (∀ i : Fin m, l ≠ n₂.1 i) → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))) :
    n₁ = n₂ := by
  have hlast_eq : n₁.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = n₂.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- Every n₂.1 j > n₁.1 (m - 1), so by h1b, Set.range n₂.1 ⊆ Set.range n₁.1, contradiction on n₁ (m - 1)
      have hmem : ∀ j : Fin m, ∃ i : Fin m, n₂.1 j = n₁.1 i := fun j => by
        by_contra hno; push Not at hno
        have hgt1 : n₁.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < n₂.1 j := by
          have hj_le : n₂.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ n₂.1 j := by
            by_cases he : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
            · rw [he]
            · have hlt_j : j < ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
                have hne_val : j.1 ≠ m - 1 := fun h => he (Fin.ext h)
                change j.1 < m - 1; omega
              exact (n₂.2.1 hlt_j).le
          exact lt_of_lt_of_le hlt hj_le
        exact not_lt_of_ge (h1b (n₂.1 j) hgt1 hno) (h2a j)
      choose f hf using hmem
      have hf_inj : Function.Injective f := fun a b hab =>
        n₂.2.1.injective (by rw [hf a, hf b, hab])
      have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
      obtain ⟨j, hj⟩ := hf_surj ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      have hj_ge : n₂.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ n₂.1 j := by
        by_cases he : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
        · rw [he]
        · have hlt_j : j < ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
            have hne_val : j.1 ≠ m - 1 := fun h => he (Fin.ext h)
            change j.1 < m - 1; omega
          exact (n₂.2.1 hlt_j).le
      have : n₂.1 j = n₁.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by rw [hf j, hj]
      omega
    · have hmem : ∀ j : Fin m, ∃ i : Fin m, n₁.1 j = n₂.1 i := fun j => by
        by_contra hno; push Not at hno
        have hgt2 : n₂.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < n₁.1 j := by
          have hj_le : n₁.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ n₁.1 j := by
            by_cases he : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
            · rw [he]
            · have hlt_j : j < ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
                have hne_val : j.1 ≠ m - 1 := fun h => he (Fin.ext h)
                change j.1 < m - 1; omega
              exact (n₁.2.1 hlt_j).le
          exact lt_of_lt_of_le hgt hj_le
        exact not_lt_of_ge (h2b (n₁.1 j) hgt2 hno) (h1a j)
      choose f hf using hmem
      have hf_inj : Function.Injective f := fun a b hab =>
        n₁.2.1.injective (by rw [hf a, hf b, hab])
      have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
      obtain ⟨j, hj⟩ := hf_surj ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      have hj_ge : n₁.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ ≤ n₁.1 j := by
        by_cases he : j = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
        · rw [he]
        · have hlt_j : j < ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
            have hne_val : j.1 ≠ m - 1 := fun h => he (Fin.ext h)
            change j.1 < m - 1; omega
          exact (n₁.2.1 hlt_j).le
      have : n₁.1 j = n₂.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by rw [hf j, hj]
      omega
  -- Both tuples have the exact same finite image, and both are strictly decreasing!
  have hrange : Set.range n₁.1 = Set.range n₂.1 := by
    ext l; simp only [Set.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      · exact ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, by rw [hi, hlast_eq]⟩
      · have hgt : n₂.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < n₁.1 i := by
          rw [← hlast_eq]
          have hlt_i : i < ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
            have hne_val : i.1 ≠ m - 1 := fun h => hi (Fin.ext h)
            change i.1 < m - 1; omega
          exact n₁.2.1 hlt_i
        by_contra hno; push Not at hno
        exact not_lt_of_ge (h2b (n₁.1 i) hgt (fun j h => hno j h.symm)) (h1a i)
    · rintro ⟨i, rfl⟩
      by_cases hi : i = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      · exact ⟨⟨m - 1, Nat.sub_lt hm zero_lt_one⟩, by rw [hi, ← hlast_eq]⟩
      · have hgt : n₁.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < n₂.1 i := by
          rw [hlast_eq]
          have hlt_i : i < ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := by
            have hne_val : i.1 ≠ m - 1 := fun h => hi (Fin.ext h)
            change i.1 < m - 1; omega
          exact n₂.2.1 hlt_i
        by_contra hno; push Not at hno
        exact not_lt_of_ge (h1b (n₂.1 i) hgt (fun j h => hno j h.symm)) (h2a i)
  -- Two strictly decreasing functions on Fin m with the same range are equal
  have hfun : n₁.1 = n₂.1 := by
    funext i
    have hcard_gt : ∀ (f : Fin m → ℕ), StrictAnti f → ∀ j : Fin m,
        ((Finset.univ.image f).filter (fun y => f j < y)).card = j.1 := fun f hf j => by
      have heq : (Finset.univ.image f).filter (fun y => f j < y) =
          (Finset.univ.filter (fun k : Fin m => k < j)).image f := by
        ext y; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨k, rfl⟩, hlt⟩
          refine ⟨k, ?_, rfl⟩
          by_contra hge; exact not_lt_of_ge (hf.antitone (not_lt.mp hge)) hlt
        · rintro ⟨k, hlt, rfl⟩
          exact ⟨⟨k, rfl⟩, hf hlt⟩
      rw [heq, Finset.card_image_of_injective _ hf.injective]
      have hcard_lt : (Finset.univ.filter (fun k : Fin m => k < j)).card = j.1 := by
        have hbij : Finset.univ.filter (fun k : Fin m => k < j) =
            (Finset.range j.1).attach.image (fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) j.2⟩) := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro hlt; exact ⟨k.1, Finset.mem_range.mpr hlt, Fin.ext rfl⟩
          · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
        rw [hbij, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
          Finset.card_attach, Finset.card_range]
      exact hcard_lt
    have himg : Finset.univ.image n₁.1 = Finset.univ.image n₂.1 := by
      ext y; simp only [Finset.mem_image, Finset.mem_univ, true_and]
      have := Set.ext_iff.mp hrange y
      simpa only [Set.mem_range] using this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsub : (Finset.univ.image n₂.1).filter (fun y => n₂.1 i < y) ⊂
          (Finset.univ.image n₁.1).filter (fun y => n₁.1 i < y) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨n₂.1 i, ?_, ?_⟩
          · rw [Finset.mem_filter, himg]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hlt⟩
          · simp
        · intro y hy; rw [Finset.mem_filter] at hy ⊢
          exact ⟨himg ▸ hy.1, lt_trans hlt hy.2⟩
      have hlt_c := Finset.card_lt_card hsub
      rw [hcard_gt n₁.1 n₁.2.1 i, hcard_gt n₂.1 n₂.2.1 i] at hlt_c
      omega
    · have hsub : (Finset.univ.image n₁.1).filter (fun y => n₁.1 i < y) ⊂
          (Finset.univ.image n₂.1).filter (fun y => n₂.1 i < y) := by
        rw [Finset.ssubset_iff_of_subset]
        · refine ⟨n₁.1 i, ?_, ?_⟩
          · rw [Finset.mem_filter, ← himg]; exact ⟨Finset.mem_image_of_mem _ (Finset.mem_univ i), hgt⟩
          · simp
        · intro y hy; rw [Finset.mem_filter] at hy ⊢
          exact ⟨himg ▸ hy.1, lt_trans hgt hy.2⟩
      have hlt_c := Finset.card_lt_card hsub
      rw [hcard_gt n₁.1 n₁.2.1 i, hcard_gt n₂.1 n₂.2.1 i] at hlt_c
      omega
  exact Subtype.ext hfun

lemma mthOldestCoarse_disjoint {δ x : ℝ} {P Q : ℕ → Prop} {m : ℕ} (hm : 0 < m)
    {Ω : Type*} {B : ℤ → Ω → ℝ} (hPQ : ∀ n, ¬ (P n ∧ Q n)) :
    Disjoint {ω | mthOldestCoarseIn δ x P hm B ω} {ω | mthOldestCoarseIn δ x Q hm B ω} := by
  rw [Set.disjoint_left]
  rintro ω ⟨n₁, h1a, h1b, hP⟩ ⟨n₂, h2a, h2b, hQ⟩
  have heq := mthOldestCoarse_unique hm h1a h1b h2a h2b
  subst heq
  exact hPQ _ ⟨hP, hQ⟩

lemma measurableSet_mthOldestCoarseIn {Ω : Type*} [MeasurableSpace Ω] {B : ℤ → Ω → ℝ}
    (hB : ∀ i : ℤ, Measurable (B i)) (δ x : ℝ) (P : ℕ → Prop) {m : ℕ} (hm : 0 < m) :
    MeasurableSet {ω | mthOldestCoarseIn δ x P hm B ω} := by
  have heq : {ω | mthOldestCoarseIn δ x P hm B ω} =
      ⋃ n : OrderedAges m,
        ((⋂ i : Fin m, {ω | δ * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) ∩
         (⋂ l : ℕ, ⋂ (_ : n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l),
           ⋂ (_ : ∀ i : Fin m, l ≠ n.1 i),
             {ω | B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))}) ∩
         {ω | P (n.1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩)}) := by
    ext ω; simp [mthOldestCoarseIn, and_assoc]
  rw [heq]
  haveI : Countable (OrderedAges m) :=
    inferInstanceAs (Countable {n : Fin m → ℕ // StrictAnti n ∧ ∀ i, 1 ≤ n i})
  refine MeasurableSet.iUnion fun n => ?_
  refine ((MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hB _)).inter ?_).inter
    (MeasurableSet.const _)
  exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
    measurableSet_le (hB _) measurable_const

/-- If `ω` has finitely many coarse marks and at least `m` coarse marks, then the `m` oldest
    coarse marks exist as an `OrderedAges m` tuple. -/
lemma exists_mthOldestCoarse_of_finite {δ x : ℝ} {m : ℕ} (hm : 0 < m)
    {Ω : Type*} {B : ℤ → Ω → ℝ} {ω : Ω}
    (hfin : ∃ N₀ : ℕ, ∀ l > N₀, B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ)))
    (hge : ∃ N₁ : ℕ, m ≤ ((Finset.Icc (1 : ℕ) N₁).filter
      (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card) :
    mthOldestCoarseIn δ x (fun _ => True) hm B ω := by
  classical
  rcases hfin with ⟨N₀, hN₀⟩
  rcases hge with ⟨N₁, hN₁⟩
  set N := max N₀ N₁
  set S : Finset ℕ := (Finset.Icc (1 : ℕ) N).filter
    (fun l : ℕ => δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω)
  have hS_card : m ≤ S.card := by
    refine hN₁.trans (Finset.card_le_card fun l hl => ?_)
    dsimp only [S]
    simp only [Finset.mem_filter, Finset.mem_Icc] at hl ⊢
    exact ⟨⟨hl.1.1, hl.1.2.trans (le_max_right _ _)⟩, hl.2⟩
  -- Take the m largest elements of S via Finset.orderEmbOfFin
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let f : Fin m → ℕ := fun i => e ⟨S.card - 1 - i.1, by omega⟩
  have hf_anti : StrictAnti f := fun a b hab => by
    dsimp only [f]
    exact e.strictMono (show (⟨S.card - 1 - b.1, by omega⟩ : Fin S.card) <
      ⟨S.card - 1 - a.1, by omega⟩ from by simp only [Fin.mk_lt_mk]; omega)
  have hf_mem : ∀ i : Fin m, f i ∈ S := fun i => Finset.orderEmbOfFin_mem S rfl _
  have hf_pos : ∀ i : Fin m, 1 ≤ f i := fun i => (Finset.mem_Icc.mp (Finset.mem_filter.mp (hf_mem i)).1).1
  refine ⟨⟨f, hf_anti, hf_pos⟩, ?_, ?_, trivial⟩
  · intro i; exact (Finset.mem_filter.mp (hf_mem i)).2
  · intro l hl hne
    by_contra hlt; push Not at hlt
    have hl_le_N : l ≤ N := by
      by_contra hgt; push Not at hgt
      exact not_lt_of_ge (hN₀ l (lt_of_le_of_lt (le_max_left _ _) hgt)) hlt
    have hl_pos : 1 ≤ l := by
      have := hf_pos ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      omega
    have hl_mem : l ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hl_pos, hl_le_N⟩, hlt⟩
    have hmem_range : l ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin S rfl]; exact Finset.mem_coe.mpr hl_mem
    rcases hmem_range with ⟨idx, hidx⟩
    -- Since e (S.card - m) = f (m - 1) < l = e idx, we must have S.card - m < idx
    have hidx_gt : S.card - 1 - (m - 1) < idx.1 := by
      have : (⟨S.card - 1 - (m - 1), by omega⟩ : Fin S.card) < idx :=
        e.strictMono.lt_iff_lt.mp (by rw [hidx]; exact hl)
      exact this
    let j : Fin m := ⟨S.card - 1 - idx.1, by omega⟩
    have hj_eq : f j = l := by
      dsimp only [f, j]
      have hsub : S.card - 1 - (S.card - 1 - idx.1) = idx.1 := by omega
      have hfin : (⟨S.card - 1 - (S.card - 1 - idx.1), by omega⟩ : Fin S.card) = idx := Fin.ext hsub
      rw [hfin, hidx]
    exact hne j hj_eq.symm

/-- Almost surely, only finitely many coarse marks exist at threshold `δ > 0`. -/
lemma ae_eventually_no_coarse_marks {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ α δ x : ℝ}
    (hα : 1 < α) (hδ : 0 < δ) (hx : 0 ≤ x)
    (hQ : QueueInput μ A B ρ)
    (hF : RegularServiceTail α (tail μ (B 0))) :
    ∀ᵐ ω ∂μ, ∃ N₀ : ℕ, ∀ l > N₀, B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ)) := by
  have hsum : (∑' l : ℕ, μ {ω | δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω}) < ∞ := by
    obtain ⟨C, _, hev⟩ := riemann_tail_sum_O_H hα hδ (tail_antitone μ (B 0))
      (fun _ => tail_nonneg μ (B 0) _) hF
    obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hev
    set M : ℕ := ⌈max y₀ 1⌉₊
    have htail_lt : (∑' d : ℕ, ENNReal.ofReal (tail μ (B 0) (δ * ((M : ℝ) + ((d + 1 : ℕ) : ℝ))))) < ∞ :=
      lt_of_le_of_lt (hy₀ (M : ℝ) (le_trans (le_max_left _ _) (Nat.le_ceil _))) ENNReal.ofReal_lt_top
    have hsplit : (∑' l : ℕ, μ {ω | δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω}) ≤
        (∑ l ∈ Finset.range (M + 1), μ {ω | δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω}) +
        (∑' d : ℕ, μ {ω | δ * (x + ((M + 1 + d : ℕ) : ℝ)) < B (-((M + 1 + d : ℕ) : ℤ)) ω}) := by
      let g : ℕ → ℝ≥0∞ := fun l => μ {ω | δ * (x + (l : ℝ)) < B (-(l : ℤ)) ω}
      change (∑' l : ℕ, g l) ≤ (∑ l ∈ Finset.range (M + 1), g l) + ∑' d : ℕ, g (M + 1 + d)
      rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have hs_sp : ∑ l ∈ s, g l =
          (∑ l ∈ s.filter (· < M + 1), g l) + (∑ l ∈ s.filter (fun l => ¬ l < M + 1), g l) :=
        (Finset.sum_filter_add_sum_filter_not s (· < M + 1) g).symm
      rw [hs_sp]
      refine add_le_add ?_ ?_
      · exact Finset.sum_le_sum_of_subset fun l hl => Finset.mem_range.mpr (Finset.mem_filter.mp hl).2
      · let s' : Finset ℕ := (s.filter (fun l => ¬ l < M + 1)).image (fun l => l - (M + 1))
        have heq : ∑ l ∈ s.filter (fun l => ¬ l < M + 1), g l = ∑ d ∈ s', g (M + 1 + d) := by
          refine Finset.sum_bij (fun l _ => l - (M + 1)) ?_ ?_ ?_ ?_
          · intro l hl; exact Finset.mem_image_of_mem _ hl
          · intro l₁ hl₁ l₂ hl₂ h
            have h1 := (Finset.mem_filter.mp hl₁).2; have h2 := (Finset.mem_filter.mp hl₂).2; omega
          · intro d hd; rcases Finset.mem_image.mp hd with ⟨l, hl, rfl⟩; exact ⟨l, hl, rfl⟩
          · intro l hl; have h1 := (Finset.mem_filter.mp hl).2; congr 1; omega
        rw [heq]
        exact ENNReal.sum_le_tsum s'
    refine lt_of_le_of_lt hsplit ?_
    refine ENNReal.add_lt_top.mpr ⟨ENNReal.sum_lt_top.mpr fun _ _ => measure_lt_top μ _, ?_⟩
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum fun d => ?_) htail_lt
    have hsame : μ {ω | δ * (x + ((M + 1 + d : ℕ) : ℝ)) < B (-((M + 1 + d : ℕ) : ℤ)) ω} =
        ENNReal.ofReal (tail μ (B 0) (δ * (x + ((M + 1 + d : ℕ) : ℝ)))) := by
      rw [tail, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact (hQ.identDistribB (-((M + 1 + d : ℕ) : ℤ))).measure_mem_eq measurableSet_Ioi
    rw [hsame]
    refine ENNReal.ofReal_le_ofReal (tail_antitone μ (B 0) ?_)
    have : ((M : ℝ) + ((d + 1 : ℕ) : ℝ)) ≤ x + ((M + 1 + d : ℕ) : ℝ) := by push_cast; linarith
    exact mul_le_mul_of_nonneg_left this hδ.le
  have hbc := MeasureTheory.ae_eventually_notMem hsum.ne
  refine hbc.mono fun ω hω => ?_
  rcases eventually_atTop.mp hω with ⟨N₀, hN₀⟩
  exact ⟨N₀, fun l hl => not_lt.mp (hN₀ l hl.le)⟩

end SharedDefinitions

section ShiftAndMonotonicity

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Arbitrary integer shift of a `QueueInput`. -/
lemma queueInput_add_shift {A B : ℤ → Ω → ℝ} {ρ : ℝ} (hQ : QueueInput μ A B ρ) (d : ℤ) :
    QueueInput μ (fun i => A (i + d)) (fun i => B (i + d)) ρ where
  measurableA i := hQ.measurableA (i + d)
  measurableB i := hQ.measurableB (i + d)
  nonnegativeA i := hQ.nonnegativeA (i + d)
  nonnegativeB i := hQ.nonnegativeB (i + d)
  integrableA := by
    have h0 : Integrable (A (0 + d)) μ := (hQ.identDistribA (0 + d)).integrable_iff.mpr hQ.integrableA
    exact h0
  integrableB := by
    have h0 : Integrable (B (0 + d)) μ := (hQ.identDistribB (0 + d)).integrable_iff.mpr hQ.integrableB
    exact h0
  meanA := by
    have h1 := (hQ.identDistribA (0 + d)).integral_eq
    rw [h1]; exact hQ.meanA
  meanB := by
    have h1 := (hQ.identDistribB (0 + d)).integral_eq
    rw [h1]; exact hQ.meanB
  sameA i := (hQ.sameA (i + d)).trans (hQ.sameA (0 + d)).symm
  sameB i := (hQ.sameB (i + d)).trans (hQ.sameB (0 + d)).symm
  independent := by
    let g : ℤ ⊕ ℤ → ℤ ⊕ ℤ := Sum.map (· + d) (· + d)
    have hg : Function.Injective g := by
      rintro (i | i) (j | j) h <;> simp [g] at h <;> simp [h]
    have hcomp := hQ.independent.precomp hg
    refine hcomp.congr fun x => ae_of_all _ fun ω => ?_
    cases x <;> rfl

/-- Full two-sided process shift `IdentDistrib` for any shift `d : ℤ`. -/
lemma queueInput_add_shift_identDistrib [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ}
    (hQ : QueueInput μ A B ρ) (d : ℤ) :
    IdentDistrib
      (fun ω (j : ℤ ⊕ ℤ) => Sum.elim A B j ω)
      (fun ω (j : ℤ ⊕ ℤ) => Sum.elim (fun i => A (i + d)) (fun i => B (i + d)) j ω) μ μ := by
  have hmarg : ∀ j : ℤ ⊕ ℤ,
      IdentDistrib (Sum.elim A B j)
        (Sum.elim (fun i => A (i + d)) (fun i => B (i + d)) j) μ μ := by
    rintro (i | i)
    · exact (hQ.identDistribA i).trans (hQ.identDistribA (i + d)).symm
    · exact (hQ.identDistribB i).trans (hQ.identDistribB (i + d)).symm
  exact IdentDistrib.pi hmarg hQ.independent (queueInput_add_shift hQ d).independent

private lemma list_sum_eq_sum_getD : ∀ (L : List ℝ), L.sum = ∑ j : Fin L.length, L.getD j.1 0
  | [] => by simp
  | a :: l => by
    simp only [List.sum_cons, List.length_cons, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getD_cons_zero, List.getD_cons_succ, list_sum_eq_sum_getD l]

lemma headD_eq_getD_zero (L : List ℝ) : L.headD 0 = L.getD 0 0 := by
  cases L <;> rfl

/-- Measurability of `fromEmpty` sum. -/
lemma measurable_fromEmpty_sum (s n : ℕ) {A B : ℤ → Ω → ℝ}
    (hA : ∀ i, Measurable (A i)) (hB : ∀ i, Measurable (B i)) :
    Measurable (fun ω => (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).sum) := by
  have heq : ∀ ω, (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).sum =
      ∑ j : Fin s, (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).getD j.1 0 := fun ω => by
    have hl : (fromEmpty s n (fun i => A i ω) (fun i => B i ω)).length = s :=
      fromEmpty_length s n _ _
    rw [list_sum_eq_sum_getD]
    exact Fintype.sum_equiv (finCongr hl) _ _ (fun _ => rfl)
  simp_rw [heq]
  exact Finset.measurable_sum Finset.univ fun j _ =>
    measurable_fromEmpty_getD s n A B (fun i _ _ => hA i) (fun i _ _ => hB i) j.1

/-- `critProb μ k n A B h x` equals the `fromEmpty k (n - 1)` tail probability at observation `0`. -/
lemma critProb_eq_fromEmpty [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ}
    (hQ : QueueInput μ A B ρ) (k n : ℕ) (h x : ℝ) :
    μ.real {ω | h * x < (fromEmpty k (n - 1) (fun i => A i ω) (fun i => B i ω)).headD 0} =
      critProb μ k n A B h x := by
  set N := n - 1
  have hshift := queueInput_add_shift_identDistrib hQ (-(N : ℤ))
  let F : ((ℤ ⊕ ℤ) → ℝ) → ℝ := fun p =>
    (runFrom (fun j => p (Sum.inl (j : ℤ))) (fun j => p (Sum.inr (j : ℤ)))
      (List.replicate k 0) N).headD 0
  have hF_meas : Measurable F := by
    have heq : F = fun p => (fromEmpty k N
        (fun i => p (Sum.inl (i + (N : ℤ))))
        (fun i => p (Sum.inr (i + (N : ℤ))))).getD 0 0 := by
      funext p
      dsimp only [F]
      rw [headD_eq_getD_zero]
      congr 1
      have hrun := fromEmpty_eq_runFrom
        (fun i => p (Sum.inl (i + (N : ℤ))))
        (fun i => p (Sum.inr (i + (N : ℤ)))) k N
      rw [hrun]
      congr 1 <;> (funext j; simp)
    rw [heq]
    exact measurable_fromEmpty_getD k N _ _
      (fun i _ _ => measurable_pi_apply _) (fun i _ _ => measurable_pi_apply _) 0
  have hid := hshift.comp hF_meas
  have hmeas_eq := hid.measure_mem_eq (s := Set.Ioi (h * x)) measurableSet_Ioi
  have hlhs : (F ∘ fun ω j => Sum.elim A B j ω) ⁻¹' Set.Ioi (h * x) =
      {ω | h * x < critWait k N A B ω} := by
    ext ω; rfl
  have hrhs : (F ∘ fun ω j => Sum.elim (fun i => A (i + -(N : ℤ))) (fun i => B (i + -(N : ℤ))) j ω) ⁻¹'
      Set.Ioi (h * x) =
      {ω | h * x < (fromEmpty k N (fun i => A i ω) (fun i => B i ω)).headD 0} := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_def, Set.mem_Ioi, Set.mem_setOf_eq, F]
    rw [fromEmpty_eq_runFrom]
    have h1 : (fun j : ℕ => A ((j : ℤ) + -(N : ℤ)) ω) = (fun j : ℕ => A ((j : ℤ) - (N : ℤ)) ω) := by
      funext j; rw [sub_eq_add_neg]
    have h2 : (fun j : ℕ => B ((j : ℤ) + -(N : ℤ)) ω) = (fun j : ℕ => B ((j : ℤ) - (N : ℤ)) ω) := by
      funext j; rw [sub_eq_add_neg]
    simp [h1, h2]
  rw [hlhs, hrhs] at hmeas_eq
  unfold critProb
  rw [measureReal_def, measureReal_def, hmeas_eq]

/-- Monotonicity of `queueStep` in both service size and workload vector. -/
lemma queueStep_mono_service {b₁ b₂ a : ℝ} (hb : b₁ ≤ b₂) {v w : List ℝ}
    (h : List.Forall₂ (· ≤ ·) v w) :
    List.Forall₂ (· ≤ ·) (queueStep b₁ a v) (queueStep b₂ a w) := by
  cases h with
  | nil => exact .nil
  | cons hxy htail =>
    apply insertionSort_mono
    have hmap : ∀ {l₁ l₂ : List ℝ}, List.Forall₂ (· ≤ ·) l₁ l₂ →
        List.Forall₂ (· ≤ ·) (l₁.map fun u => max 0 (u - a)) (l₂.map fun u => max 0 (u - a)) := by
      intro l₁ l₂ hl
      induction hl with
      | nil => exact .nil
      | cons h1 _ ih => exact .cons (max_le_max le_rfl (sub_le_sub_right h1 a)) ih
    exact hmap (.cons (add_le_add hxy hb) htail)

/-- Monotonicity of `runFrom` in both service sequence and initial vector. -/
lemma runFrom_mono_service (A B₁ B₂ : ℕ → ℝ) (hB : ∀ i, B₁ i ≤ B₂ i)
    {v w : List ℝ} (h0 : List.Forall₂ (· ≤ ·) v w) (n : ℕ) :
    List.Forall₂ (· ≤ ·) (runFrom A B₁ v n) (runFrom A B₂ w n) := by
  induction n with
  | zero => exact h0
  | succ k ih => exact queueStep_mono_service (hB k) ih

end ShiftAndMonotonicity

section DeterministicLowerComparison

private lemma headD_le_mem_of_sorted {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) {y : ℝ} (hy : y ∈ w) :
    w.headD 0 ≤ y := by
  cases w with
  | nil => simp at hy
  | cons x xs =>
    simp only [List.headD_cons]
    rcases List.mem_cons.mp hy with rfl | hxs
    · exact le_rfl
    · exact (List.pairwise_cons.mp hw).1 y hxs

private lemma headD_gt_of_all_gt {w : List ℝ} (hne : w ≠ []) {c : ℝ} (h : ∀ y ∈ w, c < y) :
    c < w.headD 0 := by
  cases w with
  | nil => exact absurd rfl hne
  | cons x xs => exact h x (by simp)

private lemma perm_split_head {v L w : List ℝ} (hv : v.Pairwise (· ≤ ·)) (hw : w.Pairwise (· ≤ ·))
    (hv_ne : v ≠ []) (hperm : (v ++ L).Perm w)
    {M : ℝ} (hL : ∀ y ∈ L, M < y) (hw_le : w.headD 0 ≤ M) :
    w.headD 0 = v.headD 0 ∧ (v.tail ++ L).Perm w.tail := by
  cases hv_eq : v with
  | nil => exact absurd hv_eq hv_ne
  | cons v₀ vs =>
    cases hw_eq : w with
    | nil =>
      have := hperm.length_eq
      rw [hv_eq, hw_eq] at this; simp at this
    | cons w₀ ws =>
      subst hv_eq hw_eq
      simp only [List.headD_cons, List.tail_cons] at hw_le ⊢
      have hw0_mem : w₀ ∈ (v₀ :: vs) ++ L := hperm.mem_iff.mpr (by simp)
      have hv0_mem : v₀ ∈ w₀ :: ws := hperm.mem_iff.mp (by simp)
      have hw0_le_v0 : w₀ ≤ v₀ := headD_le_mem_of_sorted hw hv0_mem
      have hw0_in_v : w₀ ∈ v₀ :: vs := by
        rcases List.mem_append.mp hw0_mem with h1 | h2
        · exact h1
        · exfalso; linarith [hL w₀ h2]
      have hv0_le_w0 : v₀ ≤ w₀ := headD_le_mem_of_sorted hv hw0_in_v
      have heq : w₀ = v₀ := le_antisymm hw0_le_v0 hv0_le_w0
      refine ⟨heq, ?_⟩
      rw [heq] at hperm
      exact hperm.cons_inv

/-- Deterministic persistence lower bound (`paper/long-ages.tex`, Subsection 3.2):
    If `m` prescribed jobs at ages `i_0 > ... > i_{m-1} = n` each satisfy
    `B(-i_j) > ∑_{[-i_j, 0)} A + x` and the critical `k`-server queue over `[-n + 1, 0)`
    ends with wait `> x`, then `fromEmpty (k + m) i_0 A B` has wait `> x`. -/
theorem det_long_lower_comparison {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {x : ℝ} (hx : 0 < x)
    {n : ℕ} (hn : 1 ≤ n) (v : OrderedAbove (m - 1) n)
    (A B : ℤ → ℝ) (hA : ∀ i, 0 ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hpersist : ∀ j : Fin m,
      (∑ a ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A a) + x < B (-(fullAge hm n v j : ℤ)))
    (hcrit : x < (fromEmpty k (n - 1) A B).headD 0) :
    x < (fromEmpty (k + m) (fullAge hm n v ⟨0, hm⟩) A B).headD 0 := by
  set i₀ : ℕ := fullAge hm n v ⟨0, hm⟩
  set s : ℕ := k + m
  have hi₀_ge_n : n ≤ i₀ := fullAge_ge_n hm n v ⟨0, hm⟩
  have hage_le_i₀ : ∀ j : Fin m, fullAge hm n v j ≤ i₀ := fun j => by
    by_cases hj : j = ⟨0, hm⟩
    · rw [hj]
    · have hlt_j : (⟨0, hm⟩ : Fin m) < j := by
        have hne_val : 0 ≠ j.1 := fun h => hj (Fin.ext h.symm)
        change 0 < j.1; omega
      exact (fullAge_strictAnti hm n v hlt_j).le
  -- Forward-indexed sequences from -i₀ to 0 (length i₀)
  let Af : ℕ → ℝ := fun t => A ((t : ℤ) - (i₀ : ℤ))
  let Bf : ℕ → ℝ := fun t => B ((t : ℤ) - (i₀ : ℤ))
  let T : ℕ → ℝ := fun t => ∑ u ∈ Finset.range t, Af u
  have hAf_nn : ∀ t, 0 ≤ Af t := fun t => hA _
  have hBf_nn : ∀ t, 0 ≤ Bf t := fun t => hB _
  have hT_step : ∀ t, T (t + 1) = T t + Af t := fun t => Finset.sum_range_succ Af t
  have hT_mono : Monotone T := monotone_nat_of_le_succ fun t => by rw [hT_step]; linarith [hAf_nn t]
  -- Arrival step for prescribed job j is t_j = i₀ - fullAge j
  let tAge : Fin m → ℕ := fun j => i₀ - fullAge hm n v j
  have htAge_strictMono : StrictMono tAge := fun a b hab => by
    have hlt := fullAge_strictAnti hm n v hab
    have ha := hage_le_i₀ a
    dsimp only [tAge]; omega
  have htAge_last : tAge ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ = i₀ - n := by
    dsimp only [tAge]; rw [fullAge_last]
  have htAge_lt_start : ∀ j : Fin m, tAge j < i₀ - (n - 1) := fun j => by
    have h1 := fullAge_ge_n hm n v j
    have h2 := hage_le_i₀ j
    dsimp only [tAge]; omega
  -- Elapsed time from tAge j to i₀ equals ∑_{[-fullAge j, 0)} A
  have hT_diff_eq : ∀ j : Fin m, T i₀ - T (tAge j) =
      ∑ a ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A a := fun j => by
    have h1 := sum_forward_eq_Ico A i₀ (tAge j) i₀ (Nat.sub_le _ _) le_rfl
    have hsub : i₀ - tAge j = fullAge hm n v j := by have := hage_le_i₀ j; dsimp only [tAge]; omega
    simpa only [Af, T, hsub, Nat.sub_self, Nat.cast_zero, neg_zero] using h1
  -- Erase ordinary services strictly before t_start := i₀ - (n - 1)
  set t_start : ℕ := i₀ - (n - 1)
  let B' : ℕ → ℝ := fun t =>
    if t < t_start then (if ∃ j : Fin m, t = tAge j then Bf t else 0) else Bf t
  have hB'_le : ∀ t, B' t ≤ Bf t := fun t => by
    dsimp only [B']; split_ifs <;> [exact le_rfl; exact hBf_nn t; exact le_rfl]
  have hB'_nn : ∀ t, 0 ≤ B' t := fun t => by
    dsimp only [B']; split_ifs <;> [exact hBf_nn t; exact le_rfl; exact hBf_nn t]
  -- Phase 1: up to t_start, runFrom Af B' (replicate s 0) t is a Perm of replicate (s - c(t)) 0 ++ L(t)
  -- where c(t) = #{j | tAge j < t} and every y ∈ L(t) satisfies y + T t > T i₀ + x.
  have hphase1 : ∀ t ≤ t_start,
      ∃ L : List ℝ,
        L.length = (Finset.univ.filter (fun j : Fin m => tAge j < t)).card ∧
        (List.replicate (s - L.length) (0 : ℝ) ++ L).Perm (runFrom Af B' (List.replicate s 0) t) ∧
        ∀ y ∈ L, T i₀ + x < y + T t := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨[], by simp, by simp [runFrom], fun _ hy => by simp at hy⟩
    | succ u ih =>
      intro hu_le
      obtain ⟨L, hL_len, hperm, hL_gt⟩ := ih (Nat.le_of_succ_le hu_le)
      have hu_lt : u < t_start := hu_le
      have hcard_le : L.length ≤ m := by
        rw [hL_len]
        exact (Finset.card_le_univ _).trans (by simp)
      -- Every element of L is > T i₀ + x - T u > 0
      have hL_pos : ∀ y ∈ L, 0 < y := fun y hy => by
        have hgt := hL_gt y hy
        have hTu : T u ≤ T i₀ := hT_mono (by omega)
        linarith
      -- Therefore the head of w_u := runFrom Af B' (replicate s 0) u is 0 (since s - L.length ≥ k ≥ 1)!
      set wu := runFrom Af B' (List.replicate s 0) u
      have hwu_sorted : wu.Pairwise (· ≤ ·) :=
        runFrom_sorted Af B' _ (List.pairwise_replicate.mpr (Or.inr le_rfl)) u
      have hzero_ge : 1 ≤ s - L.length := by omega
      have hrep_eq : List.replicate (s - L.length) (0 : ℝ) =
          (0 : ℝ) :: List.replicate (s - L.length - 1) (0 : ℝ) := by
        conv_lhs => rw [show s - L.length = (s - L.length - 1) + 1 by omega, List.replicate_succ]
      have hwu_head : wu.headD 0 = 0 ∧
          (List.replicate (s - L.length - 1) (0 : ℝ) ++ L).Perm wu.tail := by
        have hsp := perm_split_head
          (v := List.replicate (s - L.length) (0 : ℝ)) (L := L) (w := wu)
          (List.pairwise_replicate.mpr (Or.inr le_rfl)) hwu_sorted
          (by rw [hrep_eq]; exact List.cons_ne_nil _ _) hperm
          (M := 0) (fun y hy => hL_pos y hy)
          (by
            have h0mem : (0 : ℝ) ∈ wu := hperm.mem_iff.mp (by rw [hrep_eq]; simp)
            exact headD_le_mem_of_sorted hwu_sorted h0mem)
        rw [hrep_eq] at hsp
        exact ⟨hsp.1, hsp.2⟩
      have hwu_cons : wu = 0 :: wu.tail := by
        cases hwu_eq : wu with
        | nil =>
          have := hperm.length_eq; rw [hwu_eq] at this; simp at this; omega
        | cons a l =>
          rw [hwu_eq] at hwu_head
          simp only [List.headD_cons, List.tail_cons] at hwu_head ⊢
          rw [hwu_head.1]
      -- Evolution of L under max 0 (· - Af u)
      let L_shift : List ℝ := L.map (fun y => max 0 (y - Af u))
      have hL_shift_gt : ∀ y ∈ L_shift, T i₀ + x < y + T (u + 1) := fun y hy => by
        obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
        have hz_gt := hL_gt z hz
        rw [hT_step u]
        have hTu1 : T u + Af u ≤ T i₀ := by rw [← hT_step u]; exact hT_mono (by omega)
        rw [max_eq_right (by linarith)]
        linarith
      have hrep_map : (List.replicate (s - L.length - 1) (0 : ℝ)).map (fun y => max 0 (y - Af u)) =
          List.replicate (s - L.length - 1) (0 : ℝ) := by
        rw [List.map_replicate, zero_sub, max_eq_left (neg_nonpos.mpr (hAf_nn u))]
      by_cases hex : ∃ j : Fin m, u = tAge j
      · rcases hex with ⟨j, hj⟩
        have hB'u : B' u = Bf u := by simp [B', hj]
        have hBfu_eq : Bf u = B (-(fullAge hm n v j : ℤ)) := by
          dsimp only [Bf]; congr 1
          have h1 := hage_le_i₀ j
          rw [hj]; dsimp only [tAge]; omega
        have hnew_gt : T i₀ + x < max 0 (Bf u - Af u) + T (u + 1) := by
          have hp := hpersist j
          rw [← hT_diff_eq j, ← hj, ← hBfu_eq] at hp
          rw [hT_step u]
          have hTu1 : T u + Af u ≤ T i₀ := by rw [← hT_step u]; exact hT_mono (by omega)
          rw [max_eq_right (by linarith)]
          linarith
        refine ⟨max 0 (Bf u - Af u) :: L_shift, ?_, ?_, ?_⟩
        · have hflt : Finset.univ.filter (fun l : Fin m => tAge l < u + 1) =
              insert j (Finset.univ.filter (fun l : Fin m => tAge l < u)) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
            constructor
            · intro hlt
              by_cases he : tAge l = u
              · left; exact htAge_strictMono.injective (he.trans hj)
              · right; omega
            · rintro (rfl | hlt) <;> omega
          have hj_not : j ∉ Finset.univ.filter (fun l : Fin m => tAge l < u) := by
            simp [hj]
          rw [hflt, Finset.card_insert_of_notMem hj_not]
          simp [L_shift, hL_len]
        · have hstep_eq : runFrom Af B' (List.replicate s 0) (u + 1) = queueStep (B' u) (Af u) wu := rfl
          rw [hstep_eq, hB'u, hwu_cons]
          have hq : queueStep (Bf u) (Af u) (0 :: wu.tail) =
              (((0 + Bf u) :: wu.tail).map (fun y => max 0 (y - Af u))).insertionSort (· ≤ ·) := rfl
          rw [hq, zero_add]
          have hlen_eq : s - (max 0 (Bf u - Af u) :: L_shift).length = s - L.length - 1 := by
            simp [L_shift]; omega
          rw [hlen_eq]
          have hp1 : (List.replicate (s - L.length - 1) (0 : ℝ) ++ (max 0 (Bf u - Af u) :: L_shift)).Perm
              (max 0 (Bf u - Af u) :: (List.replicate (s - L.length - 1) (0 : ℝ) ++ L_shift)) :=
            List.perm_middle
          have hp2 : (List.replicate (s - L.length - 1) (0 : ℝ) ++ L_shift).Perm
              (wu.tail.map (fun y => max 0 (y - Af u))) := by
            rw [← hrep_map, ← List.map_append]
            exact hwu_head.2.map _
          exact hp1.trans ((hp2.cons _).trans (List.perm_insertionSort _ _).symm)
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact hnew_gt
          · exact hL_shift_gt y hy'
      · have hB'u : B' u = 0 := by simp [B', hu_lt, hex]
        refine ⟨L_shift, ?_, ?_, hL_shift_gt⟩
        · have hflt : Finset.univ.filter (fun l : Fin m => tAge l < u + 1) =
              Finset.univ.filter (fun l : Fin m => tAge l < u) := by
            ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro hlt
              by_cases he : tAge l = u
              · exact absurd ⟨l, he.symm⟩ hex
              · omega
            · intro hlt; omega
          rw [hflt]; simp [L_shift, hL_len]
        · have hstep_eq : runFrom Af B' (List.replicate s 0) (u + 1) = queueStep (B' u) (Af u) wu := rfl
          rw [hstep_eq, hB'u, hwu_cons]
          have hq : queueStep 0 (Af u) (0 :: wu.tail) =
              (((0 + 0) :: wu.tail).map (fun y => max 0 (y - Af u))).insertionSort (· ≤ ·) := rfl
          rw [hq, zero_add]
          have hlen_eq : s - L_shift.length = s - L.length := by simp [L_shift]
          rw [hlen_eq, hrep_eq]
          have h0eq : max (0 : ℝ) (0 - Af u) = 0 := by
            rw [zero_sub, max_eq_left (neg_nonpos.mpr (hAf_nn u))]
          have hp2 : (List.replicate (s - L.length - 1) (0 : ℝ) ++ L_shift).Perm
              (wu.tail.map (fun y => max 0 (y - Af u))) := by
            rw [← hrep_map, ← List.map_append]
            exact hwu_head.2.map _
          have hp3 : ((0 : ℝ) :: (List.replicate (s - L.length - 1) (0 : ℝ) ++ L_shift)).Perm
              (((0 : ℝ) :: wu.tail).map (fun y => max 0 (y - Af u))) := by
            rw [List.map_cons, h0eq]
            exact hp2.cons 0
          exact hp3.trans (List.perm_insertionSort (· ≤ ·) _).symm
  -- At t_start, all m prescribed ages have occurred, so L₀.length = m and s - m = k!
  obtain ⟨L₀, hL₀_len, hL₀_perm, hL₀_gt⟩ := hphase1 t_start le_rfl
  have hL₀_m : L₀.length = m := by
    rw [hL₀_len]
    have hall : Finset.univ.filter (fun j : Fin m => tAge j < t_start) = Finset.univ := by
      ext j; simp [htAge_lt_start j]
    rw [hall, Finset.card_univ, Fintype.card_fin]
  -- Phase 2: run from t_start to i₀ = t_start + (n - 1) comparing with critical k-server queue!
  let Af_suf : ℕ → ℝ := fun u => Af (t_start + u)
  let Bf_suf : ℕ → ℝ := fun u => Bf (t_start + u)
  have hrun_split : ∀ u : ℕ,
      runFrom Af B' (List.replicate s 0) (t_start + u) =
        runFrom Af_suf Bf_suf (runFrom Af B' (List.replicate s 0) t_start) u := fun u => by
    induction u with
    | zero => rfl
    | succ r ihr =>
      change queueStep (B' (t_start + r)) (Af (t_start + r))
          (runFrom Af B' (List.replicate s 0) (t_start + r)) =
        queueStep (Bf (t_start + r)) (Af (t_start + r))
          (runFrom Af_suf Bf_suf (runFrom Af B' (List.replicate s 0) t_start) r)
      have hB'_eq : B' (t_start + r) = Bf (t_start + r) := by
        dsimp only [B']; rw [if_neg (by omega)]
      rw [ihr, hB'_eq]
  have hphase2 : ∀ u ≤ n - 1,
      T i₀ + x < (runFrom Af B' (List.replicate s 0) (t_start + u)).headD 0 + T (t_start + u) ∨
      ∃ L : List ℝ,
        (runFrom Af_suf Bf_suf (List.replicate k 0) u ++ L).Perm
          (runFrom Af B' (List.replicate s 0) (t_start + u)) ∧
        ∀ y ∈ L, T i₀ + x < y + T (t_start + u) := by
    intro u
    induction u with
    | zero =>
      intro _
      right
      refine ⟨L₀, ?_, hL₀_gt⟩
      simpa only [Nat.add_zero, runFrom, hL₀_m, show s - m = k by dsimp only [s]; omega] using hL₀_perm
    | succ r ihr =>
      intro hr_le
      rcases ihr (Nat.le_of_succ_le hr_le) with hA | ⟨L, hperm, hL_gt⟩
      · left
        have hmono := min_abs_avail_mono Af B' T (List.replicate s 0)
          (List.pairwise_replicate.mpr (Or.inr le_rfl))
          (by intro h; have := congrArg List.length h; simp [s] at this; omega)
          hB'_nn hT_step (show t_start + r ≤ t_start + (r + 1) by omega)
        exact lt_of_lt_of_le hA hmono
      · set wr := runFrom Af B' (List.replicate s 0) (t_start + r)
        set vr := runFrom Af_suf Bf_suf (List.replicate k 0) r
        by_cases hgt : T i₀ + x < wr.headD 0 + T (t_start + r)
        · left
          have hmono := min_abs_avail_mono Af B' T (List.replicate s 0)
            (List.pairwise_replicate.mpr (Or.inr le_rfl))
            (by intro h; have := congrArg List.length h; simp [s] at this; omega)
            hB'_nn hT_step (show t_start + r ≤ t_start + (r + 1) by omega)
          exact lt_of_lt_of_le hgt hmono
        · right
          push Not at hgt
          have hvr_sorted : vr.Pairwise (· ≤ ·) :=
            runFrom_sorted Af_suf Bf_suf _ (List.pairwise_replicate.mpr (Or.inr le_rfl)) r
          have hwr_sorted : wr.Pairwise (· ≤ ·) :=
            runFrom_sorted Af B' _ (List.pairwise_replicate.mpr (Or.inr le_rfl)) (t_start + r)
          have hvr_ne : vr ≠ [] := by
            intro h; have hl := runFrom_length Af_suf Bf_suf (List.replicate k 0) r
            change vr.length = (List.replicate k 0).length at hl
            rw [h, List.length_replicate] at hl; simp at hl; omega
          have hsp := perm_split_head hvr_sorted hwr_sorted hvr_ne hperm
            (M := T i₀ + x - T (t_start + r)) (fun y hy => by linarith [hL_gt y hy]) (by linarith)
          set a := Af (t_start + r)
          set b := Bf (t_start + r)
          let L' : List ℝ := L.map (fun y => max 0 (y - a))
          refine ⟨L', ?_, ?_⟩
          · rw [hrun_split (r + 1)]
            dsimp only [wr] at hperm hsp
            rw [hrun_split r] at hperm hsp
            cases hvr_eq : vr with
            | nil => exact absurd hvr_eq hvr_ne
            | cons v₀ vs =>
              cases hwr_eq : runFrom Af_suf Bf_suf (runFrom Af B' (List.replicate s 0) t_start) r with
              | nil =>
                have hl := hperm.length_eq
                change (vr ++ L).length = (runFrom Af_suf Bf_suf (runFrom Af B' (List.replicate s 0) t_start) r).length at hl
                rw [hvr_eq, hwr_eq] at hl; simp at hl
              | cons w₀ ws =>
                rw [hvr_eq, hwr_eq] at hsp
                simp only [List.headD_cons, List.tail_cons] at hsp
                dsimp only [vr] at hvr_eq
                simp only [runFrom, hvr_eq, hwr_eq]
                change (queueStep b a (v₀ :: vs) ++ L').Perm (queueStep b a (w₀ :: ws))
                have hqv : (queueStep b a (v₀ :: vs)).Perm
                    (((v₀ + b) :: vs).map (fun y => max 0 (y - a))) :=
                  List.perm_insertionSort (· ≤ ·) _
                have hqw : (queueStep b a (w₀ :: ws)).Perm
                    (((w₀ + b) :: ws).map (fun y => max 0 (y - a))) :=
                  List.perm_insertionSort (· ≤ ·) _
                refine List.Perm.trans (hqv.append_right L') (List.Perm.trans ?_ hqw.symm)
                rw [← List.map_append, List.cons_append, hsp.1]
                exact (hsp.2.cons (v₀ + b)).map _
          · intro y hy
            obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
            have hz_gt := hL_gt z hz
            have hT_next : T (t_start + (r + 1)) = T (t_start + r) + a := by
              rw [show t_start + (r + 1) = (t_start + r) + 1 by omega, hT_step]
            have hT_le : T (t_start + (r + 1)) ≤ T i₀ := hT_mono (by omega)
            rw [hT_next] at hT_le ⊢
            rw [max_eq_right (by linarith)]
            linarith
  -- Specialize Phase 2 to u = n - 1 (where t_start + (n - 1) = i₀)!
  have hts_eq : t_start + (n - 1) = i₀ := by dsimp only [t_start]; omega
  have hcrit_suf : x < (runFrom Af_suf Bf_suf (List.replicate k 0) (n - 1)).headD 0 := by
    have heq1 : Af_suf = fun j : ℕ => A ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
      funext j; dsimp only [Af_suf, Af]; congr 1; omega
    have heq2 : Bf_suf = fun j : ℕ => B ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) := by
      funext j; dsimp only [Bf_suf, Bf]; congr 1; omega
    rw [heq1, heq2, ← fromEmpty_eq_runFrom]
    exact hcrit
  have hB'_head_gt : x < (runFrom Af B' (List.replicate s 0) i₀).headD 0 := by
    rcases hphase2 (n - 1) le_rfl with hA | ⟨L, hperm, hL_gt⟩
    · rw [hts_eq] at hA; linarith
    · rw [hts_eq] at hperm hL_gt
      have hne : runFrom Af B' (List.replicate s 0) i₀ ≠ [] := by
        intro h; have := runFrom_length Af B' (List.replicate s 0) i₀
        rw [h, List.length_replicate] at this; simp [s] at this; omega
      refine headD_gt_of_all_gt hne fun y hy => ?_
      rcases List.mem_append.mp (hperm.mem_iff.mpr hy) with hv | hL
      · have hvs := runFrom_sorted Af_suf Bf_suf (List.replicate k (0 : ℝ)) (List.pairwise_replicate.mpr (Or.inr le_rfl)) (n - 1)
        exact lt_of_lt_of_le hcrit_suf (headD_le_mem_of_sorted hvs hv)
      · linarith [hL_gt y hL]
  -- Restore erased services B' ≤ Bf by monotonicity!
  have hrefl : List.Forall₂ (· ≤ ·) (List.replicate s (0 : ℝ)) (List.replicate s (0 : ℝ)) :=
    List.forall₂_same.mpr fun _ _ => le_rfl
  have hmono_B := runFrom_mono_service Af B' Bf hB'_le hrefl i₀
  have hhead_le : (runFrom Af B' (List.replicate s 0) i₀).headD 0 ≤
      (runFrom Af Bf (List.replicate s 0) i₀).headD 0 := by
    generalize runFrom Af B' (List.replicate s 0) i₀ = l1 at hmono_B ⊢
    generalize runFrom Af Bf (List.replicate s 0) i₀ = l2 at hmono_B ⊢
    cases hmono_B with
    | nil => exact le_rfl
    | cons hle _ => exact hle
  rw [fromEmpty_eq_runFrom]
  exact lt_of_lt_of_le hB'_head_gt hhead_le

end DeterministicLowerComparison

section LongAgesLowerBound

private lemma summable_sigma_fiber {ι : Type*} {β : ι → Type*} {f : (Σ i, β i) → ℝ}
    (hf : Summable f) (i : ι) : Summable (fun b : β i => f ⟨i, b⟩) :=
  hf.comp_injective (fun _ _ h => by cases h; rfl)

/-- Long-age lower bound (`paper/long-ages.tex`, `\eqref{eq:long-lower}`):
    for fixed `0 < ε < 1/4`, `0 < δ ≤ 1/2`, and `L₀ = max 2 (2 / ε + 1)`, there exists
    `C_err > 0` (independent of `L ≥ L₀` and `θ > 0`) such that for every `θ > 0` and every
    `L ≥ L₀`, eventually as `x → ∞`,
    `(b_m (1 + ε)^(-m α) - θ) * S_L(1) - C_err * H(L x)^(m + 1) ≤ P(D > x, n > L x)`. -/
theorem long_ages_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : ℤ → Ω → ℝ} {s k : ℕ} {α δ ε : ℝ}
    (hk : 0 < k) (hks : k < s) (hα : 1 < α)
    (hδ : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hε : 0 < ε) (hε_small : ε < 1 / 4)
    (hQ : QueueInput μ A B (k : ℝ))
    (hF : RegularServiceTail α (tail μ (B 0)))
    (hlight : Tendsto (fun x => tail μ (A 0) x / tail μ (B 0) x) atTop (𝓝 0)) :
    let m := s - k
    let hm : 0 < m := by omega
    ∃ L₀ : ℝ, 1 ≤ L₀ ∧ ∃ C_err > 0, ∀ θ > 0, ∀ L ≥ L₀,
      ∀ᶠ x : ℝ in atTop,
        (bm m (α - 1) * (1 + ε) ^ (-(m : ℝ) * α) - θ) * Slong μ k m A B L 1 x -
          C_err * H (tail μ (B 0)) (L * x) ^ (m + 1) ≤
          μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩
            {ω | mthOldestCoarseGt δ x L hm B ω}) := by
  set m : ℕ := s - k
  have hm : 0 < m := by dsimp only [m]; omega
  have hm1 : 1 ≤ m := hm
  have hkm : k + m = s := by dsimp only [m]; omega
  set L₀ : ℝ := max 2 (2 / ε + 1)
  have hL₀_ge1 : 1 ≤ L₀ := le_trans (by norm_num) (le_max_left _ _)
  have hL₀_ge2 : 2 ≤ L₀ := le_max_left _ _
  have hL₀_eps : 2 / ε < L₀ := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  -- Asymptotic ingredients independent of L and θ
  set a : ℝ := 1 + ε
  have ha_pos : 0 < a := by dsimp only [a]; linarith
  have hanti : Antitone (tail μ (B 0)) := tail_antitone μ (B 0)
  have hF_nn : ∀ t, 0 ≤ tail μ (B 0) t := fun t => tail_nonneg μ (B 0) t
  -- 1. Gap upper deviation: μ { (1 + ε/2) i < ∑_{[-i, 0)} A } ≤ C_gap * H(i)
  obtain ⟨C_gap, hC_gap_pos, hev_gap⟩ :=
    gap_upper_dev_bound hα (by positivity : 0 < ε / 2) hQ hF hlight
  -- 2. Extra older coarse mark bound: ∑_{l > n} F(δ l) ≤ C_ext * H(n)
  obtain ⟨C_ext, hC_ext_pos, hev_ext⟩ := riemann_tail_sum_O_H hα hδ hanti hF_nn hF
  -- 3. Tail weight ratio: weight(a, n) / (H(n)^m / n) → b_m * a^(-m α)
  have hwt := orderedAgeWeight_asymp hα ha_pos hm1 hanti hF_nn hF
  -- 4. Sum of H(n)^(m+1) / n over n > y is O(H(y)^(m+1))
  obtain ⟨C_sum1, hC_sum1_pos, hev_sum1⟩ := sum_H_pow_div_n_O_H_pow (j := m + 1) hα (by omega) hanti hF_nn hF
  -- 5. Sum of H(n)^m / n over n > y is summable
  obtain ⟨C_sum0, hC_sum0_pos, hev_sum0⟩ := sum_H_pow_div_n_O_H_pow (j := m) hα hm1 hanti hF_nn hF
  -- Constant C_err independent of L and θ:
  set W_top : ℝ := bm m (α - 1) * a ^ (-(m : ℝ) * α) + 1
  have hW_top_pos : 0 < W_top := by
    have hbm_pos : 0 < bm m (α - 1) := by
      unfold bm; positivity [Nat.factorial_pos (m - 1), show (0 : ℝ) < α - 1 by linarith]
    have ha_rpow : 0 < a ^ (-(m : ℝ) * α) := Real.rpow_pos_of_pos ha_pos _
    dsimp only [W_top]; positivity
  -- Potter/monotone comparison H(i) ≤ C_H * H(n) for i ≥ n
  obtain ⟨y_pot, hy_pot_pos, _, _, C_pot, hC_pot_pos, hpot⟩ :=
    regularServiceTail_potter_ge_one (by linarith) hanti hF (by linarith : 0 < (α - 1) / 2)
  set C_bad : ℝ := (m : ℝ) * C_gap * C_pot + C_ext
  set C_err : ℝ := W_top * C_bad * C_sum1
  have hC_err_pos : 0 < C_err := by positivity
  refine ⟨L₀, hL₀_ge1, C_err, hC_err_pos, fun θ hθ L hL => ?_⟩
  have hL_pos : 0 < L := lt_of_lt_of_le (by linarith) (hL₀_ge1.trans hL)
  have hL_ge2 : 2 ≤ L := hL₀_ge2.trans hL
  have hL_eps : 2 / ε < L := lt_of_lt_of_le hL₀_eps hL
  -- Threshold N_min : ℕ such that all n ≥ N_min satisfy gap, ext, weight, and Potter bounds
  have hwt_lo := hwt.eventually (lt_mem_nhds (by linarith : bm m (α - 1) * a ^ (-(m : ℝ) * α) - θ <
    bm m (α - 1) * a ^ (-(m : ℝ) * α)))
  have hwt_hi := hwt.eventually (gt_mem_nhds (by linarith : bm m (α - 1) * a ^ (-(m : ℝ) * α) < W_top))
  have hF_nat := tendsto_natCast_atTop_atTop.eventually (regularServiceTail_pos hF)
  have hev_ext_nat := tendsto_natCast_atTop_atTop.eventually hev_ext
  have hev_n_all := ((((hev_gap.and hev_ext_nat).and (hwt_lo.and hwt_hi)).and hF_nat).and
    (eventually_ge_atTop (max 1 ⌈max y_pot 1⌉₊)))
  rcases eventually_atTop.mp hev_n_all with ⟨N_min, hN_min⟩
  -- For x large enough, L * x ≥ N_min and sum_H bounds hold at y = L * x
  have hLx_atTop : Tendsto (fun x : ℝ => L * x) atTop atTop :=
    Tendsto.const_mul_atTop hL_pos tendsto_id
  have hAB_nn : ∀ᵐ ω ∂μ, (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω) :=
    (ae_all_iff.mpr hQ.nonnegativeA).and (ae_all_iff.mpr hQ.nonnegativeB)
  have hnull : μ {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))} = 0 := ae_iff.mp hAB_nn
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hLx_atTop.eventually (eventually_ge_atTop (N_min : ℝ)),
    hLx_atTop.eventually hev_sum1,
    hLx_atTop.eventually hev_sum0] with x hx_pos hLx_ge hsum1_x hsum0_x
  -- For each n > L * x and v : OrderedAbove (m - 1) n, define the disjoint good event E(n, v)
  let GoodTuple : (n : ℕ) → OrderedAbove (m - 1) n → Set Ω := fun n v =>
    {ω | ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)) ∧
      (∀ j : Fin m, a * (fullAge hm n v j : ℝ) < B (-(fullAge hm n v j : ℤ)) ω) ∧
      (∀ l : ℕ, n < l → (∀ j : Fin m, l ≠ fullAge hm n v j) → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))) ∧
      (∀ j : Fin m, ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω ≤
        (1 + ε / 2) * (fullAge hm n v j : ℝ)) ∧
      x < (fromEmpty k (n - 1) (fun i => A i ω) (fun i => B i ω)).headD 0}
  -- 1. Inclusion: every GoodTuple n v with n > L * x is contained in {D > x} ∩ {mthOldestCoarseGt}
  have hsub_target : ∀ n : ℕ, L * x < (n : ℝ) → ∀ v : OrderedAbove (m - 1) n,
      GoodTuple n v ⊆ {ω | ENNReal.ofReal x < wait s A B ω} ∩
        {ω | mthOldestCoarseGt δ x L hm B ω} := by
    intro n hn_gt v ω ⟨hnn, hpres, hnoext, hgap, hcrit⟩
    have hn1 : 1 ≤ n := by
      have h1 : (N_min : ℝ) < (n : ℝ) := lt_of_le_of_lt hLx_ge hn_gt
      have hN1 : (1 : ℝ) ≤ (N_min : ℝ) := by
        exact_mod_cast (le_trans (le_max_left _ _) (hN_min N_min le_rfl).2 : 1 ≤ N_min)
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (n : ℝ))
    have hcoarse : ∀ j : Fin m, δ * (x + (fullAge hm n v j : ℝ)) < B (-(fullAge hm n v j : ℤ)) ω := by
      intro j
      have hage_ge : (n : ℝ) ≤ (fullAge hm n v j : ℝ) := by exact_mod_cast fullAge_ge_n hm n v j
      have hx_le_age : x ≤ (fullAge hm n v j : ℝ) := by nlinarith only [hL_ge2, hx_pos, hn_gt, hage_ge]
      have h1 : δ * (x + (fullAge hm n v j : ℝ)) ≤ (fullAge hm n v j : ℝ) := by
        nlinarith only [hδ_half, hx_le_age, hx_pos, hage_ge]
      have h2 : (fullAge hm n v j : ℝ) < a * (fullAge hm n v j : ℝ) := by
        dsimp only [a]; nlinarith only [hε, hx_pos, hx_le_age]
      exact lt_trans (lt_of_le_of_lt h1 h2) (hpres j)
    refine ⟨?_, ?_⟩
    · -- D > x via det_long_lower_comparison + wait = ⨆ N, ofReal (fromEmpty s N).headD 0
      have hpersist : ∀ j : Fin m,
          (∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω) + x <
            B (-(fullAge hm n v j : ℤ)) ω := fun j => by
        have hage_ge : (n : ℝ) ≤ (fullAge hm n v j : ℝ) := by exact_mod_cast fullAge_ge_n hm n v j
        have hx_lt : x < (ε / 2) * (fullAge hm n v j : ℝ) := by
          have : (2 / ε) * x < (n : ℝ) := lt_trans (mul_lt_mul_of_pos_right hL_eps hx_pos) hn_gt
          have h2x : 2 * x < ε * (n : ℝ) := by
            have h1 := mul_lt_mul_of_pos_left this hε
            field_simp [hε.ne'] at h1; linarith
          nlinarith only [h2x, hε, hage_ge]
        have hgj := hgap j
        have hpj := hpres j
        dsimp only [a] at hpj
        linarith
      have hdet := det_long_lower_comparison hk hm hx_pos hn1 v (fun i => A i ω) (fun i => B i ω)
        hnn.1 hnn.2 hpersist hcrit
      rw [hkm] at hdet
      have hlt_enn : ENNReal.ofReal x <
          ENNReal.ofReal ((fromEmpty s (fullAge hm n v ⟨0, hm⟩) (fun i => A i ω) (fun i => B i ω)).headD 0) :=
        (ENNReal.ofReal_lt_ofReal_iff (lt_trans hx_pos hdet)).mpr hdet
      exact lt_of_lt_of_le hlt_enn (le_iSup (fun N =>
        ENNReal.ofReal ((fromEmpty s N (fun i => A i ω) (fun i => B i ω)).headD 0)) _)
    · -- mthOldestCoarseGt δ x L hm B ω witnessed by toOrderedAges hm hn1 v
      refine ⟨toOrderedAges hm hn1 v, hcoarse, ?_, ?_⟩
      · intro l hl hne
        change fullAge hm n v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l at hl
        rw [fullAge_last] at hl
        exact hnoext l hl hne
      · change L * x < (fullAge hm n v ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ : ℝ)
        rw [fullAge_last]; exact hn_gt
  -- 2. Disjointness of GoodTuple n v across distinct (n, v) with n > L * x
  have hdisj_tuple : Pairwise (Function.onFun Disjoint
      (fun p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1 => GoodTuple p.1.1 p.2)) := by
    intro p₁ p₂ hne
    dsimp only [Function.onFun]
    rw [Set.disjoint_left]
    intro ω h1 h2
    have hN1_real : (1 : ℝ) ≤ (N_min : ℝ) := by
      exact_mod_cast (le_trans (le_max_left _ _) (hN_min N_min le_rfl).2 : 1 ≤ N_min)
    have hn1 : 1 ≤ p₁.1.1 := by
      have hlt1 : (N_min : ℝ) < (p₁.1.1 : ℝ) := lt_of_le_of_lt hLx_ge p₁.1.2
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (p₁.1.1 : ℝ))
    have hn2 : 1 ≤ p₂.1.1 := by
      have hlt2 : (N_min : ℝ) < (p₂.1.1 : ℝ) := lt_of_le_of_lt hLx_ge p₂.1.2
      exact_mod_cast (by linarith : (1 : ℝ) ≤ (p₂.1.1 : ℝ))
    have hcoarse1 : ∀ j : Fin m, δ * (x + (fullAge hm p₁.1.1 p₁.2 j : ℝ)) <
        B (-(fullAge hm p₁.1.1 p₁.2 j : ℤ)) ω := fun j => by
      have hage_ge : (p₁.1.1 : ℝ) ≤ (fullAge hm p₁.1.1 p₁.2 j : ℝ) := by exact_mod_cast fullAge_ge_n hm _ _ j
      have hx_le : x ≤ (fullAge hm p₁.1.1 p₁.2 j : ℝ) := by nlinarith only [hL_ge2, hx_pos, p₁.1.2, hage_ge]
      have : δ * (x + (fullAge hm p₁.1.1 p₁.2 j : ℝ)) < a * (fullAge hm p₁.1.1 p₁.2 j : ℝ) := by
        dsimp only [a]; nlinarith only [hδ_half, hε, hx_pos, hx_le]
      exact lt_trans this (h1.2.1 j)
    have hcoarse2 : ∀ j : Fin m, δ * (x + (fullAge hm p₂.1.1 p₂.2 j : ℝ)) <
        B (-(fullAge hm p₂.1.1 p₂.2 j : ℤ)) ω := fun j => by
      have hage_ge : (p₂.1.1 : ℝ) ≤ (fullAge hm p₂.1.1 p₂.2 j : ℝ) := by exact_mod_cast fullAge_ge_n hm _ _ j
      have hx_le : x ≤ (fullAge hm p₂.1.1 p₂.2 j : ℝ) := by nlinarith only [hL_ge2, hx_pos, p₂.1.2, hage_ge]
      have : δ * (x + (fullAge hm p₂.1.1 p₂.2 j : ℝ)) < a * (fullAge hm p₂.1.1 p₂.2 j : ℝ) := by
        dsimp only [a]; nlinarith only [hδ_half, hε, hx_pos, hx_le]
      exact lt_trans this (h2.2.1 j)
    have hnoext1 : ∀ l : ℕ, (toOrderedAges hm hn1 p₁.2).1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l →
        (∀ i : Fin m, l ≠ (toOrderedAges hm hn1 p₁.2).1 i) → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ)) := by
      intro l hl hne'
      change fullAge hm p₁.1.1 p₁.2 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l at hl
      rw [fullAge_last] at hl
      exact h1.2.2.1 l hl hne'
    have hnoext2 : ∀ l : ℕ, (toOrderedAges hm hn2 p₂.2).1 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l →
        (∀ i : Fin m, l ≠ (toOrderedAges hm hn2 p₂.2).1 i) → B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ)) := by
      intro l hl hne'
      change fullAge hm p₂.1.1 p₂.2 ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ < l at hl
      rw [fullAge_last] at hl
      exact h2.2.2.1 l hl hne'
    have heq_ord := mthOldestCoarse_unique hm
      (n₁ := toOrderedAges hm hn1 p₁.2) (n₂ := toOrderedAges hm hn2 p₂.2)
      hcoarse1 hnoext1 hcoarse2 hnoext2
    have hfun : fullAge hm p₁.1.1 p₁.2 = fullAge hm p₂.1.1 p₂.2 := congrArg Subtype.val heq_ord
    have hn_eq : p₁.1.1 = p₂.1.1 := by
      have := congrFun hfun ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩
      simpa only [fullAge_last] using this
    have hp1_eq : p₁.1 = p₂.1 := Subtype.ext hn_eq
    rcases p₁ with ⟨n1, v1⟩
    rcases p₂ with ⟨n2, v2⟩
    dsimp only at hp1_eq hfun
    subst hp1_eq
    have hv_eq : v1 = v2 := by
      refine Subtype.ext (funext fun j => ?_)
      have := congrFun hfun ⟨j.1, lt_of_lt_of_le j.2 (Nat.sub_le m 1)⟩
      simpa only [fullAge, dif_pos j.2] using this
    exact hne (by subst hv_eq; rfl)
  -- 3. Measurability of GoodTuple n v
  have hmeas_tuple : ∀ n : ℕ, ∀ v : OrderedAbove (m - 1) n, MeasurableSet (GoodTuple n v) := fun n v => by
    have hm_nn : MeasurableSet {ω | (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)} := by
      have heq : {ω | (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)} =
          (⋂ i : ℤ, {ω | (0 : ℝ) ≤ A i ω}) ∩ (⋂ i : ℤ, {ω | (0 : ℝ) ≤ B i ω}) := by ext ω; simp
      rw [heq]
      exact (MeasurableSet.iInter fun i => measurableSet_le measurable_const (hQ.measurableA i)).inter
        (MeasurableSet.iInter fun i => measurableSet_le measurable_const (hQ.measurableB i))
    have hm_pres : MeasurableSet {ω | ∀ j : Fin m, a * (fullAge hm n v j : ℝ) < B (-(fullAge hm n v j : ℤ)) ω} := by
      have heq : {ω | ∀ j : Fin m, a * (fullAge hm n v j : ℝ) < B (-(fullAge hm n v j : ℤ)) ω} =
          ⋂ j : Fin m, {ω | a * (fullAge hm n v j : ℝ) < B (-(fullAge hm n v j : ℤ)) ω} := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun j => measurableSet_lt measurable_const (hQ.measurableB _)
    have hm_noext : MeasurableSet {ω | ∀ l : ℕ, n < l → (∀ j : Fin m, l ≠ fullAge hm n v j) →
        B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))} := by
      have heq : {ω | ∀ l : ℕ, n < l → (∀ j : Fin m, l ≠ fullAge hm n v j) →
          B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))} =
          ⋂ l : ℕ, ⋂ (_ : n < l), ⋂ (_ : ∀ j : Fin m, l ≠ fullAge hm n v j),
            {ω | B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))} := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
        measurableSet_le (hQ.measurableB _) measurable_const
    have hm_gap : MeasurableSet {ω | ∀ j : Fin m, ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω ≤
        (1 + ε / 2) * (fullAge hm n v j : ℝ)} := by
      have heq : {ω | ∀ j : Fin m, ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω ≤
          (1 + ε / 2) * (fullAge hm n v j : ℝ)} =
          ⋂ j : Fin m, {ω | ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω ≤
            (1 + ε / 2) * (fullAge hm n v j : ℝ)} := by ext ω; simp
      rw [heq]
      exact MeasurableSet.iInter fun j =>
        measurableSet_le (Finset.measurable_sum _ fun u _ => hQ.measurableA u) measurable_const
    have hm_crit : MeasurableSet {ω | x < (fromEmpty k (n - 1) (fun i => A i ω) (fun i => B i ω)).headD 0} := by
      simp_rw [headD_eq_getD_zero]
      exact measurableSet_lt measurable_const
        (measurable_fromEmpty_getD k (n - 1) A B (fun i _ _ => hQ.measurableA i) (fun i _ _ => hQ.measurableB i) 0)
    exact hm_nn.inter (hm_pres.inter (hm_noext.inter (hm_gap.inter hm_crit)))
  -- 4. Termwise probability lower bound on μ.real (GoodTuple n v) via independence!
  have hmeas_all : ∀ i : ℤ ⊕ ℤ, Measurable (Sum.elim A B i) := fun i =>
    Sum.casesOn i hQ.measurableA hQ.measurableB
  have hterm_lb : ∀ n : ℕ, L * x < (n : ℝ) → ∀ v : OrderedAbove (m - 1) n,
      (∏ j : Fin m, tail μ (B 0) (a * (fullAge hm n v j : ℝ))) *
        (critProb μ k n A B 1 x - C_bad * H (tail μ (B 0)) (n : ℝ)) ≤
        μ.real (GoodTuple n v) := by
    intro n hn_gt v
    have hn_ge : N_min ≤ n := by
      have : (N_min : ℝ) < (n : ℝ) := lt_of_le_of_lt hLx_ge hn_gt
      exact_mod_cast this.le
    have hprops := hN_min n hn_ge
    have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hprops.2
    -- Define E_pres, E_crit, E_gap, E_ext
    let E_pres : Set Ω := ⋂ j : Fin m, {ω | a * (fullAge hm n v j : ℝ) < B (-(fullAge hm n v j : ℤ)) ω}
    let E_crit : Set Ω := {ω | x < (fromEmpty k (n - 1) (fun i => A i ω) (fun i => B i ω)).headD 0}
    let E_gap : Set Ω := ⋃ j : Fin m, {ω | (1 + ε / 2) * (fullAge hm n v j : ℝ) <
      ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω}
    let E_ext : Set Ω := ⋃ l : {l : ℕ // n < l ∧ ∀ j : Fin m, l ≠ fullAge hm n v j},
      {ω | δ * (x + (l.1 : ℝ)) < B (-(l.1 : ℤ)) ω}
    let E_nn : Set Ω := {ω | ¬ ((∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω))}
    -- Inclusion: E_pres ∩ E_crit ⊆ GoodTuple n v ∪ (E_pres ∩ E_gap) ∪ (E_pres ∩ E_ext) ∪ E_nn
    have hcov : E_pres ∩ E_crit ⊆ GoodTuple n v ∪ (E_pres ∩ E_gap) ∪ (E_pres ∩ E_ext) ∪ E_nn := by
      intro ω ⟨hp, hc⟩
      by_cases hnn : (∀ i : ℤ, 0 ≤ A i ω) ∧ (∀ i : ℤ, 0 ≤ B i ω)
      · by_cases hnoext : ∀ l : ℕ, n < l → (∀ j : Fin m, l ≠ fullAge hm n v j) →
            B (-(l : ℤ)) ω ≤ δ * (x + (l : ℝ))
        · by_cases hgap_ok : ∀ j : Fin m, ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω ≤
              (1 + ε / 2) * (fullAge hm n v j : ℝ)
          · left; left; left
            exact ⟨hnn, Set.mem_iInter.mp hp, hnoext, hgap_ok, hc⟩
          · push Not at hgap_ok
            left; left; right
            exact ⟨hp, Set.mem_iUnion.mpr hgap_ok⟩
        · push Not at hnoext
          rcases hnoext with ⟨l, hl, hne, hlt⟩
          left; right
          exact ⟨hp, Set.mem_iUnion.mpr ⟨⟨l, hl, hne⟩, hlt⟩⟩
      · right; exact hnn
    -- Exact measure of E_pres = ∏ F(a * fullAge j)
    let S_pres : Finset (ℤ ⊕ ℤ) := Finset.univ.image (fun j : Fin m => Sum.inr (-(fullAge hm n v j : ℤ)))
    have hpres_eq : μ E_pres = ∏ j : Fin m, ENNReal.ofReal (tail μ (B 0) (a * (fullAge hm n v j : ℝ))) := by
      have hindB : iIndepFun (fun j : Fin m => B (-(fullAge hm n v j : ℤ))) μ := by
        have hinj : Function.Injective (fun j : Fin m => Sum.inr (-(fullAge hm n v j : ℤ)) : Fin m → ℤ ⊕ ℤ) := by
          intro j₁ j₂ heq
          have h1 : (fullAge hm n v j₁ : ℤ) = (fullAge hm n v j₂ : ℤ) := by
            have := Sum.inr.inj heq; omega
          exact (fullAge_strictAnti hm n v).injective (by exact_mod_cast h1)
        exact hQ.independent.precomp hinj
      have hpre : E_pres = ⋂ j ∈ (Finset.univ : Finset (Fin m)),
          (fun ω => B (-(fullAge hm n v j : ℤ)) ω) ⁻¹' Set.Ioi (a * (fullAge hm n v j : ℝ)) := by
        ext ω; simp [E_pres]
      rw [hpre, iIndepFun_iff_measure_inter_preimage_eq_mul.mp hindB Finset.univ
        (sets := fun j => Set.Ioi (a * (fullAge hm n v j : ℝ))) (fun _ _ => measurableSet_Ioi)]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [tail, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact (hQ.identDistribB _).measure_mem_eq measurableSet_Ioi
    -- Independence of E_pres with E_crit
    have hpres_crit : μ (E_pres ∩ E_crit) = μ E_pres * μ E_crit := by
      let S_crit : Finset (ℤ ⊕ ℤ) :=
        (Finset.range (n - 1)).image (fun j : ℕ => Sum.inl ((j : ℤ) - ((n - 1 : ℕ) : ℤ))) ∪
        (Finset.range (n - 1)).image (fun j : ℕ => Sum.inr ((j : ℤ) - ((n - 1 : ℕ) : ℤ)))
      have hdisj : Disjoint S_pres S_crit := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨j, _, rfl⟩
        rcases Finset.mem_union.mp hz2 with hA | hB
        · rcases Finset.mem_image.mp hA with ⟨_, _, h⟩; cases h
        · rcases Finset.mem_image.mp hB with ⟨u, hu, h⟩
          have hu' := Finset.mem_range.mp hu
          have h1 := Sum.inr.inj h
          have hge := fullAge_ge_n hm n v j
          omega
      have hind := hQ.independent.indepFun_finset S_pres S_crit hdisj hmeas_all
      let U₁ : Set (S_pres → ℝ) := ⋂ j : Fin m,
        {f | a * (fullAge hm n v j : ℝ) <
          f ⟨Sum.inr (-(fullAge hm n v j : ℤ)), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩}
      have hU₁_m : MeasurableSet U₁ :=
        MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply _)
      let A_c : ℤ → (S_crit → ℝ) → ℝ := fun i f =>
        if h : Sum.inl i ∈ S_crit then f ⟨Sum.inl i, h⟩ else 0
      let B_c : ℤ → (S_crit → ℝ) → ℝ := fun i f =>
        if h : Sum.inr i ∈ S_crit then f ⟨Sum.inr i, h⟩ else 0
      let U₂ : Set (S_crit → ℝ) := {f | x < (fromEmpty k (n - 1) (fun i => A_c i f) (fun i => B_c i f)).headD 0}
      have hU₂_m : MeasurableSet U₂ := by
        have hAc : ∀ i, Measurable (A_c i) := fun i => by
          dsimp only [A_c]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
        have hBc : ∀ i, Measurable (B_c i) := fun i => by
          dsimp only [B_c]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
        simp_rw [U₂, headD_eq_getD_zero]
        exact measurableSet_lt measurable_const
          (measurable_fromEmpty_getD k (n - 1) A_c B_c (fun i _ _ => hAc i) (fun i _ _ => hBc i) 0)
      have h1 : (fun ω (i : S_pres) => Sum.elim A B i.1 ω) ⁻¹' U₁ = E_pres := by
        ext ω; simp [U₁, E_pres]
      have h2 : (fun ω (i : S_crit) => Sum.elim A B i.1 ω) ⁻¹' U₂ = E_crit := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_setOf_eq, U₂, E_crit]
        have hfe : fromEmpty k (n - 1)
            (fun i => A_c i fun q : S_crit => Sum.elim A B q.1 ω)
            (fun i => B_c i fun q : S_crit => Sum.elim A B q.1 ω) =
            fromEmpty k (n - 1) (fun i => A i ω) (fun i => B i ω) := by
          rw [fromEmpty_eq_runFrom, fromEmpty_eq_runFrom]
          have hstep : ∀ r ≤ n - 1,
              runFrom (fun j => A_c ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) fun q : S_crit => Sum.elim A B q.1 ω)
                (fun j => B_c ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) fun q : S_crit => Sum.elim A B q.1 ω)
                (List.replicate k 0) r =
              runFrom (fun j => A ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) ω)
                (fun j => B ((j : ℤ) - ((n - 1 : ℕ) : ℤ)) ω)
                (List.replicate k 0) r := fun r hr => by
            induction r with
            | zero => rfl
            | succ t iht =>
              simp only [runFrom, iht (Nat.le_of_succ_le hr)]
              have ht : t ∈ Finset.range (n - 1) := Finset.mem_range.mpr hr
              have hmA : Sum.inl ((t : ℤ) - ((n - 1 : ℕ) : ℤ)) ∈ S_crit :=
                Finset.mem_union_left _ (Finset.mem_image_of_mem _ ht)
              have hmB : Sum.inr ((t : ℤ) - ((n - 1 : ℕ) : ℤ)) ∈ S_crit :=
                Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)
              simp [A_c, B_c, hmA, hmB]
          exact hstep (n - 1) le_rfl
        rw [hfe]
      have hmul := hind.measure_inter_preimage_eq_mul U₁ U₂ hU₁_m hU₂_m
      rwa [h1, h2] at hmul
    -- Independence of E_pres with E_gap (gaps are Sum.inl, prescribed services are Sum.inr!)
    have hpres_gap : μ (E_pres ∩ E_gap) ≤ μ E_pres * ENNReal.ofReal (((m : ℝ) * C_gap * C_pot) * H (tail μ (B 0)) (n : ℝ)) := by
      let S_gap : Finset (ℤ ⊕ ℤ) :=
        (Finset.Ico (-(fullAge hm n v ⟨0, hm⟩ : ℤ)) 0).image Sum.inl
      have hdisj : Disjoint S_pres S_gap := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp hz2 with ⟨_, _, h⟩; cases h
      have hind := hQ.independent.indepFun_finset S_pres S_gap hdisj hmeas_all
      let U₁ : Set (S_pres → ℝ) := ⋂ j : Fin m,
        {f | a * (fullAge hm n v j : ℝ) <
          f ⟨Sum.inr (-(fullAge hm n v j : ℤ)), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩}
      have hU₁_m : MeasurableSet U₁ :=
        MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply _)
      let A_g : ℤ → (S_gap → ℝ) → ℝ := fun i f =>
        if h : Sum.inl i ∈ S_gap then f ⟨Sum.inl i, h⟩ else 0
      let U₂ : Set (S_gap → ℝ) := ⋃ j : Fin m,
        {f | (1 + ε / 2) * (fullAge hm n v j : ℝ) <
          ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A_g u f}
      have hU₂_m : MeasurableSet U₂ := by
        have hAg : ∀ i, Measurable (A_g i) := fun i => by
          dsimp only [A_g]; split_ifs <;> [exact measurable_pi_apply _; exact measurable_const]
        exact MeasurableSet.iUnion fun j =>
          measurableSet_lt measurable_const (Finset.measurable_sum _ fun u _ => hAg u)
      have h1 : (fun ω (i : S_pres) => Sum.elim A B i.1 ω) ⁻¹' U₁ = E_pres := by
        ext ω; simp [U₁, E_pres]
      have h2 : (fun ω (i : S_gap) => Sum.elim A B i.1 ω) ⁻¹' U₂ = E_gap := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq, U₂, E_gap]
        refine exists_congr fun j => ?_
        have hage_le : fullAge hm n v j ≤ fullAge hm n v ⟨0, hm⟩ := by
          by_cases hj : j = ⟨0, hm⟩
          · rw [hj]
          · have hlt_j : (⟨0, hm⟩ : Fin m) < j := by
              have hne_val : 0 ≠ j.1 := fun h => hj (Fin.ext h.symm)
              change 0 < j.1; omega
            exact (fullAge_strictAnti hm n v hlt_j).le
        have hsum_eq : ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0,
            A_g u (fun q : S_gap => Sum.elim A B q.1 ω) =
            ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω := by
          refine Finset.sum_congr rfl fun u hu => ?_
          have hu' : u ∈ Finset.Ico (-(fullAge hm n v ⟨0, hm⟩ : ℤ)) 0 := by
            simp only [Finset.mem_Ico] at hu ⊢; omega
          have hmA : Sum.inl u ∈ S_gap := Finset.mem_image_of_mem _ hu'
          simp [A_g, hmA]
        rw [hsum_eq]
      have hmul := hind.measure_inter_preimage_eq_mul U₁ U₂ hU₁_m hU₂_m
      rw [h1, h2] at hmul
      rw [hmul]
      refine mul_le_mul_right ?_ _
      refine (measure_iUnion_fintype_le _ _).trans ?_
      have hterm_gap : ∀ j : Fin m,
          μ {ω | (1 + ε / 2) * (fullAge hm n v j : ℝ) <
            ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω} ≤
            ENNReal.ofReal (C_gap * C_pot * H (tail μ (B 0)) (n : ℝ)) := fun j => by
        set ij := fullAge hm n v j
        have hij_ge : n ≤ ij := fullAge_ge_n hm n v j
        have hgj := (hN_min ij (hn_ge.trans hij_ge)).1.1.1.1
        refine hgj.trans (ENNReal.ofReal_le_ofReal ?_)
        -- H(ij) ≤ C_pot * H(n) by Potter bound since ij ≥ n ≥ y_pot
        have hn_ypot : y_pot ≤ (n : ℝ) := by
          have h1 : ⌈max y_pot 1⌉₊ ≤ n := le_trans (le_max_right _ _) hprops.2
          exact le_trans (le_max_left _ _) (le_trans (Nat.le_ceil _) (by exact_mod_cast h1))
        have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
        have hFn_pos : 0 < tail μ (B 0) (n : ℝ) := hprops.1.2
        have hp_ij := (hpot (n : ℝ) hn_ypot ((ij : ℝ) / (n : ℝ))
          ((one_le_div hn_pos).mpr (by exact_mod_cast hij_ge))).2
        rw [div_mul_cancel₀ _ hn_pos.ne', div_le_iff₀ hFn_pos] at hp_ij
        have hHij : H (tail μ (B 0)) (ij : ℝ) ≤ C_pot * H (tail μ (B 0)) (n : ℝ) := by
          unfold H
          have hrat_le : ((ij : ℝ) / (n : ℝ)) * ((ij : ℝ) / (n : ℝ)) ^ (-α + (α - 1) / 2) ≤ 1 := by
            have h1 : ((ij : ℝ) / (n : ℝ)) * ((ij : ℝ) / (n : ℝ)) ^ (-α + (α - 1) / 2) =
                ((ij : ℝ) / (n : ℝ)) ^ (-((α - 1) / 2)) := by
              rw [← Real.rpow_one_add' (by positivity) (by linarith)]
              congr 1; ring
            rw [h1]
            exact Real.rpow_le_one_of_one_le_of_nonpos ((one_le_div hn_pos).mpr (by exact_mod_cast hij_ge))
              (by linarith)
          calc (ij : ℝ) * tail μ (B 0) (ij : ℝ)
              ≤ (ij : ℝ) * (C_pot * ((ij : ℝ) / (n : ℝ)) ^ (-α + (α - 1) / 2) * tail μ (B 0) (n : ℝ)) :=
                mul_le_mul_of_nonneg_left hp_ij (Nat.cast_nonneg _)
            _ = C_pot * (((ij : ℝ) / (n : ℝ)) * ((ij : ℝ) / (n : ℝ)) ^ (-α + (α - 1) / 2)) *
                ((n : ℝ) * tail μ (B 0) (n : ℝ)) := by field_simp [hn_pos.ne']
            _ ≤ C_pot * 1 * ((n : ℝ) * tail μ (B 0) (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrat_le hC_pot_pos.le)
                  (mul_nonneg hn_pos.le hFn_pos.le)
            _ = C_pot * ((n : ℝ) * tail μ (B 0) (n : ℝ)) := by ring
        calc C_gap * H (tail μ (B 0)) (ij : ℝ)
            ≤ C_gap * (C_pot * H (tail μ (B 0)) (n : ℝ)) := mul_le_mul_of_nonneg_left hHij hC_gap_pos.le
          _ = C_gap * C_pot * H (tail μ (B 0)) (n : ℝ) := by ring
      calc ∑ j : Fin m, μ {ω | (1 + ε / 2) * (fullAge hm n v j : ℝ) <
              ∑ u ∈ Finset.Ico (-(fullAge hm n v j : ℤ)) 0, A u ω}
          ≤ ∑ _j : Fin m, ENNReal.ofReal (C_gap * C_pot * H (tail μ (B 0)) (n : ℝ)) :=
            Finset.sum_le_sum fun j _ => hterm_gap j
        _ = (m : ℝ≥0∞) * ENNReal.ofReal (C_gap * C_pot * H (tail μ (B 0)) (n : ℝ)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ = ENNReal.ofReal ((m : ℝ) * C_gap * C_pot * H (tail μ (B 0)) (n : ℝ)) := by
            rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg m)]; ring_nf
    -- Independence of E_pres with each single extra coarse mark l > n, l ∉ fullAge
    have hpres_ext : μ (E_pres ∩ E_ext) ≤ μ E_pres * ENNReal.ofReal (C_ext * H (tail μ (B 0)) (n : ℝ)) := by
      have hinter : E_pres ∩ E_ext = ⋃ l : {l : ℕ // n < l ∧ ∀ j : Fin m, l ≠ fullAge hm n v j},
          (E_pres ∩ {ω | δ * (x + (l.1 : ℝ)) < B (-(l.1 : ℤ)) ω}) := Set.inter_iUnion _ _
      rw [hinter]
      refine (measure_iUnion_le _).trans ?_
      have hterm_ext : ∀ l : {l : ℕ // n < l ∧ ∀ j : Fin m, l ≠ fullAge hm n v j},
          μ (E_pres ∩ {ω | δ * (x + (l.1 : ℝ)) < B (-(l.1 : ℤ)) ω}) =
            μ E_pres * ENNReal.ofReal (tail μ (B 0) (δ * (x + (l.1 : ℝ)))) := fun l => by
        let S_l : Finset (ℤ ⊕ ℤ) := {Sum.inr (-(l.1 : ℤ))}
        have hdisj : Disjoint S_pres S_l := by
          rw [Finset.disjoint_singleton_right]
          intro hmem
          rcases Finset.mem_image.mp hmem with ⟨j, _, heq⟩
          have h1 := Sum.inr.inj heq
          exact l.2.2 j (by omega)
        have hind := hQ.independent.indepFun_finset S_pres S_l hdisj hmeas_all
        let U₁ : Set (S_pres → ℝ) := ⋂ j : Fin m,
          {f | a * (fullAge hm n v j : ℝ) <
            f ⟨Sum.inr (-(fullAge hm n v j : ℤ)), Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩}
        let U₂ : Set (S_l → ℝ) := {f | δ * (x + (l.1 : ℝ)) <
          f ⟨Sum.inr (-(l.1 : ℤ)), Finset.mem_singleton_self _⟩}
        have hmul := hind.measure_inter_preimage_eq_mul U₁ U₂
          (MeasurableSet.iInter fun j => measurableSet_lt measurable_const (measurable_pi_apply _))
          (measurableSet_lt measurable_const (measurable_pi_apply _))
        have h1 : (fun ω (i : S_pres) => Sum.elim A B i.1 ω) ⁻¹' U₁ = E_pres := by
          ext ω; simp [U₁, E_pres]
        have h2 : (fun ω (i : S_l) => Sum.elim A B i.1 ω) ⁻¹' U₂ =
            {ω | δ * (x + (l.1 : ℝ)) < B (-(l.1 : ℤ)) ω} := by
          ext ω; simp [U₂]
        rw [h1, h2] at hmul
        rw [hmul]
        congr 1
        rw [tail, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact (hQ.identDistribB _).measure_mem_eq measurableSet_Ioi
      simp_rw [hterm_ext, ENNReal.tsum_mul_left]
      refine mul_le_mul_right ?_ _
      -- Bound ∑'_{l > n, l ∉ fullAge} ofReal (F(δ(x + l))) ≤ ∑'_{d : ℕ} ofReal (F(δ(n + (d + 1)))) ≤ ofReal (C_ext * H(n))
      let emb : {l : ℕ // n < l ∧ ∀ j : Fin m, l ≠ fullAge hm n v j} → ℕ := fun l => l.1 - (n + 1)
      have hemb_inj : Function.Injective emb := fun l₁ l₂ h => by
        refine Subtype.ext ?_
        have h1 := l₁.2.1; have h2 := l₂.2.1; dsimp only [emb] at h; omega
      have hts_le : (∑' l : {l : ℕ // n < l ∧ ∀ j : Fin m, l ≠ fullAge hm n v j},
          ENNReal.ofReal (tail μ (B 0) (δ * (x + (l.1 : ℝ))))) ≤
          ∑' d : ℕ, ENNReal.ofReal (tail μ (B 0) (δ * ((n : ℝ) + ((d + 1 : ℕ) : ℝ)))) := by
        calc (∑' l : {l : ℕ // n < l ∧ ∀ j : Fin m, l ≠ fullAge hm n v j},
                ENNReal.ofReal (tail μ (B 0) (δ * (x + (l.1 : ℝ)))))
            ≤ ∑' l : {l : ℕ // n < l ∧ ∀ j : Fin m, l ≠ fullAge hm n v j},
                ENNReal.ofReal (tail μ (B 0) (δ * ((n : ℝ) + ((emb l + 1 : ℕ) : ℝ)))) := by
              refine ENNReal.tsum_le_tsum fun l => ENNReal.ofReal_le_ofReal (hanti ?_)
              have h1 := l.2.1
              have heq : (n : ℝ) + ((emb l + 1 : ℕ) : ℝ) = (l.1 : ℝ) := by
                dsimp only [emb]; exact_mod_cast (by omega : n + (l.1 - (n + 1) + 1) = l.1)
              rw [heq]; nlinarith
          _ ≤ ∑' d : ℕ, ENNReal.ofReal (tail μ (B 0) (δ * ((n : ℝ) + ((d + 1 : ℕ) : ℝ)))) :=
              ENNReal.tsum_comp_le_tsum_of_injective hemb_inj _
      exact hts_le.trans hprops.1.1.1.2
    -- Combine inclusion + union bound in ENNReal, then convert to ℝ!
    have hcov_meas : μ (E_pres ∩ E_crit) ≤
        μ (GoodTuple n v) + μ (E_pres ∩ E_gap) + μ (E_pres ∩ E_ext) := by
      calc μ (E_pres ∩ E_crit)
          ≤ μ (GoodTuple n v ∪ (E_pres ∩ E_gap) ∪ (E_pres ∩ E_ext) ∪ E_nn) := measure_mono hcov
        _ ≤ μ (GoodTuple n v ∪ (E_pres ∩ E_gap) ∪ (E_pres ∩ E_ext)) + μ E_nn := measure_union_le _ _
        _ = μ (GoodTuple n v ∪ (E_pres ∩ E_gap) ∪ (E_pres ∩ E_ext)) := by rw [hnull, add_zero]
        _ ≤ μ (GoodTuple n v ∪ (E_pres ∩ E_gap)) + μ (E_pres ∩ E_ext) := measure_union_le _ _
        _ ≤ μ (GoodTuple n v) + μ (E_pres ∩ E_gap) + μ (E_pres ∩ E_ext) := by
            gcongr; exact measure_union_le _ _
    have hEpres_real : μ.real E_pres = ∏ j : Fin m, tail μ (B 0) (a * (fullAge hm n v j : ℝ)) := by
      rw [measureReal_def, hpres_eq]
      rw [← ENNReal.ofReal_prod_of_nonneg (fun j _ => hF_nn _),
        ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ => hF_nn _)]
    have hEcrit_real : μ.real E_crit = critProb μ k n A B 1 x := by
      have := critProb_eq_fromEmpty hQ k n 1 x
      simpa only [one_mul] using this
    have hcomb_enn : μ E_pres * μ E_crit ≤
        μ (GoodTuple n v) +
        μ E_pres * ENNReal.ofReal (((m : ℝ) * C_gap * C_pot) * H (tail μ (B 0)) (n : ℝ)) +
        μ E_pres * ENNReal.ofReal (C_ext * H (tail μ (B 0)) (n : ℝ)) := by
      rw [← hpres_crit]
      exact hcov_meas.trans (add_le_add (add_le_add le_rfl hpres_gap) hpres_ext)
    have hto := ENNReal.toReal_mono
      (ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,
        ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top⟩,
        ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top⟩) hcomb_enn
    rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _,
        ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top⟩)
        (ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top),
      ENNReal.toReal_add (measure_ne_top μ _)
        (ENNReal.mul_ne_top (measure_ne_top μ _) ENNReal.ofReal_ne_top),
      ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by unfold H; positivity [hF_nn (n : ℝ)]),
      ENNReal.toReal_ofReal (by unfold H; positivity [hF_nn (n : ℝ)])] at hto
    simp only [← measureReal_def] at hto
    rw [hEpres_real, hEcrit_real] at hto
    dsimp only [C_bad]
    linarith
  -- 5. Sum μ (GoodTuple n v) over all disjoint (n, v) with L * x < n
  have hdisj_sum : (∑' p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1,
      μ (GoodTuple p.1.1 p.2)) ≤
      μ ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) := by
    haveI : Countable (Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1) := by
      haveI : ∀ n : {n : ℕ // L * x < (n : ℝ)}, Countable (OrderedAbove (m - 1) n.1) := fun _ =>
        inferInstanceAs (Countable {v : Fin (m - 1) → ℕ // StrictAnti v ∧ ∀ j, _ < v j})
      infer_instance
    rw [← measure_iUnion hdisj_tuple (fun p => hmeas_tuple p.1.1 p.2)]
    exact measure_mono (Set.iUnion_subset fun p => hsub_target p.1.1 p.1.2 p.2)
  -- Convert ENNReal tsum to ℝ tsum of μ.real (GoodTuple n v)
  have hsum_gt_real : Summable (fun p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1 =>
      μ.real (GoodTuple p.1.1 p.2)) := by
    have hlt_top : (∑' p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1,
        μ (GoodTuple p.1.1 p.2)) < ∞ := lt_of_le_of_lt hdisj_sum (measure_lt_top μ _)
    exact ENNReal.summable_toReal hlt_top.ne
  have hsum_gt_le : (∑' p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1,
      μ.real (GoodTuple p.1.1 p.2)) ≤
      μ.real ({ω | ENNReal.ofReal x < wait s A B ω} ∩ {ω | mthOldestCoarseGt δ x L hm B ω}) := by
    rw [measureReal_def]
    have hlt_top : (∑' p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1,
        μ (GoodTuple p.1.1 p.2)) < ∞ := lt_of_le_of_lt hdisj_sum (measure_lt_top μ _)
    have heq : (∑' p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1,
        μ.real (GoodTuple p.1.1 p.2)) =
        (∑' p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1,
          μ (GoodTuple p.1.1 p.2)).toReal :=
      (ENNReal.tsum_toReal_eq (fun _ => measure_ne_top μ _)).symm
    rw [heq]
    exact ENNReal.toReal_mono (measure_ne_top μ _) hdisj_sum
  -- For each n > L * x, sum hterm_lb over v : OrderedAbove (m - 1) n
  have hsum_F : Summable (fun i : ℕ => tail μ (B 0) (a * (i : ℝ))) := by
    obtain ⟨C, _, hev⟩ := riemann_tail_sum_O_H hα ha_pos hanti hF_nn hF
    obtain ⟨y₀, hy₀⟩ := eventually_atTop.mp hev
    set M : ℕ := ⌈max y₀ 1⌉₊
    have hlt : (∑' d : ℕ, ENNReal.ofReal (tail μ (B 0) (a * ((M : ℝ) + ((d + 1 : ℕ) : ℝ))))) < ∞ :=
      lt_of_le_of_lt (hy₀ (M : ℝ) (le_trans (le_max_left _ _) (Nat.le_ceil _))) ENNReal.ofReal_lt_top
    have hs : Summable (fun d : ℕ => tail μ (B 0) (a * ((M + 1 + d : ℕ) : ℝ))) := by
      have h1 := ENNReal.summable_toReal hlt.ne
      refine h1.congr fun d => ?_
      rw [ENNReal.toReal_ofReal (hF_nn _)]
      congr 2; push_cast; ring
    exact (summable_nat_add_iff (M + 1)).mp (hs.congr fun d => by congr 2; push_cast; ring)
  have hprod_eq : ∀ (n : ℕ) (v : OrderedAbove (m - 1) n),
      (∏ j : Fin m, tail μ (B 0) (a * (fullAge hm n v j : ℝ))) =
        tail μ (B 0) (a * (n : ℝ)) * ∏ j : Fin (m - 1), tail μ (B 0) (a * (v.1 j : ℝ)) := fun n v => by
    let e : Fin ((m - 1) + 1) ≃ Fin m := finCongr (Nat.sub_add_cancel hm1)
    have hsplit : (∏ j : Fin m, tail μ (B 0) (a * (fullAge hm n v j : ℝ))) =
        (∏ j : Fin (m - 1), tail μ (B 0) (a * (fullAge hm n v (e j.castSucc) : ℝ))) *
          tail μ (B 0) (a * (fullAge hm n v (e (Fin.last (m - 1))) : ℝ)) := by
      rw [← Fintype.prod_equiv e (fun j => tail μ (B 0) (a * (fullAge hm n v (e j) : ℝ)))
        (fun j => tail μ (B 0) (a * (fullAge hm n v j : ℝ))) (fun _ => rfl)]
      exact Fin.prod_univ_castSucc _
    have hlast : e (Fin.last (m - 1)) = ⟨m - 1, Nat.sub_lt hm zero_lt_one⟩ := Fin.ext rfl
    rw [hsplit, hlast, fullAge_last, mul_comm]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    have hcast : e j.castSucc = ⟨j.1, by omega⟩ := Fin.ext rfl
    rw [hcast]
    simp [fullAge, j.2]
  have hn_fiber_lb : ∀ n : {n : ℕ // L * x < (n : ℝ)},
      (bm m (α - 1) * a ^ (-(m : ℝ) * α) - θ) *
        ((H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B 1 x) -
      (W_top * C_bad) * (H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) ≤
      ∑' v : OrderedAbove (m - 1) n.1, μ.real (GoodTuple n.1 v) := by
    intro n
    have hn_ge : N_min ≤ n.1 := by
      have : (N_min : ℝ) < (n.1 : ℝ) := lt_of_le_of_lt hLx_ge n.2
      exact_mod_cast this.le
    have hprops := hN_min n.1 hn_ge
    have hn1 : 1 ≤ n.1 := le_trans (le_max_left _ _) hprops.2
    have hn_pos : (0 : ℝ) < (n.1 : ℝ) := by exact_mod_cast hn1
    have hFn_pos : 0 < tail μ (B 0) (n.1 : ℝ) := hprops.1.2
    have hHn_pos : 0 < H (tail μ (B 0)) (n.1 : ℝ) := mul_pos hn_pos hFn_pos
    have hW_summ : Summable (fun v : OrderedAbove (m - 1) n.1 =>
        ∏ j : Fin (m - 1), tail μ (B 0) (a * (v.1 j : ℝ))) :=
      (orderedAbove_prod_bounds (r := m - 1) (n := n.1) (f := fun i => tail μ (B 0) (a * (i : ℝ)))
        (fun _ => hF_nn _) (fun _ _ h => hanti (mul_le_mul_of_nonneg_left (by exact_mod_cast h) ha_pos.le))
        hsum_F).1
    have hfiber_summ : Summable (fun v : OrderedAbove (m - 1) n.1 => μ.real (GoodTuple n.1 v)) :=
      summable_sigma_fiber hsum_gt_real n
    have hmul_summ : Summable (fun v : OrderedAbove (m - 1) n.1 =>
        (∏ j : Fin m, tail μ (B 0) (a * (fullAge hm n.1 v j : ℝ))) *
          (critProb μ k n.1 A B 1 x - C_bad * H (tail μ (B 0)) (n.1 : ℝ))) := by
      simp_rw [hprod_eq]
      exact (hW_summ.mul_left _).mul_right _
    have hsum_v := Summable.tsum_le_tsum (fun v => hterm_lb n.1 n.2 v) hmul_summ hfiber_summ
    simp_rw [hprod_eq] at hsum_v
    rw [tsum_mul_right, tsum_mul_left] at hsum_v
    set W_n : ℝ := tail μ (B 0) (a * (n.1 : ℝ)) *
      ∑' v : OrderedAbove (m - 1) n.1, ∏ j : Fin (m - 1), tail μ (B 0) (a * (v.1 j : ℝ))
    have hW_lo : (bm m (α - 1) * a ^ (-(m : ℝ) * α) - θ) * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) ≤ W_n :=
      ((lt_div_iff₀ (div_pos (pow_pos hHn_pos m) hn_pos)).mp hprops.1.1.2.1).le
    have hW_hi : W_n ≤ W_top * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) :=
      ((div_lt_iff₀ (div_pos (pow_pos hHn_pos m) hn_pos)).mp hprops.1.1.2.2).le
    have hcrit_nn : 0 ≤ critProb μ k n.1 A B 1 x := measureReal_nonneg
    have hpow_succ : (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * H (tail μ (B 0)) (n.1 : ℝ) =
        H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ) := by
      rw [pow_succ]; ring
    have h1 : (bm m (α - 1) * a ^ (-(m : ℝ) * α) - θ) *
          ((H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B 1 x) ≤
        W_n * critProb μ k n.1 A B 1 x := by
      have := mul_le_mul_of_nonneg_right hW_lo hcrit_nn
      linarith
    have h2 : W_n * (C_bad * H (tail μ (B 0)) (n.1 : ℝ)) ≤
        (W_top * C_bad) * (H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) := by
      calc W_n * (C_bad * H (tail μ (B 0)) (n.1 : ℝ))
          ≤ (W_top * (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ))) * (C_bad * H (tail μ (B 0)) (n.1 : ℝ)) :=
            mul_le_mul_of_nonneg_right hW_hi (mul_nonneg (by positivity) hHn_pos.le)
        _ = (W_top * C_bad) * ((H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * H (tail μ (B 0)) (n.1 : ℝ)) := by ring
        _ = (W_top * C_bad) * (H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) := by rw [hpow_succ]
    change W_n * (critProb μ k n.1 A B 1 x - C_bad * H (tail μ (B 0)) (n.1 : ℝ)) ≤ _ at hsum_v
    linarith
  -- 6. Sum hn_fiber_lb over n : {n : ℕ // L * x < n}
  have hsum_sigma_eq : (∑' p : Σ n : {n : ℕ // L * x < (n : ℝ)}, OrderedAbove (m - 1) n.1,
      μ.real (GoodTuple p.1.1 p.2)) =
      ∑' n : {n : ℕ // L * x < (n : ℝ)}, ∑' v : OrderedAbove (m - 1) n.1, μ.real (GoodTuple n.1 v) :=
    hsum_gt_real.tsum_sigma' fun n => summable_sigma_fiber hsum_gt_real n
  have hsum_sub_S : Summable (fun n : {n : ℕ // L * x < (n : ℝ)} =>
      (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B 1 x) := by
    have hbase : Summable (fun n : {n : ℕ // L * x < (n : ℝ)} =>
        H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) := by
      refine (hsum0_x.1.comp_injective Subtype.val_injective).congr fun n => ?_
      simp [n.2]
    refine Summable.of_nonneg_of_le
      (fun n => mul_nonneg (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _))
        measureReal_nonneg)
      (fun n => by
        have hle1 : critProb μ k n.1 A B 1 x ≤ 1 := by
          unfold critProb; rw [measureReal_def]
          exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
        calc (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B 1 x
            ≤ (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hle1 (div_nonneg (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (hF_nn _)) _) (Nat.cast_nonneg _))
          _ = H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ) := mul_one _)
      hbase
  have hsum_sub_H1 : Summable (fun n : {n : ℕ // L * x < (n : ℝ)} =>
      H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) := by
    refine (hsum1_x.1.comp_injective Subtype.val_injective).congr fun n => ?_
    simp [n.2]
  have hsum_sub_gt : Summable (fun n : {n : ℕ // L * x < (n : ℝ)} =>
      ∑' v : OrderedAbove (m - 1) n.1, μ.real (GoodTuple n.1 v)) :=
    hsum_gt_real.sigma
  have hsum_n := Summable.tsum_le_tsum hn_fiber_lb
    ((hsum_sub_S.mul_left _).sub (hsum_sub_H1.mul_left _)) hsum_sub_gt
  rw [Summable.tsum_sub (hsum_sub_S.mul_left _) (hsum_sub_H1.mul_left _),
    tsum_mul_left, tsum_mul_left, ← hsum_sigma_eq] at hsum_n
  -- Identify subtype tsums with full-ℕ conditional tsums
  have hS_eq : (∑' n : {n : ℕ // L * x < (n : ℝ)},
      (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B 1 x) =
      Slong μ k m A B L 1 x := by
    unfold Slong Sband
    change (∑' n : ↑{n : ℕ | L * x < (n : ℝ)},
      (H (tail μ (B 0)) (n.1 : ℝ) ^ m / (n.1 : ℝ)) * critProb μ k n.1 A B 1 x) = _
    rw [tsum_subtype {n : ℕ | L * x < (n : ℝ)}
      (fun n => (H (tail μ (B 0)) (n : ℝ) ^ m / (n : ℝ)) * critProb μ k n A B 1 x)]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  have hH1_eq : (∑' n : {n : ℕ // L * x < (n : ℝ)},
      H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) =
      ∑' n : ℕ, if L * x < (n : ℝ) then H (tail μ (B 0)) (n : ℝ) ^ (m + 1) / (n : ℝ) else 0 := by
    change (∑' n : ↑{n : ℕ | L * x < (n : ℝ)}, H (tail μ (B 0)) (n.1 : ℝ) ^ (m + 1) / (n.1 : ℝ)) = _
    rw [tsum_subtype {n : ℕ | L * x < (n : ℝ)} (fun n => H (tail μ (B 0)) (n : ℝ) ^ (m + 1) / (n : ℝ))]
    simp only [Set.indicator_apply, Set.mem_setOf_eq]
  rw [hS_eq, hH1_eq] at hsum_n
  have herr_le : (W_top * C_bad) *
      (∑' n : ℕ, if L * x < (n : ℝ) then H (tail μ (B 0)) (n : ℝ) ^ (m + 1) / (n : ℝ) else 0) ≤
      C_err * H (tail μ (B 0)) (L * x) ^ (m + 1) := by
    dsimp only [C_err]
    calc (W_top * C_bad) *
            (∑' n : ℕ, if L * x < (n : ℝ) then H (tail μ (B 0)) (n : ℝ) ^ (m + 1) / (n : ℝ) else 0)
        ≤ (W_top * C_bad) * (C_sum1 * H (tail μ (B 0)) (L * x) ^ (m + 1)) :=
          mul_le_mul_of_nonneg_left hsum1_x.2 (by positivity)
      _ = W_top * C_bad * C_sum1 * H (tail μ (B 0)) (L * x) ^ (m + 1) := by ring
  linarith [hsum_gt_le]

end LongAgesLowerBound

end

end FossHalfLoad

#print axioms FossHalfLoad.det_long_lower_comparison
#print axioms FossHalfLoad.long_ages_lower
