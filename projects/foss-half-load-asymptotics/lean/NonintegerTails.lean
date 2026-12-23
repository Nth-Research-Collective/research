import PrescribedMarksInt
import CoarseMarks
import Challenge

/-!
# Noninteger-Load Exact Tail Asymptotics (`paper/bounded.tex`, Section 3)

Proves the Bonferroni exact-marks sandwich and closes the complete noninteger-load
conjunct `Challenge.nonintegerTails` of `Challenge.frozen`.
-/

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal Topology BigOperators

noncomputable section

section BonferroniMarks

/-- Existence of at least `j` ordered positive ages marked at threshold `δ' * (x + l)`. -/
def hasAtLeastMarks (j : ℕ) (δ' x : ℝ) {Ω : Type*} (B : ℤ → Ω → ℝ) (ω : Ω) : Prop :=
  ∃ n : OrderedAges j, ∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω

/-- Exact-mark event: the jobs at `n : OrderedAges j` are marked at threshold `δ'`,
    and NO other positive age `l ≥ 1` is marked at threshold `δ'`. -/
def exactMarks (j : ℕ) (δ' x : ℝ) {Ω : Type*} (B : ℤ → Ω → ℝ) (n : OrderedAges j) (ω : Ω) : Prop :=
  (∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω) ∧
  (∀ l : ℕ, 1 ≤ l → (∀ i : Fin j, l ≠ n.1 i) → B (-(l : ℤ)) ω ≤ δ' * (x + (l : ℝ)))

lemma measurableSet_exactMarks {Ω : Type*} [MeasurableSpace Ω] {B : ℤ → Ω → ℝ}
    (hB : ∀ i : ℤ, Measurable (B i)) (j : ℕ) (δ' x : ℝ) (n : OrderedAges j) :
    MeasurableSet {ω | exactMarks j δ' x B n ω} := by
  have heq : {ω | exactMarks j δ' x B n ω} =
      (⋂ i : Fin j, {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) ∩
      (⋂ l : ℕ, ⋂ (_ : 1 ≤ l), ⋂ (_ : ∀ i : Fin j, l ≠ n.1 i),
        {ω | B (-(l : ℤ)) ω ≤ δ' * (x + (l : ℝ))}) := by
    ext ω; simp [exactMarks]
  rw [heq]
  exact (MeasurableSet.iInter fun i => measurableSet_lt measurable_const (hB _)).inter
    (MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
      measurableSet_le (hB _) measurable_const)

/-- Exact-mark events for distinct ordered age tuples are pairwise disjoint. -/
lemma exactMarks_pairwise_disjoint (j : ℕ) (δ' x : ℝ) {Ω : Type*} (B : ℤ → Ω → ℝ) :
    Pairwise (fun n₁ n₂ : OrderedAges j =>
      Disjoint {ω | exactMarks j δ' x B n₁ ω} {ω | exactMarks j δ' x B n₂ ω}) := by
  intro n₁ n₂ hne
  rw [Set.disjoint_left]
  intro ω h1 h2
  apply hne
  -- Every age in n₁ must appear in n₂, and symmetrically
  have h12 : ∀ i : Fin j, ∃ k : Fin j, n₁.1 i = n₂.1 k := by
    intro i
    by_contra hno; push Not at hno
    exact not_lt_of_ge (h2.2 (n₁.1 i) (n₁.2.2 i) hno) (h1.1 i)
  have h21 : ∀ k : Fin j, ∃ i : Fin j, n₂.1 k = n₁.1 i := by
    intro k
    by_contra hno; push Not at hno
    exact not_lt_of_ge (h1.2 (n₂.1 k) (n₂.2.2 k) hno) (h2.1 k)
  -- Strong induction on index r < j proves n₁ r = n₂ r
  have hcoord : ∀ r : ℕ, ∀ hr : r < j, n₁.1 ⟨r, hr⟩ = n₂.1 ⟨r, hr⟩ := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro hr
      obtain ⟨k, hk⟩ := h12 ⟨r, hr⟩
      have hkr : r ≤ k.1 := by
        by_contra hlt
        have hlt' : k.1 < r := not_le.mp hlt
        have heq := ih k.1 hlt' k.2
        have hsame : n₁.1 ⟨r, hr⟩ = n₁.1 ⟨k.1, k.2⟩ := hk.trans heq.symm
        have hlt_fin : (⟨k.1, k.2⟩ : Fin j) < ⟨r, hr⟩ := hlt'
        exact absurd hsame (ne_of_lt (n₁.2.1 hlt_fin))
      have hle1 : n₁.1 ⟨r, hr⟩ ≤ n₂.1 ⟨r, hr⟩ := by
        rw [hk]; exact n₂.2.1.antitone (show (⟨r, hr⟩ : Fin j) ≤ k from hkr)
      obtain ⟨i, hi⟩ := h21 ⟨r, hr⟩
      have hir : r ≤ i.1 := by
        by_contra hlt
        have hlt' : i.1 < r := not_le.mp hlt
        have heq := ih i.1 hlt' i.2
        have hsame : n₂.1 ⟨r, hr⟩ = n₂.1 ⟨i.1, i.2⟩ := hi.trans heq
        have hlt_fin : (⟨i.1, i.2⟩ : Fin j) < ⟨r, hr⟩ := hlt'
        exact absurd hsame (ne_of_lt (n₂.2.1 hlt_fin))
      have hle2 : n₂.1 ⟨r, hr⟩ ≤ n₁.1 ⟨r, hr⟩ := by
        rw [hi]; exact n₁.2.1.antitone (show (⟨r, hr⟩ : Fin j) ≤ i from hir)
      exact le_antisymm hle1 hle2
  exact Subtype.ext (funext fun i => hcoord i.1 i.2)

/-- Having no `j` ordered positive marks implies every prefix `[1, N]` has at most `j - 1` marks. -/
lemma not_hasAtLeastMarks_implies_card_le {j : ℕ} (hj : 0 < j) (δ' x : ℝ)
    {Ω : Type*} (B : ℤ → Ω → ℝ) {ω : Ω}
    (hno : ¬ hasAtLeastMarks j δ' x B ω) (N : ℕ) :
    ((Finset.Icc 1 N).filter (fun l : ℕ => δ' * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card ≤ j - 1 := by
  by_contra hgt
  set S := (Finset.Icc 1 N).filter (fun l : ℕ => δ' * (x + (l : ℝ)) < B (-(l : ℤ)) ω)
  have hge : j ≤ S.card := by change ¬ S.card ≤ j - 1 at hgt; omega
  set L : List ℕ := S.sort (· ≥ ·)
  have hL_len : L.length = S.card := Finset.length_sort (· ≥ ·)
  have hL_sorted : L.Pairwise (· ≥ ·) := Finset.pairwise_sort S (· ≥ ·)
  have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≥ ·)
  have hL_strict : L.Pairwise (· > ·) :=
    (hL_sorted.and hL_nodup).imp fun ⟨hge', hne⟩ => lt_of_le_of_ne hge' (Ne.symm hne)
  let n : Fin j → ℕ := fun i => L[i.1]'(by omega)
  have hn_anti : StrictAnti n := by
    intro i₁ i₂ hlt
    exact (List.pairwise_iff_getElem.mp hL_strict) i₁.1 i₂.1 (by omega) (by omega) hlt
  have hn_mem : ∀ i : Fin j, n i ∈ S := fun i =>
    (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem (l := L) (n := i.1) (by omega))
  have hn_pos : ∀ i : Fin j, 1 ≤ n i := fun i =>
    (Finset.mem_Icc.mp (Finset.mem_filter.mp (hn_mem i)).1).1
  have hn_mark : ∀ i : Fin j, δ' * (x + (n i : ℝ)) < B (-(n i : ℤ)) ω := fun i =>
    (Finset.mem_filter.mp (hn_mem i)).2
  exact hno ⟨⟨n, hn_anti, hn_pos⟩, hn_mark⟩

/-- Product probability for `j + 1` distinct negative indices `(n 0, ..., n (j-1), l)`. -/
private lemma prob_marks_and_extra {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ} (h : QueueInput μ A B ρ)
    {j : ℕ} (n : OrderedAges j) {l : ℕ} (hl : ∀ i : Fin j, l ≠ n.1 i) (δ' x : ℝ) :
    μ {ω | (∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω) ∧
      δ' * (x + (l : ℝ)) < B (-(l : ℤ)) ω} =
    (∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) *
      ENNReal.ofReal (tail μ (B 0) (δ' * (x + (l : ℝ)))) := by
  let idx : Fin (j + 1) → ℤ ⊕ ℤ := Fin.cases (Sum.inr (-(l : ℤ))) (fun i => Sum.inr (-(n.1 i : ℤ)))
  have hidx_inj : Function.Injective idx := by
    intro a b
    refine Fin.cases ?_ (fun i => ?_) a <;> refine Fin.cases ?_ (fun k => ?_) b <;> intro hab
    · rfl
    · simp only [idx, Fin.cases_zero, Fin.cases_succ, Sum.inr.injEq, neg_inj, Nat.cast_inj] at hab
      exact absurd hab (hl k)
    · simp only [idx, Fin.cases_zero, Fin.cases_succ, Sum.inr.injEq, neg_inj, Nat.cast_inj] at hab
      exact absurd hab.symm (hl i)
    · simp only [idx, Fin.cases_succ, Sum.inr.injEq, neg_inj, Nat.cast_inj] at hab
      exact congrArg Fin.succ (n.2.1.injective hab)
  have hind := h.independent.precomp hidx_inj
  let sets : Fin (j + 1) → Set Ω := Fin.cases
    {ω | δ' * (x + (l : ℝ)) < B (-(l : ℤ)) ω}
    (fun i => {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω})
  have hset_eq : {ω | (∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω) ∧
      δ' * (x + (l : ℝ)) < B (-(l : ℤ)) ω} = ⋂ r : Fin (j + 1), sets r := by
    ext ω
    simp only [Set.mem_setOf_eq, Set.mem_iInter, Fin.forall_fin_succ, sets, Fin.cases_zero, Fin.cases_succ]
    tauto
  have hsets_meas : ∀ r : Fin (j + 1),
      MeasurableSet[MeasurableSpace.comap (fun ω => Sum.elim A B (idx r) ω) inferInstance] (sets r) := by
    intro r
    refine Fin.cases ?_ (fun i => ?_) r
    · exact ⟨Set.Ioi (δ' * (x + (l : ℝ))), measurableSet_Ioi, rfl⟩
    · exact ⟨Set.Ioi (δ' * (x + (n.1 i : ℝ))), measurableSet_Ioi, rfl⟩
  rw [hset_eq]
  have hind_prod := iIndepFun.meas_iInter hind hsets_meas
  rw [hind_prod, Fin.prod_univ_succ, mul_comm]
  have htail_eq : ∀ (m : ℕ), μ {ω | δ' * (x + (m : ℝ)) < B (-(m : ℤ)) ω} =
      ENNReal.ofReal (tail μ (B 0) (δ' * (x + (m : ℝ)))) := fun m => by
    have hsame := (h.identDistribB (-(m : ℤ))).measure_mem_eq (s := Set.Ioi (δ' * (x + (m : ℝ)))) measurableSet_Ioi
    change μ (B (-(m : ℤ)) ⁻¹' Set.Ioi _) = _
    rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
  congr 1
  · refine Finset.prod_congr rfl fun i _ => htail_eq (n.1 i)
  · exact htail_eq l

/-- Countable sum over an injective image in `ℝ≥0∞` is bounded by the full sum. -/
lemma ennreal_tsum_comp_le_of_inj {α β : Type*} {f : β → ℝ≥0∞} {g : α → β}
    (hg : Function.Injective g) : (∑' a : α, f (g a)) ≤ ∑' b : β, f b := by
  classical
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← Finset.sum_image (f := f) (g := g) (fun _ _ _ _ h => hg h)]
  exact ENNReal.sum_le_tsum (s.image g)

/-- Bonferroni exact-marks lower bound: for any measurable family `A n ⊆ {∀ i, B(-n i) > δ' (x + n i)}`,
    requiring no extra marks lowers the sum by at most `(∑_{r ≥ 1} F(δ' (x + r))) ^ (j + 1)`. -/
theorem bonferroni_exactMarks_lower {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ} (h : QueueInput μ A B ρ)
    {j : ℕ} (δ' x : ℝ)
    (E : OrderedAges j → Set Ω) (hE_meas : ∀ n, MeasurableSet (E n))
    (hE_sub : ∀ n, E n ⊆ {ω | ∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω})
    (hsum1 : (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ≠ ∞) :
    (∑' n : OrderedAges j, μ.real (E n)) -
      ((∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (j + 1)).toReal ≤
    μ.real (⋃ n : OrderedAges j, E n ∩ {ω | exactMarks j δ' x B n ω}) := by
  have hdisj : Pairwise (fun n₁ n₂ : OrderedAges j =>
      Disjoint (E n₁ ∩ {ω | exactMarks j δ' x B n₁ ω}) (E n₂ ∩ {ω | exactMarks j δ' x B n₂ ω})) :=
    fun n₁ n₂ hne => (exactMarks_pairwise_disjoint j δ' x B hne).mono Set.inter_subset_right Set.inter_subset_right
  haveI : Countable (OrderedAges j) := inferInstanceAs (Countable {n : Fin j → ℕ // StrictAnti n ∧ ∀ i, 1 ≤ n i})
  have hunion_eq : μ (⋃ n : OrderedAges j, E n ∩ {ω | exactMarks j δ' x B n ω}) =
      ∑' n : OrderedAges j, μ (E n ∩ {ω | exactMarks j δ' x B n ω}) :=
    measure_iUnion hdisj fun n => (hE_meas n).inter (measurableSet_exactMarks h.measurableB j δ' x n)
  -- Per-tuple difference bound in ℝ≥0∞
  have hdiff_n : ∀ n : OrderedAges j,
      μ (E n) ≤ μ (E n ∩ {ω | exactMarks j δ' x B n ω}) +
        (∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) *
          (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) := by
    intro n
    have hcov : E n ⊆ (E n ∩ {ω | exactMarks j δ' x B n ω}) ∪
        ⋃ l : {l : ℕ // 1 ≤ l ∧ ∀ i : Fin j, l ≠ n.1 i},
          {ω | (∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω) ∧
            δ' * (x + (l.1 : ℝ)) < B (-(l.1 : ℤ)) ω} := by
      intro ω hω
      by_cases hex : exactMarks j δ' x B n ω
      · exact Or.inl ⟨hω, hex⟩
      · right
        have h1 := hE_sub n hω
        have hnot : ¬ ∀ l : ℕ, 1 ≤ l → (∀ i : Fin j, l ≠ n.1 i) → B (-(l : ℤ)) ω ≤ δ' * (x + (l : ℝ)) :=
          fun hall => hex ⟨h1, hall⟩
        push Not at hnot
        rcases hnot with ⟨l, hl1, hlne, hlt⟩
        exact Set.mem_iUnion.mpr ⟨⟨l, hl1, hlne⟩, h1, hlt⟩
    calc
      μ (E n) ≤ μ (E n ∩ {ω | exactMarks j δ' x B n ω}) +
          ∑' l : {l : ℕ // 1 ≤ l ∧ ∀ i : Fin j, l ≠ n.1 i},
            μ {ω | (∀ i : Fin j, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω) ∧
              δ' * (x + (l.1 : ℝ)) < B (-(l.1 : ℤ)) ω} :=
        (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _)))
      _ = μ (E n ∩ {ω | exactMarks j δ' x B n ω}) +
          ∑' l : {l : ℕ // 1 ≤ l ∧ ∀ i : Fin j, l ≠ n.1 i},
            (∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) *
              ENNReal.ofReal (tail μ (B 0) (δ' * (x + (l.1 : ℝ)))) := by
        congr 1; exact tsum_congr fun l => prob_marks_and_extra h n l.2.2 δ' x
      _ = μ (E n ∩ {ω | exactMarks j δ' x B n ω}) +
          (∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) *
            ∑' l : {l : ℕ // 1 ≤ l ∧ ∀ i : Fin j, l ≠ n.1 i},
              ENNReal.ofReal (tail μ (B 0) (δ' * (x + (l.1 : ℝ)))) := by
        rw [ENNReal.tsum_mul_left]
      _ ≤ _ := by
        gcongr
        let f_l : {l : ℕ // 1 ≤ l ∧ ∀ i : Fin j, l ≠ n.1 i} → ℕ := fun l => l.1 - 1
        have hf_l : Function.Injective f_l := fun l₁ l₂ heq =>
          Subtype.ext (by have := l₁.2.1; have := l₂.2.1; dsimp only [f_l] at heq; omega)
        calc
          ∑' l : {l : ℕ // 1 ≤ l ∧ ∀ i : Fin j, l ≠ n.1 i},
              ENNReal.ofReal (tail μ (B 0) (δ' * (x + (l.1 : ℝ))))
              = ∑' l : {l : ℕ // 1 ≤ l ∧ ∀ i : Fin j, l ≠ n.1 i},
                  ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((f_l l + 1 : ℕ) : ℝ)))) := by
                refine tsum_congr fun l => ?_
                have : f_l l + 1 = l.1 := Nat.sub_add_cancel l.2.1
                rw [this]
          _ ≤ ∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ)))) :=
                ennreal_tsum_comp_le_of_inj hf_l
  -- Product sum bound ∑' n : OrderedAges j, ∏ i, F(δ' (x + n i)) ≤ S^j
  have hprod_le : (∑' n : OrderedAges j,
      ∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) ≤
      (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ j := by
    let f_n : OrderedAges j → (Fin j → ℕ) := fun n i => n.1 i - 1
    have hf_n : Function.Injective f_n := fun n₁ n₂ heq => Subtype.ext (funext fun i => by
      have h1 := n₁.2.2 i; have h2 := n₂.2.2 i; have hi := congrFun heq i; dsimp only [f_n] at hi; omega)
    have hprod_eq : ∀ k : ℕ,
        (∑' m : Fin k → ℕ, ∏ i : Fin k, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((m i + 1 : ℕ) : ℝ))))) =
          (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ k := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        let e : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
          { toFun := fun n => (n 0, fun i => n i.succ)
            invFun := fun p => Fin.cons p.1 p.2
            left_inv := fun n => funext fun i => Fin.cases rfl (fun _ => rfl) i
            right_inv := fun p => by ext <;> rfl }
        rw [← e.symm.tsum_eq]
        have hsp : ∀ p : ℕ × (Fin k → ℕ),
            (∏ i : Fin (k + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (((e.symm p) i + 1 : ℕ) : ℝ))))) =
            ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.1 + 1 : ℕ) : ℝ)))) *
              ∏ i : Fin k, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.2 i + 1 : ℕ) : ℝ)))) := fun p => by
          rw [Fin.prod_univ_succ]; rfl
        simp_rw [hsp]
        rw [ENNReal.tsum_prod', pow_succ']
        simp_rw [ENNReal.tsum_mul_left, ih]
        rw [ENNReal.tsum_mul_right]
    calc
      ∑' n : OrderedAges j, ∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))
          = ∑' n : OrderedAges j, ∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((f_n n i + 1 : ℕ) : ℝ)))) := by
            refine tsum_congr fun n => Finset.prod_congr rfl fun i _ => ?_
            have : f_n n i + 1 = n.1 i := Nat.sub_add_cancel (n.2.2 i)
            rw [this]
      _ ≤ ∑' m : Fin j → ℕ, ∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((m i + 1 : ℕ) : ℝ)))) :=
            ennreal_tsum_comp_le_of_inj hf_n
      _ = _ := hprod_eq j
  -- Sum hdiff_n over all n : OrderedAges j!
  have hsum_enn : (∑' n : OrderedAges j, μ (E n)) ≤
      μ (⋃ n : OrderedAges j, E n ∩ {ω | exactMarks j δ' x B n ω}) +
        (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (j + 1) := by
    rw [hunion_eq]
    calc
      ∑' n : OrderedAges j, μ (E n)
          ≤ ∑' n : OrderedAges j, (μ (E n ∩ {ω | exactMarks j δ' x B n ω}) +
              (∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) *
                (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ)))))) :=
            ENNReal.tsum_le_tsum hdiff_n
      _ = (∑' n : OrderedAges j, μ (E n ∩ {ω | exactMarks j δ' x B n ω})) +
            (∑' n : OrderedAges j, ∏ i : Fin j, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) *
              (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) := by
            rw [ENNReal.tsum_add, ENNReal.tsum_mul_right]
      _ ≤ (∑' n : OrderedAges j, μ (E n ∩ {ω | exactMarks j δ' x B n ω})) +
            (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ j *
              (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) := by
            gcongr
      _ = _ := by rw [pow_succ]
  -- Convert ENNReal inequality to ℝ
  have hne_top_rhs : μ (⋃ n : OrderedAges j, E n ∩ {ω | exactMarks j δ' x B n ω}) +
      (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (j + 1) ≠ ∞ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top μ _, ENNReal.pow_ne_top hsum1⟩
  have hne_top_lhs : (∑' n : OrderedAges j, μ (E n)) ≠ ∞ :=
    ne_of_lt (hsum_enn.trans_lt (lt_top_iff_ne_top.mpr hne_top_rhs))
  have htoReal := ENNReal.toReal_mono hne_top_rhs hsum_enn
  rw [ENNReal.toReal_add (measure_ne_top μ _) (ENNReal.pow_ne_top hsum1)] at htoReal
  have htsum_real : (∑' n : OrderedAges j, μ (E n)).toReal = ∑' n : OrderedAges j, μ.real (E n) := by
    have hsum_r : Summable (fun n : OrderedAges j => μ.real (E n)) := ENNReal.summable_toReal hne_top_lhs
    rw [← ENNReal.toReal_ofReal (tsum_nonneg fun _ => measureReal_nonneg),
      ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsum_r]
    congr 1; refine tsum_congr fun n => ?_
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [htsum_real] at htoReal
  change _ ≤ (μ _).toReal
  linarith

/-- Polynomial error `x ^ (-Q)` is `o(H F x ^ m)` whenever `Q > m * α`. -/
lemma poly_div_H_pow_tendsto_zero {α : ℝ} (hα : 1 < α) {F : ℝ → ℝ}
    (hanti : Antitone F) (hF : RegularServiceTail α F)
    (m : ℕ) {Q : ℝ} (hQ : (m : ℝ) * α < Q) :
    Tendsto (fun x : ℝ => x ^ (-Q) / H F x ^ m) atTop (𝓝 0) := by
  set ζ : ℝ := (Q - (m : ℝ) * α) / (2 * ((m : ℝ) + 1))
  have hζ_pos : 0 < ζ := by dsimp only [ζ]; positivity
  obtain ⟨x₀, hx₀, C₁, hC₁, _, _, hpot⟩ :=
    regularServiceTail_potter_ge_one (by linarith) hanti hF hζ_pos
  have hFx₀ : 0 < F x₀ := by
    -- Pick x₁ ≥ max x₀ 1 where F x₁ > 0, then F x₀ ≥ F x₁ > 0 by antitone!
    obtain ⟨x₁, hx₁_ge, hFx₁⟩ := ((eventually_ge_atTop x₀).and (regularServiceTail_pos hF)).exists
    exact hFx₁.trans_le (hanti hx₁_ge)
  set c₀ : ℝ := C₁ * F x₀ * x₀ ^ (α + ζ)
  have hc₀_pos : 0 < c₀ := by positivity
  set γ : ℝ := Q - (m : ℝ) * (α - 1 + ζ)
  have hγ_pos : 0 < γ := by
    dsimp only [γ, ζ]
    have h1 : (m : ℝ) * ((Q - (m : ℝ) * α) / (2 * ((m : ℝ) + 1))) ≤ (Q - (m : ℝ) * α) / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Nat.cast_nonneg (α := ℝ) m]
    nlinarith [Nat.cast_nonneg (α := ℝ) m]
  have hdom : Tendsto (fun x : ℝ => c₀ ^ (-(m : ℤ)) * x ^ (-γ)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hγ_pos).const_mul (c₀ ^ (-(m : ℤ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
    exact div_nonneg (Real.rpow_nonneg hx.le _) (pow_nonneg (mul_pos hx hFx).le m)
  · filter_upwards [eventually_ge_atTop (max x₀ 1), regularServiceTail_pos hF] with x hx hFx
    have hx₀_le : x₀ ≤ x := (le_max_left _ _).trans hx
    have hx_pos : 0 < x := by linarith [(le_max_right x₀ 1).trans hx]
    have hu : 1 ≤ x / x₀ := (one_le_div hx₀).mpr hx₀_le
    have h1 := (hpot x₀ le_rfl (x / x₀) hu).1
    rw [div_mul_cancel₀ x hx₀.ne', le_div_iff₀ hFx₀] at h1
    have hdiv : (x / x₀) ^ (-α - ζ) = x ^ (-α - ζ) * x₀ ^ (α + ζ) := by
      rw [Real.div_rpow hx_pos.le hx₀.le, show -α - ζ = -(α + ζ) by ring,
        Real.rpow_neg hx₀.le, div_inv_eq_mul]
    rw [hdiv] at h1
    have hHx_ge : c₀ * x ^ (1 - α - ζ) ≤ H F x := by
      unfold H
      have hpow : x * x ^ (-α - ζ) = x ^ (1 - α - ζ) := by
        rw [show (1 - α - ζ) = 1 + (-α - ζ) by ring, Real.rpow_add hx_pos, Real.rpow_one]
      calc c₀ * x ^ (1 - α - ζ) = x * (C₁ * (x ^ (-α - ζ) * x₀ ^ (α + ζ)) * F x₀) := by rw [← hpow]; dsimp only [c₀]; ring
        _ ≤ x * F x := mul_le_mul_of_nonneg_left h1 hx_pos.le
    have hHm_ge : c₀ ^ m * x ^ ((m : ℝ) * (1 - α - ζ)) ≤ H F x ^ m := by
      have hp := pow_le_pow_left₀ (by positivity) hHx_ge m
      rw [mul_pow, ← Real.rpow_natCast (x ^ _), ← Real.rpow_mul hx_pos.le] at hp
      rwa [mul_comm (1 - α - ζ) (m : ℝ)] at hp
    have hHm_pos : 0 < H F x ^ m := pow_pos (mul_pos hx_pos hFx) m
    have hlow_pos : 0 < c₀ ^ m * x ^ ((m : ℝ) * (1 - α - ζ)) := by positivity
    calc
      x ^ (-Q) / H F x ^ m
          ≤ x ^ (-Q) / (c₀ ^ m * x ^ ((m : ℝ) * (1 - α - ζ))) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hx_pos.le _) hlow_pos hHm_ge
      _ = c₀ ^ (-(m : ℤ)) * x ^ (-γ) := by
            rw [zpow_neg, zpow_natCast, div_eq_mul_inv, mul_inv,
              ← Real.rpow_neg hx_pos.le, mul_left_comm, ← Real.rpow_add hx_pos]
            congr 2; dsimp only [γ]; ring

end BonferroniMarks

section NonintegerMain

/-- **Complete noninteger-load theorem** (`Challenge.nonintegerTails`):
    For `0 < ρ < s`, `ρ ∉ ℤ`, `1 < α`, and regularly varying `F` with index `-α`,
    `0 < C_m < ∞` and `waitTail μ s A B x ~ C_m * H F x ^ m` where `m = s - ⌊ρ⌋₊`. -/
theorem nonintegerTails_proved {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {s : ℕ} {ρ α : ℝ} {A B : ℤ → Ω → ℝ}
    (hρ : 0 < ρ) (hρs : ρ < (s : ℝ)) (hα : 1 < α)
    (h : QueueInput μ A B ρ) (hF : RegularServiceTail α (tail μ (B 0)))
    (hnonint : ρ ≠ (⌊ρ⌋₊ : ℝ)) :
    nonintegerTails s ρ α (tail μ (B 0)) (waitTail μ s A B) := by
  set m : ℕ := s - ⌊ρ⌋₊
  set r : ℕ := ⌊ρ⌋₊ + 1
  have hr_pos : 0 < r := Nat.succ_pos _
  have hfloor_lt : ⌊ρ⌋₊ < s := (Nat.floor_lt hρ.le).mpr hρs
  have hrs : r ≤ s := hfloor_lt
  have hs_pos : 0 < s := lt_of_lt_of_le hr_pos hrs
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hρr : ρ < (r : ℝ) := by dsimp only [r]; push_cast; exact Nat.lt_floor_add_one ρ
  have hs_sub_r : s - r = m - 1 := by dsimp only [m, r]; omega
  have hsm_lt_ρ : ((s - m : ℕ) : ℝ) < ρ := by
    have hsm : s - m = ⌊ρ⌋₊ := by dsimp only [m]; omega
    rw [hsm]
    exact lt_of_le_of_ne (Nat.floor_le hρ.le) hnonint.symm
  -- Step 1: Apply coarse_marks_exclusion_prob with η = 1 and Q = m * α + 1
  set Q : ℝ := (m : ℝ) * α + 1
  have hQ_pos : 0 < Q := by positivity
  obtain ⟨δ_max, hδ_max, C_env, hC_env, hev_excl⟩ :=
    coarse_marks_exclusion_prob hr_pos hrs hρ hρr hα one_pos hQ_pos h hF
  -- Step 2: For every 0 < δ' ≤ δ_max, waitTail(x) / H(x)^m → paretoMeasure(Target δ').toReal!
  let L_of (δ' : ℝ) : ℝ :=
    (paretoMeasure α m
      ({v : MarkVector m | admissibleMarks v ∧ 1 < fluidDelay s ρ v ∧
        ∀ i : Fin m, δ' * (1 + (v i).1) < (v i).2} ∩ Set.univ)).toReal
  have hlim_for_δ : ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ_max →
      Tendsto (fun x : ℝ => waitTail μ s A B x / H (tail μ (B 0)) x ^ m) atTop (𝓝 (L_of δ')) := by
    intro δ' hδ'_pos hδ'_le
    have hsum_lim := prescribed_marks_sum_limit hs_pos hm_pos hρ hρs hα hδ'_pos h hF
      (G := Set.univ) MeasurableSet.univ (by simp)
    obtain ⟨C_tail, hC_tail, hev_tail⟩ :=
      riemann_tail_sum_O_H hα hδ'_pos (tail_antitone μ (B 0)) (fun _ => tail_nonneg μ (B 0) _) hF
    have hpoly0 : Tendsto (fun x : ℝ => C_env * x ^ (-Q) / H (tail μ (B 0)) x ^ m) atTop (𝓝 0) := by
      have h1 := poly_div_H_pow_tendsto_zero hα (tail_antitone μ (B 0)) hF m (show (m : ℝ) * α < Q by dsimp only [Q]; linarith)
      simpa only [mul_div_assoc, mul_zero] using h1.const_mul C_env
    have hH0 : Tendsto (fun x : ℝ => C_tail ^ (m + 1) * H (tail μ (B 0)) x) atTop (𝓝 0) := by
      simpa using (regularServiceTail_H_tendsto_zero hα (tail_antitone μ (B 0)) hF).const_mul (C_tail ^ (m + 1))
    -- Squeeze waitTail(x) / H(x)^m between (sum_lim - O(H(x))) and (sum_lim + O(x^{-Q}/H(x)^m))!
    have hlo_lim : Tendsto (fun x : ℝ =>
        (∑' n : OrderedAges m,
          μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
            ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) /
          H (tail μ (B 0)) x ^ m - C_tail ^ (m + 1) * H (tail μ (B 0)) x)
        atTop (𝓝 (L_of δ')) := by
      simpa only [L_of, Set.inter_univ, sub_zero] using hsum_lim.sub hH0
    have hhi_lim : Tendsto (fun x : ℝ =>
        (∑' n : OrderedAges m,
          μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
            ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) /
          H (tail μ (B 0)) x ^ m + C_env * x ^ (-Q) / H (tail μ (B 0)) x ^ m)
        atTop (𝓝 (L_of δ')) := by
      simpa only [L_of, Set.inter_univ, add_zero] using hsum_lim.add hpoly0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
    · -- Lower bound via Bonferroni!
      filter_upwards [hev_tail, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x htail hx hFx
      have hHx : 0 < H (tail μ (B 0)) x := mul_pos hx hFx
      have hsum1_ne_top : (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ≠ ∞ :=
        ne_of_lt (htail.trans_lt ENNReal.ofReal_lt_top)
      let E : OrderedAges m → Set Ω := fun n =>
        {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
          ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}
      have hE_meas : ∀ n : OrderedAges m, MeasurableSet (E n) := fun n => by
        refine (measurableSet_lt measurable_const
          (measurable_wait s A B (fun i _ => h.measurableA i) (fun i _ => h.measurableB i))).inter
          (MeasurableSet.univ.inter ?_)
        have hEq : {ω | ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} =
            ⋂ i : Fin m, {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by ext ω; simp
        change MeasurableSet {ω | ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}
        rw [hEq]
        exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (h.measurableB _)
      have hbonf := bonferroni_exactMarks_lower h δ' x E hE_meas (fun n ω hω => hω.2.2) hsum1_ne_top
      have hsub_wait : (⋃ n : OrderedAges m, E n ∩ {ω | exactMarks m δ' x B n ω}) ⊆
          {ω | ENNReal.ofReal x < wait s A B ω} := by
        intro ω hω
        rcases Set.mem_iUnion.mp hω with ⟨n, hn, _⟩
        exact hn.1
      have hwait_ge : μ.real (⋃ n : OrderedAges m, E n ∩ {ω | exactMarks m δ' x B n ω}) ≤ waitTail μ s A B x := by
        unfold waitTail
        rw [measureReal_def]
        exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_wait)
      have herr_le : ((∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 1)).toReal ≤
          C_tail ^ (m + 1) * H (tail μ (B 0)) x ^ (m + 1) := by
        have hpow : (∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 1) ≤
            ENNReal.ofReal ((C_tail * H (tail μ (B 0)) x) ^ (m + 1)) := by
          rw [ENNReal.ofReal_pow (mul_nonneg hC_tail.le hHx.le)]
          exact pow_le_pow_left' htail (m + 1)
        have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top hpow
        rwa [ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg hC_tail.le hHx.le) _), mul_pow] at hto
      have hdiv_err : ((∑' r : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((r + 1 : ℕ) : ℝ))))) ^ (m + 1)).toReal /
          H (tail μ (B 0)) x ^ m ≤ C_tail ^ (m + 1) * H (tail μ (B 0)) x := by
        rw [div_le_iff₀ (pow_pos hHx m)]
        calc _ ≤ C_tail ^ (m + 1) * H (tail μ (B 0)) x ^ (m + 1) := herr_le
          _ = C_tail ^ (m + 1) * H (tail μ (B 0)) x * H (tail μ (B 0)) x ^ m := by rw [pow_succ']; ring
      have hsub_div := div_le_div_of_nonneg_right (hbonf.trans hwait_ge) (pow_pos hHx m).le
      rw [sub_div] at hsub_div
      linarith
    · -- Upper bound via coarse_marks_exclusion_prob + countable subadditivity!
      filter_upwards [hev_excl δ' hδ'_pos hδ'_le, hev_tail, eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF]
        with x hexcl htail hx hFx
      have hHx : 0 < H (tail μ (B 0)) x := mul_pos hx hFx
      have hcov : {ω | ENNReal.ofReal x < wait s A B ω} ⊆
          ({ω | ENNReal.ofReal (1 * x) < wait s A B ω} ∩
            {ω | ∀ N : ℕ, ((Finset.Icc (1 : ℕ) N).filter
              (fun l : ℕ => δ' * (x + (l : ℝ)) < B (-(l : ℤ)) ω)).card ≤ s - r}) ∪
          ⋃ n : OrderedAges m, {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
            ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by
        intro ω hω
        by_cases hhas : hasAtLeastMarks m δ' x B ω
        · rcases hhas with ⟨n, hn⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨n, hω, Set.mem_univ _, hn⟩)
        · left
          refine ⟨by simpa using hω, fun N => ?_⟩
          rw [hs_sub_r]
          exact not_hasAtLeastMarks_implies_card_le hm_pos δ' x B hhas N
      haveI : Countable (OrderedAges m) :=
        inferInstanceAs (Countable {n : Fin m → ℕ // StrictAnti n ∧ ∀ i, 1 ≤ n i})
      have hmeas_le : μ {ω | ENNReal.ofReal x < wait s A B ω} ≤
          ENNReal.ofReal (C_env * x ^ (-Q)) +
          ∑' n : OrderedAges m, μ {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
            ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} :=
        (measure_mono hcov).trans ((measure_union_le _ _).trans (add_le_add hexcl (measure_iUnion_le _)))
      -- Show the tsum in ℝ≥0∞ is finite so we can convert via toReal!
      have htsum_ne_top : (∑' n : OrderedAges m, μ {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
          ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) ≠ ∞ := by
        have h1_lt : (∑' k : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((k + 1 : ℕ) : ℝ))))) < ∞ :=
          htail.trans_lt ENNReal.ofReal_lt_top
        have hdom : ∀ n : OrderedAges m,
            μ {ω | ENNReal.ofReal x < wait s A B ω ∧
              (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
              ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} ≤
            ∏ i : Fin m, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ)))) := fun n => by
          have hsub_m : {ω | ENNReal.ofReal x < wait s A B ω ∧
              (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
              ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} ⊆
              ⋂ i : Fin m, {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := fun ω hω =>
            Set.mem_iInter.mpr hω.2.2
          refine (measure_mono hsub_m).trans_eq ?_
          have hidx_inj : Function.Injective (fun i : Fin m => (Sum.inr (-(n.1 i : ℤ)) : ℤ ⊕ ℤ)) :=
            fun i₁ i₂ heq => n.2.1.injective (by simp at heq; exact heq)
          have hind := h.independent.precomp hidx_inj
          have hpre : (⋂ i : Fin m, {ω | δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}) =
              ⋂ i : Fin m, (fun ω => Sum.elim A B (Sum.inr (-(n.1 i : ℤ))) ω) ⁻¹'
                Set.Ioi (δ' * (x + (n.1 i : ℝ))) := by ext ω; simp
          rw [hpre, iIndepFun.meas_iInter hind (fun i => ⟨Set.Ioi (δ' * (x + (n.1 i : ℝ))), measurableSet_Ioi, rfl⟩)]
          refine Finset.prod_congr rfl fun i _ => ?_
          have hsame := (h.identDistribB (-(n.1 i : ℤ))).measure_mem_eq
            (s := Set.Ioi (δ' * (x + (n.1 i : ℝ)))) measurableSet_Ioi
          change μ (B (-(n.1 i : ℤ)) ⁻¹' Set.Ioi (δ' * (x + (n.1 i : ℝ)))) = _
          rw [hsame]; unfold tail; rw [ENNReal.ofReal_toReal (measure_ne_top μ _)]; rfl
        have hfin_prod : (∑' n : OrderedAges m,
            ∏ i : Fin m, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) < ∞ := by
          let f_n : OrderedAges m → (Fin m → ℕ) := fun n i => n.1 i - 1
          have hf_n : Function.Injective f_n := fun n₁ n₂ heq => Subtype.ext (funext fun i => by
            have h1 := n₁.2.2 i; have h2 := n₂.2.2 i; have hi := congrFun heq i; dsimp only [f_n] at hi; omega)
          have hprod_eq : ∀ k : ℕ,
              (∑' p : Fin k → ℕ, ∏ i : Fin k, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p i + 1 : ℕ) : ℝ))))) =
                (∑' k : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((k + 1 : ℕ) : ℝ))))) ^ k := by
            intro k; induction k with
            | zero => simp
            | succ k ih =>
              let e : (Fin (k + 1) → ℕ) ≃ ℕ × (Fin k → ℕ) :=
                { toFun := fun n => (n 0, fun i => n i.succ)
                  invFun := fun p => Fin.cons p.1 p.2
                  left_inv := fun n => funext fun i => Fin.cases rfl (fun _ => rfl) i
                  right_inv := fun p => by ext <;> rfl }
              rw [← e.symm.tsum_eq]
              have hsp : ∀ p : ℕ × (Fin k → ℕ),
                  (∏ i : Fin (k + 1), ENNReal.ofReal (tail μ (B 0) (δ' * (x + (((e.symm p) i + 1 : ℕ) : ℝ))))) =
                  ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.1 + 1 : ℕ) : ℝ)))) *
                    ∏ i : Fin k, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p.2 i + 1 : ℕ) : ℝ)))) := fun p => by
                rw [Fin.prod_univ_succ]; rfl
              simp_rw [hsp]; rw [ENNReal.tsum_prod', pow_succ']; simp_rw [ENNReal.tsum_mul_left, ih]
              rw [ENNReal.tsum_mul_right]
          have hle_m : (∑' n : OrderedAges m,
              ∏ i : Fin m, ENNReal.ofReal (tail μ (B 0) (δ' * (x + (n.1 i : ℝ))))) ≤
              (∑' k : ℕ, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((k + 1 : ℕ) : ℝ))))) ^ m := by
            calc
              _ = ∑' n : OrderedAges m, ∏ i : Fin m, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((f_n n i + 1 : ℕ) : ℝ)))) := by
                    refine tsum_congr fun n => Finset.prod_congr rfl fun i _ => ?_
                    have : f_n n i + 1 = n.1 i := Nat.sub_add_cancel (n.2.2 i); rw [this]
              _ ≤ ∑' p : Fin m → ℕ, ∏ i : Fin m, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p i + 1 : ℕ) : ℝ)))) :=
                    ennreal_tsum_comp_le_of_inj
                      (f := fun p : Fin m → ℕ => ∏ i : Fin m, ENNReal.ofReal (tail μ (B 0) (δ' * (x + ((p i + 1 : ℕ) : ℝ)))))
                      hf_n
              _ = _ := hprod_eq m
          exact hle_m.trans_lt (ENNReal.pow_lt_top h1_lt)
        exact ne_of_lt ((ENNReal.tsum_le_tsum hdom).trans_lt hfin_prod)
      have htoReal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, htsum_ne_top⟩) hmeas_le
      rw [ENNReal.toReal_add ENNReal.ofReal_ne_top htsum_ne_top,
        ENNReal.toReal_ofReal (mul_nonneg hC_env.le (Real.rpow_nonneg hx.le _))] at htoReal
      have htsum_real : (∑' n : OrderedAges m, μ {ω | ENNReal.ofReal x < wait s A B ω ∧
          (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
          ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω}).toReal =
          ∑' n : OrderedAges m, μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧
            (fun i => ((n.1 i : ℝ) / x, B (-(n.1 i : ℤ)) ω / x)) ∈ (Set.univ : Set (MarkVector m)) ∧
            ∀ i : Fin m, δ' * (x + (n.1 i : ℝ)) < B (-(n.1 i : ℤ)) ω} := by
        have hsr := ENNReal.summable_toReal htsum_ne_top
        rw [← ENNReal.toReal_ofReal (tsum_nonneg fun _ => measureReal_nonneg),
          ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hsr]
        congr 1; refine tsum_congr fun n => ?_
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rw [htsum_real] at htoReal
      have hdiv := div_le_div_of_nonneg_right htoReal (pow_pos hHx m).le
      rw [add_div] at hdiv
      unfold waitTail; linarith
  -- Step 3: Uniqueness of limits forces L_of δ' = L_of δ_max for all 0 < δ' ≤ δ_max!
  have hL_const : ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ_max → L_of δ' = L_of δ_max := fun δ' h1 h2 =>
    tendsto_nhds_unique (hlim_for_δ δ' h1 h2) (hlim_for_δ δ_max hδ_max le_rfl)
  -- Step 4: Take δ'_k = δ_max / (k + 1) ↓ 0 by monotone convergence of measure!
  let A_seq (k : ℕ) : Set (MarkVector m) :=
    {v : MarkVector m | admissibleMarks v ∧ 1 < fluidDelay s ρ v ∧
      ∀ i : Fin m, (δ_max / ((k : ℝ) + 1)) * (1 + (v i).1) < (v i).2}
  have hA_mono : Monotone A_seq := by
    intro k₁ k₂ hk v hv
    refine ⟨hv.1, hv.2.1, fun i => ?_⟩
    have hle : δ_max / ((k₂ : ℝ) + 1) ≤ δ_max / ((k₁ : ℝ) + 1) :=
      div_le_div_of_nonneg_left hδ_max.le (by positivity) (by linarith [Nat.cast_le (α := ℝ).mpr hk])
    have hpos1 : 0 < 1 + (v i).1 := by linarith [(hv.1.2 i).1]
    exact (mul_le_mul_of_nonneg_right hle hpos1.le).trans_lt (hv.2.2 i)
  have hA_union : (⋃ k : ℕ, A_seq k) = {v : MarkVector m | admissibleMarks v ∧ 1 < fluidDelay s ρ v} := by
    ext v
    simp only [Set.mem_iUnion, Set.mem_setOf_eq, A_seq]
    constructor
    · rintro ⟨_, h1, h2, _⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      -- Pick k large enough that δ_max / (k + 1) < min_i (v i).2 / (1 + (v i).1)!
      have hmin_pos : 0 < Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
          (fun i : Fin m => (v i).2 / (1 + (v i).1)) := by
        rw [Finset.lt_inf'_iff]; intro i _
        exact div_pos (h1.2 i).2 (by linarith [(h1.2 i).1])
      obtain ⟨k, hk⟩ := exists_nat_gt (δ_max /
        Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩ (fun i : Fin m => (v i).2 / (1 + (v i).1)))
      refine ⟨k, h1, h2, fun i => ?_⟩
      have hle_i : Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
          (fun r : Fin m => (v r).2 / (1 + (v r).1)) ≤ (v i).2 / (1 + (v i).1) :=
        Finset.inf'_le (f := fun r : Fin m => (v r).2 / (1 + (v r).1)) (Finset.mem_univ i)
      have hdiv_lt : δ_max / ((k : ℝ) + 1) < (v i).2 / (1 + (v i).1) := by
        have hk' : δ_max / Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
            (fun r : Fin m => (v r).2 / (1 + (v r).1)) < (k : ℝ) + 1 := by linarith
        have hlt1 : δ_max / ((k : ℝ) + 1) < Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
            (fun r : Fin m => (v r).2 / (1 + (v r).1)) :=
          (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hmin_pos).mp hk' |>.trans_eq (mul_comm _ _))
        exact hlt1.trans_le hle_i
      exact (lt_div_iff₀ (by linarith [(h1.2 i).1])).mp hdiv_lt
  have hA_val : ∀ k : ℕ, paretoMeasure α m (A_seq k) = ENNReal.ofReal (L_of δ_max) := by
    intro k
    have hδk_pos : 0 < δ_max / ((k : ℝ) + 1) := by positivity
    have hδk_le : δ_max / ((k : ℝ) + 1) ≤ δ_max :=
      div_le_self hδ_max.le (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hsub_A : A_seq k ⊆ {v : MarkVector m | ∀ i : Fin m, 0 < (v i).1 ∧ (δ_max / ((k : ℝ) + 1)) * (1 + (v i).1) < (v i).2} :=
      fun v hv i => ⟨(hv.1.2 i).1, hv.2.2 i⟩
    have hlt_top : paretoMeasure α m (A_seq k) < ∞ :=
      (measure_mono hsub_A).trans_lt (paretoMeasure_above_threshold_lt_top hα hδk_pos m)
    have heq_L : (paretoMeasure α m (A_seq k)).toReal = L_of δ_max := by
      have h1 := hL_const (δ_max / ((k : ℝ) + 1)) hδk_pos hδk_le
      simpa only [L_of, Set.inter_univ] using h1
    rw [← heq_L, ENNReal.ofReal_toReal hlt_top.ne]
  have hC_eq : fluidCoefficient s ρ α m = ENNReal.ofReal (L_of δ_max) := by
    rw [fluidCoefficient_eq_paretoMeasure s ρ α m hs_pos hρ, ← hA_union]
    have ht := tendsto_measure_iUnion_atTop (μ := paretoMeasure α m) hA_mono
    have ht' : Tendsto (fun _ : ℕ => ENNReal.ofReal (L_of δ_max)) atTop
        (𝓝 (paretoMeasure α m (⋃ k, A_seq k))) := ht.congr fun k => hA_val k
    exact (tendsto_nhds_unique ht' tendsto_const_nhds)
  -- Step 5: Assemble positiveFinite C and equivTail!
  have hC_pos : 0 < fluidCoefficient s ρ α m :=
    fluidCoefficient_pos hρ hρs hα (show m ≤ s by dsimp only [m]; omega) hsm_lt_ρ
  have hC_lt_top : fluidCoefficient s ρ α m < ∞ := by rw [hC_eq]; exact ENNReal.ofReal_lt_top
  have hC_toReal_eq : (fluidCoefficient s ρ α m).toReal = L_of δ_max := by
    rw [hC_eq, ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
  have hC_toReal_pos : 0 < (fluidCoefficient s ρ α m).toReal :=
    ENNReal.toReal_pos hC_pos.ne' hC_lt_top.ne
  refine ⟨⟨hC_pos, hC_lt_top⟩, ?_⟩
  unfold equivTail
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
    exact mul_pos hC_toReal_pos (pow_pos (mul_pos hx hFx) _)
  · have hlim_main := hlim_for_δ δ_max hδ_max le_rfl
    rw [← hC_toReal_eq] at hlim_main
    have hdiv_C := hlim_main.div_const (fluidCoefficient s ρ α m).toReal
    rw [div_self hC_toReal_pos.ne'] at hdiv_C
    refine hdiv_C.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), regularServiceTail_pos hF] with x hx hFx
    rw [div_div, mul_comm]

end NonintegerMain

end

end FossHalfLoad

#print axioms FossHalfLoad.bonferroni_exactMarks_lower
#print axioms FossHalfLoad.nonintegerTails_proved
