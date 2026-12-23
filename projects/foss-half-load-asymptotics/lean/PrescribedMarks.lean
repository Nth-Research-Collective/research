import FluidCoeffProps
import StationaryLimit
import TailBounds

namespace FossHalfLoad

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

section ShiftAndPinDisintegration

/-- Iterate `QueueInput.shift` `N` times: shifted inputs `(A (· - N), B (· - N))` still satisfy `QueueInput`. -/
lemma QueueInput.shift_nat {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : ℤ → Ω → ℝ} {ρ : ℝ} (h : QueueInput μ A B ρ) :
    ∀ N : ℕ, QueueInput μ (fun i => A (i - (N : ℤ))) (fun i => B (i - (N : ℤ))) ρ
  | 0 => by simpa using h
  | N + 1 => by
    have hprev := h.shift_nat N
    have hnext := hprev.shift
    have hA : (fun i : ℤ => A (i - 1 - (N : ℤ))) = fun i : ℤ => A (i - ((N + 1 : ℕ) : ℤ)) := by
      funext i; congr 1; push_cast; ring
    have hB : (fun i : ℤ => B (i - 1 - (N : ℤ))) = fun i : ℤ => B (i - ((N + 1 : ℕ) : ℤ)) := by
      funext i; congr 1; push_cast; ring
    rwa [hA, hB] at hnext

/-- Shifting `emptyLimitVec` back by `N` steps and running `N` steps of `runFrom` recovers `emptyLimitVec` a.s. -/
theorem emptyLimitVec_runFrom_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s : ℕ} {ρ : ℝ}
    (hs : 0 < s) (hρ : ρ < (s : ℝ)) (h : QueueInput μ A B ρ) :
    ∀ N : ℕ, ∀ᵐ ω ∂μ,
      List.ofFn (emptyLimitVec s (fun i => A i ω) (fun i => B i ω)) =
        runFrom (fun k => A (-(N : ℤ) + (k : ℤ)) ω) (fun k => B (-(N : ℤ) + (k : ℤ)) ω)
          (List.ofFn (emptyLimitVec s (fun i => A (i - (N : ℤ)) ω) (fun i => B (i - (N : ℤ)) ω))) N := by
  intro N
  induction N with
  | zero =>
    refine ae_of_all _ fun ω => ?_
    simp [runFrom]
  | succ N ih =>
    have hshift := emptyLimitVec_shift_ae s ρ
      (fun i => A (i - (N : ℤ))) (fun i => B (i - (N : ℤ))) hs hρ (h.shift_nat N)
    -- Wait: instead of shifting at the left, induct on shifting h once!
    -- Actually, apply ih to h.shift and combine with emptyLimitVec_shift_ae on h!
    clear hshift ih
    -- Do a clean induction generalizing A, B:
    revert A B h
    intro A B h
    have hgen : ∀ (M : ℕ) (A' B' : ℤ → Ω → ℝ), QueueInput μ A' B' ρ →
        ∀ᵐ ω ∂μ, List.ofFn (emptyLimitVec s (fun i => A' i ω) (fun i => B' i ω)) =
          runFrom (fun k => A' (-(M : ℤ) + (k : ℤ)) ω) (fun k => B' (-(M : ℤ) + (k : ℤ)) ω)
            (List.ofFn (emptyLimitVec s (fun i => A' (i - (M : ℤ)) ω) (fun i => B' (i - (M : ℤ)) ω))) M := by
      intro M
      induction M with
      | zero =>
        intro A' B' _
        refine ae_of_all _ fun ω => by simp [runFrom]
      | succ M ihM =>
        intro A' B' h'
        have hstep1 := emptyLimitVec_shift_ae s ρ A' B' hs hρ h'
        have hstepM := ihM (fun i => A' (i - 1)) (fun i => B' (i - 1)) h'.shift
        filter_upwards [hstep1, hstepM] with ω h1 hM
        rw [h1, hM]
        have hrun_eq :
            runFrom (fun k => A' (-(M : ℤ) + (k : ℤ) - 1) ω) (fun k => B' (-(M : ℤ) + (k : ℤ) - 1) ω)
              (List.ofFn (emptyLimitVec s (fun i => A' (i - (M : ℤ) - 1) ω) (fun i => B' (i - (M : ℤ) - 1) ω))) M =
            runFrom (fun k => A' (-((M + 1 : ℕ) : ℤ) + (k : ℤ)) ω) (fun k => B' (-((M + 1 : ℕ) : ℤ) + (k : ℤ)) ω)
              (List.ofFn (emptyLimitVec s (fun i => A' (i - ((M + 1 : ℕ) : ℤ)) ω) (fun i => B' (i - ((M + 1 : ℕ) : ℤ)) ω))) M := by
          have hA1 : (fun k : ℕ => A' (-(M : ℤ) + (k : ℤ) - 1) ω) =
              fun k : ℕ => A' (-((M + 1 : ℕ) : ℤ) + (k : ℤ)) ω := by
            funext k; congr 1; push_cast; ring
          have hB1 : (fun k : ℕ => B' (-(M : ℤ) + (k : ℤ) - 1) ω) =
              fun k : ℕ => B' (-((M + 1 : ℕ) : ℤ) + (k : ℤ)) ω := by
            funext k; congr 1; push_cast; ring
          have hA2 : (fun i : ℤ => A' (i - (M : ℤ) - 1) ω) =
              fun i : ℤ => A' (i - ((M + 1 : ℕ) : ℤ)) ω := by
            funext i; congr 1; push_cast; ring
          have hB2 : (fun i : ℤ => B' (i - (M : ℤ) - 1) ω) =
              fun i : ℤ => B' (i - ((M + 1 : ℕ) : ℤ)) ω := by
            funext i; congr 1; push_cast; ring
          rw [hA1, hB1, hA2, hB2]
        rw [hrun_eq]
        have hlast : (-((M + 1 : ℕ) : ℤ) + (M : ℤ)) = -1 := by push_cast; ring
        change queueStep (B' (-1) ω) (A' (-1) ω) _ =
          queueStep (B' (-((M + 1 : ℕ) : ℤ) + (M : ℤ)) ω) (A' (-((M + 1 : ℕ) : ℤ) + (M : ℤ)) ω) _
        rw [hlast]
    exact hgen (N + 1) A B h

/-- Shift invariance of `emptyLimitVec` across `N` steps. -/
lemma emptyLimitVec_shift_nat_identDistrib {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ} (s : ℕ) (h : QueueInput μ A B ρ) :
    ∀ N : ℕ, IdentDistrib
      (fun ω => emptyLimitVec s (fun i => A (i - (N : ℤ)) ω) (fun i => B (i - (N : ℤ)) ω))
      (fun ω => emptyLimitVec s (fun i => A i ω) (fun i => B i ω)) μ μ := by
  intro N
  induction N with
  | zero =>
    simpa using IdentDistrib.refl
      (measurable_emptyLimitVec s A B (fun i _ => h.measurableA i) (fun i _ => h.measurableB i)).aemeasurable
  | succ N ih =>
    have h1 := emptyLimitVec_shift_identDistrib s (h.shift_nat N)
    have hidx : ∀ i : ℤ, i - 1 - (N : ℤ) = i - ((N + 1 : ℕ) : ℤ) := fun i => by push_cast; ring
    have h1' : IdentDistrib
        (fun ω => emptyLimitVec s (fun i => A (i - ((N + 1 : ℕ) : ℤ)) ω)
          (fun i => B (i - ((N + 1 : ℕ) : ℤ)) ω))
        (fun ω => emptyLimitVec s (fun i => A (i - (N : ℤ)) ω) (fun i => B (i - (N : ℤ)) ω)) μ μ := by
      simpa only [hidx] using h1.symm
    exact h1'.trans ih

/-- Data strictly independent of the `j` pinned service sizes at ages `n : Fin j → ℕ`. -/
abbrev RestSpace (s N : ℕ) := (Fin s → ℝ) × (Fin N → ℝ) × (Fin N → ℝ)

/-- Extract the unpinned data `(W_{-N}, A_{-N..-1}, B_unpinned_{-N..-1})` for ages `n : Fin j → ℕ`
    with `N = n ⟨0, hj⟩`. -/
def restData (s : ℕ) {j : ℕ} (hj : 0 < j) (n : Fin j → ℕ)
    {Ω : Type*} (A B : ℤ → Ω → ℝ) (ω : Ω) : RestSpace s (n ⟨0, hj⟩) :=
  let N := n ⟨0, hj⟩
  (emptyLimitVec s (fun i => A (i - (N : ℤ)) ω) (fun i => B (i - (N : ℤ)) ω),
   fun k : Fin N => A (-(N : ℤ) + (k.1 : ℤ)) ω,
   fun k : Fin N => if ∃ i : Fin j, k.1 + n i = N then 0 else B (-(N : ℤ) + (k.1 : ℤ)) ω)

/-- Deterministic service sequence on `0, ..., N - 1` overriding the `j` pinned positions with `b`. -/
def overrideB {j : ℕ} (hj : 0 < j) (n : Fin j → ℕ) (b : Fin j → ℝ)
    (Brest : Fin (n ⟨0, hj⟩) → ℝ) (k : ℕ) : ℝ :=
  let N := n ⟨0, hj⟩
  if h : ∃ i : Fin j, k + n i = N then
    b (Classical.choose h)
  else if hk : k < N then
    Brest ⟨k, hk⟩
  else 0

/-- Deterministic queue run over `N = n 0` steps given pinned sizes `b` and unpinned data `r`. -/
def runWithPins (s : ℕ) {j : ℕ} (hj : 0 < j) (n : Fin j → ℕ)
    (b : Fin j → ℝ) (r : RestSpace s (n ⟨0, hj⟩)) : List ℝ :=
  let N := n ⟨0, hj⟩
  runFrom (fun k => if hk : k < N then r.2.1 ⟨k, hk⟩ else 0)
    (overrideB hj n b r.2.2) (List.ofFn r.1) N

private lemma runFrom_congr {A₁ A₂ B₁ B₂ : ℕ → ℝ} {w : List ℝ} :
    ∀ m : ℕ, (∀ k < m, A₁ k = A₂ k) → (∀ k < m, B₁ k = B₂ k) →
      runFrom A₁ B₁ w m = runFrom A₂ B₂ w m := by
  intro m
  induction m with
  | zero => intro _ _; rfl
  | succ m ih =>
    intro hA hB
    simp only [runFrom]
    rw [ih (fun k hk => hA k (Nat.lt_succ_of_lt hk)) (fun k hk => hB k (Nat.lt_succ_of_lt hk)),
      hA m (Nat.lt_succ_self m), hB m (Nat.lt_succ_self m)]

private lemma runWithPins_eq_runFrom {Ω : Type*} (s : ℕ) {j : ℕ} (hj : 0 < j)
    {n : Fin j → ℕ} (_hn_anti : StrictAnti n) (A B : ℤ → Ω → ℝ) (ω : Ω) :
    runWithPins s hj n (fun i => B (-(n i : ℤ)) ω) (restData s hj n A B ω) =
      runFrom (fun k => A (-(n ⟨0, hj⟩ : ℤ) + (k : ℤ)) ω)
        (fun k => B (-(n ⟨0, hj⟩ : ℤ) + (k : ℤ)) ω)
        (List.ofFn (emptyLimitVec s (fun i => A (i - (n ⟨0, hj⟩ : ℤ)) ω)
          (fun i => B (i - (n ⟨0, hj⟩ : ℤ)) ω)))
        (n ⟨0, hj⟩) := by
  unfold runWithPins restData
  refine runFrom_congr (n ⟨0, hj⟩) (fun k hk => by simp [hk]) (fun k hk => ?_)
  unfold overrideB
  by_cases hex : ∃ i : Fin j, k + n i = n ⟨0, hj⟩
  · rw [dif_pos hex]
    have hspec : k + n (Classical.choose hex) = n ⟨0, hj⟩ := Classical.choose_spec hex
    have h1 : -(n ⟨0, hj⟩ : ℤ) + (k : ℤ) = -(n (Classical.choose hex) : ℤ) := by omega
    rw [h1]
  · rw [dif_neg hex, dif_pos hk]
    dsimp only
    rw [if_neg hex]

lemma measurable_restData {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {A B : ℤ → Ω → ℝ} {ρ : ℝ} (h : QueueInput μ A B ρ)
    (s : ℕ) {j : ℕ} (hj : 0 < j) (n : Fin j → ℕ) :
    Measurable (restData s hj n A B) := by
  unfold restData
  have h1 : Measurable (fun ω => emptyLimitVec s (fun i => A (i - (n ⟨0, hj⟩ : ℤ)) ω)
      (fun i => B (i - (n ⟨0, hj⟩ : ℤ)) ω)) :=
    measurable_emptyLimitVec s _ _ (fun i _ => h.measurableA _) (fun i _ => h.measurableB _)
  have h2 : Measurable (fun ω (k : Fin (n ⟨0, hj⟩)) => A (-(n ⟨0, hj⟩ : ℤ) + (k.1 : ℤ)) ω) :=
    measurable_pi_lambda _ fun k => h.measurableA _
  have h3 : Measurable (fun ω (k : Fin (n ⟨0, hj⟩)) =>
      if ∃ i : Fin j, k.1 + n i = n ⟨0, hj⟩ then (0 : ℝ) else B (-(n ⟨0, hj⟩ : ℤ) + (k.1 : ℤ)) ω) := by
    refine measurable_pi_lambda _ fun k => ?_
    by_cases hk : ∃ i : Fin j, k.1 + n i = n ⟨0, hj⟩
    · simp only [hk, ↓reduceIte]; exact measurable_const
    · simp only [hk, ↓reduceIte]; exact h.measurableB _
  exact h1.prodMk (h2.prodMk h3)

lemma measurable_runWithPins_headD (s : ℕ) {j : ℕ} (hj : 0 < j) (n : Fin j → ℕ) :
    Measurable (fun p : (Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩) =>
      (runWithPins s hj n p.1 p.2).headD 0) := by
  -- Every coordinate of runFrom is measurable (by induction on step count)
  have hget : ∀ (m : ℕ) (idx : ℕ),
      Measurable (fun p : (Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩) =>
        (runFrom (fun k => if hk : k < n ⟨0, hj⟩ then p.2.2.1 ⟨k, hk⟩ else 0)
          (overrideB hj n p.1 p.2.2.2) (List.ofFn p.2.1) m).getD idx 0) := by
    intro m
    induction m with
    | zero =>
      intro idx
      simp only [runFrom]
      by_cases hidx : idx < s
      · have heq : ∀ p : (Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩),
            (List.ofFn p.2.1).getD idx 0 = p.2.1 ⟨idx, hidx⟩ := fun p => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_pos hidx]; rfl
        simp_rw [heq]
        exact (measurable_pi_apply (⟨idx, hidx⟩ : Fin s)).comp (measurable_fst.comp measurable_snd)
      · have heq : ∀ p : (Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩),
            (List.ofFn p.2.1).getD idx 0 = 0 := fun p => by
          rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn, dif_neg hidx]; rfl
        simp_rw [heq]
        exact measurable_const
    | succ m ih =>
      -- Each queueStep coordinate is a continuous (hence measurable) function of the length-s list + (b, a)
      -- Use continuity of orderedInsert/insertionSort on fixed-length vectors via Fin s → ℝ!
      have hlen : ∀ p : (Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩),
          (runFrom (fun k => if hk : k < n ⟨0, hj⟩ then p.2.2.1 ⟨k, hk⟩ else 0)
            (overrideB hj n p.1 p.2.2.2) (List.ofFn p.2.1) m).length = s := fun p => by
        have hstep_len : ∀ (A' B' : ℕ → ℝ) (w : List ℝ) (t : ℕ), (runFrom A' B' w t).length = w.length := by
          intro A' B' w t; induction t with
          | zero => rfl
          | succ t iht =>
            simp only [runFrom]
            cases hrun : runFrom A' B' w t with
            | nil => rw [hrun] at iht; simpa [queueStep] using iht
            | cons hd tl =>
              rw [hrun] at iht
              rw [queueStep, (List.perm_insertionSort (· ≤ ·) _).length_eq, List.length_map,
                List.length_cons, ← iht]
              rfl
        rw [hstep_len, List.length_ofFn]
      -- Measurability of one step (v : Fin s → ℝ, b : ℝ, a : ℝ) ↦ (queueStep b a (List.ofFn v)).getD idx 0
      -- Prove via List.getD_eq_getElem?_getD and measurability of insertionSort on Fin k → ℝ!
      have hsort_meas : ∀ (k : ℕ) (idx : ℕ),
          Measurable (fun v : Fin k → ℝ => ((List.ofFn v).insertionSort (· ≤ ·)).getD idx 0) := by
        intro k
        induction k with
        | zero =>
          intro idx
          have : (fun v : Fin 0 → ℝ => ((List.ofFn v).insertionSort (· ≤ ·)).getD idx 0) = fun _ => 0 := by
            funext v; simp
          rw [this]; exact measurable_const
        | succ k ihk =>
          -- orderedInsert (· ≤ ·) x ys: its idx-th entry is measurable in (x, ys : Fin k → ℝ)
          have hins_meas : ∀ (l : ℕ) (idx : ℕ),
              Measurable (fun q : ℝ × (Fin l → ℝ) =>
                (List.orderedInsert (· ≤ ·) q.1 (List.ofFn q.2)).getD idx 0) := by
            intro l
            induction l with
            | zero =>
              intro idx
              cases idx with
              | zero => simpa using measurable_fst
              | succ idx =>
                have : (fun q : ℝ × (Fin 0 → ℝ) => (List.orderedInsert (· ≤ ·) q.1 (List.ofFn q.2)).getD (idx + 1) 0) =
                    fun _ => 0 := by funext q; simp
                rw [this]; exact measurable_const
            | succ l ihl =>
              intro idx
              have heq : ∀ q : ℝ × (Fin (l + 1) → ℝ),
                  (List.orderedInsert (· ≤ ·) q.1 (List.ofFn q.2)).getD idx 0 =
                    if q.1 ≤ q.2 0 then
                      (q.1 :: List.ofFn q.2).getD idx 0
                    else
                      (q.2 0 :: List.orderedInsert (· ≤ ·) q.1 (List.ofFn (fun i : Fin l => q.2 i.succ))).getD idx 0 := by
                intro q
                rw [List.ofFn_succ, List.orderedInsert]
                split_ifs <;> rfl
              simp_rw [heq]
              refine Measurable.ite
                (measurableSet_le measurable_fst ((measurable_pi_apply 0).comp measurable_snd)) ?_ ?_
              · cases idx with
                | zero => simpa using measurable_fst
                | succ idx =>
                  by_cases hlt : idx < l + 1
                  · have h1 : ∀ q : ℝ × (Fin (l + 1) → ℝ),
                        (q.1 :: List.ofFn q.2).getD (idx + 1) 0 = q.2 ⟨idx, hlt⟩ := fun q => by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_ofFn, dif_pos hlt]; rfl
                    simp_rw [h1]
                    exact (measurable_pi_apply (⟨idx, hlt⟩ : Fin (l + 1))).comp measurable_snd
                  · have h1 : ∀ q : ℝ × (Fin (l + 1) → ℝ),
                        (q.1 :: List.ofFn q.2).getD (idx + 1) 0 = 0 := fun q => by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_ofFn, dif_neg hlt]; rfl
                    simp_rw [h1]; exact measurable_const
              · cases idx with
                | zero =>
                  exact (measurable_pi_apply (0 : Fin (l + 1))).comp measurable_snd
                | succ idx =>
                  have htail := (ihl idx).comp
                    (measurable_fst.prodMk (measurable_pi_lambda (fun (q : ℝ × (Fin (l + 1) → ℝ)) (i : Fin l) => q.2 i.succ) fun i : Fin l =>
                      (measurable_pi_apply i.succ).comp measurable_snd))
                  exact htail
          intro idx
          have hstep : ∀ v : Fin (k + 1) → ℝ,
              ((List.ofFn v).insertionSort (· ≤ ·)).getD idx 0 =
                (List.orderedInsert (· ≤ ·) (v 0)
                  (List.ofFn (fun i : Fin k => ((List.ofFn (fun r : Fin k => v r.succ)).insertionSort (· ≤ ·)).getD i.1 0))).getD idx 0 := by
            intro v
            rw [List.ofFn_succ, List.insertionSort_cons]
            congr 2
            refine List.ext_getElem (by simp [(List.perm_insertionSort (· ≤ ·) _).length_eq]) fun i hi₁ hi₂ => ?_
            simp only [List.getElem_ofFn]
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]; rfl
          simp_rw [hstep]
          have hpair : Measurable (fun v : Fin (k + 1) → ℝ =>
              (v 0, fun i : Fin k => ((List.ofFn (fun r : Fin k => v r.succ)).insertionSort (· ≤ ·)).getD i.1 0)) :=
            (measurable_pi_apply (0 : Fin (k + 1))).prodMk
              (measurable_pi_lambda _ fun i : Fin k =>
                (ihk i.1).comp (measurable_pi_lambda _ fun r : Fin k => measurable_pi_apply r.succ))
          exact (hins_meas k idx).comp hpair
      have hA_meas : Measurable (fun p : (Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩) =>
          if hk : m < n ⟨0, hj⟩ then p.2.2.1 ⟨m, hk⟩ else 0) := by
        by_cases hk : m < n ⟨0, hj⟩
        · simp only [hk, ↓reduceDIte]
          exact (measurable_pi_apply (⟨m, hk⟩ : Fin (n ⟨0, hj⟩))).comp
            (measurable_fst.comp (measurable_snd.comp measurable_snd))
        · simp only [hk, ↓reduceDIte]; exact measurable_const
      have hB_meas : Measurable (fun p : (Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩) =>
          overrideB hj n p.1 p.2.2.2 m) := by
        unfold overrideB
        by_cases hex : ∃ i : Fin j, m + n i = n ⟨0, hj⟩
        · simp only [hex, ↓reduceDIte]
          exact (measurable_pi_apply (Classical.choose hex)).comp measurable_fst
        · simp only [hex, ↓reduceDIte]
          by_cases hk : m < n ⟨0, hj⟩
          · simp only [hk, ↓reduceDIte]
            exact (measurable_pi_apply (⟨m, hk⟩ : Fin (n ⟨0, hj⟩))).comp
              (measurable_snd.comp (measurable_snd.comp measurable_snd))
          · simp only [hk, ↓reduceDIte]; exact measurable_const
      intro idx
      cases s with
      | zero =>
        have hnil : ∀ p : (Fin j → ℝ) × RestSpace 0 (n ⟨0, hj⟩),
            (runFrom (fun k => if hk : k < n ⟨0, hj⟩ then p.2.2.1 ⟨k, hk⟩ else 0)
              (overrideB hj n p.1 p.2.2.2) (List.ofFn p.2.1) (m + 1)).getD idx 0 = 0 := fun p => by
          have hl := hlen p
          have h0 : runFrom (fun k => if hk : k < n ⟨0, hj⟩ then p.2.2.1 ⟨k, hk⟩ else 0)
              (overrideB hj n p.1 p.2.2.2) (List.ofFn p.2.1) m = [] := List.eq_nil_of_length_eq_zero hl
          rw [runFrom, h0]; rfl
        simp_rw [hnil]; exact measurable_const
      | succ s' =>
        let prevVec : (Fin j → ℝ) × RestSpace (s' + 1) (n ⟨0, hj⟩) → (Fin (s' + 1) → ℝ) := fun p r =>
          let w := runFrom (fun k => if hk : k < n ⟨0, hj⟩ then p.2.2.1 ⟨k, hk⟩ else 0)
            (overrideB hj n p.1 p.2.2.2) (List.ofFn p.2.1) m
          let a := if hk : m < n ⟨0, hj⟩ then p.2.2.1 ⟨m, hk⟩ else 0
          let b := overrideB hj n p.1 p.2.2.2 m
          max 0 ((if r.1 = 0 then w.getD 0 0 + b else w.getD r.1 0) - a)
        have hprev_meas : Measurable prevVec := by
          refine measurable_pi_lambda _ fun r => ?_
          dsimp only [prevVec]
          refine measurable_const.max (Measurable.sub ?_ hA_meas)
          by_cases hr : r.1 = 0
          · simp only [hr, ↓reduceIte]; exact (ih 0).add hB_meas
          · simp only [hr, ↓reduceIte]; exact ih r.1
        have hrew : ∀ p : (Fin j → ℝ) × RestSpace (s' + 1) (n ⟨0, hj⟩),
            (runFrom (fun k => if hk : k < n ⟨0, hj⟩ then p.2.2.1 ⟨k, hk⟩ else 0)
              (overrideB hj n p.1 p.2.2.2) (List.ofFn p.2.1) (m + 1)).getD idx 0 =
              ((List.ofFn (prevVec p)).insertionSort (· ≤ ·)).getD idx 0 := by
          intro p
          simp only [runFrom]
          set w := runFrom (fun k => if hk : k < n ⟨0, hj⟩ then p.2.2.1 ⟨k, hk⟩ else 0)
            (overrideB hj n p.1 p.2.2.2) (List.ofFn p.2.1) m
          have hwl : w.length = s' + 1 := hlen p
          cases hw : w with
          | nil => rw [hw] at hwl; simp at hwl
          | cons hd tl =>
            have hw' : runFrom (fun k => if hk : k < n ⟨0, hj⟩ then p.2.2.1 ⟨k, hk⟩ else 0)
                (overrideB hj n p.1 p.2.2.2) (List.ofFn p.2.1) m = hd :: tl := hw
            simp only [queueStep]
            congr 2
            refine List.ext_getElem (by rw [hw] at hwl; simpa using hwl) fun i hi₁ hi₂ => ?_
            simp only [List.getElem_map, List.getElem_ofFn, prevVec]
            cases i with
            | zero =>
              simp only [List.getElem_cons_zero, ↓reduceIte, hw', List.getD_eq_getElem?_getD,
                List.getElem?_cons_zero, Option.getD_some]
            | succ i =>
              have hi_tl : i < tl.length := by rw [hw] at hwl; simp at hwl hi₁; omega
              simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceIte, hw',
                List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_eq_getElem hi_tl,
                Option.getD_some]
        simp_rw [hrew]
        exact (hsort_meas (s' + 1) idx).comp hprev_meas
  have hhead : ∀ p : (Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩),
      (runWithPins s hj n p.1 p.2).headD 0 = (runWithPins s hj n p.1 p.2).getD 0 0 := fun p => by
    cases runWithPins s hj n p.1 p.2 <;> rfl
  simp_rw [hhead]
  exact hget (n ⟨0, hj⟩) 0

/-- Independence between the `j` pinned service sizes and `restData`. -/
theorem pinnedB_indep_restData {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ} (h : QueueInput μ A B ρ)
    (s : ℕ) {j : ℕ} (hj : 0 < j) {n : Fin j → ℕ} (hn_anti : StrictAnti n) :
    IndepFun (fun ω (i : Fin j) => B (-(n i : ℤ)) ω) (restData s hj n A B) μ := by
  let X : ℤ ⊕ ℤ → Ω → ℝ := Sum.elim A B
  let m : ℤ ⊕ ℤ → MeasurableSpace Ω := fun q => MeasurableSpace.comap (X q) inferInstance
  have hm_le : ∀ q, m q ≤ ‹MeasurableSpace Ω› := by
    rintro (i | i)
    · exact (h.measurableA i).comap_le
    · exact (h.measurableB i).comap_le
  let T : Set (ℤ ⊕ ℤ) := Set.range (fun i : Fin j => Sum.inr (-(n i : ℤ)))
  let S : Set (ℤ ⊕ ℤ) := Tᶜ
  have hTS : Disjoint T S := disjoint_compl_right
  have hind : Indep (⨆ q ∈ T, m q) (⨆ q ∈ S, m q) μ :=
    indep_iSup_of_disjoint hm_le h.independent hTS
  have hmeas_pins : Measurable[⨆ q ∈ T, m q] (fun ω (i : Fin j) => B (-(n i : ℤ)) ω) := by
    letI : MeasurableSpace Ω := ⨆ q ∈ T, m q
    refine measurable_pi_lambda _ fun i => ?_
    have hmem : (Sum.inr (-(n i : ℤ)) : ℤ ⊕ ℤ) ∈ T := ⟨i, rfl⟩
    exact measurable_iff_comap_le.mpr (le_biSup m hmem)
  have hmeas_rest : Measurable[⨆ q ∈ S, m q] (restData s hj n A B) := by
    letI : MeasurableSpace Ω := ⨆ q ∈ S, m q
    unfold restData
    have h1 : Measurable (fun ω => emptyLimitVec s (fun i => A (i - (n ⟨0, hj⟩ : ℤ)) ω)
        (fun i => B (i - (n ⟨0, hj⟩ : ℤ)) ω)) := by
      refine measurable_emptyLimitVec s _ _ ?_ ?_
      · intro i _
        have hmem : (Sum.inl (i - (n ⟨0, hj⟩ : ℤ)) : ℤ ⊕ ℤ) ∈ S := by
          simp [S, T]
        exact measurable_iff_comap_le.mpr (le_biSup m hmem)
      · intro i hi
        have hmem : (Sum.inr (i - (n ⟨0, hj⟩ : ℤ)) : ℤ ⊕ ℤ) ∈ S := by
          simp only [S, T, Set.mem_compl_iff, Set.mem_range, not_exists]
          intro r hr
          have hEq : i - (n ⟨0, hj⟩ : ℤ) = -(n r : ℤ) := Sum.inr.inj hr.symm
          have hle : n r ≤ n ⟨0, hj⟩ := hn_anti.antitone (show (⟨0, hj⟩ : Fin j) ≤ r from Nat.zero_le r.1)
          omega
        exact measurable_iff_comap_le.mpr (le_biSup m hmem)
    have h2 : Measurable (fun ω (k : Fin (n ⟨0, hj⟩)) => A (-(n ⟨0, hj⟩ : ℤ) + (k.1 : ℤ)) ω) := by
      refine measurable_pi_lambda _ fun k => ?_
      have hmem : (Sum.inl (-(n ⟨0, hj⟩ : ℤ) + (k.1 : ℤ)) : ℤ ⊕ ℤ) ∈ S := by simp [S, T]
      exact measurable_iff_comap_le.mpr (le_biSup m hmem)
    have h3 : Measurable (fun ω (k : Fin (n ⟨0, hj⟩)) =>
        if ∃ i : Fin j, k.1 + n i = n ⟨0, hj⟩ then (0 : ℝ) else B (-(n ⟨0, hj⟩ : ℤ) + (k.1 : ℤ)) ω) := by
      refine measurable_pi_lambda _ fun k => ?_
      by_cases hk : ∃ i : Fin j, k.1 + n i = n ⟨0, hj⟩
      · simp only [hk, ↓reduceIte]; exact measurable_const
      · simp only [hk, ↓reduceIte]
        have hmem : (Sum.inr (-(n ⟨0, hj⟩ : ℤ) + (k.1 : ℤ)) : ℤ ⊕ ℤ) ∈ S := by
          simp only [S, T, Set.mem_compl_iff, Set.mem_range, not_exists]
          intro r hr
          have hEq : -(n ⟨0, hj⟩ : ℤ) + (k.1 : ℤ) = -(n r : ℤ) := Sum.inr.inj hr.symm
          exact hk ⟨r, by omega⟩
        exact measurable_iff_comap_le.mpr (le_biSup m hmem)
    exact h1.prodMk (h2.prodMk h3)
  exact indep_of_indep_of_le hind hmeas_pins.comap_le hmeas_rest.comap_le

/-- Law of the `j` pinned services is the `j`-fold product of `μ.map (B 0)`. -/
lemma pinnedB_map_eq_pi {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ} (h : QueueInput μ A B ρ)
    {j : ℕ} {n : Fin j → ℕ} (hn_anti : StrictAnti n) :
    μ.map (fun ω (i : Fin j) => B (-(n i : ℤ)) ω) = Measure.pi (fun _ : Fin j => μ.map (B 0)) := by
  have hinj : Function.Injective (fun i : Fin j => (Sum.inr (-(n i : ℤ)) : ℤ ⊕ ℤ)) := by
    intro i₁ i₂ hEq
    have h1 : (-(n i₁ : ℤ)) = -(n i₂ : ℤ) := Sum.inr.inj hEq
    exact hn_anti.injective (by omega)
  have hind : iIndepFun (fun (i : Fin j) (ω : Ω) => B (-(n i : ℤ)) ω) μ :=
    h.independent.precomp hinj
  rw [iIndepFun_iff_map_fun_eq_pi_map (fun i => (h.measurableB _).aemeasurable)] at hind
  rw [hind]
  congr 1; funext i; exact h.sameB _

/-- Exact Fubini disintegration of `{x < wait ∧ pinnedB ∈ U}` over the `j` pinned service sizes. -/
theorem pinned_event_measure_eq_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s : ℕ} {ρ : ℝ}
    (hs : 0 < s) (hρ : ρ < (s : ℝ)) (h : QueueInput μ A B ρ)
    {j : ℕ} (hj : 0 < j) {n : Fin j → ℕ} (hn_anti : StrictAnti n)
    {x : ℝ} (hx : 0 ≤ x) {U : Set (Fin j → ℝ)} (hU : MeasurableSet U) :
    μ.real {ω | ENNReal.ofReal x < wait s A B ω ∧ (fun i => B (-(n i : ℤ)) ω) ∈ U} =
      ∫ b : Fin j → ℝ,
        U.indicator (fun b => μ.real {ω | x < (runWithPins s hj n b (restData s hj n A B ω)).headD 0}) b
        ∂(Measure.pi fun _ : Fin j => μ.map (B 0)) := by
  let X : Ω → Fin j → ℝ := fun ω i => B (-(n i : ℤ)) ω
  let Y : Ω → RestSpace s (n ⟨0, hj⟩) := restData s hj n A B
  have hX_meas : Measurable X := measurable_pi_lambda _ fun i => h.measurableB _
  have hY_meas : Measurable Y := measurable_restData h s hj n
  have hind : IndepFun X Y μ := pinnedB_indep_restData h s hj hn_anti
  -- Rewrite wait s A B ω = ENNReal.ofReal ((runWithPins ... (X ω) (Y ω)).headD 0) a.s.
  have hae : ∀ᵐ ω ∂μ,
      (ENNReal.ofReal x < wait s A B ω ∧ X ω ∈ U) ↔
      (x < (runWithPins s hj n (X ω) (Y ω)).headD 0 ∧ X ω ∈ U) := by
    filter_upwards [wait_eq_emptyLimit_head_ae s ρ A B hs hρ h,
      historiesBounded_ae s ρ A B hs hρ h,
      emptyLimitVec_runFrom_ae hs hρ h (n ⟨0, hj⟩)] with ω hwait hbdd hrun
    have hhead : wait s A B ω = ENNReal.ofReal ((runWithPins s hj n (X ω) (Y ω)).headD 0) := by
      rw [hwait, emptyLimit_eq_ofFn_emptyLimitVec_of_bounded s _ _ hbdd, hrun,
        ← runWithPins_eq_runFrom s hj hn_anti A B ω]
    rw [hhead, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hx]
  have hmeas_eq : μ {ω | ENNReal.ofReal x < wait s A B ω ∧ X ω ∈ U} =
      μ {ω | x < (runWithPins s hj n (X ω) (Y ω)).headD 0 ∧ X ω ∈ U} :=
    measure_congr (by filter_upwards [hae] with ω hω; exact propext hω)
  rw [measureReal_def, hmeas_eq]
  -- Push forward via IndepFun.map_prod
  let S_prod : Set ((Fin j → ℝ) × RestSpace s (n ⟨0, hj⟩)) :=
    {p | x < (runWithPins s hj n p.1 p.2).headD 0 ∧ p.1 ∈ U}
  have hS_meas : MeasurableSet S_prod :=
    (measurableSet_lt measurable_const (measurable_runWithPins_headD s hj n)).inter
      (hU.preimage measurable_fst)
  have hmap_prod : μ.map (fun ω => (X ω, Y ω)) = (μ.map X).prod (μ.map Y) :=
    (indepFun_iff_map_prod_eq_prod_map_map hX_meas.aemeasurable hY_meas.aemeasurable).mp hind
  have hpre : μ {ω | x < (runWithPins s hj n (X ω) (Y ω)).headD 0 ∧ X ω ∈ U} =
      ((μ.map X).prod (μ.map Y)) S_prod := by
    rw [← hmap_prod, Measure.map_apply (hX_meas.prodMk hY_meas) hS_meas]
    rfl
  rw [hpre]
  haveI : IsProbabilityMeasure (μ.map X) := Measure.isProbabilityMeasure_map hX_meas.aemeasurable
  haveI : IsProbabilityMeasure (μ.map Y) := Measure.isProbabilityMeasure_map hY_meas.aemeasurable
  rw [Measure.prod_apply hS_meas, pinnedB_map_eq_pi h hn_anti]
  -- Convert ENNReal lintegral of bounded slice probabilities to Bochner integral
  let P_pi : Measure (Fin j → ℝ) := Measure.pi (fun _ : Fin j => μ.map (B 0))
  haveI : IsProbabilityMeasure P_pi := by
    haveI : ∀ _ : Fin j, IsProbabilityMeasure (μ.map (B 0)) := fun _ =>
      Measure.isProbabilityMeasure_map (h.measurableB 0).aemeasurable
    unfold P_pi; infer_instance
  let g : (Fin j → ℝ) → ℝ :=
    U.indicator (fun b => μ.real {ω | x < (runWithPins s hj n b (Y ω)).headD 0})
  have hslice_eq : ∀ b : Fin j → ℝ,
      (μ.map Y) (Prod.mk b ⁻¹' S_prod) = ENNReal.ofReal (g b) := fun b => by
    dsimp only [g]
    by_cases hb : b ∈ U
    · rw [Set.indicator_of_mem hb]
      have hsec_meas : MeasurableSet {r : RestSpace s (n ⟨0, hj⟩) | x < (runWithPins s hj n b r).headD 0} :=
        measurableSet_lt measurable_const
          ((measurable_runWithPins_headD s hj n).comp (measurable_const.prodMk measurable_id))
      have hsec_eq : Prod.mk b ⁻¹' S_prod = {r : RestSpace s (n ⟨0, hj⟩) | x < (runWithPins s hj n b r).headD 0} := by
        ext r; simp [S_prod, hb]
      rw [hsec_eq, Measure.map_apply hY_meas hsec_meas, measureReal_def,
        ENNReal.ofReal_toReal (measure_ne_top μ _)]
      rfl
    · rw [Set.indicator_of_notMem hb, ENNReal.ofReal_zero]
      have hsec_eq : Prod.mk b ⁻¹' S_prod = ∅ := by ext r; simp [S_prod, hb]
      rw [hsec_eq, measure_empty]
  have hmeas_g : Measurable g := by
    have h1 : Measurable (fun b : Fin j → ℝ => (μ.map Y) (Prod.mk b ⁻¹' S_prod)) :=
      measurable_measure_prodMk_left hS_meas
    have heq : g = fun b => ((μ.map Y) (Prod.mk b ⁻¹' S_prod)).toReal := by
      funext b
      rw [hslice_eq b, ENNReal.toReal_ofReal]
      dsimp only [g]
      by_cases hb : b ∈ U
      · rw [Set.indicator_of_mem hb]; exact measureReal_nonneg
      · rw [Set.indicator_of_notMem hb]
    rw [heq]
    exact h1.ennreal_toReal
  have hg_nn : ∀ b, 0 ≤ g b := fun b => by
    dsimp only [g]; by_cases hb : b ∈ U <;> simp [hb, measureReal_nonneg]
  have hg_le1 : ∀ b, g b ≤ 1 := fun b => by
    dsimp only [g]
    by_cases hb : b ∈ U
    · rw [Set.indicator_of_mem hb]
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := μ))
    · rw [Set.indicator_of_notMem hb]; norm_num
  have hg_int : Integrable g P_pi :=
    Integrable.of_bound hmeas_g.aestronglyMeasurable 1 (ae_of_all _ fun b => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hg_nn b)]; exact hg_le1 b)
  change (∫⁻ b, (μ.map Y) (Prod.mk b ⁻¹' S_prod) ∂P_pi).toReal = ∫ b, g b ∂P_pi
  simp_rw [hslice_eq]
  rw [← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hg_nn) hmeas_g.aestronglyMeasurable]

end ShiftAndPinDisintegration

section DeterministicMultiIntervalFluid

private lemma runFrom_add (A B : ℕ → ℝ) (w : List ℝ) (m L : ℕ) :
    runFrom A B w (m + L) = runFrom (fun r => A (m + r)) (fun r => B (m + r)) (runFrom A B w m) L := by
  induction L with
  | zero => simp [runFrom]
  | succ L ih =>
    rw [← Nat.add_assoc, runFrom, runFrom, ih]

private lemma runFrom_sorted' {A B : ℕ → ℝ} {w : List ℝ} (hw : w.Pairwise (· ≤ ·)) :
    ∀ m : ℕ, (runFrom A B w m).Pairwise (· ≤ ·)
  | 0 => hw
  | m + 1 => by
    simp only [runFrom]
    cases runFrom A B w m with
    | nil => simp [queueStep]
    | cons _ _ => exact List.pairwise_insertionSort (· ≤ ·) _

private lemma runFrom_nonneg_all {A B : ℕ → ℝ} {w : List ℝ} (hw : ∀ u ∈ w, 0 ≤ u) :
    ∀ m : ℕ, ∀ u ∈ runFrom A B w m, 0 ≤ u
  | 0 => hw
  | m + 1 => by
    intro u hu
    simp only [runFrom] at hu
    cases hrun : runFrom A B w m with
    | nil => rw [hrun] at hu; simp [queueStep] at hu
    | cons hd tl =>
      rw [hrun] at hu
      simp only [queueStep] at hu
      have hmem := (List.perm_insertionSort (· ≤ ·) _).mem_iff.mp hu
      rcases List.mem_map.mp hmem with ⟨_, _, rfl⟩
      exact le_max_left _ _

private lemma orderedInsert_forall₂_abs_diff' {ε : ℝ} :
    ∀ {xs ys : List ℝ}, xs.Pairwise (· ≤ ·) → ys.Pairwise (· ≤ ·) →
      List.Forall₂ (fun a b => |a - b| ≤ ε) xs ys →
      ∀ {x y : ℝ}, |x - y| ≤ ε →
        List.Forall₂ (fun a b => |a - b| ≤ ε)
          (List.orderedInsert (· ≤ ·) x xs) (List.orderedInsert (· ≤ ·) y ys) := by
  intro xs ys hxs hys hxy
  induction hxy with
  | nil => intro x y h; exact List.Forall₂.cons h List.Forall₂.nil
  | cons hab hrest ih =>
    rename_i a b l₁ l₂
    intro x y hxy_le
    rw [List.pairwise_cons] at hxs hys
    have hcons_eq : ∀ (u : ℝ) (l : List ℝ), (∀ v ∈ l, u ≤ v) → List.orderedInsert (· ≤ ·) u l = u :: l := by
      intro u l hu; cases l with | nil => rfl | cons c _ => simp [List.orderedInsert, hu c (by simp)]
    simp only [List.orderedInsert]
    by_cases hxa : x ≤ a
    · by_cases hyb : y ≤ b
      · simp only [hxa, hyb, ↓reduceIte]
        exact List.Forall₂.cons hxy_le (List.Forall₂.cons hab hrest)
      · simp only [hxa, hyb, ↓reduceIte]
        have hby : b < y := not_le.mp hyb
        have hxb : |x - b| ≤ ε := by rw [abs_le] at hab hxy_le ⊢; constructor <;> linarith
        have hay : |a - y| ≤ ε := by rw [abs_le] at hab hxy_le ⊢; constructor <;> linarith
        refine List.Forall₂.cons hxb ?_
        rw [← hcons_eq a l₁ hxs.1]
        exact ih hxs.2 hys.2 hay
    · by_cases hyb : y ≤ b
      · simp only [hxa, hyb, ↓reduceIte]
        have hax : a < x := not_le.mp hxa
        have hay : |a - y| ≤ ε := by rw [abs_le] at hab hxy_le ⊢; constructor <;> linarith
        have hxb : |x - b| ≤ ε := by rw [abs_le] at hab hxy_le ⊢; constructor <;> linarith
        refine List.Forall₂.cons hay ?_
        rw [← hcons_eq b l₂ hys.1]
        exact ih hxs.2 hys.2 hxb
      · simp only [hxa, hyb, ↓reduceIte]
        exact List.Forall₂.cons hab (ih hxs.2 hys.2 hxy_le)

private lemma insertionSort_forall₂_abs_diff {ε : ℝ} :
    ∀ {l₁ l₂ : List ℝ}, List.Forall₂ (fun a b => |a - b| ≤ ε) l₁ l₂ →
      List.Forall₂ (fun a b => |a - b| ≤ ε)
        (l₁.insertionSort (· ≤ ·)) (l₂.insertionSort (· ≤ ·)) := by
  intro l₁ l₂ h
  induction h with
  | nil => exact List.Forall₂.nil
  | cons hab _ ih =>
    rw [List.insertionSort_cons, List.insertionSort_cons]
    exact orderedInsert_forall₂_abs_diff'
      (List.pairwise_insertionSort (· ≤ ·) _) (List.pairwise_insertionSort (· ≤ ·) _) ih hab

private lemma queueStep_close_fluidInsert {a b b' δ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {w w' : List ℝ} (hw_nn : ∀ u ∈ w, 0 ≤ u)
    (hww' : List.Forall₂ (fun u v => |u - v| ≤ δ) w w') (hbb' : |b - b'| ≤ δ) :
    List.Forall₂ (fun u v => |u - v| ≤ 2 * δ + a) (queueStep b a w) (fluidInsert b' w') := by
  cases hww' with
  | nil => exact List.Forall₂.nil
  | cons hhd htl =>
    rename_i u u' l l'
    unfold queueStep fluidInsert
    refine insertionSort_forall₂_abs_diff ?_
    simp only [List.map_cons]
    refine List.Forall₂.cons ?_ ?_
    · have hu_nn : 0 ≤ u := hw_nn u (by simp)
      have hmax : |max 0 (u + b - a) - (u + b)| ≤ a := by
        rcases le_total (u + b) a with hle | hge
        · rw [max_eq_left (by linarith), zero_sub, abs_neg, abs_of_nonneg (by linarith)]
          exact hle
        · rw [max_eq_right (by linarith), show u + b - a - (u + b) = -a by ring, abs_neg, abs_of_nonneg ha]
      have hdiff : |(u + b) - (u' + b')| ≤ 2 * δ := by
        rw [show (u + b) - (u' + b') = (u - u') + (b - b') by ring]
        exact (abs_add_le _ _).trans (by linarith)
      calc
        |max 0 (u + b - a) - (u' + b')|
            ≤ |max 0 (u + b - a) - (u + b)| + |(u + b) - (u' + b')| := abs_sub_le _ _ _
        _ ≤ 2 * δ + a := by linarith
    · rw [List.forall₂_map_left_iff]
      have htl_nn : ∀ x ∈ l, 0 ≤ x := fun x hx => hw_nn x (List.mem_cons_of_mem _ hx)
      clear hhd hw_nn
      induction htl with
      | nil => exact List.Forall₂.nil
      | cons hxy hrest ih =>
        rename_i x y r r'
        refine List.Forall₂.cons ?_ (ih fun z hz => htl_nn z (List.mem_cons_of_mem _ hz))
        have hx_nn : 0 ≤ x := htl_nn x (by simp)
        have hmax : |max 0 (x - a) - x| ≤ a := by
          rcases le_total x a with hle | hge
          · rw [max_eq_left (by linarith), zero_sub, abs_neg, abs_of_nonneg hx_nn]; exact hle
          · rw [max_eq_right (by linarith), show x - a - x = -a by ring, abs_neg, abs_of_nonneg ha]
        have hδ_nn : 0 ≤ δ := (abs_nonneg _).trans hxy
        calc
          |max 0 (x - a) - y| ≤ |max 0 (x - a) - x| + |x - y| := abs_sub_le _ _ _
          _ ≤ 2 * δ + a := by linarith

private lemma queueStep_scale_local {c : ℝ} (hc : 0 < c) (b a : ℝ) (w : List ℝ) :
    (queueStep b a w).map (· / c) = queueStep (b / c) (a / c) (w.map (· / c)) := by
  have h := runFrom_scale hc (fun _ => a) (fun _ => b) w 1
  simp only [runFrom] at h
  exact h.symm

/-- Clean recursive version of the deterministic multi-interval fluid limit indexed by `jobs : List (ℝ × ℝ)`.
    Each pin `r : Fin j` occurs at step index `start k r`, followed by `len k r` ordinary steps. -/
private lemma runFrom_pins_fluid_tendsto
    {s : ℕ} (hs : 0 < s) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ (j : ℕ) (v : MarkVector j), admissibleMarks v →
      ∀ (w₀ : List ℝ), w₀.length = s → w₀.Pairwise (· ≤ ·) → (∀ u ∈ w₀, 0 ≤ u) →
      ∀ (x : ℕ → ℝ), (∀ᶠ k in atTop, 0 < x k) →
      ∀ (wInit : ℕ → List ℝ), (∀ k, (wInit k).Pairwise (· ≤ ·)) → (∀ k, ∀ u ∈ wInit k, 0 ≤ u) →
        ListLimit (fun k => (wInit k).map (· / x k)) w₀ →
      ∀ (A B : ℕ → ℕ → ℝ), (∀ k m, 0 ≤ A k m) → (∀ k m, 0 ≤ B k m) →
      ∀ (n : ℕ → Fin j → ℕ) (b : ℕ → Fin j → ℝ),
        (∀ᶠ k in atTop, StrictAnti (n k)) →
        (∀ᶠ k in atTop, ∀ i : Fin j, 1 ≤ n k i) →
        (∀ i : Fin j, Tendsto (fun k => (n k i : ℝ) / x k) atTop (𝓝 (v i).1)) →
        (∀ i : Fin j, Tendsto (fun k => b k i / x k) atTop (𝓝 (v i).2)) →
        -- Pinned step indices inside [0, N_k) when j > 0:
        ∀ (totalSteps : ℕ → ℕ),
          (∀ k (hj : 0 < j), totalSteps k = n k ⟨0, hj⟩) →
          (∀ (hj : 0 < j) (i : Fin j),
            ∀ᶠ k in atTop, B k (n k ⟨0, hj⟩ - n k i) = b k i) →
          (∀ (hj : 0 < j) (i : Fin j),
            Tendsto (fun k => A k (n k ⟨0, hj⟩ - n k i) / x k) atTop (𝓝 0)) →
          (∀ (hj : 0 < j) (i : Fin j),
            let segStart : ℕ → ℕ := fun k => n k ⟨0, hj⟩ - n k i + 1
            let segLen : ℕ → ℕ := fun k =>
              if hi : i.1 + 1 < j then n k i - n k ⟨i.1 + 1, hi⟩ - 1 else n k i - 1
            let t_i : ℝ :=
              if hi : i.1 + 1 < j then (v i).1 - (v ⟨i.1 + 1, hi⟩).1 else (v i).1
            Tendsto (fun k => (∑ m ∈ Finset.range (segLen k), A k (segStart k + m)) / x k) atTop (𝓝 t_i) ∧
            (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ m ≤ segLen k,
              |(∑ r ∈ Finset.range m, B k (segStart k + r)) / x k -
                ρ * ((∑ r ∈ Finset.range m, A k (segStart k + r)) / x k)| ≤ ε) ∧
            Tendsto (fun k => maxService (fun r => B k (segStart k + r)) (segLen k) / x k) atTop (𝓝 0)) →
        (j = 0 → ∀ k, totalSteps k = 0) →
        ListLimit (fun k => (runFrom (A k) (B k) (wInit k) (totalSteps k)).map (· / x k))
          (fluidRun ρ (List.ofFn v) w₀) := by
  intro j
  induction j with
  | zero =>
    intro v _ w₀ _ _ _ x _ wInit _ _ hinit A B _ _ _ _ _ _ _ _ totalSteps _ _ _ _ htot0
    simp only [List.ofFn_zero, fluidRun]
    have heq : (fun k => (runFrom (A k) (B k) (wInit k) (totalSteps k)).map (· / x k)) =
        fun k => (wInit k).map (· / x k) := by
      funext k; rw [htot0 rfl k]; rfl
    rw [heq]; exact hinit
  | succ j ih =>
    intro v hv w₀ hw0_len hw0_sorted hw0_nn x hx wInit hwInit_sorted hwInit_nn hinit
      A B hA hB n b hn_anti hn_pos hn_tend hb_tend totalSteps htot hBpin hApin hsegs _
    have hj_pos : 0 < j + 1 := Nat.succ_pos j
    -- Step 1: single pinned step at index 0: queueStep (B k 0) (A k 0) (wInit k)
    have hstep1 : ListLimit (fun k => (runFrom (A k) (B k) (wInit k) 1).map (· / x k))
        (fluidInsert (v 0).2 w₀) := by
      intro ε hε
      have h1 := hinit (ε / 4) (by linarith)
      have h2 := (hb_tend 0).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by linarith))
      have h3 := (hApin hj_pos 0).eventually (Metric.ball_mem_nhds _ (show 0 < ε / 4 by linarith))
      have h4 := hBpin hj_pos 0
      filter_upwards [hx, h1, h2, h3, h4] with k hxk hw_close hb_close ha_close hBp
      have hidx0 : n k ⟨0, hj_pos⟩ - n k 0 = 0 := Nat.sub_self _
      rw [hidx0] at hBp ha_close
      simp only [runFrom, queueStep_scale_local hxk, hBp]
      rw [Real.dist_eq] at hb_close ha_close
      have hqs := queueStep_close_fluidInsert (a := A k 0 / x k) (b := b k 0 / x k) (b' := (v 0).2)
        (δ := ε / 4) (div_nonneg (hA k 0) hxk.le) (div_nonneg (by rw [← hBp]; exact hB k 0) hxk.le)
        (w := (wInit k).map (· / x k)) (w' := w₀)
        (fun u hu => by rcases List.mem_map.mp hu with ⟨y, hy, rfl⟩; exact div_nonneg (hwInit_nn k y hy) hxk.le)
        hw_close hb_close.le
      refine hqs.imp fun {u y} hle => ?_
      rw [sub_zero, abs_of_nonneg (div_nonneg (hA k 0) hxk.le)] at ha_close
      linarith
    -- Step 2: ordinary fluid interval of length segLen0 k starting at step 1
    let segLen0 : ℕ → ℕ := fun k =>
      if hi : 0 + 1 < j + 1 then n k 0 - n k ⟨1, hi⟩ - 1 else n k 0 - 1
    let t0 : ℝ :=
      if hi : 0 + 1 < j + 1 then (v 0).1 - (v ⟨1, hi⟩).1 else (v 0).1
    have ht0_pos : 0 < t0 := by
      dsimp only [t0]
      split_ifs with hi
      · exact sub_pos.mpr (hv.1 (show (0 : Fin (j + 1)) < ⟨1, hi⟩ by simp [Fin.lt_def]))
      · exact (hv.2 0).1
    have hseg0 := hsegs hj_pos 0
    have hins_sorted : (fluidInsert (v 0).2 w₀).Pairwise (· ≤ ·) := by
      cases w₀ with
      | nil => simp [fluidInsert]
      | cons _ _ => exact List.pairwise_insertionSort (· ≤ ·) _
    have hins_ne : fluidInsert (v 0).2 w₀ ≠ [] := by
      intro hnil
      have hlen : (fluidInsert (v 0).2 w₀).length = w₀.length := by
        cases w₀ with
        | nil => rfl
        | cons _ _ => exact (List.perm_insertionSort (· ≤ ·) _).length_eq
      rw [hnil, hw0_len] at hlen; simp at hlen; omega
    have hins_nn : ∀ u ∈ fluidInsert (v 0).2 w₀, 0 ≤ u := by
      cases w₀ with
      | nil => simp [fluidInsert]
      | cons hd tl =>
        intro u hu
        have hmem := (List.perm_insertionSort (· ≤ ·) _).mem_iff.mp hu
        rcases List.mem_cons.mp hmem with rfl | htl
        · exact add_nonneg (hw0_nn hd (by simp)) (hv.2 0).2.le
        · exact hw0_nn u (List.mem_cons_of_mem _ htl)
    have hstep2 : ListLimit (fun k => (runFrom (A k) (B k) (wInit k) (1 + segLen0 k)).map (· / x k))
        (fluidAdvance ρ t0 (fluidInsert (v 0).2 w₀)) := by
      have hrew : ∀ k, runFrom (A k) (B k) (wInit k) (1 + segLen0 k) =
          runFrom (fun r => A k (1 + r)) (fun r => B k (1 + r)) (runFrom (A k) (B k) (wInit k) 1) (segLen0 k) :=
        fun k => runFrom_add (A k) (B k) (wInit k) 1 (segLen0 k)
      simp_rw [hrew]
      have hseg0' : Tendsto (fun k => (∑ m ∈ Finset.range (segLen0 k), A k (1 + m)) / x k) atTop (𝓝 t0) ∧
          (∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ m ≤ segLen0 k,
            |(∑ r ∈ Finset.range m, B k (1 + r)) / x k -
              ρ * ((∑ r ∈ Finset.range m, A k (1 + r)) / x k)| ≤ ε) ∧
          Tendsto (fun k => maxService (fun r => B k (1 + r)) (segLen0 k) / x k) atTop (𝓝 0) := by
        have hstart0 : ∀ k, n k ⟨0, hj_pos⟩ - n k 0 + 1 = 1 := fun k => by
          have : (⟨0, hj_pos⟩ : Fin (j + 1)) = 0 := rfl
          rw [this, Nat.sub_self]
        simpa only [hstart0, Fin.val_zero] using hseg0
      exact runFrom_fluid_tendsto hins_sorted hins_ne hins_nn hρ ht0_pos x hx segLen0
        (fun k => runFrom (A k) (B k) (wInit k) 1)
        (fun k r => A k (1 + r)) (fun k r => B k (1 + r))
        (fun k => runFrom_sorted' (hwInit_sorted k) 1)
        (fun k => runFrom_nonneg_all (hwInit_nn k) 1)
        (fun k r => hA k (1 + r)) (fun k r => hB k (1 + r))
        hstep1 hseg0'.1 hseg0'.2.1 hseg0'.2.2
    -- Step 3: apply IH to the remaining j pins v' = v ∘ Fin.succ!
    let v' : MarkVector j := fun i => v i.succ
    have hv' : admissibleMarks v' :=
      ⟨fun i₁ i₂ hlt => hv.1 (Fin.succ_lt_succ_iff.mpr hlt), fun i => hv.2 i.succ⟩
    have hfluid_step : fluidRun ρ (List.ofFn v) w₀ =
        fluidRun ρ (List.ofFn v') (fluidAdvance ρ t0 (fluidInsert (v 0).2 w₀)) := by
      rw [List.ofFn_succ, fluidRun]
      have hdt : (v 0).1 - ((List.ofFn v').headD (0, 0)).1 = t0 := by
        dsimp only [t0]
        cases j with
        | zero => simp [v']
        | succ j' =>
          simp only [show 0 + 1 < j' + 1 + 1 by omega, ↓reduceDIte]
          rw [List.ofFn_succ, List.headD_cons]
          rfl
      rw [hdt]
    rw [hfluid_step]
    have hadv_len : (fluidAdvance ρ t0 (fluidInsert (v 0).2 w₀)).length = s := by
      unfold fluidAdvance
      rw [List.length_map]
      have : (fluidInsert (v 0).2 w₀).length = w₀.length := by
        cases w₀ with | nil => rfl | cons _ _ => exact (List.perm_insertionSort (· ≤ ·) _).length_eq
      rw [this, hw0_len]
    have hadv_sorted : (fluidAdvance ρ t0 (fluidInsert (v 0).2 w₀)).Pairwise (· ≤ ·) := by
      unfold fluidAdvance
      refine hins_sorted.map _ fun u₁ u₂ hle => ?_
      have h1 := max_le_max_right (waterLevel ρ t0 (fluidInsert (v 0).2 w₀)) hle
      have h2 := max_le_max_right t0 h1
      linarith
    have hadv_nn : ∀ u ∈ fluidAdvance ρ t0 (fluidInsert (v 0).2 w₀), 0 ≤ u := by
      intro u hu; unfold fluidAdvance at hu
      rcases List.mem_map.mp hu with ⟨y, _, rfl⟩
      linarith [le_max_right (max y (waterLevel ρ t0 (fluidInsert (v 0).2 w₀))) t0]
    cases j with
    | zero =>
      -- No remaining pins! totalSteps k = n k 0 = 1 + segLen0 k eventually!
      simp only [List.ofFn_zero, fluidRun]
      intro ε hε
      filter_upwards [hstep2 ε hε, hn_pos] with k hk hpos_k
      have htot_eq : totalSteps k = 1 + segLen0 k := by
        rw [htot k hj_pos]
        dsimp only [segLen0]
        simp only [show ¬ (0 + 1 < 0 + 1) by omega, ↓reduceDIte]
        have h1 : 1 ≤ n k 0 := hpos_k 0
        change n k 0 = 1 + (n k 0 - 1)
        omega
      rwa [htot_eq]
    | succ j' =>
      have hj'_pos : 0 < j' + 1 := Nat.succ_pos j'
      have h0_eq : (⟨0, hj_pos⟩ : Fin (j' + 2)) = 0 := rfl
      have h1_eq : (⟨0, hj'_pos⟩ : Fin (j' + 1)).succ = ⟨1, by omega⟩ := rfl
      let step1 : ℕ → ℕ := fun k => 1 + segLen0 k
      have hstep1_eq : ∀ᶠ k in atTop, step1 k = n k 0 - n k ⟨1, by omega⟩ := by
        filter_upwards [hn_anti] with k hanti
        dsimp only [step1, segLen0]
        simp only [show 0 + 1 < j' + 1 + 1 by omega, ↓reduceDIte]
        have hlt : n k ⟨1, by omega⟩ < n k 0 := hanti (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
        omega
      have hih := ih v' hv' (fluidAdvance ρ t0 (fluidInsert (v 0).2 w₀)) hadv_len hadv_sorted hadv_nn
        x hx (fun k => runFrom (A k) (B k) (wInit k) (step1 k))
        (fun k => runFrom_sorted' (hwInit_sorted k) (step1 k))
        (fun k => runFrom_nonneg_all (hwInit_nn k) (step1 k))
        hstep2
        (fun k r => A k (step1 k + r)) (fun k r => B k (step1 k + r))
        (fun k r => hA k (step1 k + r)) (fun k r => hB k (step1 k + r))
        (fun k i => n k i.succ) (fun k i => b k i.succ)
        (by filter_upwards [hn_anti] with k hk i₁ i₂ hlt; exact hk (Fin.succ_lt_succ_iff.mpr hlt))
        (by filter_upwards [hn_pos] with k hk i; exact hk i.succ)
        (fun i => hn_tend i.succ) (fun i => hb_tend i.succ)
        (fun k => n k ⟨1, by omega⟩) (fun k _ => rfl)
        (fun _ i => by
          filter_upwards [hstep1_eq, hBpin hj_pos i.succ, hn_anti] with k hs1 hBp hanti
          have hle1 : n k i.succ ≤ n k ⟨1, by omega⟩ := hanti.antitone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
          have hlt0 : n k ⟨1, by omega⟩ < n k 0 := hanti (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
          have hidx : step1 k + (n k ⟨1, by omega⟩ - n k i.succ) = n k 0 - n k i.succ := by omega
          rw [h1_eq, hidx]
          simpa only [h0_eq] using hBp)
        (fun _ i => by
          have h1 := hApin hj_pos i.succ
          refine h1.congr' ?_
          filter_upwards [hstep1_eq, hn_anti] with k hs1 hanti
          have hle1 : n k i.succ ≤ n k ⟨1, by omega⟩ := hanti.antitone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
          have hlt0 : n k ⟨1, by omega⟩ < n k 0 := hanti (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
          have hidx : step1 k + (n k ⟨1, by omega⟩ - n k i.succ) = n k 0 - n k i.succ := by omega
          rw [h0_eq, h1_eq, hidx])
        (fun _ i => by
          have hseg := hsegs hj_pos i.succ
          have hidx_ev : ∀ᶠ k in atTop,
              step1 k + (n k ⟨1, by omega⟩ - n k i.succ + 1) = n k 0 - n k i.succ + 1 := by
            filter_upwards [hstep1_eq, hn_anti] with k hs1 hanti
            have hle1 : n k i.succ ≤ n k ⟨1, by omega⟩ := hanti.antitone (Fin.succ_le_succ_iff.mpr (Fin.zero_le i))
            have hlt0 : n k ⟨1, by omega⟩ < n k 0 := hanti (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
            omega
          have hlen_eq : ∀ k,
              (if hi : i.1 + 1 < j' + 1 then n k i.succ - n k (⟨i.1 + 1, hi⟩ : Fin (j' + 1)).succ - 1 else n k i.succ - 1) =
              (if hi : i.succ.1 + 1 < j' + 2 then n k i.succ - n k ⟨i.succ.1 + 1, hi⟩ - 1 else n k i.succ - 1) := fun k => by
            have hval : i.succ.1 = i.1 + 1 := Fin.val_succ i
            by_cases h1 : i.1 + 1 < j' + 1
            · have h2 : i.succ.1 + 1 < j' + 2 := by omega
              simp only [h1, h2, ↓reduceDIte]; rfl
            · have h2 : ¬ (i.succ.1 + 1 < j' + 2) := by omega
              simp only [h1, h2, ↓reduceDIte]
          have ht_eq :
              (if hi : i.1 + 1 < j' + 1 then (v' i).1 - (v' ⟨i.1 + 1, hi⟩).1 else (v' i).1) =
              (if hi : i.succ.1 + 1 < j' + 2 then (v i.succ).1 - (v ⟨i.succ.1 + 1, hi⟩).1 else (v i.succ).1) := by
            have hval : i.succ.1 = i.1 + 1 := Fin.val_succ i
            by_cases h1 : i.1 + 1 < j' + 1
            · have h2 : i.succ.1 + 1 < j' + 2 := by omega
              simp only [h1, h2, ↓reduceDIte]; rfl
            · have h2 : ¬ (i.succ.1 + 1 < j' + 2) := by omega
              simp only [h1, h2, ↓reduceDIte]; rfl
          refine ⟨?_, ?_, ?_⟩
          · rw [ht_eq]
            refine hseg.1.congr' ?_
            filter_upwards [hidx_ev] with k hk
            rw [h0_eq, h1_eq, hlen_eq k]
            simp only [← Nat.add_assoc, hk]
          · intro ε hε
            filter_upwards [hseg.2.1 ε hε, hidx_ev] with k hk hidx m hm
            rw [hlen_eq k] at hm
            rw [h0_eq] at hk
            rw [h1_eq]
            simpa only [← Nat.add_assoc, hidx] using hk m hm
          · refine hseg.2.2.congr' ?_
            filter_upwards [hidx_ev] with k hk
            rw [h0_eq, h1_eq, hlen_eq k]
            simp only [← Nat.add_assoc, hk])
        (fun h0 => absurd h0 (Nat.succ_ne_zero j'))
      intro ε hε
      filter_upwards [hih ε hε, hstep1_eq, hn_anti] with k hk hs1 hanti
      have hlt0 : n k ⟨1, by omega⟩ < n k 0 := hanti (Fin.mk_lt_mk.mpr Nat.zero_lt_one)
      have htot_eq : totalSteps k = step1 k + n k ⟨1, by omega⟩ := by
        rw [htot k hj_pos, h0_eq]; omega
      rw [htot_eq, runFrom_add]
      exact hk

end DeterministicMultiIntervalFluid

section ProbabilisticLLNAndConvergence

/-- If `a_m / m → c` deterministically, then `max_{m ≤ L} |a_m - c * m| / L → 0` as `L → ∞`. -/
private lemma prefix_max_div_tendsto_zero {f : ℕ → ℝ} {c : ℝ}
    (hf : Tendsto (fun m : ℕ => f m / (m : ℝ)) atTop (𝓝 c)) (_hf0 : f 0 = 0) :
    Tendsto (fun L : ℕ =>
      (Finset.range (L + 1)).sup' ⟨0, by simp⟩ (fun m => |f m - c * (m : ℝ)|) / (L : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hev := (Metric.tendsto_atTop.mp hf) (ε / 2) (by linarith)
  rcases hev with ⟨M, hM⟩
  let M' : ℕ := max M 1
  set B0 : ℝ := (Finset.range (M' + 1)).sup' ⟨0, by simp⟩ (fun m => |f m - c * (m : ℝ)|)
  have hB0_nn : 0 ≤ B0 := (abs_nonneg _).trans (Finset.le_sup' (fun m => |f m - c * (m : ℝ)|) (by simp : 0 ∈ Finset.range (M' + 1)))
  obtain ⟨L₀, hL₀⟩ := exists_nat_gt (max (B0 / (ε / 2)) (M' : ℝ))
  refine ⟨max L₀ 1, fun L hL => ?_⟩
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hL_gt : B0 / (ε / 2) < (L : ℝ) := (le_max_left _ _).trans_lt (hL₀.trans_le (by exact_mod_cast (le_max_left L₀ 1 |>.trans hL)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg]
  · rw [div_lt_iff₀ hL_pos]
    have hsup_lt : (Finset.range (L + 1)).sup' ⟨0, by simp⟩ (fun m => |f m - c * (m : ℝ)|) < ε * (L : ℝ) := by
      rw [Finset.sup'_lt_iff]
      intro m hm
      have hm_le : m ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      by_cases hmM : m ≤ M'
      · have hle_B0 : |f m - c * (m : ℝ)| ≤ B0 :=
          Finset.le_sup' (fun r => |f r - c * (r : ℝ)|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hmM))
        have hB0_lt : B0 < (ε / 2) * (L : ℝ) := (div_lt_iff₀' (by linarith : 0 < ε / 2)).mp hL_gt
        linarith
      · have hm_ge : M ≤ m := by omega
        have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
        have hclose := hM m hm_ge
        rw [Real.dist_eq] at hclose
        have hmul : |f m - c * (m : ℝ)| = |f m / (m : ℝ) - c| * (m : ℝ) := by
          calc |f m - c * (m : ℝ)| = |(f m / (m : ℝ) - c) * (m : ℝ)| := by
                rw [sub_mul, div_mul_cancel₀ _ hm_pos.ne']
            _ = |f m / (m : ℝ) - c| * |(m : ℝ)| := abs_mul _ _
            _ = |f m / (m : ℝ) - c| * (m : ℝ) := by rw [abs_of_pos hm_pos]
        have hm_le_L : (m : ℝ) ≤ (L : ℝ) := by exact_mod_cast hm_le
        rw [hmul]
        nlinarith
    exact hsup_lt
  · refine div_nonneg ?_ hL_pos.le
    exact (abs_nonneg _).trans (Finset.le_sup' (fun m => |f m - c * (m : ℝ)|) (by simp : 0 ∈ Finset.range (L + 1)))

/-- For any shifted block `[start, start + L)`, the `(A, B)` pairs have the same joint distribution
    as the reverse-indexed past pairs `(A (-1 - r), B (-1 - r))`. -/
private lemma block_identDistrib_past {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ : ℝ} (h : QueueInput μ A B ρ)
    (start : ℤ) (L : ℕ) :
    IdentDistrib
      (fun ω (p : Fin L ⊕ Fin L) => Sum.elim (fun r : Fin L => A (start + (r.1 : ℤ)) ω)
        (fun r : Fin L => B (start + (r.1 : ℤ)) ω) p)
      (fun ω (p : Fin L ⊕ Fin L) => Sum.elim (fun r : Fin L => A (-(r.1 : ℤ) - 1) ω)
        (fun r : Fin L => B (-(r.1 : ℤ) - 1) ω) p) μ μ := by
  let f₁ : Fin L ⊕ Fin L → ℤ ⊕ ℤ := Sum.map (fun r : Fin L => start + (r.1 : ℤ)) (fun r : Fin L => start + (r.1 : ℤ))
  let f₂ : Fin L ⊕ Fin L → ℤ ⊕ ℤ := Sum.map (fun r : Fin L => -(r.1 : ℤ) - 1) (fun r : Fin L => -(r.1 : ℤ) - 1)
  have hf₁ : Function.Injective f₁ := by
    rintro (r₁ | r₁) (r₂ | r₂) hEq <;> simp only [f₁, Sum.map_inl, Sum.map_inr] at hEq
    · exact congrArg Sum.inl (Fin.ext (by have := Sum.inl.inj hEq; omega))
    · cases hEq
    · cases hEq
    · exact congrArg Sum.inr (Fin.ext (by have := Sum.inr.inj hEq; omega))
  have hf₂ : Function.Injective f₂ := by
    rintro (r₁ | r₁) (r₂ | r₂) hEq <;> simp only [f₂, Sum.map_inl, Sum.map_inr] at hEq
    · exact congrArg Sum.inl (Fin.ext (by have := Sum.inl.inj hEq; omega))
    · cases hEq
    · cases hEq
    · exact congrArg Sum.inr (Fin.ext (by have := Sum.inr.inj hEq; omega))
  have hind₁ := h.independent.precomp hf₁
  have hind₂ := h.independent.precomp hf₂
  have hm₁ : ∀ p : Fin L ⊕ Fin L, Measurable (fun ω => Sum.elim A B (f₁ p) ω) := by
    rintro (r | r) <;> [exact h.measurableA _; exact h.measurableB _]
  have hm₂ : ∀ p : Fin L ⊕ Fin L, Measurable (fun ω => Sum.elim A B (f₂ p) ω) := by
    rintro (r | r) <;> [exact h.measurableA _; exact h.measurableB _]
  have hmap₁ := (iIndepFun_iff_map_fun_eq_pi_map (fun p => (hm₁ p).aemeasurable)).mp hind₁
  have hmap₂ := (iIndepFun_iff_map_fun_eq_pi_map (fun p => (hm₂ p).aemeasurable)).mp hind₂
  have hfun₁ : (fun ω (p : Fin L ⊕ Fin L) => Sum.elim (fun r : Fin L => A (start + (r.1 : ℤ)) ω)
      (fun r : Fin L => B (start + (r.1 : ℤ)) ω) p) = fun ω p => Sum.elim A B (f₁ p) ω := by
    funext ω p; rcases p with r | r <;> rfl
  have hfun₂ : (fun ω (p : Fin L ⊕ Fin L) => Sum.elim (fun r : Fin L => A (-(r.1 : ℤ) - 1) ω)
      (fun r : Fin L => B (-(r.1 : ℤ) - 1) ω) p) = fun ω p => Sum.elim A B (f₂ p) ω := by
    funext ω p; rcases p with r | r <;> rfl
  rw [hfun₁, hfun₂]
  refine ⟨(measurable_pi_lambda _ hm₁).aemeasurable, (measurable_pi_lambda _ hm₂).aemeasurable, ?_⟩
  rw [hmap₁, hmap₂]
  congr 1; funext p
  rcases p with r | r
  · exact (h.sameA _).trans (h.sameA _).symm
  · exact (h.sameB _).trans (h.sameB _).symm

/-- Almost-sure convergence to `0` implies convergence in probability to `0`. -/
private lemma prob_gt_tendsto_zero_of_ae_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Z : ℕ → Ω → ℝ} (hZ : ∀ k, Measurable (Z k))
    (hae : ∀ᵐ ω ∂μ, Tendsto (fun k => Z k ω) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => μ.real {ω | δ < |Z k ω|}) atTop (𝓝 0) := by
  have hrew : ∀ k, μ.real {ω | δ < |Z k ω|} =
      ∫ ω, ({ω | δ < |Z k ω|}).indicator (fun _ => (1 : ℝ)) ω ∂μ := fun k => by
    symm
    exact (MeasureTheory.integral_indicator_const (1 : ℝ)
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hZ k)))).trans (by simp)
  simp_rw [hrew]
  have h0 : (0 : ℝ) = ∫ _ : Ω, (0 : ℝ) ∂μ := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) ?_ (integrable_const 1) ?_ ?_
  · intro k
    exact (measurable_const.indicator
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (hZ k)))).aestronglyMeasurable
  · intro k
    exact ae_of_all _ fun ω => by
      by_cases h : δ < |Z k ω| <;> simp [h]
  · filter_upwards [hae] with ω hω
    have hev : ∀ᶠ k in atTop, |Z k ω| < δ := by
      have := (Metric.tendsto_atTop.mp hω) δ hδ
      rw [Filter.eventually_atTop]
      rcases this with ⟨K, hK⟩
      exact ⟨K, fun k hk => by simpa [Real.dist_eq] using hK k hk⟩
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev] with k hk
    rw [Set.indicator_of_notMem (show ω ∉ {ω | δ < |Z k ω|} from not_lt.mpr hk.le)]

/-- Simultaneous probabilistic LLN on an arbitrary moving block `[start k, start k + L k)`
    whose scaled length `L k / x k → t > 0`. -/
private lemma interval_lln_prob_tendsto_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {ρ α : ℝ} (_hρ : 0 < ρ) (hα : 1 < α)
    (h : QueueInput μ A B ρ) (hF : RegularServiceTail α (tail μ (B 0)))
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    (start : ℕ → ℤ) (L : ℕ → ℕ) {t : ℝ} (ht : 0 < t)
    (hL : Tendsto (fun k => (L k : ℝ) / x k) atTop (𝓝 t))
    {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun k => μ.real {ω |
      δ < |(∑ r ∈ Finset.range (L k), A (start k + (r : ℤ)) ω) / x k - t| ∨
      (∃ m ≤ L k, δ < |(∑ r ∈ Finset.range m, B (start k + (r : ℤ)) ω) / x k -
        ρ * ((∑ r ∈ Finset.range m, A (start k + (r : ℤ)) ω) / x k)|) ∨
      δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k}) atTop (𝓝 0) := by
  have hL_atTop : Tendsto L atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    have h1 := (Metric.tendsto_atTop.mp hL) (t / 2) (by linarith)
    have h2 := (tendsto_atTop.mp hx) (max 1 ((M : ℝ) / (t / 2)))
    rcases h1 with ⟨K₁, hK₁⟩
    rcases Filter.eventually_atTop.mp h2 with ⟨K₂, hK₂⟩
    refine ⟨max K₁ K₂, fun k hk => ?_⟩
    have hxk : 1 ≤ x k := (le_max_left _ _).trans (hK₂ k ((le_max_right K₁ K₂).trans hk))
    have hxk' : (M : ℝ) / (t / 2) ≤ x k := (le_max_right _ _).trans (hK₂ k ((le_max_right K₁ K₂).trans hk))
    have hlk := hK₁ k ((le_max_left K₁ K₂).trans hk)
    rw [Real.dist_eq, abs_lt] at hlk
    have hge : t / 2 < (L k : ℝ) / x k := by linarith
    have hmul : (t / 2) * x k < (L k : ℝ) := (lt_div_iff₀ (by linarith)).mp hge
    have hM_le : (M : ℝ) ≤ (t / 2) * x k := (div_le_iff₀' (by linarith)).mp hxk'
    exact_mod_cast (hM_le.trans hmul.le)
  have hpast_eq_sum : ∀ (f : ℤ → ℝ) (m : ℕ), pastSum f m = ∑ r ∈ Finset.range m, f (-(r : ℤ) - 1) :=
    fun f m => Finset.sum_congr rfl fun r _ => by unfold pastIndex; congr 1; omega
  -- Split into the three events by union bound
  have h1 : Tendsto (fun k => μ.real {ω | δ < |(∑ r ∈ Finset.range (L k), A (start k + (r : ℤ)) ω) / x k - t|})
      atTop (𝓝 0) := by
    -- Compare via IdentDistrib to past_averages_A_ae!
    have hae_A : ∀ᵐ ω ∂μ, Tendsto (fun k =>
        (∑ r ∈ Finset.range (L k), A (-(r : ℤ) - 1) ω) / x k - t) atTop (𝓝 0) := by
      filter_upwards [past_averages_A_ae h] with ω hω
      simp_rw [hpast_eq_sum] at hω
      have hcomp := hω.comp hL_atTop
      have hmul := hcomp.mul hL
      have hsub : Tendsto (fun k =>
          ((∑ r ∈ Finset.range (L k), A (-(r : ℤ) - 1) ω) / (L k : ℝ)) * ((L k : ℝ) / x k) - t)
          atTop (𝓝 (1 * t - t)) := hmul.sub tendsto_const_nhds
      rw [one_mul, sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [hL_atTop.eventually_gt_atTop 0] with k hk
      have hLk_ne : (L k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      rw [div_mul_div_cancel₀ hLk_ne]
    have htend_past := prob_gt_tendsto_zero_of_ae_tendsto (μ := μ)
      (fun k => ((Finset.measurable_sum _ fun r _ => h.measurableA _).div_const _).sub measurable_const)
      hae_A hδ
    refine htend_past.congr fun k => ?_
    let f : (Fin (L k) ⊕ Fin (L k) → ℝ) → ℝ := fun y =>
      (∑ r : Fin (L k), y (Sum.inl r)) / x k - t
    have hf_meas : Measurable f :=
      ((Finset.measurable_sum Finset.univ fun r _ => measurable_pi_apply (Sum.inl r)).div_const (x k)).sub
        measurable_const
    have hid := (block_identDistrib_past h (start k) (L k)).comp hf_meas
    have hsum1 : ∀ ω, (∑ r ∈ Finset.range (L k), A (start k + (r : ℤ)) ω) =
        ∑ r : Fin (L k), A (start k + (r.1 : ℤ)) ω := fun ω => (Fin.sum_univ_eq_sum_range _ _).symm
    have hsum2 : ∀ ω, (∑ r ∈ Finset.range (L k), A (-(r : ℤ) - 1) ω) =
        ∑ r : Fin (L k), A (-(r.1 : ℤ) - 1) ω := fun ω => (Fin.sum_univ_eq_sum_range _ _).symm
    have heq := hid.measure_mem_eq (s := {u : ℝ | δ < |u|})
      (measurableSet_lt measurable_const continuous_abs.measurable)
    simp only [measureReal_def]
    congr 1
    simpa [f, hsum1, hsum2, Set.preimage] using heq.symm
  have h2 : Tendsto (fun k => μ.real {ω | ∃ m ≤ L k,
      δ < |(∑ r ∈ Finset.range m, B (start k + (r : ℤ)) ω) / x k -
        ρ * ((∑ r ∈ Finset.range m, A (start k + (r : ℤ)) ω) / x k)|}) atTop (𝓝 0) := by
    -- Past maximum drift / x k → 0 a.s.
    have hae_drift : ∀ᵐ ω ∂μ, Tendsto (fun k =>
        (Finset.range (L k + 1)).sup' ⟨0, by simp⟩ (fun m =>
          |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) / x k)
        atTop (𝓝 0) := by
      filter_upwards [past_averages_A_ae h, past_averages_B_ae h] with ω hωA hωB
      simp_rw [hpast_eq_sum] at hωA hωB
      have hdiff : Tendsto (fun m : ℕ =>
          ((∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)) / (m : ℝ))
          atTop (𝓝 0) := by
        have h1 := hωB.sub (hωA.const_mul ρ)
        rw [mul_one, sub_self] at h1
        refine h1.congr fun m => by rw [sub_div, mul_div_assoc]
      have hmax := prefix_max_div_tendsto_zero hdiff (by simp)
      have hmul := (hmax.comp hL_atTop).mul hL
      rw [zero_mul] at hmul
      refine hmul.congr' ?_
      filter_upwards [hL_atTop.eventually_gt_atTop 0] with k hk
      have hLk_ne : (L k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
      simp only [Function.comp_apply, zero_mul, sub_zero]
      rw [div_mul_div_cancel₀ hLk_ne]
    have hsup_meas : ∀ k, Measurable (fun ω =>
        (Finset.range (L k + 1)).sup' ⟨0, by simp⟩ (fun m =>
          |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) / x k) := by
      intro k
      have hterm : ∀ m, Measurable (fun ω =>
          |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) := fun m =>
        continuous_abs.measurable.comp
          ((Finset.measurable_sum _ fun r _ => h.measurableB _).sub
            (measurable_const.mul (Finset.measurable_sum _ fun r _ => h.measurableA _)))
      -- Measurability of Finset.sup' via induction on range (N + 1)
      have hfin : ∀ N : ℕ, Measurable (fun ω =>
          (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun m =>
            |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|)) := by
        intro N
        induction N with
        | zero => simp
        | succ N ihN =>
          have heq : ∀ ω, (Finset.range (N + 1 + 1)).sup' ⟨0, by simp⟩ (fun m =>
              |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) =
              max ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun m =>
                |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|))
              |(∑ r ∈ Finset.range (N + 1), B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range (N + 1), A (-(r : ℤ) - 1) ω)| := by
            intro ω
            have hins : (Finset.range (N + 1 + 1)).sup' ⟨0, by simp⟩ (fun m =>
                |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) =
                (insert (N + 1) (Finset.range (N + 1))).sup' (by simp) (fun m =>
                  |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) := by
              refine Finset.sup'_congr _ (Finset.range_add_one) (fun _ _ => rfl)
            rw [hins, Finset.sup'_insert ⟨0, by simp⟩]
            exact max_comm _ _
          simp_rw [heq]
          exact ihN.max (hterm (N + 1))
      exact (hfin (L k)).div_const (x k)
    have htend_past := prob_gt_tendsto_zero_of_ae_tendsto hsup_meas hae_drift hδ
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_past
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hx.eventually_gt_atTop 0] with k hxk
    -- Match the event via IdentDistrib
    let f : (Fin (L k) ⊕ Fin (L k) → ℝ) → ℝ := fun y =>
      (Finset.range (L k + 1)).sup' ⟨0, by simp⟩ (fun m =>
        |(∑ r : Fin (L k), if r.1 < m then y (Sum.inr r) else 0) -
          ρ * (∑ r : Fin (L k), if r.1 < m then y (Sum.inl r) else 0)|) / x k
    have hf_meas : Measurable f := by
      have hterm : ∀ m, Measurable (fun y : Fin (L k) ⊕ Fin (L k) → ℝ =>
          |(∑ r : Fin (L k), if r.1 < m then y (Sum.inr r) else 0) -
            ρ * (∑ r : Fin (L k), if r.1 < m then y (Sum.inl r) else 0)|) := fun m =>
        continuous_abs.measurable.comp
          ((Finset.measurable_sum _ fun r _ => by
              by_cases hr : r.1 < m
              · simp only [hr, ↓reduceIte]; exact measurable_pi_apply _
              · simp only [hr, ↓reduceIte]; exact measurable_const).sub
            (measurable_const.mul (Finset.measurable_sum _ fun r _ => by
              by_cases hr : r.1 < m
              · simp only [hr, ↓reduceIte]; exact measurable_pi_apply _
              · simp only [hr, ↓reduceIte]; exact measurable_const)))
      have hfin : ∀ N : ℕ, Measurable (fun y : Fin (L k) ⊕ Fin (L k) → ℝ =>
          (Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun m =>
            |(∑ r : Fin (L k), if r.1 < m then y (Sum.inr r) else 0) -
              ρ * (∑ r : Fin (L k), if r.1 < m then y (Sum.inl r) else 0)|)) := by
        intro N; induction N with
        | zero => simp
        | succ N ihN =>
          have heq : ∀ y : Fin (L k) ⊕ Fin (L k) → ℝ, (Finset.range (N + 1 + 1)).sup' ⟨0, by simp⟩ (fun m =>
              |(∑ r : Fin (L k), if r.1 < m then y (Sum.inr r) else 0) -
                ρ * (∑ r : Fin (L k), if r.1 < m then y (Sum.inl r) else 0)|) =
              max ((Finset.range (N + 1)).sup' ⟨0, by simp⟩ (fun m =>
                |(∑ r : Fin (L k), if r.1 < m then y (Sum.inr r) else 0) -
                  ρ * (∑ r : Fin (L k), if r.1 < m then y (Sum.inl r) else 0)|))
              |(∑ r : Fin (L k), if r.1 < N + 1 then y (Sum.inr r) else 0) -
                ρ * (∑ r : Fin (L k), if r.1 < N + 1 then y (Sum.inl r) else 0)| := fun y => by
            have hins : (Finset.range (N + 1 + 1)).sup' ⟨0, by simp⟩ (fun m =>
                |(∑ r : Fin (L k), if r.1 < m then y (Sum.inr r) else 0) -
                  ρ * (∑ r : Fin (L k), if r.1 < m then y (Sum.inl r) else 0)|) =
                (insert (N + 1) (Finset.range (N + 1))).sup' (by simp) (fun m =>
                  |(∑ r : Fin (L k), if r.1 < m then y (Sum.inr r) else 0) -
                    ρ * (∑ r : Fin (L k), if r.1 < m then y (Sum.inl r) else 0)|) :=
              Finset.sup'_congr _ (Finset.range_add_one) (fun _ _ => rfl)
            rw [hins, Finset.sup'_insert ⟨0, by simp⟩]; exact max_comm _ _
          simp_rw [heq]; exact ihN.max (hterm (N + 1))
      exact (hfin (L k)).div_const (x k)
    have hsum_eq : ∀ (g : ℕ → ℝ) (m : ℕ), m ≤ L k →
        (∑ r : Fin (L k), if r.1 < m then g r.1 else 0) = ∑ r ∈ Finset.range m, g r := by
      intro g m hm
      rw [Fin.sum_univ_eq_sum_range (fun r => if r < m then g r else 0) (L k),
        ← Finset.sum_filter]
      have hfil : (Finset.range (L k)).filter (· < m) = Finset.range m := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [hfil]
    have hid := (block_identDistrib_past h (start k) (L k)).comp hf_meas
    have hset_eq : {ω | ∃ m ≤ L k,
        δ < |(∑ r ∈ Finset.range m, B (start k + (r : ℤ)) ω) / x k -
          ρ * ((∑ r ∈ Finset.range m, A (start k + (r : ℤ)) ω) / x k)|} =
        {ω | δ < |f (fun p => Sum.elim (fun r : Fin (L k) => A (start k + (r.1 : ℤ)) ω)
          (fun r : Fin (L k) => B (start k + (r.1 : ℤ)) ω) p)|} := by
      ext ω
      simp only [Set.mem_setOf_eq, f, Sum.elim_inr, Sum.elim_inl]
      have hsup_nn : 0 ≤ (Finset.range (L k + 1)).sup' ⟨0, by simp⟩ (fun m =>
          |(∑ r : Fin (L k), if r.1 < m then B (start k + (r.1 : ℤ)) ω else 0) -
            ρ * (∑ r : Fin (L k), if r.1 < m then A (start k + (r.1 : ℤ)) ω else 0)|) / x k :=
        div_nonneg ((abs_nonneg _).trans (Finset.le_sup'
          (f := fun m => |(∑ r : Fin (L k), if r.1 < m then B (start k + (r.1 : ℤ)) ω else 0) -
            ρ * (∑ r : Fin (L k), if r.1 < m then A (start k + (r.1 : ℤ)) ω else 0)|)
          (by simp : 0 ∈ Finset.range (L k + 1)))) hxk.le
      rw [abs_of_nonneg hsup_nn, lt_div_iff₀ hxk, Finset.lt_sup'_iff]
      constructor
      · rintro ⟨m, hm, hgt⟩
        refine ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hm), ?_⟩
        rw [hsum_eq (fun r => B (start k + (r : ℤ)) ω) m hm,
          hsum_eq (fun r => A (start k + (r : ℤ)) ω) m hm]
        rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hxk, lt_div_iff₀ hxk] at hgt
        exact hgt
      · rintro ⟨m, hm, hgt⟩
        have hm' : m ≤ L k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        refine ⟨m, hm', ?_⟩
        rw [hsum_eq (fun r => B (start k + (r : ℤ)) ω) m hm',
          hsum_eq (fun r => A (start k + (r : ℤ)) ω) m hm'] at hgt
        rw [← mul_div_assoc, ← sub_div, abs_div, abs_of_pos hxk, lt_div_iff₀ hxk]
        exact hgt
    have heq := hid.measure_mem_eq (s := {u : ℝ | δ < |u|})
      (measurableSet_lt measurable_const continuous_abs.measurable)
    have hpast_eq : {ω | δ < |f (fun p => Sum.elim (fun r : Fin (L k) => A (-(r.1 : ℤ) - 1) ω)
          (fun r : Fin (L k) => B (-(r.1 : ℤ) - 1) ω) p)|} =
        {ω | δ < |(Finset.range (L k + 1)).sup' ⟨0, by simp⟩ (fun m =>
          |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) / x k|} := by
      ext ω
      simp only [Set.mem_setOf_eq, f, Sum.elim_inr, Sum.elim_inl]
      have hcongr : ∀ m ∈ Finset.range (L k + 1),
          |(∑ r : Fin (L k), if r.1 < m then B (-(r.1 : ℤ) - 1) ω else 0) -
            ρ * (∑ r : Fin (L k), if r.1 < m then A (-(r.1 : ℤ) - 1) ω else 0)| =
          |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)| := by
        intro m hm
        have hm' : m ≤ L k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [hsum_eq (fun r => B (-(r : ℤ) - 1) ω) m hm', hsum_eq (fun r => A (-(r : ℤ) - 1) ω) m hm']
      have hsup_eq : (Finset.range (L k + 1)).sup' ⟨0, by simp⟩ (fun m =>
            |(∑ r : Fin (L k), if r.1 < m then B (-(r.1 : ℤ) - 1) ω else 0) -
              ρ * (∑ r : Fin (L k), if r.1 < m then A (-(r.1 : ℤ) - 1) ω else 0)|) =
          (Finset.range (L k + 1)).sup' ⟨0, by simp⟩ (fun m =>
            |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) :=
        Finset.sup'_congr ⟨0, by simp⟩ rfl hcongr
      rw [hsup_eq]
    rw [measureReal_def, measureReal_def, hset_eq]
    have hmeq : μ {ω | δ < |f (fun p => Sum.elim (fun r : Fin (L k) => A (start k + (r.1 : ℤ)) ω)
        (fun r : Fin (L k) => B (start k + (r.1 : ℤ)) ω) p)|} =
        μ {ω | δ < |(Finset.range (L k + 1)).sup' ⟨0, by simp⟩ (fun m =>
          |(∑ r ∈ Finset.range m, B (-(r : ℤ) - 1) ω) - ρ * (∑ r ∈ Finset.range m, A (-(r : ℤ) - 1) ω)|) / x k|} := by
      rw [← hpast_eq]; simpa [Set.preimage] using heq
    rw [hmeq]
  have h3 : Tendsto (fun k => μ.real {ω | δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k})
      atTop (𝓝 0) := by
    -- Union bound: ≤ (L k / x k) * (x k * F(δ * x k)) → t * 0 = 0
    have hH_zero : Tendsto (fun k => (L k : ℝ) / x k * (H (tail μ (B 0)) (δ * x k) / δ)) atTop (𝓝 0) := by
      have hH := (regularServiceTail_H_tendsto_zero hα (tail_antitone μ (B 0)) hF).comp
        (Filter.Tendsto.const_mul_atTop hδ hx)
      have hdiv := hH.div_const δ
      rw [zero_div] at hdiv
      simpa using hL.mul hdiv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hH_zero
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hx.eventually_gt_atTop 0] with k hxk
    have hsub : {ω | δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k} ⊆
        ⋃ r ∈ Finset.range (L k), {ω | δ * x k < B (start k + (r : ℤ)) ω} := by
      intro ω hω
      rw [Set.mem_setOf_eq, lt_div_iff₀ hxk] at hω
      -- maxService is foldl max 0 over range (L k); if > δ * x k > 0, some r < L k has B > δ * x k
      have hfold : ∀ (m : ℕ) (f : ℕ → ℝ) (y : ℝ), 0 < y → y < maxService f m →
          ∃ r ∈ Finset.range m, y < f r := by
        intro m f y hy
        induction m with
        | zero => simp [maxService]; linarith
        | succ m ih =>
          intro hgt
          have hstep : maxService f (m + 1) = max (maxService f m) (f m) := rfl
          rw [hstep, lt_max_iff] at hgt
          rcases hgt with h1 | h2
          · rcases ih h1 with ⟨r, hr, hlt⟩
            exact ⟨r, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hr)), hlt⟩
          · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), h2⟩
      rcases hfold (L k) (fun r => B (start k + (r : ℤ)) ω) (δ * x k) (mul_pos hδ hxk) hω with ⟨r, hr, hlt⟩
      exact Set.mem_biUnion hr hlt
    have hmeas_le : μ {ω | δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k} ≤
        ∑ r ∈ Finset.range (L k), μ {ω | δ * x k < B (start k + (r : ℤ)) ω} :=
      (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    have heach : ∀ r : ℕ, μ {ω | δ * x k < B (start k + (r : ℤ)) ω} = ENNReal.ofReal (tail μ (B 0) (δ * x k)) := by
      intro r
      have hmap := h.sameB (start k + (r : ℤ))
      have h1 := Measure.map_apply (μ := μ) (s := {u : ℝ | δ * x k < u})
        (h.measurableB (start k + (r : ℤ))) (measurableSet_lt measurable_const measurable_id)
      have h2 := Measure.map_apply (μ := μ) (s := {u : ℝ | δ * x k < u})
        (h.measurableB 0) (measurableSet_lt measurable_const measurable_id)
      rw [hmap] at h1
      have heq : μ {ω | δ * x k < B (start k + (r : ℤ)) ω} = μ {ω | δ * x k < B 0 ω} := h1.symm.trans h2
      rw [heq, tail, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    have hsum_le : μ.real {ω | δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k} ≤
        (L k : ℝ) * tail μ (B 0) (δ * x k) := by
      rw [measureReal_def]
      calc
        (μ {ω | δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k}).toReal
            ≤ (∑ r ∈ Finset.range (L k), μ {ω | δ * x k < B (start k + (r : ℤ)) ω}).toReal :=
              ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun _ _ => measure_ne_top μ _) hmeas_le
        _ = ∑ r ∈ Finset.range (L k), (μ {ω | δ * x k < B (start k + (r : ℤ)) ω}).toReal :=
              ENNReal.toReal_sum fun _ _ => measure_ne_top μ _
        _ = (L k : ℝ) * tail μ (B 0) (δ * x k) := by
              simp_rw [heach, ENNReal.toReal_ofReal (tail_nonneg μ (B 0) _), Finset.sum_const,
                Finset.card_range, nsmul_eq_mul]
    have hrew : (L k : ℝ) * tail μ (B 0) (δ * x k) = (L k : ℝ) / x k * (H (tail μ (B 0)) (δ * x k) / δ) := by
      unfold H; field_simp [hxk.ne', hδ.ne']
    linarith
  -- Combine h1, h2, h3 via union bound
  have hsum_zero : Tendsto (fun k =>
      μ.real {ω | δ < |(∑ r ∈ Finset.range (L k), A (start k + (r : ℤ)) ω) / x k - t|} +
      μ.real {ω | ∃ m ≤ L k, δ < |(∑ r ∈ Finset.range m, B (start k + (r : ℤ)) ω) / x k -
        ρ * ((∑ r ∈ Finset.range m, A (start k + (r : ℤ)) ω) / x k)|} +
      μ.real {ω | δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k}) atTop (𝓝 0) := by
    simpa using (h1.add h2).add h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_zero
    (fun _ => measureReal_nonneg) (fun k => ?_)
  have hsub : {ω | δ < |(∑ r ∈ Finset.range (L k), A (start k + (r : ℤ)) ω) / x k - t| ∨
        (∃ m ≤ L k, δ < |(∑ r ∈ Finset.range m, B (start k + (r : ℤ)) ω) / x k -
          ρ * ((∑ r ∈ Finset.range m, A (start k + (r : ℤ)) ω) / x k)|) ∨
        δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k} =
      ({ω | δ < |(∑ r ∈ Finset.range (L k), A (start k + (r : ℤ)) ω) / x k - t|} ∪
        {ω | ∃ m ≤ L k, δ < |(∑ r ∈ Finset.range m, B (start k + (r : ℤ)) ω) / x k -
          ρ * ((∑ r ∈ Finset.range m, A (start k + (r : ℤ)) ω) / x k)|}) ∪
      {ω | δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k} := by
    ext ω; simp [or_assoc]
  rw [hsub]
  have hu1 := measureReal_union_le (μ := μ)
    ({ω | δ < |(∑ r ∈ Finset.range (L k), A (start k + (r : ℤ)) ω) / x k - t|} ∪
      {ω | ∃ m ≤ L k, δ < |(∑ r ∈ Finset.range m, B (start k + (r : ℤ)) ω) / x k -
        ρ * ((∑ r ∈ Finset.range m, A (start k + (r : ℤ)) ω) / x k)|})
    {ω | δ < maxService (fun r => B (start k + (r : ℤ)) ω) (L k) / x k}
  have hu2 := measureReal_union_le (μ := μ)
    {ω | δ < |(∑ r ∈ Finset.range (L k), A (start k + (r : ℤ)) ω) / x k - t|}
    {ω | ∃ m ≤ L k, δ < |(∑ r ∈ Finset.range m, B (start k + (r : ℤ)) ω) / x k -
      ρ * ((∑ r ∈ Finset.range m, A (start k + (r : ℤ)) ω) / x k)|}
  linarith

/-- Sequential convergence in probability of the scaled pinned delay to `fluidDelay s ρ v`. -/
theorem pinned_delay_tendsto_prob {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s j : ℕ} {ρ α : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hρ : 0 < ρ) (hρs : ρ < (s : ℝ)) (hα : 1 < α)
    (h : QueueInput μ A B ρ) (hF : RegularServiceTail α (tail μ (B 0)))
    {v : MarkVector j} (hv : admissibleMarks v)
    {x : ℕ → ℝ} (hx : Tendsto x atTop atTop)
    {n : ℕ → Fin j → ℕ} {b : ℕ → Fin j → ℝ}
    (hn_tend : ∀ i : Fin j, Tendsto (fun k => (n k i : ℝ) / x k) atTop (𝓝 (v i).1))
    (hb_tend : ∀ i : Fin j, Tendsto (fun k => b k i / x k) atTop (𝓝 (v i).2))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => μ.real {ω | ε < |(runWithPins s hj (n k) (b k)
      (restData s hj (n k) A B ω)).headD 0 / x k - fluidDelay s ρ v|}) atTop (𝓝 0) := by
  haveI : NeZero j := ⟨hj.ne'⟩
  -- Step 1: Extract a single quantitative threshold δ > 0 and K₀ by contradiction from runFrom_pins_fluid_tendsto!
  have hn_anti_ev : ∀ᶠ k in atTop, StrictAnti (n k) := by
    have hpair : ∀ i₁ i₂ : Fin j, i₁ < i₂ → ∀ᶠ k in atTop, n k i₂ < n k i₁ := by
      intro i₁ i₂ hlt
      have hdiff := (hn_tend i₁).sub (hn_tend i₂)
      have hpos : 0 < (v i₁).1 - (v i₂).1 := sub_pos.mpr (hv.1 hlt)
      filter_upwards [hdiff.eventually (lt_mem_nhds hpos), hx.eventually_gt_atTop 0] with k hk hxk
      have : (n k i₂ : ℝ) / x k < (n k i₁ : ℝ) / x k := by linarith
      have hlt' : (n k i₂ : ℝ) < (n k i₁ : ℝ) := (div_lt_div_iff_of_pos_right hxk).mp this
      exact_mod_cast hlt'
    have hfin : ∀ᶠ k in atTop, ∀ p : Fin j × Fin j, p.1 < p.2 → n k p.2 < n k p.1 := by
      rw [Filter.eventually_all]
      intro p
      by_cases hp : p.1 < p.2
      · filter_upwards [hpair p.1 p.2 hp] with k hk _; exact hk
      · exact Eventually.of_forall fun _ h => absurd h hp
    filter_upwards [hfin] with k hk i₁ i₂ hlt; exact hk (i₁, i₂) hlt
  have hn_pos_ev : ∀ᶠ k in atTop, ∀ i : Fin j, 1 ≤ n k i := by
    have heach : ∀ i : Fin j, ∀ᶠ k in atTop, 1 ≤ n k i := by
      intro i
      have hpos : 0 < (v i).1 := (hv.2 i).1
      filter_upwards [(hn_tend i).eventually (lt_mem_nhds (show (v i).1 / 2 < (v i).1 by linarith)),
        hx.eventually_gt_atTop (2 / (v i).1)] with k h1 h2
      have hxk : 0 < x k := (by positivity : (0 : ℝ) < 2 / (v i).1).trans h2
      have hmul : ((v i).1 / 2) * x k < (n k i : ℝ) := (lt_div_iff₀ hxk).mp h1
      have hgt1 : 1 < ((v i).1 / 2) * x k := by
        have hmul2 := mul_lt_mul_of_pos_left h2 (show (0 : ℝ) < (v i).1 / 2 by linarith)
        have hcancel : (v i).1 / 2 * (2 / (v i).1) = 1 := by field_simp [hpos.ne']
        linarith
      have : (1 : ℝ) < (n k i : ℝ) := hgt1.trans hmul
      exact_mod_cast this.le
    exact Filter.eventually_all.mpr heach
  have hb_pos_ev : ∀ᶠ k in atTop, ∀ i : Fin j, 0 ≤ b k i := by
    have heach : ∀ i : Fin j, ∀ᶠ k in atTop, 0 ≤ b k i := by
      intro i
      filter_upwards [(hb_tend i).eventually (lt_mem_nhds (hv.2 i).2), hx.eventually_gt_atTop 0] with k h1 h2
      exact (div_pos_iff_of_pos_right h2).mp h1 |>.le
    exact Filter.eventually_all.mpr heach
  -- Define deterministic good condition parameterized by (k, δ) on RestSpace s (n k 0)
  let segStart : ℕ → Fin j → ℕ := fun k i => n k ⟨0, hj⟩ - n k i + 1
  let segLen : ℕ → Fin j → ℕ := fun k i =>
    if hi : i.1 + 1 < j then n k i - n k ⟨i.1 + 1, hi⟩ - 1 else n k i - 1
  let segDur : Fin j → ℝ := fun i =>
    if hi : i.1 + 1 < j then (v i).1 - (v ⟨i.1 + 1, hi⟩).1 else (v i).1
  let GoodRest (k : ℕ) (δ : ℝ) (r : RestSpace s (n k ⟨0, hj⟩)) : Prop :=
    (List.ofFn r.1).Pairwise (· ≤ ·) ∧
    (∀ u ∈ List.ofFn r.1, 0 ≤ u) ∧
    (∀ c : Fin s, r.1 c ≤ δ * x k) ∧
    (∀ m : Fin (n k ⟨0, hj⟩), 0 ≤ r.2.1 m ∧ 0 ≤ r.2.2 m) ∧
    (∀ i : Fin j, ∀ hidx : n k ⟨0, hj⟩ - n k i < n k ⟨0, hj⟩, r.2.1 ⟨n k ⟨0, hj⟩ - n k i, hidx⟩ ≤ δ * x k) ∧
    (∀ i : Fin j,
      |(∑ m ∈ Finset.range (segLen k i),
        if hm : segStart k i + m < n k ⟨0, hj⟩ then r.2.1 ⟨segStart k i + m, hm⟩ else 0) / x k - segDur i| ≤ δ ∧
      (∀ m ≤ segLen k i,
        |(∑ q ∈ Finset.range m,
          if hq : segStart k i + q < n k ⟨0, hj⟩ then r.2.2 ⟨segStart k i + q, hq⟩ else 0) / x k -
          ρ * ((∑ q ∈ Finset.range m,
            if hq : segStart k i + q < n k ⟨0, hj⟩ then r.2.1 ⟨segStart k i + q, hq⟩ else 0) / x k)| ≤ δ) ∧
      maxService (fun q => if hq : segStart k i + q < n k ⟨0, hj⟩ then r.2.2 ⟨segStart k i + q, hq⟩ else 0)
        (segLen k i) / x k ≤ δ)
  -- Extract (δ > 0, K₀) such that ∀ k ≥ K₀, GoodRest k δ r → |headD / x k - fluidDelay s ρ v| ≤ ε
  have hquant : ∃ δ : ℝ, 0 < δ ∧ ∃ K₀ : ℕ, ∀ k ≥ K₀, ∀ r : RestSpace s (n k ⟨0, hj⟩),
      GoodRest k δ r → |(runWithPins s hj (n k) (b k) r).headD 0 / x k - fluidDelay s ρ v| ≤ ε := by
    by_contra hno
    push Not at hno
    -- For each m : ℕ, choose k_m ≥ m and r_m with GoodRest (k_m) (1 / (m + 1)) r_m violating ε
    have hchoose : ∀ m : ℕ, ∃ k ≥ m, ∃ r : RestSpace s (n k ⟨0, hj⟩),
        GoodRest k (1 / ((m : ℝ) + 1)) r ∧
        ε < |(runWithPins s hj (n k) (b k) r).headD 0 / x k - fluidDelay s ρ v| := by
      intro m
      rcases hno (1 / ((m : ℝ) + 1)) (by positivity) m with ⟨k, hk, r, hr, hviol⟩
      exact ⟨k, hk, r, hr, hviol⟩
    choose kSeq hkSeq rSeq hrGood hrViol using hchoose
    have hk_atTop : Tendsto kSeq atTop atTop :=
      tendsto_atTop_atTop.mpr fun M => ⟨M, fun m hm => hm.trans (hkSeq m)⟩
    have hx_sub : ∀ᶠ m in atTop, 0 < x (kSeq m) := (hx.comp hk_atTop).eventually_gt_atTop 0
    have hn_anti_sub : ∀ᶠ m in atTop, StrictAnti (n (kSeq m)) := hk_atTop.eventually hn_anti_ev
    have hn_pos_sub : ∀ᶠ m in atTop, ∀ i : Fin j, 1 ≤ n (kSeq m) i := hk_atTop.eventually hn_pos_ev
    have hb_pos_sub : ∀ᶠ m in atTop, ∀ i : Fin j, 0 ≤ b (kSeq m) i := hk_atTop.eventually hb_pos_ev
    have hinv_tend : Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    -- Apply runFrom_pins_fluid_tendsto along kSeq!
    let A' : ℕ → ℕ → ℝ := fun m t => if ht : t < n (kSeq m) ⟨0, hj⟩ then (rSeq m).2.1 ⟨t, ht⟩ else 0
    let B' : ℕ → ℕ → ℝ := fun m t => overrideB hj (n (kSeq m)) (b (kSeq m)) (rSeq m).2.2 t
    have hA'_nn : ∀ m t, 0 ≤ A' m t := fun m t => by
      dsimp only [A']; split_ifs with ht
      · exact ((hrGood m).2.2.2.1 ⟨t, ht⟩).1
      · exact le_rfl
    have hB'_nn : ∀ᶠ m in atTop, ∀ t, 0 ≤ B' m t := by
      filter_upwards [hb_pos_sub] with m hbm t
      dsimp only [B', overrideB]
      split_ifs with h1 h2
      · exact hbm (Classical.choose h1)
      · exact ((hrGood m).2.2.2.1 ⟨t, h2⟩).2
      · exact le_rfl
    -- Replace B' by max 0 (B' m t) so ∀ m t, 0 ≤ B'' m t (agrees eventually!)
    let B'' : ℕ → ℕ → ℝ := fun m t => max 0 (B' m t)
    have hlim := runFrom_pins_fluid_tendsto hs hρ j v hv (List.replicate s 0)
      (by simp) (List.pairwise_replicate.mpr (Or.inr le_rfl)) (fun u hu => by simp [List.mem_replicate.mp hu])
      (fun m => x (kSeq m)) hx_sub (fun m => List.ofFn (rSeq m).1)
      (fun m => (hrGood m).1) (fun m => (hrGood m).2.1)
      (by
        intro η hη
        filter_upwards [hinv_tend.eventually (gt_mem_nhds hη), hx_sub] with m hm hxm
        rw [List.forall₂_iff_get]
        refine ⟨by simp, fun idx h1 h2 => ?_⟩
        simp only [List.get_eq_getElem, List.getElem_map, List.getElem_ofFn, List.getElem_replicate, sub_zero]
        have hnn : 0 ≤ (rSeq m).1 ⟨idx, by simpa using h1⟩ :=
          (hrGood m).2.1 _ (List.mem_ofFn.mpr ⟨⟨idx, by simpa using h1⟩, rfl⟩)
        rw [abs_of_nonneg (div_nonneg hnn hxm.le), div_le_iff₀ hxm]
        have hle := (hrGood m).2.2.1 ⟨idx, by simpa using h1⟩
        exact hle.trans (mul_le_mul_of_nonneg_right hm.le hxm.le))
      A' B'' hA'_nn (fun _ _ => le_max_left _ _)
      (fun m => n (kSeq m)) (fun m => b (kSeq m))
      hn_anti_sub hn_pos_sub
      (fun i => (hn_tend i).comp hk_atTop) (fun i => (hb_tend i).comp hk_atTop)
      (fun m => n (kSeq m) ⟨0, hj⟩) (fun _ _ => rfl)
      (fun _ i => by
        filter_upwards [hn_anti_sub, hb_pos_sub] with m hanti hbm
        have hle : n (kSeq m) i ≤ n (kSeq m) ⟨0, hj⟩ := hanti.antitone (Fin.zero_le i)
        have hex : ∃ r : Fin j, (n (kSeq m) ⟨0, hj⟩ - n (kSeq m) i) + n (kSeq m) r = n (kSeq m) ⟨0, hj⟩ :=
          ⟨i, Nat.sub_add_cancel hle⟩
        have huniq : Classical.choose hex = i := by
          have hspec := Classical.choose_spec hex
          exact hanti.injective (by omega)
        dsimp only [B'', B', overrideB]
        rw [dif_pos hex, huniq, max_eq_right (hbm i)])
      (fun _ i => by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend
          (by filter_upwards [hx_sub] with m hxm; exact div_nonneg (hA'_nn m _) hxm.le) ?_
        filter_upwards [hn_anti_sub, hn_pos_sub, hx_sub] with m hanti hpos hxm
        have hle : n (kSeq m) i ≤ n (kSeq m) ⟨0, hj⟩ := hanti.antitone (Fin.zero_le i)
        have hidx : n (kSeq m) ⟨0, hj⟩ - n (kSeq m) i < n (kSeq m) ⟨0, hj⟩ := by
          have := hpos i; omega
        dsimp only [A']
        rw [dif_pos hidx, div_le_iff₀ hxm]
        exact (hrGood m).2.2.2.2.1 i hidx)
      (fun _ i => by
        -- On the ordinary segment [segStart, segStart + segLen), no index is pinned so B'' agrees with r.2.2!
        have hB_agree : ∀ᶠ m in atTop, ∀ q < segLen (kSeq m) i,
            B'' m (segStart (kSeq m) i + q) =
              if hq : segStart (kSeq m) i + q < n (kSeq m) ⟨0, hj⟩ then (rSeq m).2.2 ⟨segStart (kSeq m) i + q, hq⟩ else 0 := by
          filter_upwards [hn_anti_sub, hn_pos_sub, hb_pos_sub] with m hanti hpos hbm q hq
          have hle0 : n (kSeq m) i ≤ n (kSeq m) ⟨0, hj⟩ := hanti.antitone (Fin.zero_le i)
          have hlt_N : segStart (kSeq m) i + q < n (kSeq m) ⟨0, hj⟩ := by
            dsimp only [segStart, segLen] at hq ⊢
            split_ifs at hq with hi
            · have := hpos ⟨i.1 + 1, hi⟩; omega
            · have := hpos i; omega
          have hnot_pin : ¬ ∃ r : Fin j, (segStart (kSeq m) i + q) + n (kSeq m) r = n (kSeq m) ⟨0, hj⟩ := by
            rintro ⟨r, hr⟩
            dsimp only [segStart, segLen] at hq hr
            by_cases hri : r.1 ≤ i.1
            · have hge : n (kSeq m) i ≤ n (kSeq m) r := hanti.antitone hri
              omega
            · have hi : i.1 + 1 < j := by omega
              simp only [hi, ↓reduceDIte] at hq
              have hle_next : n (kSeq m) r ≤ n (kSeq m) ⟨i.1 + 1, hi⟩ :=
                hanti.antitone (show (⟨i.1 + 1, hi⟩ : Fin j) ≤ r by exact Nat.succ_le_of_lt (not_le.mp hri))
              omega
          dsimp only [B'', B', overrideB]
          rw [dif_neg hnot_pin, dif_pos hlt_N, max_eq_right ((hrGood m).2.2.2.1 ⟨_, hlt_N⟩).2]
        refine ⟨?_, ?_, ?_⟩
        · rw [Metric.tendsto_atTop]
          intro η hη
          rcases (Metric.tendsto_atTop.mp hinv_tend) η hη with ⟨M, hM⟩
          refine ⟨M, fun m hm => ?_⟩
          have h1 := ((hrGood m).2.2.2.2.2 i).1
          have h2 := hM m hm
          rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at h2
          rw [Real.dist_eq]
          exact h1.trans_lt h2
        · intro η hη
          filter_upwards [hinv_tend.eventually (gt_mem_nhds hη), hB_agree] with m hm hBag q hq
          have hsum_B : ∑ r ∈ Finset.range q, B'' m (segStart (kSeq m) i + r) =
              ∑ r ∈ Finset.range q, if hr : segStart (kSeq m) i + r < n (kSeq m) ⟨0, hj⟩ then
                (rSeq m).2.2 ⟨segStart (kSeq m) i + r, hr⟩ else 0 :=
            Finset.sum_congr rfl fun r hr => hBag r ((Finset.mem_range.mp hr).trans_le hq)
          rw [hsum_B]
          exact (((hrGood m).2.2.2.2.2 i).2.1 q hq).trans hm.le
        · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv_tend
            (by filter_upwards [hx_sub] with m hxm; exact div_nonneg (maxService_nonneg _ _) hxm.le) ?_
          filter_upwards [hB_agree] with m hBag
          have hmax_eq : maxService (fun r => B'' m (segStart (kSeq m) i + r)) (segLen (kSeq m) i) =
              maxService (fun r => if hr : segStart (kSeq m) i + r < n (kSeq m) ⟨0, hj⟩ then
                (rSeq m).2.2 ⟨segStart (kSeq m) i + r, hr⟩ else 0) (segLen (kSeq m) i) := by
            have hcongr : ∀ (L' : ℕ) (f₁ f₂ : ℕ → ℝ), (∀ r < L', f₁ r = f₂ r) → maxService f₁ L' = maxService f₂ L' := by
              intro L' f₁ f₂ hf; induction L' with
              | zero => rfl
              | succ L' ihL =>
                have h1 : ∀ f : ℕ → ℝ, maxService f (L' + 1) = max (maxService f L') (f L') := fun _ => rfl
                rw [h1 f₁, h1 f₂, ihL (fun r hr => hf r (Nat.lt_succ_of_lt hr)), hf L' (Nat.lt_succ_self L')]
            exact hcongr _ _ _ hBag
          rw [hmax_eq]
          exact ((hrGood m).2.2.2.2.2 i).2.2)
      (fun h0 => absurd h0 hj.ne')
    -- Now hlim gives |(runWithPins ...).headD 0 / x (kSeq m) - fluidDelay s ρ v| ≤ ε eventually, contradicting hrViol!
    have hclose := hlim ε hε
    have hfalse : ∀ᶠ m : ℕ in atTop, False := by
      filter_upwards [hclose, hB'_nn, hx_sub] with m hlist hBnn hxm
      have hrun_eq : runFrom (A' m) (B'' m) (List.ofFn (rSeq m).1) (n (kSeq m) ⟨0, hj⟩) =
          runWithPins s hj (n (kSeq m)) (b (kSeq m)) (rSeq m) := by
        unfold runWithPins
        refine runFrom_congr _ (fun _ _ => rfl) (fun t _ => ?_)
        dsimp only [B'', B']
        exact max_eq_right (hBnn t)
      rw [hrun_eq] at hlist
      have hhd_le : ∀ {l₁ l₂ : List ℝ}, List.Forall₂ (fun a b => |a - b| ≤ ε) (l₁.map (· / x (kSeq m))) l₂ →
          |l₁.headD 0 / x (kSeq m) - l₂.headD 0| ≤ ε := by
        intro l₁ l₂ hl
        cases l₁ with
        | nil =>
          cases l₂ with
          | nil => simp [hε.le]
          | cons _ _ => cases hl
        | cons hd₁ tl₁ =>
          cases l₂ with
          | nil => cases hl
          | cons hd₂ tl₂ =>
            simp only [List.map_cons, List.forall₂_cons] at hl
            exact hl.1
      exact absurd (hrViol m) (not_lt.mpr (hhd_le hlist))
    exact hfalse.exists.elim fun _ hf => hf
  -- Step 2: Now use the extracted (δ > 0, K₀) to show μ.real {¬ GoodRest k δ (restData ...)} → 0!
  rcases hquant with ⟨δ, hδ, K₀, hK₀⟩
  have hgood_fail : Tendsto (fun k => μ.real {ω | ¬ GoodRest k δ (restData s hj (n k) A B ω)}) atTop (𝓝 0) := by
    -- Event A: initial stationary vector fails sorted / nonneg / ≤ δ x k
    have hinit_tend : Tendsto (fun k => μ.real {ω |
        ¬ ((List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω))).Pairwise (· ≤ ·) ∧
           (∀ u ∈ List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω)), 0 ≤ u) ∧
           (∀ c : Fin s, emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω) c ≤ δ * x k))}) atTop (𝓝 0) := by
      -- By emptyLimitVec_shift_ae, W_0 is sorted and nonneg a.s.
      have h0_sorted_nn : ∀ᵐ ω ∂μ,
          (List.ofFn (emptyLimitVec s (fun i => A i ω) (fun i => B i ω))).Pairwise (· ≤ ·) ∧
          (∀ u ∈ List.ofFn (emptyLimitVec s (fun i => A i ω) (fun i => B i ω)), 0 ≤ u) := by
        filter_upwards [emptyLimitVec_shift_ae s ρ A B hs hρs h] with ω hsh
        rw [hsh]
        cases List.ofFn (emptyLimitVec s (fun i => A (i - 1) ω) (fun i => B (i - 1) ω)) with
        | nil => simp [queueStep]
        | cons hd tl =>
          refine ⟨List.pairwise_insertionSort (· ≤ ·) _, fun u hu => ?_⟩
          have hmem := (List.perm_insertionSort (· ≤ ·) _).mem_iff.mp hu
          rcases List.mem_map.mp hmem with ⟨_, _, rfl⟩
          exact le_max_left _ _
      -- Shift 0 exceedance probability → 0 as x k → ∞
      have h0_exceed : Tendsto (fun k => μ.real {ω | ∃ c : Fin s, δ * x k < emptyLimitVec s (fun i => A i ω) (fun i => B i ω) c})
          atTop (𝓝 0) := by
        have hcomp : ∀ c : Fin s, Tendsto (fun k =>
            μ.real {ω | δ < |(emptyLimitVec s (fun i => A i ω) (fun i => B i ω) c) / x k|}) atTop (𝓝 0) := by
          intro c
          refine prob_gt_tendsto_zero_of_ae_tendsto (μ := μ)
            (fun k => ((measurable_pi_apply c).comp
              (measurable_emptyLimitVec s A B (fun i _ => h.measurableA i) (fun i _ => h.measurableB i))).div_const _)
            (ae_of_all _ fun ω => tendsto_const_nhds.div_atTop hx) hδ
        have hsum_zero : Tendsto (fun k => ∑ c : Fin s,
            μ.real {ω | δ < |(emptyLimitVec s (fun i => A i ω) (fun i => B i ω) c) / x k|}) atTop (𝓝 0) := by
          simpa using tendsto_finsetSum Finset.univ fun c _ => hcomp c
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
          (Eventually.of_forall fun _ => measureReal_nonneg) ?_
        filter_upwards [hx.eventually_gt_atTop 0] with k hxk
        have hsub : {ω | ∃ c : Fin s, δ * x k < emptyLimitVec s (fun i => A i ω) (fun i => B i ω) c} ⊆
            ⋃ c ∈ (Finset.univ : Finset (Fin s)),
              {ω | δ < |(emptyLimitVec s (fun i => A i ω) (fun i => B i ω) c) / x k|} := by
          intro ω ⟨c, hc⟩
          refine Set.mem_biUnion (Finset.mem_univ c) ?_
          have hdiv : δ < emptyLimitVec s (fun i => A i ω) (fun i => B i ω) c / x k := (lt_div_iff₀ hxk).mpr hc
          exact hdiv.trans_le (le_abs_self _)
        exact (measureReal_mono hsub (measure_ne_top μ _)).trans (measureReal_biUnion_finset_le _ _)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0_exceed
        (fun _ => measureReal_nonneg) (fun k => ?_)
      -- IdentDistrib maps shifted bad event to shift-0 bad event!
      let S_bad : Set (Fin s → ℝ) :=
        {w | ¬ ((List.ofFn w).Pairwise (· ≤ ·) ∧ (∀ u ∈ List.ofFn w, 0 ≤ u) ∧ (∀ c : Fin s, w c ≤ δ * x k))}
      have hS_meas : MeasurableSet S_bad := by
        have h1 : MeasurableSet {w : Fin s → ℝ | (List.ofFn w).Pairwise (· ≤ ·)} := by
          have heq : {w : Fin s → ℝ | (List.ofFn w).Pairwise (· ≤ ·)} =
              ⋂ i₁ : Fin s, ⋂ i₂ : Fin s, ⋂ (_ : i₁ < i₂), {w : Fin s → ℝ | w i₁ ≤ w i₂} := by
            ext w; simp [List.pairwise_ofFn]
          rw [heq]
          exact MeasurableSet.iInter fun i₁ => MeasurableSet.iInter fun i₂ => MeasurableSet.iInter fun _ =>
            measurableSet_le (measurable_pi_apply i₁) (measurable_pi_apply i₂)
        have h2 : MeasurableSet {w : Fin s → ℝ | ∀ u ∈ List.ofFn w, 0 ≤ u} := by
          have heq : {w : Fin s → ℝ | ∀ u ∈ List.ofFn w, 0 ≤ u} = ⋂ c : Fin s, {w : Fin s → ℝ | 0 ≤ w c} := by
            ext w; simp [List.mem_ofFn]
          rw [heq]
          exact MeasurableSet.iInter fun c => measurableSet_le measurable_const (measurable_pi_apply c)
        have h3 : MeasurableSet {w : Fin s → ℝ | ∀ c : Fin s, w c ≤ δ * x k} := by
          have heq : {w : Fin s → ℝ | ∀ c : Fin s, w c ≤ δ * x k} =
              ⋂ c : Fin s, {w : Fin s → ℝ | w c ≤ δ * x k} := by
            ext w; simp
          rw [heq]
          exact MeasurableSet.iInter fun c => measurableSet_le (measurable_pi_apply c) measurable_const
        exact (h1.inter (h2.inter h3)).compl
      have hid := emptyLimitVec_shift_nat_identDistrib s h (n k ⟨0, hj⟩)
      have hmeq := hid.measure_mem_eq hS_meas
      rw [measureReal_def, measureReal_def]
      change (μ ((fun ω => emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
        (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω)) ⁻¹' S_bad)).toReal ≤ _
      rw [hmeq]
      refine ENNReal.toReal_mono (measure_ne_top μ _) ?_
      refine measure_mono_ae ?_
      filter_upwards [h0_sorted_nn] with ω ⟨hsort, hnn⟩ hbad
      simp only [S_bad] at hbad
      push Not at hbad
      exact hbad hsort hnn
    -- Event B: nonnegativity of A and B on [-(n k 0), -1] holds a.s.
    have hAB_nn_ae : ∀ k, μ.real {ω | ¬ ∀ m : Fin (n k ⟨0, hj⟩),
        0 ≤ (restData s hj (n k) A B ω).2.1 m ∧ 0 ≤ (restData s hj (n k) A B ω).2.2 m} = 0 := by
      intro k
      have hae : ∀ᵐ ω ∂μ, ∀ m : Fin (n k ⟨0, hj⟩),
          0 ≤ (restData s hj (n k) A B ω).2.1 m ∧ 0 ≤ (restData s hj (n k) A B ω).2.2 m := by
        rw [ae_all_iff]
        intro m
        filter_upwards [h.nonnegativeA (-(n k ⟨0, hj⟩ : ℤ) + (m.1 : ℤ)),
          h.nonnegativeB (-(n k ⟨0, hj⟩ : ℤ) + (m.1 : ℤ))] with ω hAm hBm
        refine ⟨hAm, ?_⟩
        dsimp only [restData]
        split_ifs
        · exact le_rfl
        · exact hBm
      rw [measureReal_def, measure_mono_null (fun ω hω => hω) (by simpa [ae_iff] using hae), ENNReal.toReal_zero]
    -- Event C: pinned gaps A(-(n k i)) > δ * x k
    have hpinA_tend : ∀ i : Fin j, Tendsto (fun k => μ.real {ω | δ * x k < A (-(n k i : ℤ)) ω}) atTop (𝓝 0) := by
      intro i
      have h0 : Tendsto (fun k => μ.real {ω | δ < |A 0 ω / x k|}) atTop (𝓝 0) :=
        prob_gt_tendsto_zero_of_ae_tendsto (fun k => (h.measurableA 0).div_const _)
          (ae_of_all _ fun ω => tendsto_const_nhds.div_atTop hx) hδ
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
        (Eventually.of_forall fun _ => measureReal_nonneg) ?_
      filter_upwards [hx.eventually_gt_atTop 0] with k hxk
      have hsame := (h.identDistribA (-(n k i : ℤ))).measure_mem_eq
        (s := {u : ℝ | δ * x k < u}) (measurableSet_lt measurable_const measurable_id)
      rw [measureReal_def, measureReal_def]
      change (μ (A (-(n k i : ℤ)) ⁻¹' {u : ℝ | δ * x k < u})).toReal ≤ _
      rw [hsame]
      refine ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun ω hω => ?_)
      have hdiv : δ < A 0 ω / x k := (lt_div_iff₀ hxk).mpr hω
      exact hdiv.trans_le (le_abs_self _)
    -- Event D: each ordinary interval i : Fin j fails the δ-LLN condition
    have hseg_tend : ∀ i : Fin j, Tendsto (fun k => μ.real {ω |
        δ < |(∑ m ∈ Finset.range (segLen k i),
          if hm : segStart k i + m < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + m, hm⟩ else 0) / x k - segDur i| ∨
        (∃ m ≤ segLen k i,
          δ < |(∑ q ∈ Finset.range m,
            if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) / x k -
            ρ * ((∑ q ∈ Finset.range m,
              if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + q, hq⟩ else 0) / x k)|) ∨
        δ < maxService (fun q => if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0)
          (segLen k i) / x k}) atTop (𝓝 0) := by
      intro i
      have ht_pos : 0 < segDur i := by
        dsimp only [segDur]; split_ifs with hi
        · exact sub_pos.mpr (hv.1 (show i < ⟨i.1 + 1, hi⟩ by simp [Fin.lt_def]))
        · exact (hv.2 i).1
      have hL_tend : Tendsto (fun k => (segLen k i : ℝ) / x k) atTop (𝓝 (segDur i)) := by
        dsimp only [segLen, segDur]
        split_ifs with hi
        · have hdiff := (hn_tend i).sub (hn_tend ⟨i.1 + 1, hi⟩)
          have hsub := hdiff.sub (tendsto_const_nhds.div_atTop hx : Tendsto (fun k => (1 : ℝ) / x k) atTop (𝓝 0))
          rw [sub_zero] at hsub
          refine hsub.congr' ?_
          filter_upwards [hn_anti_ev, hn_pos_ev] with k hanti hpos
          have hlt : n k ⟨i.1 + 1, hi⟩ < n k i := hanti (show i < ⟨i.1 + 1, hi⟩ by simp [Fin.lt_def])
          have hcast : ((n k i - n k ⟨i.1 + 1, hi⟩ - 1 : ℕ) : ℝ) = (n k i : ℝ) - (n k ⟨i.1 + 1, hi⟩ : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast, sub_div, sub_div]
        · have hsub := (hn_tend i).sub (tendsto_const_nhds.div_atTop hx : Tendsto (fun k => (1 : ℝ) / x k) atTop (𝓝 0))
          rw [sub_zero] at hsub
          refine hsub.congr' ?_
          filter_upwards [hn_pos_ev] with k hpos
          have h1 : 1 ≤ n k i := hpos i
          rw [Nat.cast_sub h1, Nat.cast_one, sub_div]
      have hlln := interval_lln_prob_tendsto_zero hρ hα h hF hx
        (fun k => -(n k ⟨0, hj⟩ : ℤ) + (segStart k i : ℤ)) (fun k => segLen k i) ht_pos hL_tend hδ
      refine hlln.congr' ?_
      filter_upwards [hn_anti_ev, hn_pos_ev] with k hanti hpos
      have hle0 : n k i ≤ n k ⟨0, hj⟩ := hanti.antitone (Fin.zero_le i)
      -- On q < segLen k i, restData.2.1 and restData.2.2 agree with A and B at -(n k 0) + segStart + q!
      have hA_eq : ∀ q < segLen k i, ∀ ω,
          (if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + q, hq⟩ else 0) =
            A (-(n k ⟨0, hj⟩ : ℤ) + (segStart k i : ℤ) + (q : ℤ)) ω := by
        intro q hq ω
        have hlt_N : segStart k i + q < n k ⟨0, hj⟩ := by
          dsimp only [segStart, segLen] at hq ⊢
          split_ifs at hq with hi
          · have := hpos ⟨i.1 + 1, hi⟩; omega
          · have := hpos i; omega
        rw [dif_pos hlt_N]
        dsimp only [restData]
        congr 1; push_cast; ring
      have hB_eq : ∀ q < segLen k i, ∀ ω,
          (if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) =
            B (-(n k ⟨0, hj⟩ : ℤ) + (segStart k i : ℤ) + (q : ℤ)) ω := by
        intro q hq ω
        have hlt_N : segStart k i + q < n k ⟨0, hj⟩ := by
          dsimp only [segStart, segLen] at hq ⊢
          split_ifs at hq with hi
          · have := hpos ⟨i.1 + 1, hi⟩; omega
          · have := hpos i; omega
        have hnot_pin : ¬ ∃ r : Fin j, (segStart k i + q) + n k r = n k ⟨0, hj⟩ := by
          rintro ⟨r, hr⟩
          dsimp only [segStart, segLen] at hq hr
          by_cases hri : r.1 ≤ i.1
          · have hge : n k i ≤ n k r := hanti.antitone hri; omega
          · have hi : i.1 + 1 < j := by omega
            simp only [hi, ↓reduceDIte] at hq
            have hle_next : n k r ≤ n k ⟨i.1 + 1, hi⟩ :=
              hanti.antitone (show (⟨i.1 + 1, hi⟩ : Fin j) ≤ r by exact Nat.succ_le_of_lt (not_le.mp hri))
            omega
        rw [dif_pos hlt_N]
        dsimp only [restData]
        rw [if_neg hnot_pin]
        congr 1; push_cast; ring
      congr 1
      ext ω
      simp only [Set.mem_setOf_eq]
      have hsumA : ∀ m ≤ segLen k i,
          (∑ q ∈ Finset.range m, if hq : segStart k i + q < n k ⟨0, hj⟩ then
            (restData s hj (n k) A B ω).2.1 ⟨segStart k i + q, hq⟩ else 0) =
          ∑ q ∈ Finset.range m, A (-(n k ⟨0, hj⟩ : ℤ) + (segStart k i : ℤ) + (q : ℤ)) ω := fun m hm =>
        Finset.sum_congr rfl fun q hq => hA_eq q ((Finset.mem_range.mp hq).trans_le hm) ω
      have hsumB : ∀ m ≤ segLen k i,
          (∑ q ∈ Finset.range m, if hq : segStart k i + q < n k ⟨0, hj⟩ then
            (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) =
          ∑ q ∈ Finset.range m, B (-(n k ⟨0, hj⟩ : ℤ) + (segStart k i : ℤ) + (q : ℤ)) ω := fun m hm =>
        Finset.sum_congr rfl fun q hq => hB_eq q ((Finset.mem_range.mp hq).trans_le hm) ω
      have hmaxB : maxService (fun q => if hq : segStart k i + q < n k ⟨0, hj⟩ then
            (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) (segLen k i) =
          maxService (fun q => B (-(n k ⟨0, hj⟩ : ℤ) + (segStart k i : ℤ) + (q : ℤ)) ω) (segLen k i) := by
        have hcongr : ∀ (L' : ℕ) (f₁ f₂ : ℕ → ℝ), (∀ r < L', f₁ r = f₂ r) → maxService f₁ L' = maxService f₂ L' := by
          intro L' f₁ f₂ hf; induction L' with
          | zero => rfl
          | succ L' ihL =>
            have h1 : ∀ f : ℕ → ℝ, maxService f (L' + 1) = max (maxService f L') (f L') := fun _ => rfl
            rw [h1 f₁, h1 f₂, ihL (fun r hr => hf r (Nat.lt_succ_of_lt hr)), hf L' (Nat.lt_succ_self L')]
        exact hcongr _ _ _ fun q hq => hB_eq q hq ω
      rw [hsumA (segLen k i) le_rfl, hmaxB]
      refine or_congr Iff.rfl (or_congr (exists_congr fun m => and_congr_right fun hm => ?_) Iff.rfl)
      rw [hsumA m hm, hsumB m hm]
    -- Combine all four pieces by union bound!
    have htotal_zero : Tendsto (fun k =>
        μ.real {ω | ¬ ((List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω))).Pairwise (· ≤ ·) ∧
           (∀ u ∈ List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω)), 0 ≤ u) ∧
           (∀ c : Fin s, emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω) c ≤ δ * x k))} +
        μ.real {ω | ¬ ∀ m : Fin (n k ⟨0, hj⟩),
          0 ≤ (restData s hj (n k) A B ω).2.1 m ∧ 0 ≤ (restData s hj (n k) A B ω).2.2 m} +
        (∑ i : Fin j, μ.real {ω | δ * x k < A (-(n k i : ℤ)) ω}) +
        (∑ i : Fin j, μ.real {ω |
          δ < |(∑ m ∈ Finset.range (segLen k i),
            if hm : segStart k i + m < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + m, hm⟩ else 0) / x k - segDur i| ∨
          (∃ m ≤ segLen k i,
            δ < |(∑ q ∈ Finset.range m,
              if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) / x k -
              ρ * ((∑ q ∈ Finset.range m,
                if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + q, hq⟩ else 0) / x k)|) ∨
          δ < maxService (fun q => if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0)
            (segLen k i) / x k})) atTop (𝓝 0) := by
      have hB0 : Tendsto (fun k => μ.real {ω | ¬ ∀ m : Fin (n k ⟨0, hj⟩),
          0 ≤ (restData s hj (n k) A B ω).2.1 m ∧ 0 ≤ (restData s hj (n k) A B ω).2.2 m}) atTop (𝓝 0) := by
        simp_rw [hAB_nn_ae]; exact tendsto_const_nhds
      have hC0 : Tendsto (fun k => ∑ i : Fin j, μ.real {ω | δ * x k < A (-(n k i : ℤ)) ω}) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ => hpinA_tend i
      have hD0 : Tendsto (fun k => ∑ i : Fin j, μ.real {ω |
          δ < |(∑ m ∈ Finset.range (segLen k i),
            if hm : segStart k i + m < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + m, hm⟩ else 0) / x k - segDur i| ∨
          (∃ m ≤ segLen k i,
            δ < |(∑ q ∈ Finset.range m,
              if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) / x k -
              ρ * ((∑ q ∈ Finset.range m,
                if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + q, hq⟩ else 0) / x k)|) ∨
          δ < maxService (fun q => if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0)
            (segLen k i) / x k}) atTop (𝓝 0) := by
        simpa using tendsto_finsetSum Finset.univ fun i _ => hseg_tend i
      simpa using ((hinit_tend.add hB0).add hC0).add hD0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htotal_zero
      (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    filter_upwards [hn_anti_ev, hn_pos_ev] with k hanti hpos
    have hsub : {ω | ¬ GoodRest k δ (restData s hj (n k) A B ω)} ⊆
        (({ω | ¬ ((List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω))).Pairwise (· ≤ ·) ∧
           (∀ u ∈ List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω)), 0 ≤ u) ∧
           (∀ c : Fin s, emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω) c ≤ δ * x k))} ∪
          {ω | ¬ ∀ m : Fin (n k ⟨0, hj⟩),
            0 ≤ (restData s hj (n k) A B ω).2.1 m ∧ 0 ≤ (restData s hj (n k) A B ω).2.2 m}) ∪
          (⋃ i ∈ (Finset.univ : Finset (Fin j)), {ω | δ * x k < A (-(n k i : ℤ)) ω})) ∪
          (⋃ i ∈ (Finset.univ : Finset (Fin j)), {ω |
            δ < |(∑ m ∈ Finset.range (segLen k i),
              if hm : segStart k i + m < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + m, hm⟩ else 0) / x k - segDur i| ∨
            (∃ m ≤ segLen k i,
              δ < |(∑ q ∈ Finset.range m,
                if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) / x k -
                ρ * ((∑ q ∈ Finset.range m,
                  if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + q, hq⟩ else 0) / x k)|) ∨
            δ < maxService (fun q => if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0)
              (segLen k i) / x k}) := by
      intro ω hnot
      by_contra hmem
      simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_univ,
        not_or, not_exists, not_lt, not_not, true_imp_iff] at hmem
      apply hnot
      rcases hmem with ⟨⟨⟨⟨h1, h2, h3⟩, h4⟩, h5⟩, h6⟩
      refine ⟨h1, h2, h3, h4, ?_, ?_⟩
      · intro i hidx
        dsimp only [restData]
        have hle : n k i ≤ n k ⟨0, hj⟩ := hanti.antitone (Fin.zero_le i)
        have hEq : -(n k ⟨0, hj⟩ : ℤ) + ((n k ⟨0, hj⟩ - n k i : ℕ) : ℤ) = -(n k i : ℤ) := by omega
        rw [hEq]
        exact h5 i
      · intro i
        rcases h6 i with ⟨h6a, h6b, h6c⟩
        exact ⟨h6a, fun m hm => not_lt.mp fun hlt => h6b m ⟨hm, hlt⟩, h6c⟩
    have h1 := measureReal_mono hsub (measure_ne_top μ _)
    have h2 := measureReal_union_le (μ := μ)
      (({ω | ¬ ((List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω))).Pairwise (· ≤ ·) ∧
           (∀ u ∈ List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω)), 0 ≤ u) ∧
           (∀ c : Fin s, emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω) c ≤ δ * x k))} ∪
          {ω | ¬ ∀ m : Fin (n k ⟨0, hj⟩),
            0 ≤ (restData s hj (n k) A B ω).2.1 m ∧ 0 ≤ (restData s hj (n k) A B ω).2.2 m}) ∪
          (⋃ i ∈ (Finset.univ : Finset (Fin j)), {ω | δ * x k < A (-(n k i : ℤ)) ω}))
      (⋃ i ∈ (Finset.univ : Finset (Fin j)), {ω |
        δ < |(∑ m ∈ Finset.range (segLen k i),
          if hm : segStart k i + m < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + m, hm⟩ else 0) / x k - segDur i| ∨
        (∃ m ≤ segLen k i,
          δ < |(∑ q ∈ Finset.range m,
            if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) / x k -
            ρ * ((∑ q ∈ Finset.range m,
              if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + q, hq⟩ else 0) / x k)|) ∨
        δ < maxService (fun q => if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0)
          (segLen k i) / x k})
    have h3 := measureReal_union_le (μ := μ)
      ({ω | ¬ ((List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω))).Pairwise (· ≤ ·) ∧
           (∀ u ∈ List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω)), 0 ≤ u) ∧
           (∀ c : Fin s, emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω) c ≤ δ * x k))} ∪
          {ω | ¬ ∀ m : Fin (n k ⟨0, hj⟩),
            0 ≤ (restData s hj (n k) A B ω).2.1 m ∧ 0 ≤ (restData s hj (n k) A B ω).2.2 m})
      (⋃ i ∈ (Finset.univ : Finset (Fin j)), {ω | δ * x k < A (-(n k i : ℤ)) ω})
    have h4 := measureReal_union_le (μ := μ)
      {ω | ¬ ((List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω))).Pairwise (· ≤ ·) ∧
           (∀ u ∈ List.ofFn (emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω)), 0 ≤ u) ∧
           (∀ c : Fin s, emptyLimitVec s (fun i => A (i - (n k ⟨0, hj⟩ : ℤ)) ω)
            (fun i => B (i - (n k ⟨0, hj⟩ : ℤ)) ω) c ≤ δ * x k))}
      {ω | ¬ ∀ m : Fin (n k ⟨0, hj⟩),
        0 ≤ (restData s hj (n k) A B ω).2.1 m ∧ 0 ≤ (restData s hj (n k) A B ω).2.2 m}
    have h5 := measureReal_biUnion_finset_le (μ := μ) (Finset.univ : Finset (Fin j))
      (fun i => {ω | δ * x k < A (-(n k i : ℤ)) ω})
    have h6 := measureReal_biUnion_finset_le (μ := μ) (Finset.univ : Finset (Fin j))
      (fun i => {ω |
        δ < |(∑ m ∈ Finset.range (segLen k i),
          if hm : segStart k i + m < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + m, hm⟩ else 0) / x k - segDur i| ∨
        (∃ m ≤ segLen k i,
          δ < |(∑ q ∈ Finset.range m,
            if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0) / x k -
            ρ * ((∑ q ∈ Finset.range m,
              if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.1 ⟨segStart k i + q, hq⟩ else 0) / x k)|) ∨
        δ < maxService (fun q => if hq : segStart k i + q < n k ⟨0, hj⟩ then (restData s hj (n k) A B ω).2.2 ⟨segStart k i + q, hq⟩ else 0)
          (segLen k i) / x k})
    linarith
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgood_fail
    (Eventually.of_forall fun _ => measureReal_nonneg) ?_
  filter_upwards [Filter.eventually_ge_atTop K₀] with k hk
  refine measureReal_mono fun ω hω hgood => ?_
  exact not_lt_of_ge (hK₀ k hk (restData s hj (n k) A B ω) hgood) hω

end ProbabilisticLLNAndConvergence

section CompactUniformConvergence

/-- Uniform convergence to `1` of the pinned delay exceedance probability on any compact subset
    of `{v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v}`. -/
theorem pinned_delay_uniform_gt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s j : ℕ} {ρ α : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hρ : 0 < ρ) (hρs : ρ < (s : ℝ)) (hα : 1 < α)
    (h : QueueInput μ A B ρ) (hF : RegularServiceTail α (tail μ (B 0)))
    {K : Set (MarkVector j)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ {v : MarkVector j | admissibleMarks v ∧ 1 < fluidDelay s ρ v})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ (n : Fin j → ℕ) (b : Fin j → ℝ),
      (fun i : Fin j => ((n i : ℝ) / x, b i / x)) ∈ K →
      1 - ε ≤ μ.real {ω | x < (runWithPins s hj n b (restData s hj n A B ω)).headD 0} := by
  by_contra hno
  rw [Filter.not_eventually] at hno
  -- Extract a sequence x_k → ∞, (n_k, b_k) with scaled vector in K and prob < 1 - ε
  have hchoose : ∀ k : ℕ, ∃ x ≥ (k : ℝ) + 1, ∃ (n : Fin j → ℕ) (b : Fin j → ℝ),
      (fun i : Fin j => ((n i : ℝ) / x, b i / x)) ∈ K ∧
      μ.real {ω | x < (runWithPins s hj n b (restData s hj n A B ω)).headD 0} < 1 - ε := by
    intro k
    have hfreq := Filter.frequently_atTop.mp hno ((k : ℝ) + 1)
    rcases hfreq with ⟨x, hx, hnot⟩
    push Not at hnot
    rcases hnot with ⟨n, b, hmem, hlt⟩
    exact ⟨x, hx, n, b, hmem, hlt⟩
  choose xSeq hxSeq nSeq bSeq hmemSeq hltSeq using hchoose
  obtain ⟨v, hvK, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hmemSeq
  have hv_adm : admissibleMarks v := (hK_sub hvK).1
  have hv_gt : 1 < fluidDelay s ρ v := (hK_sub hvK).2
  have hx_sub : Tendsto (fun k => xSeq (φ k)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M => by
      obtain ⟨N, hN⟩ := exists_nat_ge M
      refine ⟨N, fun k hk => ?_⟩
      have h1 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      linarith [hxSeq (φ k)]
  have hn_tend : ∀ i : Fin j, Tendsto (fun k => (nSeq (φ k) i : ℝ) / xSeq (φ k)) atTop (𝓝 (v i).1) := fun i =>
    (continuous_fst.comp (continuous_apply i : Continuous fun u : MarkVector j => u i)).continuousAt.tendsto.comp hφ_tend
  have hb_tend : ∀ i : Fin j, Tendsto (fun k => bSeq (φ k) i / xSeq (φ k)) atTop (𝓝 (v i).2) := fun i =>
    (continuous_snd.comp (continuous_apply i : Continuous fun u : MarkVector j => u i)).continuousAt.tendsto.comp hφ_tend
  set gap : ℝ := (fluidDelay s ρ v - 1) / 2
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  have hprob := pinned_delay_tendsto_prob hs hj hρ hρs hα h hF hv_adm hx_sub hn_tend hb_tend hgap_pos
  have hev := hprob.eventually (gt_mem_nhds hε)
  have hpos_ev := hx_sub.eventually_gt_atTop 0
  rcases (hev.and hpos_ev).exists with ⟨k, hsmall, hxk⟩
  -- Whenever |(headD / x) - fluidDelay| ≤ gap, headD / x > 1, so x < headD!
  have hcompl : {ω | (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
      (restData s hj (nSeq (φ k)) A B ω)).headD 0 ≤ xSeq (φ k)} ⊆
      {ω | gap < |(runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0 / xSeq (φ k) - fluidDelay s ρ v|} := by
    intro ω hle
    have hdiv : (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0 / xSeq (φ k) ≤ 1 := (div_le_one hxk).mpr hle
    have hneg : fluidDelay s ρ v - (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0 / xSeq (φ k) > gap := by dsimp only [gap]; linarith
    change gap < |(runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
      (restData s hj (nSeq (φ k)) A B ω)).headD 0 / xSeq (φ k) - fluidDelay s ρ v|
    rw [abs_sub_comm]
    exact hneg.trans_le (le_abs_self _)
  have hmeas_lt : MeasurableSet {ω | xSeq (φ k) < (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
      (restData s hj (nSeq (φ k)) A B ω)).headD 0} :=
    measurableSet_lt measurable_const
      ((measurable_runWithPins_headD s hj (nSeq (φ k))).comp
        (measurable_const.prodMk (measurable_restData h s hj (nSeq (φ k)))))
  have hsum1 : μ.real {ω | xSeq (φ k) < (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0} +
      μ.real {ω | (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0 ≤ xSeq (φ k)} = 1 := by
    have hcomp_eq : {ω | (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0 ≤ xSeq (φ k)} =
        {ω | xSeq (φ k) < (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
          (restData s hj (nSeq (φ k)) A B ω)).headD 0}ᶜ := by
      ext ω; simp [not_lt]
    rw [hcomp_eq, probReal_compl_eq_one_sub hmeas_lt]
    ring
  have hle_small : μ.real {ω | (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
      (restData s hj (nSeq (φ k)) A B ω)).headD 0 ≤ xSeq (φ k)} < ε :=
    (measureReal_mono hcompl).trans_lt hsmall
  linarith [hltSeq (φ k)]

/-- Uniform convergence to `0` of the pinned delay exceedance probability on any compact subset
    of `{v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v < 1}`. -/
theorem pinned_delay_uniform_lt_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {A B : ℤ → Ω → ℝ} {s j : ℕ} {ρ α : ℝ}
    (hs : 0 < s) (hj : 0 < j) (hρ : 0 < ρ) (hρs : ρ < (s : ℝ)) (hα : 1 < α)
    (h : QueueInput μ A B ρ) (hF : RegularServiceTail α (tail μ (B 0)))
    {K : Set (MarkVector j)} (hK_comp : IsCompact K)
    (hK_sub : K ⊆ {v : MarkVector j | admissibleMarks v ∧ fluidDelay s ρ v < 1})
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, ∀ (n : Fin j → ℕ) (b : Fin j → ℝ),
      (fun i : Fin j => ((n i : ℝ) / x, b i / x)) ∈ K →
      μ.real {ω | x < (runWithPins s hj n b (restData s hj n A B ω)).headD 0} ≤ ε := by
  by_contra hno
  rw [Filter.not_eventually] at hno
  have hchoose : ∀ k : ℕ, ∃ x ≥ (k : ℝ) + 1, ∃ (n : Fin j → ℕ) (b : Fin j → ℝ),
      (fun i : Fin j => ((n i : ℝ) / x, b i / x)) ∈ K ∧
      ε < μ.real {ω | x < (runWithPins s hj n b (restData s hj n A B ω)).headD 0} := by
    intro k
    have hfreq := Filter.frequently_atTop.mp hno ((k : ℝ) + 1)
    rcases hfreq with ⟨x, hx, hnot⟩
    push Not at hnot
    rcases hnot with ⟨n, b, hmem, hgt⟩
    exact ⟨x, hx, n, b, hmem, hgt⟩
  choose xSeq hxSeq nSeq bSeq hmemSeq hgtSeq using hchoose
  obtain ⟨v, hvK, φ, hφ_mono, hφ_tend⟩ := hK_comp.tendsto_subseq hmemSeq
  have hv_adm : admissibleMarks v := (hK_sub hvK).1
  have hv_lt : fluidDelay s ρ v < 1 := (hK_sub hvK).2
  have hx_sub : Tendsto (fun k => xSeq (φ k)) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M => by
      obtain ⟨N, hN⟩ := exists_nat_ge M
      refine ⟨N, fun k hk => ?_⟩
      have h1 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk.trans (hφ_mono.id_le k)
      linarith [hxSeq (φ k)]
  have hn_tend : ∀ i : Fin j, Tendsto (fun k => (nSeq (φ k) i : ℝ) / xSeq (φ k)) atTop (𝓝 (v i).1) := fun i =>
    (continuous_fst.comp (continuous_apply i : Continuous fun u : MarkVector j => u i)).continuousAt.tendsto.comp hφ_tend
  have hb_tend : ∀ i : Fin j, Tendsto (fun k => bSeq (φ k) i / xSeq (φ k)) atTop (𝓝 (v i).2) := fun i =>
    (continuous_snd.comp (continuous_apply i : Continuous fun u : MarkVector j => u i)).continuousAt.tendsto.comp hφ_tend
  set gap : ℝ := (1 - fluidDelay s ρ v) / 2
  have hgap_pos : 0 < gap := by dsimp only [gap]; linarith
  have hprob := pinned_delay_tendsto_prob hs hj hρ hρs hα h hF hv_adm hx_sub hn_tend hb_tend hgap_pos
  have hev := hprob.eventually (gt_mem_nhds hε)
  have hpos_ev := hx_sub.eventually_gt_atTop 0
  rcases (hev.and hpos_ev).exists with ⟨k, hsmall, hxk⟩
  have hsub : {ω | xSeq (φ k) < (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
      (restData s hj (nSeq (φ k)) A B ω)).headD 0} ⊆
      {ω | gap < |(runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0 / xSeq (φ k) - fluidDelay s ρ v|} := by
    intro ω hlt
    have hdiv : 1 < (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0 / xSeq (φ k) := (one_lt_div hxk).mpr hlt
    have hpos : gap < (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
        (restData s hj (nSeq (φ k)) A B ω)).headD 0 / xSeq (φ k) - fluidDelay s ρ v := by
      dsimp only [gap]; linarith
    exact hpos.trans_le (le_abs_self _)
  have hle_small : μ.real {ω | xSeq (φ k) < (runWithPins s hj (nSeq (φ k)) (bSeq (φ k))
      (restData s hj (nSeq (φ k)) A B ω)).headD 0} < ε :=
    (measureReal_mono hsub).trans_lt hsmall
  linarith [hgtSeq (φ k)]

end CompactUniformConvergence

end

end FossHalfLoad

#print axioms FossHalfLoad.pinned_event_measure_eq_integral
#print axioms FossHalfLoad.pinned_delay_tendsto_prob
#print axioms FossHalfLoad.pinned_delay_uniform_gt_one
#print axioms FossHalfLoad.pinned_delay_uniform_lt_one


