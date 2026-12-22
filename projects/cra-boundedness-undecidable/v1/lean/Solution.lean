import Source
import Compression
import RegexDFA
import Mathlib.Tactic.IntervalCases

namespace Solution

open Challenge (Expr Row Edge Code Admissible Bounded)
open Counter (Op atom Runs)
open Streaming (Update updId updSink updField updSlack1 updSlack2 updSep updScale
  outNonAccept outAccept)
open BinaryCRA (OpDFA MacroState Sym macroSize macroToNat natToMacro binSize
  binEdge binOut rowOf compileDFA bitNat boolToNat natToBool actToNat natToAct
  opToNat natToOp natToSym)
open RegexDFA (exists_opDFA prefixDFA prefixDFA_accepts_iff)

/-! ### Round-trip helpers for finite macro indices -/

private theorem boolToNat_natToBool {n : ℕ} (h : n < 2) :
    boolToNat (natToBool n) = n := by
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> rfl

private theorem actToNat_natToAct {n : ℕ} (h : n < 8) :
    actToNat (natToAct n) = n := by
  interval_cases n <;> decide

private theorem opToNat_natToOp {n : ℕ} (h : n < 6) :
    opToNat (natToOp n) = n := by
  interval_cases n <;> decide

private theorem macroToNat_natToMacro {N m : ℕ} (hm : m < macroSize N) :
    macroToNat (natToMacro N m) = m := by
  dsimp only [natToMacro]
  by_cases h1 : m < 32 * N
  · rw [dite_eq_left_of_eq_true (eq_true h1)]
    dsimp only [macroToNat]
    rw [boolToNat_natToBool (by omega), boolToNat_natToBool (by omega),
      actToNat_natToAct (by omega)]
    omega
  · rw [dite_eq_right_of_eq_false (eq_false h1)]
    by_cases h2 : m < 224 * N
    · rw [dite_eq_left_of_eq_true (eq_true h2)]
      dsimp only [macroToNat]
      rw [opToNat_natToOp (by omega), boolToNat_natToBool (by omega),
        boolToNat_natToBool (by omega), actToNat_natToAct (by omega)]
      omega
    · rw [dite_eq_right_of_eq_false (eq_false h2)]
      by_cases h3 : m < 416 * N
      · rw [dite_eq_left_of_eq_true (eq_true h3)]
        dsimp only [macroToNat]
        rw [opToNat_natToOp (by omega), boolToNat_natToBool (by omega),
          boolToNat_natToBool (by omega), actToNat_natToAct (by omega)]
        omega
      · rw [dite_eq_right_of_eq_false (eq_false h3)]
        by_cases h4 : m < 416 * N + 8
        · rw [ite_eq_left_iff.mpr (fun h => absurd h4 h)]
          dsimp only [macroToNat]
          rw [actToNat_natToAct (by omega)]
          omega
        · rw [ite_eq_right_iff.mpr (fun h => absurd h h4)]
          dsimp only [macroToNat, macroSize] at hm ⊢
          omega

/-! ### Constant lookup tables for updates, outputs, and fixed DFA transitions -/

def allUpdates : List Update :=
  [updId, updSink, updField false, updField true, updSlack1, updSlack2] ++
  (List.range 8).map (fun a => updScale (natToAct a)) ++
  (List.range 48).map (fun x => updSep (natToOp (x / 8)) (natToAct (x % 8)))

def allOutputs : List (Expr 12) :=
  outNonAccept :: (List.range 8).map (fun a => outAccept (natToAct a))

def actStepTable : List ℕ :=
  (List.range 48).map fun x => actToNat ((natToAct (x % 8)).step (natToOp (x / 8)))

def stepTable (D : OpDFA) : List ℕ :=
  (List.range (6 * D.size)).map fun x =>
    if h : x / 6 < D.size then (D.step ⟨x / 6, h⟩ (natToOp (x % 6))).val else 0

def accTable (D : OpDFA) : List Bool :=
  (List.range D.size).map fun j =>
    if h : j < D.size then D.accept ⟨j, h⟩ else false

private theorem allUpdates_scale {a : ℕ} (ha : a < 8) :
    allUpdates.getD (6 + a) updSink = updScale (natToAct a) := by
  interval_cases a <;> rfl

private theorem allUpdates_sep {o a : ℕ} (ho : o < 6) (ha : a < 8) :
    allUpdates.getD (14 + (8 * o + a)) updSink = updSep (natToOp o) (natToAct a) := by
  have hlen1 : ([updId, updSink, updField false, updField true, updSlack1, updSlack2] ++
      (List.range 8).map (fun a => updScale (natToAct a))).length = 14 := by decide
  rw [List.getD_eq_getElem?_getD]
  unfold allUpdates
  rw [List.getElem?_append_right (by rw [hlen1]; omega), hlen1]
  have hsub : 14 + (8 * o + a) - 14 = 8 * o + a := by omega
  rw [hsub, List.getElem?_map, List.getElem?_range (by omega)]
  have hdiv : (8 * o + a) / 8 = o := by omega
  have hmod : (8 * o + a) % 8 = a := by omega
  simp [hdiv, hmod]

private theorem allOutputs_accept {a : ℕ} (ha : a < 8) :
    allOutputs.getD (1 + a) outNonAccept = outAccept (natToAct a) := by
  interval_cases a <;> rfl

private theorem actStepTable_getD {o a : ℕ} (ho : o < 6) (ha : a < 8) :
    actStepTable.getD (8 * o + a) 0 = actToNat ((natToAct a).step (natToOp o)) := by
  rw [List.getD_eq_getElem?_getD]
  unfold actStepTable
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  have hdiv : (8 * o + a) / 8 = o := by omega
  have hmod : (8 * o + a) % 8 = a := by omega
  simp [hdiv, hmod]

private theorem stepTable_getD (D : OpDFA) {j c : ℕ} (hj : j < D.size) (hc : c < 6) :
    (stepTable D).getD (6 * j + c) 0 = (D.step ⟨j, hj⟩ (natToOp c)).val := by
  rw [List.getD_eq_getElem?_getD]
  unfold stepTable
  rw [List.getElem?_map, List.getElem?_range (by omega)]
  have hdiv : (6 * j + c) / 6 = j := by omega
  have hmod : (6 * j + c) % 6 = c := by omega
  simp [hdiv, hmod, hj]

private theorem accTable_getD (D : OpDFA) {j : ℕ} (hj : j < D.size) :
    (accTable D).getD j false = D.accept ⟨j, hj⟩ := by
  rw [List.getD_eq_getElem?_getD]
  unfold accTable
  rw [List.getElem?_map, List.getElem?_range hj]
  simp [hj]

/-! ### Pure arithmetic row builder matching `rowOf (prefixDFA D k hk)` -/

def prefixStepNat (stepTbl : List ℕ) (dSize k q c : ℕ) : ℕ :=
  if q < k then
    if c == 0 then q + 1 else k + dSize
  else if q < k + dSize then
    k + stepTbl.getD (6 * (q - k) + c) 0
  else
    k + dSize

def prefixAcceptNat (accTbl : List Bool) (dSize k q : ℕ) : Bool :=
  decide (k ≤ q) && decide (q < k + dSize) && accTbl.getD (q - k) false

def guardNat (c z0Nat z1Nat : ℕ) : Bool :=
  if c == 4 then z0Nat == 0
  else if c == 5 then z1Nat == 0
  else true

def rawTarget (stepTbl : List ℕ) (accTbl : List Bool) (dSize : ℕ) (b : Bool) (k idx : ℕ) : ℕ :=
  let N := k + dSize + 1
  let m := idx / 15
  let p := idx % 15
  let sinkTarget := 15 * (416 * N + 8)
  if p < 7 then
    15 * m + (2 * p + 1 + bitNat b)
  else
    let c := 2 * (p - 7) + bitNat b
    if m < 32 * N then
      let q := m / 32
      let z0Nat := (m % 32) / 16
      let z1Nat := (m % 16) / 8
      let a := m % 8
      if c < 6 then
        if guardNat c z0Nat z1Nat then
          let q' := prefixStepNat stepTbl dSize k q c
          15 * (32 * N + q' * 192 + c * 32 + a)
        else
          sinkTarget
      else if c == 11 then
        if prefixAcceptNat accTbl dSize k q then
          15 * (416 * N + a)
        else
          sinkTarget
      else
        sinkTarget
    else if m < 224 * N then
      let r := m - 32 * N
      let q := r / 192
      let o := (r % 192) / 32
      let nz0Nat := (r % 32) / 16
      let nz1Nat := (r % 16) / 8
      let a := r % 8
      if c == 6 then
        15 * (32 * N + q * 192 + o * 32 + 16 + nz1Nat * 8 + a)
      else if c == 7 then
        15 * (32 * N + q * 192 + o * 32 + nz0Nat * 16 + 8 + a)
      else if c == 8 then
        15 * (224 * N + r)
      else if c == 10 then
        15 * (q * 32 + nz0Nat * 16 + nz1Nat * 8 + actStepTable.getD (8 * o + a) 0)
      else
        sinkTarget
    else if m < 416 * N then
      let r := m - 224 * N
      if c == 9 then 15 * (32 * N + r) else sinkTarget
    else if m < 416 * N + 8 then
      if c == 12 then 15 * m else sinkTarget
    else
      sinkTarget

def rawUpd (accTbl : List Bool) (dSize : ℕ) (b : Bool) (k idx : ℕ) : ℕ :=
  let N := k + dSize + 1
  let m := idx / 15
  let p := idx % 15
  if p < 7 then
    0
  else
    let c := 2 * (p - 7) + bitNat b
    if m < 32 * N then
      let q := m / 32
      let z0Nat := (m % 32) / 16
      let z1Nat := (m % 16) / 8
      if c < 6 then
        if guardNat c z0Nat z1Nat then 0 else 1
      else if c == 11 then
        if prefixAcceptNat accTbl dSize k q then 0 else 1
      else
        1
    else if m < 224 * N then
      let r := m - 32 * N
      let o := (r % 192) / 32
      let a := r % 8
      if c == 6 then 2
      else if c == 7 then 3
      else if c == 8 then 4
      else if c == 10 then 14 + (8 * o + a)
      else 1
    else if m < 416 * N then
      if c == 9 then 5 else 1
    else if m < 416 * N + 8 then
      let a := m - 416 * N
      if c == 12 then 6 + a else 1
    else
      1

def rawOut (dSize k idx : ℕ) : ℕ :=
  let N := k + dSize + 1
  let m := idx / 15
  let p := idx % 15
  if p == 0 && decide (416 * N ≤ m) && decide (m < 416 * N + 8) then
    1 + (m - 416 * N)
  else
    0

def rawRow (stepTbl : List ℕ) (accTbl : List Bool) (dSize k idx : ℕ) : Row 12 :=
  ((rawTarget stepTbl accTbl dSize false k idx,
      allUpdates.getD (rawUpd accTbl dSize false k idx) updSink),
   (rawTarget stepTbl accTbl dSize true k idx,
      allUpdates.getD (rawUpd accTbl dSize true k idx) updSink),
   allOutputs.getD (rawOut dSize k idx) outNonAccept)

def rawCompile (stepTbl : List ℕ) (accTbl : List Bool) (dSize k : ℕ) : Code 12 :=
  (List.range (binSize (k + dSize + 1))).map (rawRow stepTbl accTbl dSize k)

/-! ### Exact equality between `rawCompile` and `compileDFA (prefixDFA D k hk)` -/

private theorem prefixStepNat_eq (D : OpDFA) (k : ℕ) (hk : 0 < k)
    {q c : ℕ} (hq : q < k + D.size + 1) (hc : c < 6) :
    prefixStepNat (stepTable D) D.size k q c =
      ((prefixDFA D k hk).step ⟨q, hq⟩ (natToOp c)).val := by
  dsimp only [prefixStepNat, prefixDFA]
  by_cases h1 : q < k
  · rw [ite_eq_left_iff.mpr (fun h => absurd h1 h), dite_eq_left_of_eq_true (eq_true h1)]
    have hinc : (c == 0) = decide (natToOp c = .inc false) := by
      interval_cases c <;> decide
    by_cases hc0 : c = 0
    · subst hc0; simp [natToOp]
    · have hcpos : 1 ≤ c := by omega
      have hne : natToOp c ≠ .inc false := by interval_cases c <;> decide
      simp [hc0, hne]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h h1), dite_eq_right_of_eq_false (eq_false h1)]
    by_cases h2 : q < k + D.size
    · rw [ite_eq_left_iff.mpr (fun h => absurd h2 h), dite_eq_left_of_eq_true (eq_true h2)]
      dsimp only
      rw [stepTable_getD D (by omega) hc]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h h2), dite_eq_right_of_eq_false (eq_false h2)]

private theorem prefixAcceptNat_eq (D : OpDFA) (k : ℕ) (hk : 0 < k)
    {q : ℕ} (hq : q < k + D.size + 1) :
    prefixAcceptNat (accTable D) D.size k q = (prefixDFA D k hk).accept ⟨q, hq⟩ := by
  dsimp only [prefixAcceptNat, prefixDFA]
  by_cases h : k ≤ q ∧ q < k + D.size
  · rw [dite_eq_left_of_eq_true (eq_true h), accTable_getD D (j := q - k) (by omega)]
    simp [h.1, h.2]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    by_cases h1 : k ≤ q
    · have h2 : ¬ (q < k + D.size) := fun h2 => h ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]

private theorem rawEdge_eq (D : OpDFA) (k : ℕ) (hk : 0 < k) (b : Bool)
    {idx : ℕ} (hidx : idx < binSize (k + D.size + 1)) :
    (rawTarget (stepTable D) (accTable D) D.size b k idx,
      allUpdates.getD (rawUpd (accTable D) D.size b k idx) updSink) =
      binEdge (prefixDFA D k hk) (natToMacro (prefixDFA D k hk).size (idx / 15)) (idx % 15) b := by
  have hsize : (prefixDFA D k hk).size = k + D.size + 1 := rfl
  dsimp only [rawTarget, rawUpd, binEdge]
  set N := k + D.size + 1
  set m := idx / 15
  set p := idx % 15
  have hm : m < macroSize N := by
    unfold binSize at hidx; omega
  have hp : p < 15 := Nat.mod_lt _ (by decide)
  by_cases hp7 : p < 7
  · rw [ite_eq_left_iff.mpr (fun h => absurd hp7 h),
      ite_eq_left_iff.mpr (fun h => absurd hp7 h),
      ite_eq_left_iff.mpr (fun h => absurd hp7 h)]
    have hmn : macroToNat (natToMacro (prefixDFA D k hk).size m) = m :=
      macroToNat_natToMacro (N := (prefixDFA D k hk).size) hm
    rw [hmn]
    rfl
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hp7),
      ite_eq_right_iff.mpr (fun h => absurd h hp7),
      ite_eq_right_iff.mpr (fun h => absurd h hp7)]
    set c := 2 * (p - 7) + bitNat b
    have hb : bitNat b < 2 := by cases b <;> decide
    have hc16 : c < 16 := by omega
    dsimp only [natToMacro]
    by_cases h1 : m < 32 * N
    · have h1' : m < 32 * (prefixDFA D k hk).size := h1
      rw [ite_eq_left_iff.mpr (fun h => absurd h1 h),
        ite_eq_left_iff.mpr (fun h => absurd h1 h),
        dite_eq_left_of_eq_true (eq_true h1')]
      have hqlt : m / 32 < N := by omega
      have ha8 : m % 8 < 8 := by omega
      have hguard : ∀ c' < 6,
          guardNat c' ((m % 32) / 16) ((m % 16) / 8) =
            BinaryCRA.guardBool (natToOp c') (natToBool ((m % 32) / 16))
              (natToBool ((m % 16) / 8)) := by
        intro c' hc'
        interval_cases c' <;> rfl
      have hstep (c' : ℕ) (hc' : c' < 6) :
          prefixStepNat (stepTable D) D.size k (m / 32) c' =
            ((prefixDFA D k hk).step ⟨m / 32, hqlt⟩ (natToOp c')).val :=
        prefixStepNat_eq D k hk hqlt hc'
      interval_cases c
      all_goals
        simp only [natToSym, BinaryCRA.macroStep]
      · rw [hguard 0 (by decide), hstep 0 (by decide)]
        simp [BinaryCRA.guardBool, natToOp, macroToNat, hsize, boolToNat, opToNat,
          actToNat_natToAct ha8, allUpdates]
      · rw [hguard 1 (by decide), hstep 1 (by decide)]
        simp [BinaryCRA.guardBool, natToOp, macroToNat, hsize, boolToNat, opToNat,
          actToNat_natToAct ha8, allUpdates]
      · rw [hguard 2 (by decide), hstep 2 (by decide)]
        simp [BinaryCRA.guardBool, natToOp, macroToNat, hsize, boolToNat, opToNat,
          actToNat_natToAct ha8, allUpdates]
      · rw [hguard 3 (by decide), hstep 3 (by decide)]
        simp [BinaryCRA.guardBool, natToOp, macroToNat, hsize, boolToNat, opToNat,
          actToNat_natToAct ha8, allUpdates]
      · rw [hguard 4 (by decide), hstep 4 (by decide)]
        by_cases hg : BinaryCRA.guardBool (Op.zero false) (natToBool (m % 32 / 16)) (natToBool (m % 16 / 8)) = true
        · simp [natToOp, hg, macroToNat, hsize, boolToNat, opToNat,
            actToNat_natToAct ha8, allUpdates]
        · simp [natToOp, hg, macroToNat, hsize, allUpdates]
      · rw [hguard 5 (by decide), hstep 5 (by decide)]
        by_cases hg : BinaryCRA.guardBool (Op.zero true) (natToBool (m % 32 / 16)) (natToBool (m % 16 / 8)) = true
        · simp [natToOp, hg, macroToNat, hsize, boolToNat, opToNat,
            actToNat_natToAct ha8, allUpdates]
        · simp [natToOp, hg, macroToNat, hsize, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
      · rw [prefixAcceptNat_eq D k hk hqlt]
        cases hacc : (prefixDFA D k hk).accept ⟨m / 32, hqlt⟩
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, actToNat_natToAct ha8, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
      · simp [macroToNat, hsize, allUpdates]
    · have h1' : ¬ (m < 32 * (prefixDFA D k hk).size) := h1
      rw [ite_eq_right_iff.mpr (fun h => absurd h h1),
        ite_eq_right_iff.mpr (fun h => absurd h h1),
        dite_eq_right_of_eq_false (eq_false h1')]
      by_cases h2 : m < 224 * N
      · have h2' : m < 224 * (prefixDFA D k hk).size := h2
        rw [ite_eq_left_iff.mpr (fun h => absurd h2 h),
          ite_eq_left_iff.mpr (fun h => absurd h2 h),
          dite_eq_left_of_eq_true (eq_true h2')]
        set r := m - 32 * N
        have hr_def : m - 32 * N = r := rfl
        have ho6 : r % 192 / 32 < 6 := by omega
        have ha8 : r % 8 < 8 := by omega
        have hz0 : r % 32 / 16 < 2 := by omega
        have hz1 : r % 16 / 8 < 2 := by omega
        interval_cases c
        all_goals
          simp only [natToSym, BinaryCRA.macroStep]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
        · simp only [show ((6 : ℕ) == 6) = true by decide, ↓reduceIte, macroToNat, hsize, hr_def,
            opToNat_natToOp ho6, boolToNat_natToBool hz1, actToNat_natToAct ha8]
          rfl
        · simp only [show ((7 : ℕ) == 6) = false by decide,
            show ((7 : ℕ) == 7) = true by decide, Bool.false_eq_true, ↓reduceIte, macroToNat,
            hsize, hr_def, opToNat_natToOp ho6, boolToNat_natToBool hz0, actToNat_natToAct ha8]
          rfl
        · simp only [show ((8 : ℕ) == 6) = false by decide,
            show ((8 : ℕ) == 7) = false by decide, show ((8 : ℕ) == 8) = true by decide,
            Bool.false_eq_true, ↓reduceIte, macroToNat, hsize, hr_def, opToNat_natToOp ho6,
            boolToNat_natToBool hz0, boolToNat_natToBool hz1, actToNat_natToAct ha8]
          refine Prod.ext ?_ rfl
          omega
        · simp [macroToNat, hsize, allUpdates]
        · simp only [show ((10 : ℕ) == 6) = false by decide,
            show ((10 : ℕ) == 7) = false by decide,
            show ((10 : ℕ) == 8) = false by decide,
            show ((10 : ℕ) == 10) = true by decide,
            Bool.false_eq_true, ↓reduceIte, macroToNat, hsize, hr_def,
            boolToNat_natToBool hz0, boolToNat_natToBool hz1]
          rw [allUpdates_sep ho6 ha8, actStepTable_getD ho6 ha8]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
        · simp [macroToNat, hsize, allUpdates]
      · have h2' : ¬ (m < 224 * (prefixDFA D k hk).size) := h2
        rw [ite_eq_right_iff.mpr (fun h => absurd h h2),
          ite_eq_right_iff.mpr (fun h => absurd h h2),
          dite_eq_right_of_eq_false (eq_false h2')]
        by_cases h3 : m < 416 * N
        · have h3' : m < 416 * (prefixDFA D k hk).size := h3
          rw [ite_eq_left_iff.mpr (fun h => absurd h3 h),
            ite_eq_left_iff.mpr (fun h => absurd h3 h),
            dite_eq_left_of_eq_true (eq_true h3')]
          set r := m - 224 * N
          have hr_def : m - 224 * N = r := rfl
          have ho6 : r % 192 / 32 < 6 := by omega
          have ha8 : r % 8 < 8 := by omega
          have hz0 : r % 32 / 16 < 2 := by omega
          have hz1 : r % 16 / 8 < 2 := by omega
          interval_cases c
          all_goals
            simp only [natToSym, BinaryCRA.macroStep]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp only [show ((9 : ℕ) == 9) = true by decide, ↓reduceIte, macroToNat, hsize,
              hr_def, opToNat_natToOp ho6, boolToNat_natToBool hz0, boolToNat_natToBool hz1,
              actToNat_natToAct ha8]
            refine Prod.ext ?_ rfl
            omega
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
          · simp [macroToNat, hsize, allUpdates]
        · have h3' : ¬ (m < 416 * (prefixDFA D k hk).size) := h3
          rw [ite_eq_right_iff.mpr (fun h => absurd h h3),
            ite_eq_right_iff.mpr (fun h => absurd h h3),
            dite_eq_right_of_eq_false (eq_false h3')]
          by_cases h4 : m < 416 * N + 8
          · have h4' : m < 416 * (prefixDFA D k hk).size + 8 := h4
            rw [ite_eq_left_iff.mpr (fun h => absurd h4 h),
              ite_eq_left_iff.mpr (fun h => absurd h4 h),
              ite_eq_left_iff.mpr (fun h => absurd h4' h)]
            have ha8 : m - 416 * N < 8 := by omega
            interval_cases c
            all_goals
              simp only [natToSym, BinaryCRA.macroStep]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp only [show ((12 : ℕ) == 12) = true by decide, ↓reduceIte]
              rw [allUpdates_scale ha8]
              have ha_eq : actToNat (natToAct (m - 416 * N)) = m - 416 * N :=
                actToNat_natToAct ha8
              simp only [macroToNat, hsize, ha_eq]
              refine Prod.ext ?_ rfl
              omega
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
            · simp [macroToNat, hsize, allUpdates]
          · have h4' : ¬ (m < 416 * (prefixDFA D k hk).size + 8) := h4
            rw [ite_eq_right_iff.mpr (fun h => absurd h h4),
              ite_eq_right_iff.mpr (fun h => absurd h h4),
              ite_eq_right_iff.mpr (fun h => absurd h h4')]
            interval_cases c <;> simp [natToSym, BinaryCRA.macroStep, macroToNat, hsize, allUpdates]

private theorem rawOut_eq (D : OpDFA) (k : ℕ) (hk : 0 < k) (idx : ℕ) :
    allOutputs.getD (rawOut D.size k idx) outNonAccept =
      binOut (natToMacro (prefixDFA D k hk).size (idx / 15)) (idx % 15) := by
  dsimp only [rawOut, binOut, natToMacro]
  set N := k + D.size + 1
  set m := idx / 15
  set p := idx % 15
  by_cases hp : p = 0
  · have hp' : (p == 0) = true := beq_iff_eq.mpr hp
    by_cases h4 : 416 * N ≤ m ∧ m < 416 * N + 8
    · have h1 : ¬ (m < 32 * (prefixDFA D k hk).size) := by dsimp [prefixDFA]; omega
      have h2 : ¬ (m < 224 * (prefixDFA D k hk).size) := by dsimp [prefixDFA]; omega
      have h3 : ¬ (m < 416 * (prefixDFA D k hk).size) := by dsimp [prefixDFA]; omega
      have h4' : m < 416 * (prefixDFA D k hk).size + 8 := by dsimp [prefixDFA]; omega
      have hcond : ((p == 0) && decide (416 * N ≤ m) && decide (m < 416 * N + 8)) = true := by
        simp [hp', h4.1, h4.2]
      rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
        dite_eq_right_of_eq_false (eq_false h3), ite_eq_left_iff.mpr (fun h => absurd h4' h),
        ite_eq_left_iff.mpr (fun h => absurd hcond h),
        ite_eq_left_iff.mpr (fun h => absurd hp' h)]
      dsimp only [BinaryCRA.macroOut]
      exact allOutputs_accept (a := m - 416 * N) (by omega)
    · have hcond : ((p == 0) && decide (416 * N ≤ m) && decide (m < 416 * N + 8)) = false := by
        by_cases hlo : 416 * N ≤ m
        · have hhi : ¬ (m < 416 * N + 8) := fun hhi => h4 ⟨hlo, hhi⟩
          simp [hp', hlo, hhi]
        · simp [hp', hlo]
      rw [ite_eq_right_iff.mpr (fun h => absurd (hcond ▸ h) Bool.false_ne_true),
        ite_eq_left_iff.mpr (fun h => absurd hp' h)]
      change outNonAccept = _
      by_cases h1 : m < 32 * (prefixDFA D k hk).size
      · rw [dite_eq_left_of_eq_true (eq_true h1)]; rfl
      · rw [dite_eq_right_of_eq_false (eq_false h1)]
        by_cases h2 : m < 224 * (prefixDFA D k hk).size
        · rw [dite_eq_left_of_eq_true (eq_true h2)]; rfl
        · rw [dite_eq_right_of_eq_false (eq_false h2)]
          by_cases h3 : m < 416 * (prefixDFA D k hk).size
          · rw [dite_eq_left_of_eq_true (eq_true h3)]; rfl
          · rw [dite_eq_right_of_eq_false (eq_false h3)]
            have h4' : ¬ (m < 416 * (prefixDFA D k hk).size + 8) := fun hlt =>
              h4 ⟨by dsimp [prefixDFA] at h3; omega, by dsimp [prefixDFA] at hlt; omega⟩
            rw [ite_eq_right_iff.mpr (fun h => absurd h h4')]
            rfl
  · have hp' : (p == 0) = false := beq_false_of_ne hp
    have hcond : ((p == 0) && decide (416 * N ≤ m) && decide (m < 416 * N + 8)) = false := by
      simp [hp']
    rw [ite_eq_right_iff.mpr (fun h => absurd (hcond ▸ h) Bool.false_ne_true),
      ite_eq_right_iff.mpr (fun h => absurd (hp' ▸ h) Bool.false_ne_true)]
    rfl

theorem rawCompile_eq_compileDFA (D : OpDFA) (k : ℕ) (hk : 0 < k) :
    rawCompile (stepTable D) (accTable D) D.size k = compileDFA (prefixDFA D k hk) := by
  unfold rawCompile compileDFA
  change (List.range (binSize (k + D.size + 1))).map (rawRow (stepTable D) (accTable D) D.size k) =
    (List.range (binSize (k + D.size + 1))).map (rowOf (prefixDFA D k hk))
  refine List.map_congr_left fun idx hidx => ?_
  have hlt : idx < binSize (k + D.size + 1) := List.mem_range.mp hidx
  unfold rawRow rowOf
  rw [rawEdge_eq D k hk false hlt, rawEdge_eq D k hk true hlt, rawOut_eq D k hk idx]

/-! ### Primrec proof for `rawCompile` and `Computable` proof for `compile` -/

private theorem primrec_add {α} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a + g a :=
  Primrec.nat_add.comp hf hg

private theorem primrec_sub {α} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a - g a :=
  Primrec.nat_sub.comp hf hg

private theorem primrec_mul {α} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a * g a :=
  Primrec.nat_mul.comp hf hg

private theorem primrec_div {α} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a / g a :=
  Primrec.nat_div.comp hf hg

private theorem primrec_mod {α} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a % g a :=
  Primrec.nat_mod.comp hf hg

private theorem primrec_lt {α} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a < g a :=
  Primrec.nat_lt.comp hf hg

private theorem primrec_le {α} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    PrimrecPred fun a => f a ≤ g a :=
  Primrec.nat_le.comp hf hg

private theorem primrec_beqNat {α} [Primcodable α] {f g : α → ℕ} (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => f a == g a :=
  Primrec.beq.comp hf hg

private theorem primrec_getD {α β} [Primcodable α] [Primcodable β] (l : List β) (d : β)
    {f : α → ℕ} (hf : Primrec f) : Primrec fun a => l.getD (f a) d :=
  (Primrec.list_getD d).comp (Primrec.const l) hf

private theorem primrec_ifBool {α β} [Primcodable α] [Primcodable β]
    {c : α → Bool} {f g : α → β} (hc : Primrec c) (hf : Primrec f) (hg : Primrec g) :
    Primrec fun a => if c a then f a else g a :=
  (Primrec.cond hc hf hg).of_eq fun a => by cases c a <;> rfl

private theorem primrec_prefixStepNat (stepTbl : List ℕ) (dSize : ℕ)
    {α} [Primcodable α] {fk fq fc : α → ℕ}
    (hk : Primrec fk) (hq : Primrec fq) (hc : Primrec fc) :
    Primrec fun a => prefixStepNat stepTbl dSize (fk a) (fq a) (fc a) := by
  unfold prefixStepNat
  refine Primrec.ite (primrec_lt hq hk) ?_ ?_
  · exact primrec_ifBool (primrec_beqNat hc (Primrec.const 0))
      (primrec_add hq (Primrec.const 1))
      (primrec_add hk (Primrec.const dSize))
  · refine Primrec.ite (primrec_lt hq (primrec_add hk (Primrec.const dSize))) ?_
      (primrec_add hk (Primrec.const dSize))
    exact primrec_add hk (primrec_getD stepTbl 0
      (primrec_add (primrec_mul (Primrec.const 6) (primrec_sub hq hk)) hc))

private theorem primrec_prefixAcceptNat (accTbl : List Bool) (dSize : ℕ)
    {α} [Primcodable α] {fk fq : α → ℕ} (hk : Primrec fk) (hq : Primrec fq) :
    Primrec fun a => prefixAcceptNat accTbl dSize (fk a) (fq a) := by
  unfold prefixAcceptNat
  exact Primrec.and.comp
    (Primrec.and.comp (primrec_le hk hq).decide
      (primrec_lt hq (primrec_add hk (Primrec.const dSize))).decide)
    (primrec_getD accTbl false (primrec_sub hq hk))

private theorem primrec_guardNat {α} [Primcodable α] {fc hz0 hz1 : α → ℕ}
    (hc : Primrec fc) (h0 : Primrec hz0) (h1 : Primrec hz1) :
    Primrec fun a => guardNat (fc a) (hz0 a) (hz1 a) := by
  unfold guardNat
  exact primrec_ifBool (primrec_beqNat hc (Primrec.const 4))
    (primrec_beqNat h0 (Primrec.const 0))
    (primrec_ifBool (primrec_beqNat hc (Primrec.const 5))
      (primrec_beqNat h1 (Primrec.const 0))
      (Primrec.const true))

private theorem primrec_rawTarget (stepTbl : List ℕ) (accTbl : List Bool) (dSize : ℕ) (b : Bool) :
    Primrec₂ (rawTarget stepTbl accTbl dSize b) := by
  change Primrec fun x : ℕ × ℕ => rawTarget stepTbl accTbl dSize b x.1 x.2
  have hk : Primrec (fun x : ℕ × ℕ => x.1) := Primrec.fst
  have hidx : Primrec (fun x : ℕ × ℕ => x.2) := Primrec.snd
  have hN : Primrec (fun x : ℕ × ℕ => x.1 + dSize + 1) :=
    primrec_add (primrec_add hk (Primrec.const dSize)) (Primrec.const 1)
  have hm : Primrec (fun x : ℕ × ℕ => x.2 / 15) := primrec_div hidx (Primrec.const 15)
  have hp : Primrec (fun x : ℕ × ℕ => x.2 % 15) := primrec_mod hidx (Primrec.const 15)
  have hsink : Primrec (fun x : ℕ × ℕ => 15 * (416 * (x.1 + dSize + 1) + 8)) :=
    primrec_mul (Primrec.const 15) (primrec_add (primrec_mul (Primrec.const 416) hN) (Primrec.const 8))
  have hc : Primrec (fun x : ℕ × ℕ => 2 * (x.2 % 15 - 7) + bitNat b) :=
    primrec_add (primrec_mul (Primrec.const 2) (primrec_sub hp (Primrec.const 7)))
      (Primrec.const (bitNat b))
  unfold rawTarget
  refine Primrec.ite (primrec_lt hp (Primrec.const 7)) ?_ ?_
  · exact primrec_add (primrec_mul (Primrec.const 15) hm)
      (primrec_add (primrec_add (primrec_mul (Primrec.const 2) hp) (Primrec.const 1))
        (Primrec.const (bitNat b)))
  · refine Primrec.ite (primrec_lt hm (primrec_mul (Primrec.const 32) hN)) ?_ ?_
    · have hq := primrec_div hm (Primrec.const 32)
      have hz0 := primrec_div (primrec_mod hm (Primrec.const 32)) (Primrec.const 16)
      have hz1 := primrec_div (primrec_mod hm (Primrec.const 16)) (Primrec.const 8)
      have ha := primrec_mod hm (Primrec.const 8)
      refine Primrec.ite (primrec_lt hc (Primrec.const 6)) ?_ ?_
      · refine primrec_ifBool (primrec_guardNat hc hz0 hz1) ?_ hsink
        have hq' := primrec_prefixStepNat stepTbl dSize hk hq hc
        exact primrec_mul (Primrec.const 15)
          (primrec_add (primrec_add (primrec_add (primrec_mul (Primrec.const 32) hN)
            (primrec_mul hq' (Primrec.const 192))) (primrec_mul hc (Primrec.const 32))) ha)
      · refine primrec_ifBool (primrec_beqNat hc (Primrec.const 11)) ?_ hsink
        refine primrec_ifBool (primrec_prefixAcceptNat accTbl dSize hk hq) ?_ hsink
        exact primrec_mul (Primrec.const 15) (primrec_add (primrec_mul (Primrec.const 416) hN) ha)
    · refine Primrec.ite (primrec_lt hm (primrec_mul (Primrec.const 224) hN)) ?_ ?_
      · have hr := primrec_sub hm (primrec_mul (Primrec.const 32) hN)
        have hq := primrec_div hr (Primrec.const 192)
        have ho := primrec_div (primrec_mod hr (Primrec.const 192)) (Primrec.const 32)
        have hz0 := primrec_div (primrec_mod hr (Primrec.const 32)) (Primrec.const 16)
        have hz1 := primrec_div (primrec_mod hr (Primrec.const 16)) (Primrec.const 8)
        have ha := primrec_mod hr (Primrec.const 8)
        refine primrec_ifBool (primrec_beqNat hc (Primrec.const 6)) ?_ ?_
        · exact primrec_mul (Primrec.const 15)
            (primrec_add (primrec_add (primrec_add (primrec_add
              (primrec_add (primrec_mul (Primrec.const 32) hN)
                (primrec_mul hq (Primrec.const 192)))
              (primrec_mul ho (Primrec.const 32))) (Primrec.const 16))
              (primrec_mul hz1 (Primrec.const 8))) ha)
        · refine primrec_ifBool (primrec_beqNat hc (Primrec.const 7)) ?_ ?_
          · exact primrec_mul (Primrec.const 15)
              (primrec_add (primrec_add (primrec_add (primrec_add
                (primrec_add (primrec_mul (Primrec.const 32) hN)
                  (primrec_mul hq (Primrec.const 192)))
                (primrec_mul ho (Primrec.const 32)))
                (primrec_mul hz0 (Primrec.const 16))) (Primrec.const 8)) ha)
          · refine primrec_ifBool (primrec_beqNat hc (Primrec.const 8)) ?_ ?_
            · exact primrec_mul (Primrec.const 15)
                (primrec_add (primrec_mul (Primrec.const 224) hN) hr)
            · refine primrec_ifBool (primrec_beqNat hc (Primrec.const 10)) ?_ hsink
              have ha' := primrec_getD actStepTable 0
                (primrec_add (primrec_mul (Primrec.const 8) ho) ha)
              exact primrec_mul (Primrec.const 15)
                (primrec_add (primrec_add (primrec_add
                  (primrec_mul hq (Primrec.const 32))
                  (primrec_mul hz0 (Primrec.const 16)))
                  (primrec_mul hz1 (Primrec.const 8))) ha')
      · refine Primrec.ite (primrec_lt hm (primrec_mul (Primrec.const 416) hN)) ?_ ?_
        · have hr := primrec_sub hm (primrec_mul (Primrec.const 224) hN)
          exact primrec_ifBool (primrec_beqNat hc (Primrec.const 9))
            (primrec_mul (Primrec.const 15) (primrec_add (primrec_mul (Primrec.const 32) hN) hr))
            hsink
        · refine Primrec.ite (primrec_lt hm (primrec_add (primrec_mul (Primrec.const 416) hN) (Primrec.const 8))) ?_ hsink
          exact primrec_ifBool (primrec_beqNat hc (Primrec.const 12))
            (primrec_mul (Primrec.const 15) hm) hsink

private theorem primrec_rawUpd (accTbl : List Bool) (dSize : ℕ) (b : Bool) :
    Primrec₂ (rawUpd accTbl dSize b) := by
  change Primrec fun x : ℕ × ℕ => rawUpd accTbl dSize b x.1 x.2
  have hk : Primrec (fun x : ℕ × ℕ => x.1) := Primrec.fst
  have hidx : Primrec (fun x : ℕ × ℕ => x.2) := Primrec.snd
  have hN : Primrec (fun x : ℕ × ℕ => x.1 + dSize + 1) :=
    primrec_add (primrec_add hk (Primrec.const dSize)) (Primrec.const 1)
  have hm : Primrec (fun x : ℕ × ℕ => x.2 / 15) := primrec_div hidx (Primrec.const 15)
  have hp : Primrec (fun x : ℕ × ℕ => x.2 % 15) := primrec_mod hidx (Primrec.const 15)
  have hc : Primrec (fun x : ℕ × ℕ => 2 * (x.2 % 15 - 7) + bitNat b) :=
    primrec_add (primrec_mul (Primrec.const 2) (primrec_sub hp (Primrec.const 7)))
      (Primrec.const (bitNat b))
  unfold rawUpd
  refine Primrec.ite (primrec_lt hp (Primrec.const 7)) (Primrec.const 0) ?_
  refine Primrec.ite (primrec_lt hm (primrec_mul (Primrec.const 32) hN)) ?_ ?_
  · have hq := primrec_div hm (Primrec.const 32)
    have hz0 := primrec_div (primrec_mod hm (Primrec.const 32)) (Primrec.const 16)
    have hz1 := primrec_div (primrec_mod hm (Primrec.const 16)) (Primrec.const 8)
    refine Primrec.ite (primrec_lt hc (Primrec.const 6))
      (primrec_ifBool (primrec_guardNat hc hz0 hz1) (Primrec.const 0) (Primrec.const 1)) ?_
    exact primrec_ifBool (primrec_beqNat hc (Primrec.const 11))
      (primrec_ifBool (primrec_prefixAcceptNat accTbl dSize hk hq) (Primrec.const 0) (Primrec.const 1))
      (Primrec.const 1)
  · refine Primrec.ite (primrec_lt hm (primrec_mul (Primrec.const 224) hN)) ?_ ?_
    · have hr := primrec_sub hm (primrec_mul (Primrec.const 32) hN)
      have ho := primrec_div (primrec_mod hr (Primrec.const 192)) (Primrec.const 32)
      have ha := primrec_mod hr (Primrec.const 8)
      exact primrec_ifBool (primrec_beqNat hc (Primrec.const 6)) (Primrec.const 2)
        (primrec_ifBool (primrec_beqNat hc (Primrec.const 7)) (Primrec.const 3)
          (primrec_ifBool (primrec_beqNat hc (Primrec.const 8)) (Primrec.const 4)
            (primrec_ifBool (primrec_beqNat hc (Primrec.const 10))
              (primrec_add (Primrec.const 14) (primrec_add (primrec_mul (Primrec.const 8) ho) ha))
              (Primrec.const 1))))
    · refine Primrec.ite (primrec_lt hm (primrec_mul (Primrec.const 416) hN))
        (primrec_ifBool (primrec_beqNat hc (Primrec.const 9)) (Primrec.const 5) (Primrec.const 1)) ?_
      refine Primrec.ite (primrec_lt hm (primrec_add (primrec_mul (Primrec.const 416) hN) (Primrec.const 8))) ?_
        (Primrec.const 1)
      have ha := primrec_sub hm (primrec_mul (Primrec.const 416) hN)
      exact primrec_ifBool (primrec_beqNat hc (Primrec.const 12))
        (primrec_add (Primrec.const 6) ha) (Primrec.const 1)

private theorem primrec_rawOut (dSize : ℕ) : Primrec₂ (rawOut dSize) := by
  change Primrec fun x : ℕ × ℕ => rawOut dSize x.1 x.2
  have hk : Primrec (fun x : ℕ × ℕ => x.1) := Primrec.fst
  have hidx : Primrec (fun x : ℕ × ℕ => x.2) := Primrec.snd
  have hN : Primrec (fun x : ℕ × ℕ => x.1 + dSize + 1) :=
    primrec_add (primrec_add hk (Primrec.const dSize)) (Primrec.const 1)
  have hm : Primrec (fun x : ℕ × ℕ => x.2 / 15) := primrec_div hidx (Primrec.const 15)
  have hp : Primrec (fun x : ℕ × ℕ => x.2 % 15) := primrec_mod hidx (Primrec.const 15)
  unfold rawOut
  have hcond : Primrec fun x : ℕ × ℕ =>
      (x.2 % 15 == 0) && decide (416 * (x.1 + dSize + 1) ≤ x.2 / 15) &&
        decide (x.2 / 15 < 416 * (x.1 + dSize + 1) + 8) :=
    Primrec.and.comp
      (Primrec.and.comp (primrec_beqNat hp (Primrec.const 0))
        (primrec_le (primrec_mul (Primrec.const 416) hN) hm).decide)
      (primrec_lt hm (primrec_add (primrec_mul (Primrec.const 416) hN) (Primrec.const 8))).decide
  exact primrec_ifBool hcond
    (primrec_add (Primrec.const 1) (primrec_sub hm (primrec_mul (Primrec.const 416) hN)))
    (Primrec.const 0)

theorem primrec_rawCompile (stepTbl : List ℕ) (accTbl : List Bool) (dSize : ℕ) :
    Primrec (rawCompile stepTbl accTbl dSize) := by
  unfold rawCompile
  have hlen : Primrec fun k : ℕ => binSize (k + dSize + 1) := by
    unfold binSize macroSize
    exact primrec_mul (Primrec.const 15)
      (primrec_add (primrec_mul (Primrec.const 416)
        (primrec_add (primrec_add Primrec.id (Primrec.const dSize)) (Primrec.const 1)))
        (Primrec.const 9))
  have hrow : Primrec₂ (rawRow stepTbl accTbl dSize) := by
    unfold rawRow
    have heF : Primrec₂ fun k idx =>
        (rawTarget stepTbl accTbl dSize false k idx,
          allUpdates.getD (rawUpd accTbl dSize false k idx) updSink) :=
      Primrec.pair (primrec_rawTarget stepTbl accTbl dSize false)
        (primrec_getD allUpdates updSink (primrec_rawUpd accTbl dSize false))
    have heT : Primrec₂ fun k idx =>
        (rawTarget stepTbl accTbl dSize true k idx,
          allUpdates.getD (rawUpd accTbl dSize true k idx) updSink) :=
      Primrec.pair (primrec_rawTarget stepTbl accTbl dSize true)
        (primrec_getD allUpdates updSink (primrec_rawUpd accTbl dSize true))
    have ho : Primrec₂ fun k idx =>
        allOutputs.getD (rawOut dSize k idx) outNonAccept :=
      primrec_getD allOutputs outNonAccept (primrec_rawOut dSize)
    exact Primrec.pair heF (Primrec.pair heT ho)
  exact Primrec.list_map (Primrec.list_range.comp hlen) hrow

private theorem primrec_two_pow : Primrec fun n : ℕ => 2 ^ n := by
  have hpow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
    Primrec.nat_iff.mpr Nat.Primrec.pow
  exact hpow.comp (Primrec.const 2) Primrec.id

/-! ### Main theorem closing `Challenge.frozen` -/

theorem answer : Challenge.frozen := by
  obtain ⟨p, hp⟩ := Counter.two_counter_halting
  obtain ⟨D, hD⟩ := exists_opDFA p
  let compile : Nat.Partrec.Code → Code 12 :=
    fun e => rawCompile (stepTable D) (accTable D) D.size (2 ^ Encodable.encode e)
  have hcomp : Computable compile := by
    have hpr : Primrec compile :=
      (primrec_rawCompile (stepTable D) (accTable D) D.size).comp
        (primrec_two_pow.comp Primrec.encode)
    exact hpr.to_comp
  refine HaltingSource.close_frozen compile hcomp fun e => ?_
  have hk : 0 < 2 ^ Encodable.encode e := Nat.two_pow_pos _
  have heq : compile e = compileDFA (prefixDFA D (2 ^ Encodable.encode e) hk) :=
    rawCompile_eq_compileDFA D (2 ^ Encodable.encode e) hk
  rw [heq]
  refine ⟨BinaryCRA.admissible_compileDFA _, ?_⟩
  rw [BinaryCRA.bounded_compileDFA_iff, ← hp e]
  have horig : Counter.pairStore 0 0 = Margins.origin := by
    funext i; cases i <;> rfl
  rw [horig]
  refine not_congr ?_
  constructor
  · rintro ⟨w, hacc, d, hrun⟩
    exact ⟨d, w, (prefixDFA_accepts_iff D p hD _ hk w).mp hacc, hrun⟩
  · rintro ⟨d, w, hm, hrun⟩
    exact ⟨w, (prefixDFA_accepts_iff D p hD _ hk w).mpr hm, d, hrun⟩

end Solution

#print axioms Solution.answer
