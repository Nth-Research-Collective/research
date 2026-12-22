import CircuitAuxRouting
import RunTransition

namespace QueueCircuit

open Challenge QueueLocal QueueController

/-! Per-register local-frame bundles on `compileNetwork C` (independent of other
registers and auxiliary stations), ready to be combined with `CircuitAuxRouting`
inside a single network-wide `FrameClosure.close_frame` call. -/

def pairDetBlock (C : GateCircuit) (p k i : ℕ) : DetectorBlock :=
  ⟨false, i == 1, clsDetProbe C p k, delGate0Route C p (C.nMem + k)⟩

def pairFrame0DetBlock (C : GateCircuit) (k i : ℕ) : DetectorBlock :=
  ⟨i == 1, i == 1, clsDetProbe C 0 k, delGate0Route C 0 (C.nMem + k)⟩

theorem pair_det_fits {C : GateCircuit} {p k : ℕ}
    (hp : p < 2) (hk : k < 2 * C.nRegs) (g : ℕ → DetectorBlock)
    (hprobeC : ∀ i, (g i).probeClass = clsDetProbe C p k) :
    DetectorGridFits (compileNetwork C) (stDet C k) (clsDetC C k) (netE C) 10 g := by
  have he := netE_ge C
  have hiC := clsDetC_info C hk
  have hiP := clsDetProbe_info C hp hk
  refine ⟨by rw [compileNetwork_station C hiC.1, hiC.2], by omega,
    by rw [compileNetwork_service C hiC.1, hiC.2]; omega,
    fun i => by rw [hprobeC i, compileNetwork_station C hiP.1, hiP.2],
    fun i => by rw [hprobeC i, compileNetwork_service C hiP.1, hiP.2]; omega,
    fun i => by rw [hprobeC i, compileNetwork_service C hiC.1, hiC.2,
      compileNetwork_service C hiP.1, hiP.2]; omega⟩

private theorem div_mod_one_add {e r : ℕ} (hr : r < e) :
    (e + r) / e = 1 ∧ (e + r) % e = r := by
  have he : 0 < e := by omega
  have h1 : (e * 1 + r) / e = 1 := by
    rw [Nat.mul_add_div he, Nat.div_eq_of_lt hr, Nat.add_zero]
  have h2 : (e * 1 + r) % e = r := by
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
  simpa [Nat.mul_one] using And.intro h1 h2

private theorem div_mod_eq_one_iff {t e r : ℕ} (hr : r < e) :
    ((t / e == 1) = true ∧ t % e = r) ↔ t = e + r := by
  constructor
  · rintro ⟨hd, hm⟩
    have hd' : t / e = 1 := by simpa using hd
    have hdiv := Nat.div_add_mod t e; rw [hd', hm] at hdiv; omega
  · rintro rfl
    have h := div_mod_one_add hr
    simp [h.1, h.2]

private theorem det_grid_tape_eq {C : GateCircuit} (hC : C.WF) {p k t : ℕ}
    (hk : k < 2 * C.nRegs) (g : ℕ → DetectorBlock)
    (hprobe : ∀ i, (g i).hasProbe = (i == 1))
    (hprobeC : ∀ i, (g i).probeClass = clsDetProbe C p k)
    (hprobeT : ∀ i, (g i).probeTail = delGate0Route C p (C.nMem + k)) :
    detectorGridTape (netE C) 10 [clsDetC C k, clsH C (otherSide k)] g t =
      (if (g (t / netE C)).hasTransit = true ∧ t % netE C = 0 then
        [[clsDetC C k, clsH C (otherSide k)]] else []) ++
      (if t = netE C + 10 then [detProbeRoute C p k] else []) := by
  have he := netE_ge C
  unfold detectorGridTape DetectorBlock.tape detectorTape
  rw [hprobe, hprobeC, hprobeT, detProbeRoute_eq hC p hk]
  have ht10 := div_mod_eq_one_iff (t := t) (e := netE C) (r := 10) (by omega)
  simp only [Bool.and_eq_true, beq_iff_eq]
  congr 1
  by_cases h10 : t = netE C + 10
  · have hb := ht10.mpr h10
    have hb' : t / netE C = 1 ∧ t % netE C = 10 := ⟨by simpa using hb.1, hb.2⟩
    rw [if_pos hb', if_pos h10]
  · have hnb : ¬ (t / netE C = 1 ∧ t % netE C = 10) := fun h => h10 (ht10.mp ⟨by simp [h.1], h.2⟩)
    rw [if_neg hnb, if_neg h10]

private theorem perm_append_two {α : Type _} (l : List α) (a b : α) :
    (l ++ [a, b]).Perm (a :: b :: l) :=
  List.perm_append_comm

private theorem otherSide_even_odd (r : ℕ) :
    otherSide (2 * r) = 2 * r + 1 ∧ otherSide (2 * r + 1) = 2 * r := by
  unfold otherSide; constructor <;> simp

private theorem gathered_nil (a : ℕ → List Job) (k : ℕ) (h : ∀ i < k, a i = []) :
    gathered a k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gathered, ih (fun i hi => h i (by omega)), h k (Nat.lt_succ_self k)]; rfl

private theorem gathered_split_later (a : ℕ → List Job) (eu : ℕ) (heu : 0 < eu) :
    gathered a (8 * eu) =
      a 0 ++ gathered (fun i => a (i + 1)) (eu - 1) ++ a eu ++
      gathered (fun i => a (eu + i + 1)) (5 * eu - 1) ++ a (6 * eu) ++
      gathered (fun i => a (6 * eu + i + 1)) (2 * eu - 1) ∧
    gathered a (9 * eu) =
      gathered a (8 * eu) ++ a (8 * eu) ++ gathered (fun i => a (8 * eu + i + 1)) (eu - 1) := by
  have stepSplit (k len : ℕ) (hlen : 0 < len) :
      gathered a (k + len) = gathered a k ++ a k ++ gathered (fun i => a (k + i + 1)) (len - 1) := by
    have h1 := gathered_add a (k + 1) (len - 1)
    rw [show k + 1 + (len - 1) = k + len by omega, gathered] at h1
    have hfun : (fun i => a (k + 1 + i)) = (fun i => a (k + i + 1)) := by
      funext i; congr 1; omega
    rw [hfun] at h1; exact h1
  have h1 := stepSplit 0 eu heu
  have h6 := stepSplit eu (5 * eu) (by omega)
  have h8 := stepSplit (6 * eu) (2 * eu) (by omega)
  have h9 := stepSplit (8 * eu) eu heu
  simp only [Nat.zero_add, gathered, List.nil_append] at h1
  rw [show eu + 5 * eu = 6 * eu by omega] at h6
  rw [show 6 * eu + 2 * eu = 8 * eu by omega] at h8
  rw [show 8 * eu + eu = 9 * eu by omega] at h9
  exact ⟨by rw [h8, h6, h1], h9⟩

/-! ### 1. Frame 0 local pair bundle -/

def frame0PairMain0Tape (C : GateCircuit) (r : ℕ) : ℕ → List Job :=
  frame0EvenTape (netE C) [clsL C (2 * r), clsDetC C (2 * r), clsH C (2 * r + 1)]
    [clsH C (2 * r)] [clsP C (2 * r)]

def frame0PairMain1Tape (C : GateCircuit) (r : ℕ) : ℕ → List Job :=
  frame0OddTape (netE C) [clsL C (2 * r + 1), clsDetC C (2 * r + 1), clsH C (2 * r)]
    [clsH C (2 * r + 1)] [clsQ C (2 * r + 1)]

def frame0PairDetTape (C : GateCircuit) (k : ℕ) : ℕ → List Job :=
  detectorGridTape (netE C) 10 [clsDetC C k, clsH C (otherSide k)] (pairFrame0DetBlock C k)

theorem pair_frame0_local {C : GateCircuit} (hC : C.WF) (o : EventOrder)
    {r : ℕ} (hr : r < C.nRegs) :
    let N := compileNetwork C
    let e := netE C
    let k0 := 2 * r
    let k1 := 2 * r + 1
    let f0 := feed N (stMain C k0) o (frame0PairMain0Tape C r) ([], [])
    let f1 := feed N (stMain C k1) o (frame0PairMain1Tape C r) ([], [])
    let fD0 := feed N (stDet C k0) o (frame0PairDetTape C k0) ([], [])
    let fD1 := feed N (stDet C k1) o (frame0PairDetTape C k1) ([], [])
    f0 (900 * e) = ([], [⟨stMain C k0, [clsP C k0], 400 * e + 1⟩]) ∧
    f1 (900 * e) = ([], []) ∧
    fD0 (900 * e) = ([], []) ∧
    fD1 (900 * e) = ([], []) ∧
    (∀ t < 900 * e,
      completed (stMain C k0) (f0 t).2 =
        if t = e then some [clsDetC C k0, clsH C k1] else none) ∧
    (∀ t < 900 * e,
      completed (stMain C k1) (f1 t).2 =
        if t = e then some [clsDetC C k1, clsH C k0] else none) ∧
    (∀ t < 900 * e,
      completed (stDet C k0) (fD0 t).2 =
        if t = e + 20 then some [clsH C k1]
        else if t = e + 21 then some (delGate0Route C 0 (C.nMem + k0)) else none) ∧
    (∀ t < 900 * e,
      completed (stDet C k1) (fD1 t).2 =
        if t = e + 20 then some [clsH C k0]
        else if t = e + 21 then some (delGate0Route C 0 (C.nMem + k1)) else none) ∧
    (∀ t < 900 * e,
      frame0PairDetTape C k0 t =
        (if t = e then [[clsDetC C k0, clsH C k1]] else []) ++
        (if t = e + 10 then [detProbeRoute C 0 k0] else [])) ∧
    (∀ t < 900 * e,
      frame0PairDetTape C k1 t =
        (if t = e then [[clsDetC C k1, clsH C k0]] else []) ++
        (if t = e + 10 then [detProbeRoute C 0 k1] else [])) := by
  dsimp only
  have he := netE_ge C
  have hk0 : 2 * r < 2 * C.nRegs := by omega
  have hk1 : 2 * r + 1 < 2 * C.nRegs := by omega
  have hL0 := clsL_info C hk0; have hH0 := clsH_info C hk0; have hP0 := clsP_info C hk0
  have hL1 := clsL_info C hk1; have hH1 := clsH_info C hk1; have hQ1 := clsQ_info C hk1
  have hC0 := clsDetC_info C hk0; have hC1 := clsDetC_info C hk1
  have hPr0 := clsDetProbe_info C (by omega : 0 < 2) hk0
  have hPr1 := clsDetProbe_info C (by omega : 0 < 2) hk1
  have hfit0 := pair_det_fits (by omega : 0 < 2) hk0 (pairFrame0DetBlock C (2 * r)) (fun _ => rfl)
  have hfit1 := pair_det_fits (by omega : 0 < 2) hk1 (pairFrame0DetBlock C (2 * r + 1)) (fun _ => rfl)
  have hf0 : ∀ t ≤ 900 * netE C,
      feed (compileNetwork C) (stMain C (2 * r)) o (frame0PairMain0Tape C r) ([], []) t =
      frame0EvenState (stMain C (2 * r)) (netE C)
        [clsL C (2 * r), clsDetC C (2 * r), clsH C (2 * r + 1)] [clsH C (2 * r)] [clsP C (2 * r)] t :=
    fun t ht => frame0_main_even o (netE C) t he ht
      (by rw [compileNetwork_station C hL0.1, hL0.2]) (by rw [compileNetwork_service C hL0.1, hL0.2])
      (by rw [compileNetwork_station C hH0.1, hH0.2]) (by rw [compileNetwork_service C hH0.1, hH0.2])
      (by rw [compileNetwork_station C hP0.1, hP0.2]) (by rw [compileNetwork_service C hP0.1, hP0.2])
  have hf1 : ∀ t,
      feed (compileNetwork C) (stMain C (2 * r + 1)) o (frame0PairMain1Tape C r) ([], []) t =
      frame0OddState (stMain C (2 * r + 1)) (netE C)
        [clsL C (2 * r + 1), clsDetC C (2 * r + 1), clsH C (2 * r)] [clsH C (2 * r + 1)] [clsQ C (2 * r + 1)] t :=
    fun t => frame0_main_odd o (netE C) t he
      (by rw [compileNetwork_station C hL1.1, hL1.2]) (by rw [compileNetwork_service C hL1.1, hL1.2])
      (by rw [compileNetwork_station C hH1.1, hH1.2]) (by rw [compileNetwork_service C hH1.1, hH1.2])
      (by rw [compileNetwork_station C hQ1.1, hQ1.2]) (by rw [compileNetwork_service C hQ1.1, hQ1.2])
  have hDetSig : ∀ (k : ℕ) (hk : k < 2 * C.nRegs) (t : ℕ), t < 900 * netE C →
      completed (stDet C k) (feed (compileNetwork C) (stDet C k) o (frame0PairDetTape C k) ([], []) t).2 =
        if t = netE C + 20 then some [clsH C (otherSide k)]
        else if t = netE C + 21 then some (delGate0Route C 0 (C.nMem + k)) else none := by
    intro k hk t _
    have hfit := pair_det_fits (by omega : 0 < 2) hk (pairFrame0DetBlock C k) (fun _ => rfl)
    have hdiv := Nat.div_add_mod t (netE C)
    have hmod : t % netE C < netE C := Nat.mod_lt t (by omega)
    have hrew : feed (compileNetwork C) (stDet C k) o (frame0PairDetTape C k) ([], []) t =
        feed (compileNetwork C) (stDet C k) o (frame0PairDetTape C k) ([], []) (netE C * (t / netE C) + t % netE C) :=
      congrArg _ hdiv.symm
    rw [hrew]
    unfold frame0PairDetTape
    rw [detector_grid_signal hfit o [clsH C (otherSide k)] (t / netE C) (t % netE C) hmod
      (by simp) (by simp [pairFrame0DetBlock, delGate0Route])]
    have hCk := clsDetC_info C hk
    have hPk := clsDetProbe_info C (by omega : 0 < 2) hk
    simp only [pairFrame0DetBlock, compileNetwork_service C hCk.1, hCk.2,
      compileNetwork_service C hPk.1, hPk.2]
    have ht20 := div_mod_eq_one_iff (t := t) (e := netE C) (r := 20) (by omega)
    have ht21 := div_mod_eq_one_iff (t := t) (e := netE C) (r := 21) (by omega)
    by_cases h20 : t = netE C + 20
    · have h := ht20.mpr h20
      rw [if_pos (by simp [h.1, h.2]), if_pos h20]
    · by_cases h21 : t = netE C + 21
      · have h := ht21.mpr h21
        have hhd1 : t / netE C = 1 := by simpa using h.1
        rw [if_neg (by simp [h.2]), if_pos (by simp [hhd1, h.2]), if_neg h20, if_pos h21]
      · have hn20 : ¬ ((t / netE C == 1) = true ∧ t % netE C = 20) := fun h => h20 (ht20.mp h)
        have hn21 : ¬ ((t / netE C == 1) = true ∧ t % netE C = 21) := fun h => h21 (ht21.mp h)
        rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun h => hn20 ⟨by simp [h.1], h.2⟩),
            if_neg (by
              simp only [Bool.and_eq_true, beq_iff_eq]
              rintro ⟨hd1, hm⟩
              simp only [hd1, ↓reduceIte] at hm
              exact hn21 ⟨by simp [hd1], hm⟩),
            if_neg h20, if_neg h21]
  have hDetTape : ∀ (k : ℕ) (hk : k < 2 * C.nRegs) (t : ℕ),
      frame0PairDetTape C k t =
        (if t = netE C then [[clsDetC C k, clsH C (otherSide k)]] else []) ++
        (if t = netE C + 10 then [detProbeRoute C 0 k] else []) := by
    intro k hk t
    unfold frame0PairDetTape
    rw [det_grid_tape_eq hC hk (pairFrame0DetBlock C k) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    dsimp only [pairFrame0DetBlock]
    congr 1
    have hte : (t / netE C == 1) = true ∧ t % netE C = 0 ↔ t = netE C := by
      constructor
      · rintro ⟨hd, hm⟩
        have hd' : t / netE C = 1 := by simpa using hd
        have hdiv := Nat.div_add_mod t (netE C); rw [hd', hm] at hdiv; omega
      · rintro rfl; simp [Nat.div_self (by omega : 0 < netE C)]
    by_cases ht' : t = netE C
    · rw [if_pos (hte.mpr ht'), if_pos ht']
    · rw [if_neg (fun h => ht' (hte.mp h)), if_neg ht']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hf0 (900 * netE C) le_rfl]; unfold frame0EvenState
    simp [show ¬ 900 * netE C = 0 by omega, show ¬ 900 * netE C ≤ netE C by omega,
      show ¬ 900 * netE C ≤ netE C + 20 by omega, show ¬ 900 * netE C ≤ 101 * netE C + 20 by omega,
      show ¬ 900 * netE C ≤ 800 * netE C by omega, show 1300 * netE C + 1 - 900 * netE C = 400 * netE C + 1 by omega]
  · rw [hf1 (900 * netE C)]; unfold frame0OddState
    simp [show ¬ 900 * netE C = 0 by omega, show ¬ 900 * netE C ≤ netE C by omega,
      show ¬ 900 * netE C ≤ netE C + 20 by omega, show ¬ 900 * netE C ≤ 50 * netE C by omega,
      show ¬ 900 * netE C ≤ 101 * netE C + 20 by omega, show ¬ 900 * netE C ≤ 301 * netE C + 20 by omega]
  · rw [show 900 * netE C = netE C * 900 by omega]
    exact detector_grid_empty_cut hfit0 o [clsH C (otherSide (2 * r))] 900
  · rw [show 900 * netE C = netE C * 900 by omega]
    exact detector_grid_empty_cut hfit1 o [clsH C (otherSide (2 * r + 1))] 900
  · intro t ht; rw [hf0 t (Nat.le_of_lt ht)]
    exact frame0_even_completed _ _ _ _ _ _ (by simp) he (Nat.le_of_lt ht)
  · intro t _; rw [hf1 t]
    exact frame0_odd_completed _ _ _ _ _ _ (by simp) he t
  · intro t ht; simpa [(otherSide_even_odd r).1] using hDetSig (2 * r) hk0 t ht
  · intro t ht; simpa [(otherSide_even_odd r).2] using hDetSig (2 * r + 1) hk1 t ht
  · intro t _; simpa [(otherSide_even_odd r).1] using hDetTape (2 * r) hk0 t
  · intro t _; simpa [(otherSide_even_odd r).2] using hDetTape (2 * r + 1) hk1 t

/-! ### 2. First-frame local pair bundle (`RegCut.start`) -/

def firstPairSendTape (C : GateCircuit) (kSend qMode : ℕ) (t : ℕ) : List Job :=
  if t = 0 then [[clsL C kSend, clsDetC C kSend, clsH C (otherSide kSend)]]
  else if t = 50 * netE C then [[clsP C kSend]]
  else if t = (900 - 100 * qMode) * netE C then [[clsP C kSend]]
  else []

def firstPairSendFeed (C : GateCircuit) (o : EventOrder) (kSend qMode n : ℕ) (v0 : List Service) :
    ℕ → Queues :=
  feed (compileNetwork C) (stMain C kSend) o (firstPairSendTape C kSend qMode)
    (List.replicate n [clsL C kSend, clsDetC C kSend, clsH C (otherSide kSend)], v0)

def firstPairDetBTape (C : GateCircuit) (o : EventOrder) (p kSend qMode n : ℕ)
    (v0 : List Service) : ℕ → List Job :=
  let fSend := firstPairSendFeed C o kSend qMode n v0
  let gB := routedGrid (netE C) (stMain C kSend) [clsDetC C kSend, clsH C (otherSide kSend)]
    (fun t s => if s = stMain C kSend then (fSend t).2 else []) (pairDetBlock C p kSend)
  detectorGridTape (netE C) 10 [clsDetC C kSend, clsH C (otherSide kSend)] gB

def firstPairDetBFeed (C : GateCircuit) (o : EventOrder) (p kSend qMode n : ℕ)
    (v0 : List Service) : ℕ → Queues :=
  feed (compileNetwork C) (stDet C kSend) o (firstPairDetBTape C o p kSend qMode n v0) ([], [])

def firstPairRecvTape (C : GateCircuit) (o : EventOrder) (p kRecv qMode n : ℕ)
    (v0 : List Service) (t : ℕ) : List Job :=
  let fDetB := firstPairDetBFeed C o p (otherSide kRecv) qMode n v0
  (if completed (stDet C (otherSide kRecv)) (fDetB t).2 = some [clsH C kRecv] then [[clsH C kRecv]] else []) ++
  (if t = 0 then [[clsL C kRecv, clsDetC C kRecv, clsH C (otherSide kRecv)]]
   else if t = 50 * netE C then [[clsQ C kRecv], [clsQ C kRecv]]
   else [])

def firstPairRecvFeed (C : GateCircuit) (o : EventOrder) (p kRecv pMode qMode n : ℕ)
    (v0 : List Service) : ℕ → Queues :=
  feed (compileNetwork C) (stMain C kRecv) o (firstPairRecvTape C o p kRecv qMode n v0)
    ([], [⟨stMain C kRecv, [clsP C kRecv], (5 - pMode) * (100 * netE C) + 1⟩])

def silentPairDetTape (C : GateCircuit) (p k : ℕ) : ℕ → List Job :=
  detectorGridTape (netE C) 10 [clsDetC C k, clsH C (otherSide k)] (pairDetBlock C p k)

def silentPairDetFeed (C : GateCircuit) (o : EventOrder) (p k : ℕ) : ℕ → Queues :=
  feed (compileNetwork C) (stDet C k) o (silentPairDetTape C p k) ([], [])

theorem silentPairDet_local {C : GateCircuit} (hC : C.WF) (o : EventOrder)
    {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    let e := netE C
    silentPairDetFeed C o p k (900 * e) = ([], []) ∧
    (∀ t < 900 * e,
      completed (stDet C k) (silentPairDetFeed C o p k t).2 =
        if t = e + 11 then some (delGate0Route C p (C.nMem + k)) else none) ∧
    (∀ t < 900 * e,
      silentPairDetTape C p k t = if t = e + 10 then [detProbeRoute C p k] else []) := by
  have he := netE_ge C
  have hfit := pair_det_fits hp hk (pairDetBlock C p k) (fun _ => rfl)
  have hPk := clsDetProbe_info C hp hk
  refine ⟨?_, ?_, ?_⟩
  · unfold silentPairDetFeed silentPairDetTape
    rw [show 900 * netE C = netE C * 900 by omega]
    exact detector_grid_empty_cut hfit o [clsH C (otherSide k)] 900
  · intro t _
    have hdiv := Nat.div_add_mod t (netE C)
    have hmod : t % netE C < netE C := Nat.mod_lt t (by omega)
    unfold silentPairDetFeed silentPairDetTape
    have hrew : feed (compileNetwork C) (stDet C k) o
        (detectorGridTape (netE C) 10 [clsDetC C k, clsH C (otherSide k)] (pairDetBlock C p k)) ([], []) t =
        feed (compileNetwork C) (stDet C k) o
        (detectorGridTape (netE C) 10 [clsDetC C k, clsH C (otherSide k)] (pairDetBlock C p k)) ([], [])
        (netE C * (t / netE C) + t % netE C) := congrArg _ hdiv.symm
    rw [hrew, detector_grid_signal hfit o [clsH C (otherSide k)] (t / netE C) (t % netE C) hmod
      (by simp) (by simp [pairDetBlock, delGate0Route])]
    simp only [pairDetBlock, Bool.false_and, Bool.false_eq_true, ite_false,
      compileNetwork_service C hPk.1, hPk.2]
    have ht11 := div_mod_eq_one_iff (t := t) (e := netE C) (r := 11) (by omega)
    by_cases h11 : t = netE C + 11
    · have h := ht11.mpr h11
      rw [if_pos (by simp [h.1, h.2]), if_pos h11]
    · have hn11 : ¬ ((t / netE C == 1) = true ∧ t % netE C = 11) := fun h => h11 (ht11.mp h)
      rw [if_neg (by simp only [Bool.and_eq_true, beq_iff_eq]; exact fun h => hn11 ⟨by simp [h.1], h.2⟩),
          if_neg h11]
  · intro t _
    unfold silentPairDetTape
    rw [det_grid_tape_eq hC hk (pairDetBlock C p k) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]
    simp [pairDetBlock]

private theorem delGate0Route_ne_clsH (C : GateCircuit) {p g k : ℕ} :
    delGate0Route C p g ≠ [clsH C k] := by
  simp [delGate0Route, gateIn0Route]

theorem pair_first_local {C : GateCircuit} (hC : C.WF) (o : EventOrder)
    {p kRecv pMode qMode n : ℕ} {v0 : List Service}
    (hp : p < 2) (hkR : kRecv < 2 * C.nRegs)
    (hpm : 1 ≤ pMode ∧ pMode ≤ 3) (hqm : 1 ≤ qMode ∧ qMode ≤ 3)
    (hpmn : pMode ≤ n + 1)
    (hv0 : advance v0 = []) (hv0_none : completed (stMain C (otherSide kRecv)) v0 = none) :
    let e := netE C
    let kSend := otherSide kRecv
    let fSend := firstPairSendFeed C o kSend qMode n v0
    let fDetB := firstPairDetBFeed C o p kSend qMode n v0
    let fRecv := firstPairRecvFeed C o p kRecv pMode qMode n v0
    let delivered := min (n + 1) (400 - 100 * qMode + finalPExtra o qMode n)
    let b' := n - (399 - 100 * qMode) - finalPExtra o qMode n
    let dPrev' := finalPExtra o qMode n
    fSend (900 * e) =
      (List.replicate b' [clsL C kSend, clsDetC C kSend, clsH C kRecv],
        [⟨stMain C kSend, [clsP C kSend], (500 - 100 * qMode) * e + dPrev' * e + 1⟩]) ∧
    (∃ wf : List Job,
      fRecv (900 * e) = (wf, [⟨stMain C kRecv, [clsH C kRecv], 1⟩]) ∧
      DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] wf ∧
      wf.count [clsH C kRecv] = delivered - pMode ∧
      wf.count [clsL C kRecv, clsDetC C kRecv, clsH C kSend] = 1) ∧
    fDetB (900 * e) = ([], []) ∧
    b' + delivered = n + 1 ∧
    dPrev' ≤ 1 ∧
    (∀ t < 900 * e, completed (stMain C kRecv) (fRecv t).2 = none) ∧
    (∀ t < 900 * e,
      completed (stMain C kSend) (fSend t).2 = none ∨
      completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv]) ∧
    (∀ t < 900 * e,
      completed (stDet C kSend) (fDetB t).2 = none ∨
      completed (stDet C kSend) (fDetB t).2 = some [clsH C kRecv] ∨
      (t = e + 21 ∧ completed (stDet C kSend) (fDetB t).2 = some (delGate0Route C p (C.nMem + kSend)))) ∧
    completed (stDet C kSend) (fDetB (e + 21)).2 = some (delGate0Route C p (C.nMem + kSend)) ∧
    (∀ t < 900 * e,
      firstPairDetBTape C o p kSend qMode n v0 t =
        (if completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv] then
          [[clsDetC C kSend, clsH C kRecv]] else []) ++
        (if t = e + 10 then [detProbeRoute C p kSend] else [])) := by
  dsimp only
  set N := compileNetwork C
  set e := netE C
  set kSend := otherSide kRecv
  have he : 1000 ≤ e := netE_ge C
  have hePos : 0 < e := by omega
  have hp1 : 1 ≤ pMode := hpm.1
  have hp3 : pMode ≤ 3 := hpm.2
  have hq1 : 1 ≤ qMode := hqm.1
  have hq3 : qMode ≤ 3 := hqm.2
  have heqE : e = netE C := rfl
  have hqEq : (900 - 100 * qMode) * e = (900 - 100 * qMode) * netE C := rfl
  have hq600 : 600 * netE C ≤ (900 - 100 * qMode) * netE C := by
    have he' := netE_ge C
    rcases (show qMode = 1 ∨ qMode = 2 ∨ qMode = 3 by omega) with rfl | rfl | rfl <;> omega
  have hq800 : (900 - 100 * qMode) * netE C ≤ 800 * netE C := by
    have he' := netE_ge C
    rcases (show qMode = 1 ∨ qMode = 2 ∨ qMode = 3 by omega) with rfl | rfl | rfl <;> omega
  have hkS : kSend < 2 * C.nRegs := otherSide_lt hkR
  have hInv : otherSide kSend = kRecv := otherSide_invol kRecv
  have hPR := clsP_info C hkR; have hQR := clsQ_info C hkR
  have hHR := clsH_info C hkR; have hLR := clsL_info C hkR
  have hPS := clsP_info C hkS; have hLS := clsL_info C hkS
  have hCS := clsDetC_info C hkS; have hPrS := clsDetProbe_info C hp hkS
  have hsvCS : N.service (clsDetC C kSend) = 20 := by rw [compileNetwork_service C hCS.1, hCS.2]
  have hsvPrS : N.service (clsDetProbe C p kSend) = 1 := by rw [compileNetwork_service C hPrS.1, hPrS.2]
  have hstPS : N.station (clsP C kSend) = stMain C kSend := by rw [compileNetwork_station C hPS.1, hPS.2]
  have hsvPS : N.service (clsP C kSend) = 500 * e := by rw [compileNetwork_service C hPS.1, hPS.2]
  have hstLS : N.station (clsL C kSend) = stMain C kSend := by rw [compileNetwork_station C hLS.1, hLS.2]
  have hsvLS : N.service (clsL C kSend) = e := by rw [compileNetwork_service C hLS.1, hLS.2]
  have hplS : clsP C kSend < clsL C kSend := by unfold clsP clsL; omega
  have hstQR : N.station (clsQ C kRecv) = stMain C kRecv := by rw [compileNetwork_station C hQR.1, hQR.2]
  have hsvQR : N.service (clsQ C kRecv) = 200 * e := by rw [compileNetwork_service C hQR.1, hQR.2]
  have hstHR : N.station (clsH C kRecv) = stMain C kRecv := by rw [compileNetwork_station C hHR.1, hHR.2]
  have hsvHR : N.service (clsH C kRecv) = 100 * e := by rw [compileNetwork_service C hHR.1, hHR.2]
  have hordR : clsQ C kRecv < clsH C kRecv ∧ clsH C kRecv < clsL C kRecv := by
    unfold clsQ clsH clsL; omega
  let aSend := firstPairSendTape C kSend qMode
  let fSend := firstPairSendFeed C o kSend qMode n v0
  let gB := routedGrid e (stMain C kSend) [clsDetC C kSend, clsH C kRecv]
    (fun t s => if s = stMain C kSend then (fSend t).2 else []) (pairDetBlock C p kSend)
  let aDetB := firstPairDetBTape C o p kSend qMode n v0
  let fDetB := firstPairDetBFeed C o p kSend qMode n v0
  let detOnly : ℕ → List Job := fun i =>
    if completed (stDet C kSend) (fDetB i).2 = some [clsH C kRecv] then [[clsH C kRecv]] else []
  let extR : ℕ → List Job := fun i =>
    if i = 0 then [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]]
    else if i = 50 * e then [[clsQ C kRecv], [clsQ C kRecv]] else []
  let aRecv := firstPairRecvTape C o p kRecv qMode n v0
  let fRecv := firstPairRecvFeed C o p kRecv pMode qMode n v0
  have haS0 : aSend 0 = [[clsL C kSend, clsDetC C kSend, clsH C kRecv]] := by
    simp [aSend, firstPairSendTape, hInv]
  have hqS1 : ∀ i, 0 < i → i < 50 * e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend, firstPairSendTape]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hPS1 : aSend (50 * e) = [[clsP C kSend]] := by
    dsimp only [aSend, firstPairSendTape]; rw [if_neg (by omega), if_pos rfl]
  have hqS2 : ∀ i, 50 * e < i → i < (900 - 100 * qMode) * e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend, firstPairSendTape]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hPS2 : aSend ((900 - 100 * qMode) * e) = [[clsP C kSend]] := by
    dsimp only [aSend, firstPairSendTape]
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hqS3 : ∀ i, (900 - 100 * qMode) * e < i → i < 900 * e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend, firstPairSendTape]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hfitB : DetectorGridFits N (stDet C kSend) (clsDetC C kSend) e 10 gB :=
    pair_det_fits hp hkS gB (fun _ => rfl)
  -- 1. Sender frame end.
  have hSendEnd : fSend (900 * e) =
      (List.replicate (n - (399 - 100 * qMode) - finalPExtra o qMode n)
        [clsL C kSend, clsDetC C kSend, clsH C kRecv],
        [⟨stMain C kSend, [clsP C kSend], (500 - 100 * qMode) * e + finalPExtra o qMode n * e + 1⟩]) := by
    simpa only [fSend, firstPairSendFeed, hInv] using
      first_sender_frame_end (N := N) (s := stMain C kSend) (p := clsP C kSend) (l := clsL C kSend)
        (pt := []) (lt := [clsDetC C kSend, clsH C kRecv]) (v := v0) (e := e) (q := qMode)
        o aSend n hePos hqm hstLS hsvLS hv0 haS0 hstPS hsvPS hplS hqS1 hPS1 hqS2 hPS2 hqS3
  -- 2. Sender completion signal and grid.
  have hSendSig : ∀ t < 900 * e,
      completed (stMain C kSend) (fSend t).2 = none ∨
      completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv] := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; exact Or.inl hv0_none
    · have hsig := first_sender_completion_signal (N := N) (s := stMain C kSend)
        (p := clsP C kSend) (l := clsL C kSend) (lt := [clsDetC C kSend, clsH C kRecv])
        (v := v0) (e := e) (q := qMode) o aSend n t hePos hqm hstLS hsvLS hv0 haS0 hstPS hsvPS hplS
        (by simp) hqS1 hPS1 hqS2 hPS2 hqS3 (by omega) (Nat.le_of_lt ht)
      dsimp only [fSend, firstPairSendFeed]; rw [hInv, hsig]
      split <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hSendE : completed (stMain C kSend) (fSend e).2 = some [clsDetC C kSend, clsH C kRecv] := by
    have hsig := first_sender_nth_signal (N := N) (s := stMain C kSend) (l := clsL C kSend)
      (tail := [clsDetC C kSend, clsH C kRecv]) (v := v0) (stride := e) o aSend n 0 hePos hstLS hsvLS hv0
      (by simp) haS0 (by omega) hqS1
    simpa [fSend, firstPairSendFeed, hInv] using hsig
  -- 3. Detector B tape equation & signal characterization.
  have hDetBTape : ∀ t < 900 * e,
      aDetB t =
        (if completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv] then
          [[clsDetC C kSend, clsH C kRecv]] else []) ++
        (if t = e + 10 then [detProbeRoute C p kSend] else []) := by
    intro t ht
    dsimp only [aDetB, firstPairDetBTape]
    rw [det_grid_tape_eq hC hkS _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), hInv]
    apply congrArg (· ++ _)
    by_cases hmod : t % e = 0
    · have hmul : netE C * (t / netE C) = t := by
        have h1 := Nat.div_add_mod t (netE C)
        have h2 : t % netE C = 0 := hmod
        omega
      dsimp only [routedGrid]
      simp only [↓reduceIte, hmul]
      by_cases hc : completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv]
      · rw [if_pos ⟨decide_eq_true hc, hmod⟩, if_pos hc]
      · rw [if_neg (fun h => hc (of_decide_eq_true h.1)), if_neg hc]
    · rw [if_neg (fun h => hmod h.2), if_neg]
      intro hc
      by_cases ht0 : t = 0
      · subst ht0; exact hmod (Nat.zero_mod e)
      · have hgrid := first_sender_completion_grid (N := N) (s := stMain C kSend)
          (p := clsP C kSend) (l := clsL C kSend) (lt := [clsDetC C kSend, clsH C kRecv])
          (v := v0) (e := e) (q := qMode) o aSend n t hePos hqm hstLS hsvLS hv0 haS0 hstPS hsvPS hplS
          (by simp) hqS1 hPS1 hqS2 hPS2 hqS3 (by omega) (Nat.le_of_lt ht) (by rw [← hInv]; exact hc)
        exact hmod (Nat.mod_eq_zero_of_dvd hgrid.2.1)
  have hDetBEnd : fDetB (900 * e) = ([], []) := by
    dsimp only [fDetB, firstPairDetBFeed, firstPairDetBTape]
    rw [show 900 * e = e * 900 by omega, hInv]
    exact detector_grid_empty_cut hfitB o [clsH C kRecv] 900
  have hDetB21 : completed (stDet C kSend) (fDetB (e + 21)).2 = some (delGate0Route C p (C.nMem + kSend)) := by
    dsimp only [fDetB, firstPairDetBFeed, firstPairDetBTape]
    rw [hInv, show e + 21 = e * 1 + 21 by omega]
    rw [detector_grid_signal hfitB o [clsH C kRecv] 1 21 (by omega) (by simp) (by simp [gB, routedGrid, pairDetBlock, delGate0Route])]
    simp [gB, routedGrid, pairDetBlock, hSendE, hsvCS, hsvPrS]
  have hDetBSig : ∀ t < 900 * e,
      completed (stDet C kSend) (fDetB t).2 = none ∨
      completed (stDet C kSend) (fDetB t).2 = some [clsH C kRecv] ∨
      (t = e + 21 ∧ completed (stDet C kSend) (fDetB t).2 = some (delGate0Route C p (C.nMem + kSend))) := by
    intro t _
    have hdiv := Nat.div_add_mod t e
    have hmod : t % e < e := Nat.mod_lt t hePos
    dsimp only [fDetB, firstPairDetBFeed, firstPairDetBTape]
    have hrew : feed N (stDet C kSend) o
        (detectorGridTape e 10 [clsDetC C kSend, clsH C kRecv] gB) ([], []) t =
        feed N (stDet C kSend) o
        (detectorGridTape e 10 [clsDetC C kSend, clsH C kRecv] gB) ([], []) (e * (t / e) + t % e) :=
      congrArg _ hdiv.symm
    rw [hInv, hrew, detector_grid_signal hfitB o [clsH C kRecv] (t / e) (t % e) hmod
      (by simp) (by simp [gB, routedGrid, pairDetBlock, delGate0Route])]
    dsimp only [gB, routedGrid, pairDetBlock]
    simp only [↓reduceIte, hsvCS, hsvPrS]
    by_cases hc : completed (stMain C kSend) (fSend (e * (t / e))).2 = some [clsDetC C kSend, clsH C kRecv]
    · simp only [hc, decide_true, Bool.true_and, ↓reduceIte]
      split
      · exact Or.inr (Or.inl rfl)
      · split
        · rename_i _ h2
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          exact Or.inr (Or.inr ⟨by rw [h2.1, h2.2] at hdiv; omega, rfl⟩)
        · exact Or.inl rfl
    · simp only [hc, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h2
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        rw [h2.1, Nat.mul_one] at hc
        exact absurd hSendE hc
      · exact Or.inl rfl
  -- 4. Receiver first frame.
  let rCut := (5 - pMode) * (100 * e)
  have hdur : rCut + 4 * (100 * e) + pMode * (100 * e) = 900 * e := by
    have := first_receiver_duration pMode (100 * e) (by omega); dsimp only [rCut]; omega
  have hrCut_gt : 50 * e < rCut := by
    dsimp only [rCut]; interval_cases pMode <;> simp <;> omega
  have hdetOnly_data : ∀ t, DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] (detOnly t) := by
    intro t x hx; dsimp only [detOnly] at hx; split at hx
    · exact Or.inl (List.mem_singleton.mp hx)
    · simp at hx
  have haRecv_perm_split (k : ℕ) :
      (gathered aRecv k).Perm (gathered detOnly k ++ gathered extR k) := by
    induction k with
    | zero => simp [gathered]
    | succ k ih =>
      rw [gathered, gathered, gathered]
      have h1 : (gathered aRecv k ++ (detOnly k ++ extR k)).Perm
          ((gathered detOnly k ++ gathered extR k) ++ (detOnly k ++ extR k)) := ih.append_right _
      exact h1.trans (by
        rw [List.append_assoc, List.append_assoc]; apply List.Perm.append_left
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.Perm.append_right _ List.perm_append_comm)
  have hextR_rCut : gathered extR rCut =
      [[clsL C kRecv, clsDetC C kRecv, clsH C kSend], [clsQ C kRecv], [clsQ C kRecv]] := by
    have h1 : gathered extR (50 * e + 1) =
        [[clsL C kRecv, clsDetC C kRecv, clsH C kSend], [clsQ C kRecv], [clsQ C kRecv]] := by
      have hg0 : gathered extR 1 = [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]] := by simp [gathered, extR]
      have hmid : gathered (fun j => extR (1 + j)) (50 * e - 1) = [] :=
        gathered_nil _ _ (fun j hj => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
      have hg50 := gathered_add extR 1 (50 * e - 1)
      rw [show 1 + (50 * e - 1) = 50 * e by omega, hg0, hmid, List.append_nil] at hg50
      rw [gathered, hg50]
      have h50 : extR (50 * e) = [[clsQ C kRecv], [clsQ C kRecv]] := by
        dsimp only [extR]; rw [if_neg (by omega), if_pos rfl]
      rw [h50]; rfl
    have htail : gathered (fun j => extR (50 * e + 1 + j)) (rCut - (50 * e + 1)) = [] :=
      gathered_nil _ _ (fun j _ => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
    have hadd := gathered_add extR (50 * e + 1) (rCut - (50 * e + 1))
    rw [show 50 * e + 1 + (rCut - (50 * e + 1)) = rCut by omega, h1, htail, List.append_nil] at hadd
    exact hadd
  let d : List Job := gathered detOnly rCut ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]]
  have hctrl : (gathered aRecv rCut).Perm ([clsQ C kRecv] :: [clsQ C kRecv] :: d) := by
    have hp' := haRecv_perm_split rCut; rw [hextR_rCut] at hp'
    refine hp'.trans ?_; dsimp only [d]
    have h1 : (gathered detOnly rCut ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend], [clsQ C kRecv], [clsQ C kRecv]]).Perm
        (gathered detOnly rCut ++ ([[clsL C kRecv, clsDetC C kRecv, clsH C kSend]] ++ [[clsQ C kRecv], [clsQ C kRecv]])) :=
      List.Perm.refl _
    refine h1.trans ?_; rw [← List.append_assoc]; exact List.perm_append_comm
  have hd_data : DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] d :=
    DataJobs.append (gathered_all rCut (fun t _ => hdetOnly_data t)) (by
      intro x hx; simp only [List.mem_singleton] at hx; exact Or.inr hx)
  have hdata_after : ∀ t, rCut ≤ t → t < rCut + 4 * (100 * e) + pMode * (100 * e) →
      DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] (aRecv t) := by
    intro t ht1 _
    have hext0 : extR t = [] := by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)]
    have haR : aRecv t = detOnly t := by change detOnly t ++ extR t = detOnly t; rw [hext0, List.append_nil]
    rw [haR]; exact hdetOnly_data t
  have hEnough : pMode ≤ (d ++ gathered (fun i => aRecv (rCut + i)) (4 * (100 * e))).count [clsH C kRecv] := by
    apply first_receiver_old_stock (q := clsQ C kRecv) (h := clsH C kRecv) (by omega) hctrl
    have hcut51 : 51 * e ≤ rCut + 4 * (100 * e) := first_receiver_cut_fits e pMode
    have hmin : pMode ≤ min (n + 1) 50 := Nat.le_min.mpr ⟨hpmn, by omega⟩
    have hdetCount : min (n + 1) 50 ≤ (gathered aRecv (rCut + 4 * (100 * e))).count [clsH C kRecv] := by
      have hcB : N.service (clsDetC C kSend) < e := by rw [hsvCS]; omega
      let time := fun i => e * (i + 1) + N.service (clsDetC C kSend)
      have hbound (i : ℕ) (hi : i < min (n + 1) 50) : e * (i + 1) ≤ 50 * e := by
        simpa only [Nat.mul_comm e 50] using Nat.mul_le_mul_left e
          (show i + 1 ≤ 50 from hi.trans_le (Nat.min_le_right _ _))
      have hlt (i : ℕ) (hi : i < min (n + 1) 50) : time i < rCut + 4 * (100 * e) := by
        have := hbound i hi; dsimp only [time]; omega
      apply gathered_count_of_hits _ _ time
        (fun i j hij => Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (by omega) hePos) _)
        _ _ hlt
      intro i hi
      have hsig := first_sender_nth_signal (N := N) (s := stMain C kSend) (l := clsL C kSend)
        (tail := [clsDetC C kSend, clsH C kRecv]) (v := v0) (stride := e) o aSend n i hePos hstLS hsvLS hv0
        (by simp) haS0 hi hqS1
      have hdetSig : completed (stDet C kSend) (fDetB (time i)).2 = some [clsH C kRecv] := by
        dsimp only [fDetB, firstPairDetBFeed, firstPairDetBTape, time]
        rw [hInv, detector_grid_signal hfitB o [clsH C kRecv] (i + 1) (N.service (clsDetC C kSend))
          hcB (by simp) (by simp [gB, routedGrid, pairDetBlock, delGate0Route])]
        dsimp only [gB, routedGrid, pairDetBlock]
        simp only [↓reduceIte]
        rw [show (fSend (e * (i + 1))).2 = (feed N (stMain C kSend) o aSend
          (List.replicate n [clsL C kSend, clsDetC C kSend, clsH C kRecv], v0) (e * (i + 1))).2 by
            dsimp only [fSend, firstPairSendFeed]; rw [hInv],
          hsig, decide_eq_true rfl, Bool.true_and, beq_self_eq_true, if_pos rfl]
      dsimp only [aRecv, firstPairRecvTape]; rw [if_pos hdetSig]; simp
    exact hmin.trans hdetCount
  obtain ⟨wf, hRecvEnd, hwfData, hwfH, hwfL, hRecvNone⟩ :=
    receiver_first_frame (N := N) (s := stMain C kRecv) (p := clsP C kRecv) (q := clsQ C kRecv)
      (h := clsH C kRecv) (l := clsL C kRecv) (lt := [clsDetC C kRecv, clsH C kSend])
      o aRecv d rCut (100 * e) pMode (by omega) hpm.1 hordR ⟨hstQR, hstHR⟩
      ⟨by rw [hsvQR]; omega, hsvHR⟩ hctrl hd_data hdata_after hEnough
  rw [hdur] at hRecvEnd hRecvNone
  have hArrPerm : (d ++ gathered (fun i => aRecv (rCut + i)) (4 * (100 * e)) ++
      gathered (fun i => aRecv (rCut + 4 * (100 * e) + i)) (pMode * (100 * e))).Perm
      (gathered detOnly (900 * e) ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]]) := by
    have hsplit900 : gathered aRecv (900 * e) =
        gathered aRecv rCut ++ gathered (fun i => aRecv (rCut + i)) (4 * (100 * e)) ++
        gathered (fun i => aRecv (rCut + 4 * (100 * e) + i)) (pMode * (100 * e)) := by
      conv_lhs => rw [← hdur]; rw [gathered_add, gathered_add]
    have hp1 : (gathered aRecv (900 * e)).Perm
        ([clsQ C kRecv] :: [clsQ C kRecv] :: (d ++ gathered (fun i => aRecv (rCut + i)) (4 * (100 * e)) ++
          gathered (fun i => aRecv (rCut + 4 * (100 * e) + i)) (pMode * (100 * e)))) := by
      rw [hsplit900]
      have h1 := (hctrl.append_right (gathered (fun i => aRecv (rCut + i)) (4 * (100 * e)))).append_right
        (gathered (fun i => aRecv (rCut + 4 * (100 * e) + i)) (pMode * (100 * e)))
      simpa [List.cons_append] using h1
    have hp2 : (gathered aRecv (900 * e)).Perm
        ([clsQ C kRecv] :: [clsQ C kRecv] :: (gathered detOnly (900 * e) ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]])) := by
      have hext900 : gathered extR (900 * e) =
          [[clsL C kRecv, clsDetC C kRecv, clsH C kSend], [clsQ C kRecv], [clsQ C kRecv]] := by
        have htail : gathered (fun j => extR (rCut + j)) (900 * e - rCut) = [] :=
          gathered_nil _ _ (fun j _ => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
        have hadd := gathered_add extR rCut (900 * e - rCut)
        rw [show rCut + (900 * e - rCut) = 900 * e by omega, hextR_rCut, htail, List.append_nil] at hadd
        exact hadd
      have hsp := haRecv_perm_split (900 * e); rw [hext900] at hsp
      refine hsp.trans ?_
      have h1 : (gathered detOnly (900 * e) ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend], [clsQ C kRecv], [clsQ C kRecv]]).Perm
          ((gathered detOnly (900 * e) ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]]) ++ [[clsQ C kRecv], [clsQ C kRecv]]) := by
        rw [List.append_assoc]; exact List.Perm.refl _
      exact h1.trans (perm_append_two _ _ _)
    exact List.Perm.cons_inv (List.Perm.cons_inv (hp1.symm.trans hp2))
  have hDetTotal : (gathered detOnly (900 * e)).count [clsH C kRecv] =
      min (n + 1) (400 - 100 * qMode + finalPExtra o qMode n) := by
    apply first_detector_total_highs (N := N) (src := stMain C kSend) (det := stDet C kSend)
      (p := clsP C kSend) (l := clsL C kSend) (c := clsDetC C kSend) (h := clsH C kRecv)
      (e := e) (q := qMode) (x := 10) (v0 := v0) o aSend detOnly n
      (fun t s => if s = stMain C kSend then (fSend t).2 else []) (pairDetBlock C p kSend)
      hfitB (fun _ => by simp [pairDetBlock, delGate0Route]) (fun _ => delGate0Route_ne_clsH C)
      hePos hqm hstLS hsvLS hstPS hsvPS hplS hv0 hv0_none haS0 hqS1 hPS1 hqS2 hPS2 hqS3
    · intro t _; rw [if_pos rfl]; dsimp only [fSend, firstPairSendFeed]; rw [hInv]
    · intro t _; simp only [detOnly, fDetB, firstPairDetBFeed, firstPairDetBTape, hInv]
      split <;> simp
  have hDetNoL : (gathered detOnly (900 * e)).count [clsL C kRecv, clsDetC C kRecv, clsH C kSend] = 0 := by
    rw [List.count_eq_zero]; intro hm
    have hmem : ∀ x ∈ gathered detOnly (900 * e), x = [clsH C kRecv] :=
      gathered_all (900 * e) (fun t _ x hx => by
        dsimp only [detOnly] at hx; split at hx
        · exact List.mem_singleton.mp hx
        · simp at hx)
    have hEq := hmem _ hm
    simp at hEq
  have hwfH_exact : wf.count [clsH C kRecv] =
      min (n + 1) (400 - 100 * qMode + finalPExtra o qMode n) - pMode := by
    rw [hwfH, hArrPerm.count_eq [clsH C kRecv], List.count_append, hDetTotal]; simp
  have hwfL_exact : wf.count [clsL C kRecv, clsDetC C kRecv, clsH C kSend] = 1 := by
    rw [hwfL, hArrPerm.count_eq [clsL C kRecv, clsDetC C kRecv, clsH C kSend],
      List.count_append, hDetNoL]; simp
  have hdP_le : finalPExtra o qMode n ≤ 1 := by unfold finalPExtra; split <;> omega
  have hSum : (n - (399 - 100 * qMode) - finalPExtra o qMode n) +
      min (n + 1) (400 - 100 * qMode + finalPExtra o qMode n) = n + 1 := by omega
  exact ⟨hSendEnd, ⟨wf, hRecvEnd, hwfData, hwfH_exact, hwfL_exact⟩, hDetBEnd, hSum, hdP_le,
    fun t ht => hRecvNone t (Nat.le_of_lt ht), hSendSig, hDetBSig, hDetB21, hDetBTape⟩

/-! ### 3. Later-frame local pair bundle (`RegCut.mid`) -/

def laterPairSendTape (C : GateCircuit) (kSend qMode : ℕ) (t : ℕ) : List Job :=
  if t = 0 then [[clsL C kSend, clsDetC C kSend, clsH C (otherSide kSend)]]
  else if t = 50 * netE C then [[clsQ C kSend]]
  else if t = (900 - 100 * qMode) * netE C then [[clsP C kSend]]
  else []

def laterPairSendFeed (C : GateCircuit) (o : EventOrder) (kSend qMode b dPrev : ℕ) : ℕ → Queues :=
  feed (compileNetwork C) (stMain C kSend) o (laterPairSendTape C kSend qMode)
    (List.replicate b [clsL C kSend, clsDetC C kSend, clsH C (otherSide kSend)],
      [⟨stMain C kSend, [clsP C kSend], (500 - 100 * qMode) * netE C + dPrev * netE C + 1⟩])

def laterPairDetBTape (C : GateCircuit) (o : EventOrder) (p kSend qMode b dPrev : ℕ) :
    ℕ → List Job :=
  let fSend := laterPairSendFeed C o kSend qMode b dPrev
  let gB := routedGrid (netE C) (stMain C kSend) [clsDetC C kSend, clsH C (otherSide kSend)]
    (fun t s => if s = stMain C kSend then (fSend t).2 else []) (pairDetBlock C p kSend)
  detectorGridTape (netE C) 10 [clsDetC C kSend, clsH C (otherSide kSend)] gB

def laterPairDetBFeed (C : GateCircuit) (o : EventOrder) (p kSend qMode b dPrev : ℕ) :
    ℕ → Queues :=
  feed (compileNetwork C) (stDet C kSend) o (laterPairDetBTape C o p kSend qMode b dPrev) ([], [])

def laterPairRecvTape (C : GateCircuit) (o : EventOrder) (p kRecv qMode b dPrev : ℕ)
    (t : ℕ) : List Job :=
  let fDetB := laterPairDetBFeed C o p (otherSide kRecv) qMode b dPrev
  (if completed (stDet C (otherSide kRecv)) (fDetB t).2 = some [clsH C kRecv] then [[clsH C kRecv]] else []) ++
  (if t = 0 then [[clsL C kRecv, clsDetC C kRecv, clsH C (otherSide kRecv)]]
   else if t = 50 * netE C then [[clsP C kRecv], [clsQ C kRecv]]
   else [])

def laterPairRecvFeed (C : GateCircuit) (o : EventOrder) (p kRecv qMode b dPrev : ℕ)
    (w : List Job) : ℕ → Queues :=
  feed (compileNetwork C) (stMain C kRecv) o (laterPairRecvTape C o p kRecv qMode b dPrev)
    (w, [⟨stMain C kRecv, [clsH C kRecv], 1⟩])

theorem pair_later_local {C : GateCircuit} (hC : C.WF) (o : EventOrder)
    {p kRecv qMode b dPrev : ℕ} {w : List Job}
    (hp : p < 2) (hkR : kRecv < 2 * C.nRegs)
    (hqm : 1 ≤ qMode ∧ qMode ≤ 3) (hd : dPrev ≤ 1)
    (hwData : DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C (otherSide kRecv)] w)
    (hwH : 1 ≤ w.count [clsH C kRecv]) :
    let e := netE C
    let kSend := otherSide kRecv
    let fSend := laterPairSendFeed C o kSend qMode b dPrev
    let fDetB := laterPairDetBFeed C o p kSend qMode b dPrev
    let fRecv := laterPairRecvFeed C o p kRecv qMode b dPrev w
    let k := laterPExtra o dPrev b
    let delivered := min (b + 1) (200 - dPrev + k)
    let b' := b - (199 - dPrev) - k
    fSend (900 * e) =
      (List.replicate b' [clsL C kSend, clsDetC C kSend, clsH C kRecv],
        [⟨stMain C kSend, [clsP C kSend], (500 - 100 * qMode) * e + k * e + 1⟩]) ∧
    (∃ wf : List Job,
      fRecv (900 * e) = (wf, [⟨stMain C kRecv, [clsH C kRecv], 1⟩]) ∧
      DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] wf ∧
      wf.count [clsH C kRecv] = w.count [clsH C kRecv] + delivered - 2 ∧
      wf.count [clsL C kRecv, clsDetC C kRecv, clsH C kSend] =
        w.count [clsL C kRecv, clsDetC C kRecv, clsH C kSend] + 1) ∧
    fDetB (900 * e) = ([], []) ∧
    b' + delivered = b + 1 ∧
    k ≤ 1 ∧
    (∀ t < 900 * e, completed (stMain C kRecv) (fRecv t).2 = none) ∧
    (∀ t < 900 * e,
      completed (stMain C kSend) (fSend t).2 = none ∨
      completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv]) ∧
    (∀ t < 900 * e,
      completed (stDet C kSend) (fDetB t).2 = none ∨
      completed (stDet C kSend) (fDetB t).2 = some [clsH C kRecv] ∨
      (t = e + 11 ∧ completed (stDet C kSend) (fDetB t).2 = some (delGate0Route C p (C.nMem + kSend)))) ∧
    completed (stDet C kSend) (fDetB (e + 11)).2 = some (delGate0Route C p (C.nMem + kSend)) ∧
    (∀ t < 900 * e,
      laterPairDetBTape C o p kSend qMode b dPrev t =
        (if completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv] then
          [[clsDetC C kSend, clsH C kRecv]] else []) ++
        (if t = e + 10 then [detProbeRoute C p kSend] else [])) := by
  dsimp only
  set N := compileNetwork C
  set e := netE C
  set kSend := otherSide kRecv
  have he : 1000 ≤ e := netE_ge C
  have hePos : 0 < e := by omega
  have hq1 : 1 ≤ qMode := hqm.1
  have hq3 : qMode ≤ 3 := hqm.2
  have heqE : e = netE C := rfl
  have hqEq : (900 - 100 * qMode) * e = (900 - 100 * qMode) * netE C := rfl
  have hq600 : 600 * netE C ≤ (900 - 100 * qMode) * netE C := by
    have he' := netE_ge C
    rcases (show qMode = 1 ∨ qMode = 2 ∨ qMode = 3 by omega) with rfl | rfl | rfl <;> omega
  have hq800 : (900 - 100 * qMode) * netE C ≤ 800 * netE C := by
    have he' := netE_ge C
    rcases (show qMode = 1 ∨ qMode = 2 ∨ qMode = 3 by omega) with rfl | rfl | rfl <;> omega
  have hkS : kSend < 2 * C.nRegs := otherSide_lt hkR
  have hInv : otherSide kSend = kRecv := otherSide_invol kRecv
  have hPR := clsP_info C hkR; have hQR := clsQ_info C hkR; have hHR := clsH_info C hkR
  have hPS := clsP_info C hkS; have hQS := clsQ_info C hkS; have hLS := clsL_info C hkS
  have hCS := clsDetC_info C hkS; have hPrS := clsDetProbe_info C hp hkS
  have hsvCS : N.service (clsDetC C kSend) = 20 := by rw [compileNetwork_service C hCS.1, hCS.2]
  have hsvPrS : N.service (clsDetProbe C p kSend) = 1 := by rw [compileNetwork_service C hPrS.1, hPrS.2]
  have hstPS : N.station (clsP C kSend) = stMain C kSend := by rw [compileNetwork_station C hPS.1, hPS.2]
  have hsvPS : N.service (clsP C kSend) = 500 * e := by rw [compileNetwork_service C hPS.1, hPS.2]
  have hstQS : N.station (clsQ C kSend) = stMain C kSend := by rw [compileNetwork_station C hQS.1, hQS.2]
  have hsvQS : N.service (clsQ C kSend) = 200 * e := by rw [compileNetwork_service C hQS.1, hQS.2]
  have hstLS : N.station (clsL C kSend) = stMain C kSend := by rw [compileNetwork_station C hLS.1, hLS.2]
  have hsvLS : N.service (clsL C kSend) = e := by rw [compileNetwork_service C hLS.1, hLS.2]
  have hplS : clsP C kSend < clsL C kSend := by unfold clsP clsL; omega
  have hqlS : clsQ C kSend < clsL C kSend := by unfold clsQ clsL; omega
  have hstPR : N.station (clsP C kRecv) = stMain C kRecv := by rw [compileNetwork_station C hPR.1, hPR.2]
  have hsvPR : N.service (clsP C kRecv) = 500 * e := by rw [compileNetwork_service C hPR.1, hPR.2]
  have hstQR : N.station (clsQ C kRecv) = stMain C kRecv := by rw [compileNetwork_station C hQR.1, hQR.2]
  have hsvQR : N.service (clsQ C kRecv) = 200 * e := by rw [compileNetwork_service C hQR.1, hQR.2]
  have hstHR : N.station (clsH C kRecv) = stMain C kRecv := by rw [compileNetwork_station C hHR.1, hHR.2]
  have hsvHR : N.service (clsH C kRecv) = 100 * e := by rw [compileNetwork_service C hHR.1, hHR.2]
  have hordR : clsP C kRecv < clsQ C kRecv ∧ clsQ C kRecv < clsH C kRecv ∧ clsH C kRecv < clsL C kRecv := by
    unfold clsP clsQ clsH clsL; omega
  let aSend := laterPairSendTape C kSend qMode
  let fSend := laterPairSendFeed C o kSend qMode b dPrev
  let gB := routedGrid e (stMain C kSend) [clsDetC C kSend, clsH C kRecv]
    (fun t s => if s = stMain C kSend then (fSend t).2 else []) (pairDetBlock C p kSend)
  let aDetB := laterPairDetBTape C o p kSend qMode b dPrev
  let fDetB := laterPairDetBFeed C o p kSend qMode b dPrev
  let detOnly : ℕ → List Job := fun i =>
    if completed (stDet C kSend) (fDetB i).2 = some [clsH C kRecv] then [[clsH C kRecv]] else []
  let extR : ℕ → List Job := fun i =>
    if i = 0 then [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]]
    else if i = 50 * e then [[clsP C kRecv], [clsQ C kRecv]] else []
  let aRecv := laterPairRecvTape C o p kRecv qMode b dPrev
  let fRecv := laterPairRecvFeed C o p kRecv qMode b dPrev w
  have haS0 : aSend 0 = [[clsL C kSend, clsDetC C kSend, clsH C kRecv]] := by
    simp [aSend, laterPairSendTape, hInv]
  have hqS1 : ∀ i, 0 < i → i < 50 * e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend, laterPairSendTape]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hQS : aSend (50 * e) = [[clsQ C kSend]] := by
    dsimp only [aSend, laterPairSendTape]; rw [if_neg (by omega), if_pos rfl]
  have hqS2 : ∀ i, 50 * e < i → i < (900 - 100 * qMode) * e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend, laterPairSendTape]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hPS2 : aSend ((900 - 100 * qMode) * e) = [[clsP C kSend]] := by
    dsimp only [aSend, laterPairSendTape]
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
  have hqS3 : ∀ i, (900 - 100 * qMode) * e < i → i < 900 * e → aSend i = [] := by
    intro i h1 h2; dsimp only [aSend, laterPairSendTape]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hfitB : DetectorGridFits N (stDet C kSend) (clsDetC C kSend) e 10 gB :=
    pair_det_fits hp hkS gB (fun _ => rfl)
  -- 1. Sender frame end.
  have hSendEnd : fSend (900 * e) =
      (List.replicate (b - (199 - dPrev) - laterPExtra o dPrev b)
        [clsL C kSend, clsDetC C kSend, clsH C kRecv],
        [⟨stMain C kSend, [clsP C kSend], (500 - 100 * qMode) * e + laterPExtra o dPrev b * e + 1⟩]) := by
    simpa only [fSend, laterPairSendFeed, hInv] using
      later_sender_frame_end (N := N) (s := stMain C kSend) (p := clsP C kSend) (qClass := clsQ C kSend)
        (l := clsL C kSend) (lt := [clsDetC C kSend, clsH C kRecv]) (e := e) (q := qMode) (dPrev := dPrev)
        o aSend b hePos hqm hd hstPS hsvPS hplS hstQS hstLS hqlS hsvQS hsvLS
        haS0 hqS1 hQS hqS2 hPS2 hqS3
  -- 2. Sender completion signal and early none at `t = e`.
  have hSendSig : ∀ t < 900 * e,
      completed (stMain C kSend) (fSend t).2 = none ∨
      completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv] := by
    intro t ht
    have hsig := later_sender_completion_signal (N := N) (s := stMain C kSend) (p := clsP C kSend)
      (qClass := clsQ C kSend) (l := clsL C kSend) (lt := [clsDetC C kSend, clsH C kRecv])
      (e := e) (q := qMode) (dPrev := dPrev) o aSend b t hePos hqm hd hstPS hsvPS hplS hstQS hstLS
      hqlS hsvQS hsvLS (by simp) haS0 hqS1 hQS hqS2 hPS2 hqS3 (Nat.le_of_lt ht)
    dsimp only [fSend, laterPairSendFeed]; rw [hInv, hsig]
    split <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hSendE : completed (stMain C kSend) (fSend e).2 = none := by
    have hsig := later_sender_completion_signal (N := N) (s := stMain C kSend) (p := clsP C kSend)
      (qClass := clsQ C kSend) (l := clsL C kSend) (lt := [clsDetC C kSend, clsH C kRecv])
      (e := e) (q := qMode) (dPrev := dPrev) o aSend b e hePos hqm hd hstPS hsvPS hplS hstQS hstLS
      hqlS hsvQS hsvLS (by simp) haS0 hqS1 hQS hqS2 hPS2 hqS3 (by omega)
    dsimp only [fSend, laterPairSendFeed]; rw [hInv, hsig]
    rw [Nat.mod_self, Nat.div_self hePos, if_neg]
    intro h; rcases h with ⟨_, h1, _⟩; interval_cases qMode <;> omega
  -- 3. Detector B tape equation & signal characterization.
  have hDetBTape : ∀ t < 900 * e,
      aDetB t =
        (if completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv] then
          [[clsDetC C kSend, clsH C kRecv]] else []) ++
        (if t = e + 10 then [detProbeRoute C p kSend] else []) := by
    intro t ht
    dsimp only [aDetB, laterPairDetBTape]
    rw [det_grid_tape_eq hC hkS _ (fun _ => rfl) (fun _ => rfl) (fun _ => rfl), hInv]
    apply congrArg (· ++ _)
    by_cases hmod : t % e = 0
    · have hmul : netE C * (t / netE C) = t := by
        have h1 := Nat.div_add_mod t (netE C)
        have h2 : t % netE C = 0 := hmod
        omega
      dsimp only [routedGrid]
      simp only [↓reduceIte, hmul]
      by_cases hc : completed (stMain C kSend) (fSend t).2 = some [clsDetC C kSend, clsH C kRecv]
      · rw [if_pos ⟨decide_eq_true hc, hmod⟩, if_pos hc]
      · rw [if_neg (fun h => hc (of_decide_eq_true h.1)), if_neg hc]
    · rw [if_neg (fun h => hmod h.2), if_neg]
      intro hc
      have hgrid := later_sender_completion_grid (N := N) (s := stMain C kSend) (p := clsP C kSend)
        (qClass := clsQ C kSend) (l := clsL C kSend) (lt := [clsDetC C kSend, clsH C kRecv])
        (e := e) (q := qMode) (dPrev := dPrev) o aSend b t hePos hqm hd hstPS hsvPS hplS hstQS hstLS
        hqlS hsvQS hsvLS (by simp) haS0 hqS1 hQS hqS2 hPS2 hqS3 (Nat.le_of_lt ht)
        (by rw [← hInv]; exact hc)
      exact hmod (Nat.mod_eq_zero_of_dvd hgrid.2.1)
  have hDetBEnd : fDetB (900 * e) = ([], []) := by
    dsimp only [fDetB, laterPairDetBFeed, laterPairDetBTape]
    rw [show 900 * e = e * 900 by omega, hInv]
    exact detector_grid_empty_cut hfitB o [clsH C kRecv] 900
  have hDetB11 : completed (stDet C kSend) (fDetB (e + 11)).2 = some (delGate0Route C p (C.nMem + kSend)) := by
    dsimp only [fDetB, laterPairDetBFeed, laterPairDetBTape]
    rw [hInv, show e + 11 = e * 1 + 11 by omega]
    rw [detector_grid_signal hfitB o [clsH C kRecv] 1 11 (by omega) (by simp) (by simp [gB, routedGrid, pairDetBlock, delGate0Route])]
    simp [gB, routedGrid, pairDetBlock, hSendE, hsvCS, hsvPrS]
  have hDetBSig : ∀ t < 900 * e,
      completed (stDet C kSend) (fDetB t).2 = none ∨
      completed (stDet C kSend) (fDetB t).2 = some [clsH C kRecv] ∨
      (t = e + 11 ∧ completed (stDet C kSend) (fDetB t).2 = some (delGate0Route C p (C.nMem + kSend))) := by
    intro t _
    have hdiv := Nat.div_add_mod t e
    have hmod : t % e < e := Nat.mod_lt t hePos
    dsimp only [fDetB, laterPairDetBFeed, laterPairDetBTape]
    have hrew : feed N (stDet C kSend) o
        (detectorGridTape e 10 [clsDetC C kSend, clsH C kRecv] gB) ([], []) t =
        feed N (stDet C kSend) o
        (detectorGridTape e 10 [clsDetC C kSend, clsH C kRecv] gB) ([], []) (e * (t / e) + t % e) :=
      congrArg _ hdiv.symm
    rw [hInv, hrew, detector_grid_signal hfitB o [clsH C kRecv] (t / e) (t % e) hmod
      (by simp) (by simp [gB, routedGrid, pairDetBlock, delGate0Route])]
    dsimp only [gB, routedGrid, pairDetBlock]
    simp only [↓reduceIte, hsvCS, hsvPrS]
    by_cases hc : completed (stMain C kSend) (fSend (e * (t / e))).2 = some [clsDetC C kSend, clsH C kRecv]
    · simp only [hc, decide_true, Bool.true_and, ↓reduceIte]
      split
      · exact Or.inr (Or.inl rfl)
      · split
        · rename_i _ h2
          simp only [Bool.and_eq_true, beq_iff_eq] at h2
          rw [h2.1, Nat.mul_one, hSendE] at hc
          exact absurd hc (by simp)
        · exact Or.inl rfl
    · simp only [hc, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      split
      · rename_i h2
        simp only [Bool.and_eq_true, beq_iff_eq] at h2
        exact Or.inr (Or.inr ⟨by rw [h2.1, h2.2] at hdiv; omega, rfl⟩)
      · exact Or.inl rfl
  -- 4. Receiver later frame.
  have hdetOnly_data : ∀ t, DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] (detOnly t) := by
    intro t x hx; dsimp only [detOnly] at hx; split at hx
    · exact Or.inl (List.mem_singleton.mp hx)
    · simp at hx
  have haRecv_data_after : ∀ t, 100 * e ≤ t →
      DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] (aRecv t) := by
    intro t ht
    have hext0 : extR t = [] := by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)]
    have haR : aRecv t = detOnly t := by change detOnly t ++ extR t = detOnly t; rw [hext0, List.append_nil]
    rw [haR]; exact hdetOnly_data t
  have hzero_data : DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] (aRecv 0) :=
    DataJobs.append (hdetOnly_data 0) (by
      intro x hx; rw [if_pos rfl, List.mem_singleton] at hx; exact Or.inr hx)
  have haRecv_perm_shift (start len : ℕ) :
      (gathered (fun i => aRecv (start + i)) len).Perm
        (gathered (fun i => detOnly (start + i)) len ++ gathered (fun i => extR (start + i)) len) := by
    induction len with
    | zero => simp [gathered]
    | succ len ih =>
      rw [gathered, gathered, gathered]
      have h1 := ih.append_right (detOnly (start + len) ++ extR (start + len))
      refine h1.trans ?_
      rw [List.append_assoc, List.append_assoc]; apply List.Perm.append_left
      rw [← List.append_assoc, ← List.append_assoc]
      exact List.Perm.append_right _ (List.perm_append_comm (l₁ := gathered (fun i => extR (start + i)) len) (l₂ := detOnly (start + len)))
  let d : List Job := gathered (fun i => detOnly (i + 1)) (100 * e - 1)
  have hd_data : DataJobs [clsH C kRecv] [clsL C kRecv, clsDetC C kRecv, clsH C kSend] d :=
    gathered_all _ (fun t _ => hdetOnly_data (t + 1))
  have hextR_slot0 : gathered (fun i => extR (i + 1)) (100 * e - 1) = [[clsP C kRecv], [clsQ C kRecv]] := by
    have hpre : gathered (fun i => extR (i + 1)) (50 * e - 1) = [] :=
      gathered_nil _ _ (fun j hj => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
    have hmid : gathered (fun i => extR (i + 1)) (50 * e) = [[clsP C kRecv], [clsQ C kRecv]] := by
      have hstep : 50 * e = (50 * e - 1) + 1 := by omega
      rw [hstep, gathered, hpre, List.nil_append]
      dsimp only [extR]; rw [if_neg (by omega), if_pos (by omega)]
    have hpost : gathered (fun j => extR (50 * e + j + 1)) (50 * e - 1) = [] :=
      gathered_nil _ _ (fun j _ => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
    have hadd := gathered_add (fun i => extR (i + 1)) (50 * e) (50 * e - 1)
    rw [show 50 * e + (50 * e - 1) = 100 * e - 1 by omega, hmid, hpost, List.append_nil] at hadd
    exact hadd
  have hctrl : (gathered (fun i => aRecv (i + 1)) (100 * e - 1)).Perm ([clsP C kRecv] :: [clsQ C kRecv] :: d) := by
    have hfun1 : (fun i => aRecv (i + 1)) = (fun i => aRecv (1 + i)) := funext (fun i => congrArg aRecv (Nat.add_comm i 1))
    have hfun2 : (fun i => detOnly (i + 1)) = (fun i => detOnly (1 + i)) := funext (fun i => congrArg detOnly (Nat.add_comm i 1))
    have hfun3 : (fun i => extR (i + 1)) = (fun i => extR (1 + i)) := funext (fun i => congrArg extR (Nat.add_comm i 1))
    have hp' := haRecv_perm_shift 1 (100 * e - 1)
    rw [← hfun1, ← hfun2, ← hfun3, hextR_slot0] at hp'
    exact hp'.trans (perm_append_two _ _ _)
  have hOneEarly : 1 ≤ (gathered aRecv (800 * e)).count [clsH C kRecv] := by
    have hcB : N.service (clsDetC C kSend) < e := by rw [hsvCS]; omega
    let idx := 700 - 100 * qMode + dPrev + 1
    let t1 := e * idx + N.service (clsDetC C kSend)
    have hlt800 : t1 < 800 * e := by
      have hidx : idx ≤ 602 := by dsimp only [idx]; omega
      have hmul : e * idx ≤ 602 * e := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right e hidx
      dsimp only [t1]; omega
    have hsend1 : completed (stMain C kSend) (fSend (e * idx)).2 = some [clsDetC C kSend, clsH C kRecv] := by
      have hsig := later_sender_completion_signal (N := N) (s := stMain C kSend) (p := clsP C kSend)
        (qClass := clsQ C kSend) (l := clsL C kSend) (lt := [clsDetC C kSend, clsH C kRecv])
        (e := e) (q := qMode) (dPrev := dPrev) o aSend b (e * idx) hePos hqm hd hstPS hsvPS hplS
        hstQS hstLS hqlS hsvQS hsvLS (by simp) haS0 hqS1 hQS hqS2 hPS2 hqS3 (by omega)
      dsimp only [fSend, laterPairSendFeed]; rw [hInv, hsig]
      rw [Nat.mul_mod_right, Nat.mul_div_cancel_left _ hePos, if_pos]
      refine ⟨rfl, by dsimp only [idx]; omega, by dsimp only [idx]; omega⟩
    have hdet1 : completed (stDet C kSend) (fDetB t1).2 = some [clsH C kRecv] := by
      dsimp only [fDetB, laterPairDetBFeed, laterPairDetBTape, t1]
      rw [hInv, detector_grid_signal hfitB o [clsH C kRecv] idx (N.service (clsDetC C kSend))
        hcB (by simp) (by simp [gB, routedGrid, pairDetBlock, delGate0Route])]
      simp [gB, routedGrid, hsend1]
    have hhit : [clsH C kRecv] ∈ aRecv t1 := by
      dsimp only [aRecv, laterPairRecvTape]; rw [if_pos hdet1]; simp
    have h1 : 1 ≤ (gathered aRecv (t1 + 1)).count [clsH C kRecv] := by
      rw [gathered, List.count_append]; have := List.count_pos_iff.mpr hhit; omega
    exact h1.trans (gathered_count_mono aRecv [clsH C kRecv] (by omega))
  have hsp89 := gathered_split_later aRecv (100 * e) (by omega)
  let pref8 := aRecv 0 ++ d ++ aRecv (100 * e) ++
    gathered (fun i => aRecv (100 * e + i + 1)) (5 * (100 * e) - 1) ++ aRecv (6 * (100 * e)) ++
    gathered (fun i => aRecv (6 * (100 * e) + i + 1)) (2 * (100 * e) - 1)
  have hPerm8 : (gathered aRecv (800 * e)).Perm ([clsP C kRecv] :: [clsQ C kRecv] :: pref8) := by
    rw [show 800 * e = 8 * (100 * e) by omega, hsp89.1]
    have h1 := (((((hctrl.append_left (aRecv 0)).append_right (aRecv (100 * e))).append_right
      (gathered (fun i => aRecv (100 * e + i + 1)) (5 * (100 * e) - 1))).append_right
      (aRecv (6 * (100 * e)))).append_right
      (gathered (fun i => aRecv (6 * (100 * e) + i + 1)) (2 * (100 * e) - 1)))
    refine h1.trans ?_; dsimp only [pref8]
    have hsw : (aRecv 0 ++ ([clsP C kRecv] :: [clsQ C kRecv] :: d)).Perm
        ([clsP C kRecv] :: [clsQ C kRecv] :: (aRecv 0 ++ d)) := by
      have hpc := List.perm_append_comm_assoc (aRecv 0) [[clsP C kRecv], [clsQ C kRecv]] d
      simpa only [List.cons_append, List.nil_append] using hpc
    simpa only [List.cons_append] using
      ((((hsw.append_right _).append_right _).append_right _).append_right _)
  have hEnough : 1 < (w ++ pref8).count [clsH C kRecv] := by
    have hneP : [clsP C kRecv] ≠ [clsH C kRecv] := by
      intro h; have := (List.cons.inj h).1; omega
    have hneQ : [clsQ C kRecv] ≠ [clsH C kRecv] := by
      intro h; have := (List.cons.inj h).1; omega
    have hc8 := hPerm8.count_eq [clsH C kRecv]
    simp only [List.count_cons, beq_iff_eq, hneP, hneQ, ↓reduceIte, Nat.add_zero] at hc8
    rw [List.count_append, ← hc8]; omega
  have hOld : [clsH C kRecv] ∈ w := List.count_pos_iff.mp (by omega)
  have hsvcR : N.service (clsP C kRecv) = 5 * (100 * e) ∧ N.service (clsQ C kRecv) = 2 * (100 * e) ∧
      N.service (clsH C kRecv) = 100 * e :=
    ⟨by rw [hsvPR]; omega, by rw [hsvQR]; omega, hsvHR⟩
  obtain ⟨w0, w1, w6, w8, wf, at0, at1, at6, at8, atEnd, hwfData, hwfH, hwfL⟩ :=
    receiver_later_frame (N := N) (s := stMain C kRecv) (p := clsP C kRecv) (q := clsQ C kRecv)
      (h := clsH C kRecv) (l := clsL C kRecv) (pt := []) (qt := []) (ht := [])
      (lt := [clsDetC C kRecv, clsH C kSend])
      o aRecv w d [⟨stMain C kRecv, [clsH C kRecv], 1⟩] (by omega) rfl hordR
      ⟨hstPR, hstQR, hstHR⟩ hsvcR hOld hwData hzero_data hctrl hd_data (haRecv_data_after _ le_rfl)
      (gathered_all _ (fun i _ => haRecv_data_after _ (by omega)))
      (haRecv_data_after _ (by omega))
      (gathered_all _ (fun i _ => haRecv_data_after _ (by omega)))
      (haRecv_data_after _ (by omega))
      (gathered_all _ (fun i _ => haRecv_data_after _ (by omega)))
      (by simpa only [pref8, List.append_assoc] using hEnough)
  have hRecvEnd : fRecv (900 * e) = (wf, [⟨stMain C kRecv, [clsH C kRecv], 1⟩]) := by
    rw [frameAt_eq_feed, show 9 * (100 * e) - 1 + 1 = 900 * e by omega] at atEnd
    exact atEnd
  have hRecvNone : ∀ t < 900 * e, completed (stMain C kRecv) (fRecv t).2 = none := fun t ht =>
    receiver_later_no_completion o aRecv w w0 w1 w6 w8 [⟨stMain C kRecv, [clsH C kRecv], 1⟩]
      (by simp [completed]) at0 at1 at6 at8 t (by omega)
  have hPerm9 : (gathered aRecv (900 * e)).Perm
      ([clsP C kRecv] :: [clsQ C kRecv] :: (pref8 ++ aRecv (8 * (100 * e)) ++
        gathered (fun i => aRecv (8 * (100 * e) + i + 1)) (100 * e - 1))) := by
    rw [show 900 * e = 9 * (100 * e) by omega, hsp89.2]
    have hP8' : (gathered aRecv (8 * (100 * e))).Perm ([clsP C kRecv] :: [clsQ C kRecv] :: pref8) := by
      rwa [show 8 * (100 * e) = 800 * e by omega]
    simpa only [List.cons_append, List.append_assoc] using
      ((hP8'.append_right (aRecv (8 * (100 * e)))).append_right
        (gathered (fun i => aRecv (8 * (100 * e) + i + 1)) (100 * e - 1)))
  have hPerm9_det : (gathered aRecv (900 * e)).Perm
      ([clsP C kRecv] :: [clsQ C kRecv] :: (gathered detOnly (900 * e) ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]])) := by
    have hext900 : gathered extR (900 * e) =
        [[clsL C kRecv, clsDetC C kRecv, clsH C kSend], [clsP C kRecv], [clsQ C kRecv]] := by
      have hg0 : gathered extR 1 = [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]] := by simp [gathered, extR]
      have htail : gathered (fun j => extR (100 * e + j)) (800 * e) = [] :=
        gathered_nil _ _ (fun j _ => by dsimp only [extR]; rw [if_neg (by omega), if_neg (by omega)])
      have h100 : gathered extR (100 * e) =
          [[clsL C kRecv, clsDetC C kRecv, clsH C kSend], [clsP C kRecv], [clsQ C kRecv]] := by
        have hadd := gathered_add extR 1 (100 * e - 1)
        have hfun : (fun i => extR (1 + i)) = (fun i => extR (i + 1)) := funext (fun i => congrArg extR (Nat.add_comm 1 i))
        rw [show 1 + (100 * e - 1) = 100 * e by omega, hg0, hfun, hextR_slot0] at hadd; exact hadd
      have hadd := gathered_add extR (100 * e) (800 * e)
      rw [show 100 * e + 800 * e = 900 * e by omega, h100, htail, List.append_nil] at hadd; exact hadd
    have hp' := haRecv_perm_shift 0 (900 * e); simp only [Nat.zero_add] at hp'; rw [hext900] at hp'
    refine hp'.trans ?_
    have h1 : (gathered detOnly (900 * e) ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend], [clsP C kRecv], [clsQ C kRecv]]).Perm
        ((gathered detOnly (900 * e) ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]]) ++ [[clsP C kRecv], [clsQ C kRecv]]) := by
      rw [List.append_assoc]; exact List.Perm.refl _
    exact h1.trans (perm_append_two _ _ _)
  have hTailPerm : (pref8 ++ aRecv (8 * (100 * e)) ++
      gathered (fun i => aRecv (8 * (100 * e) + i + 1)) (100 * e - 1)).Perm
      (gathered detOnly (900 * e) ++ [[clsL C kRecv, clsDetC C kRecv, clsH C kSend]]) :=
    List.Perm.cons_inv (List.Perm.cons_inv (hPerm9.symm.trans hPerm9_det))
  have hDetTotal : (gathered detOnly (900 * e)).count [clsH C kRecv] =
      min (b + 1) (200 - dPrev + laterPExtra o dPrev b) := by
    apply later_detector_total_highs (N := N) (src := stMain C kSend) (det := stDet C kSend)
      (p := clsP C kSend) (qClass := clsQ C kSend) (l := clsL C kSend) (c := clsDetC C kSend)
      (h := clsH C kRecv) (e := e) (q := qMode) (dPrev := dPrev) (x := 10) o aSend detOnly b
      (fun t s => if s = stMain C kSend then (fSend t).2 else []) (pairDetBlock C p kSend)
      hfitB (fun _ => by simp [pairDetBlock, delGate0Route]) (fun _ => delGate0Route_ne_clsH C)
      hePos hqm hd hstPS hsvPS hplS hstQS hstLS hqlS hsvQS hsvLS haS0 hqS1 hQS hqS2 hPS2 hqS3
    · intro t _; rw [if_pos rfl]; dsimp only [fSend, laterPairSendFeed]; rw [hInv]
    · intro t _; simp only [detOnly, fDetB, laterPairDetBFeed, laterPairDetBTape, hInv]
      split <;> simp
  have hDetNoL : (gathered detOnly (900 * e)).count [clsL C kRecv, clsDetC C kRecv, clsH C kSend] = 0 := by
    rw [List.count_eq_zero]; intro hm
    have hmem : ∀ x ∈ gathered detOnly (900 * e), x = [clsH C kRecv] :=
      gathered_all (900 * e) (fun t _ x hx => by
        dsimp only [detOnly] at hx; split at hx
        · exact List.mem_singleton.mp hx
        · simp at hx)
    have hEq := hmem _ hm
    simp at hEq
  have hwfH_exact : wf.count [clsH C kRecv] =
      w.count [clsH C kRecv] + min (b + 1) (200 - dPrev + laterPExtra o dPrev b) - 2 := by
    have heq : (w ++ aRecv 0 ++ d ++ aRecv (100 * e) ++
        gathered (fun i => aRecv (100 * e + i + 1)) (5 * (100 * e) - 1) ++ aRecv (6 * (100 * e)) ++
        gathered (fun i => aRecv (6 * (100 * e) + i + 1)) (2 * (100 * e) - 1) ++ aRecv (8 * (100 * e)) ++
        gathered (fun i => aRecv (8 * (100 * e) + i + 1)) (100 * e - 1)) =
        w ++ (pref8 ++ aRecv (8 * (100 * e)) ++
        gathered (fun i => aRecv (8 * (100 * e) + i + 1)) (100 * e - 1)) := by
      simp only [pref8, List.append_assoc]
    rw [hwfH, heq, List.count_append, hTailPerm.count_eq [clsH C kRecv], List.count_append, hDetTotal]; simp
  have hwfL_exact : wf.count [clsL C kRecv, clsDetC C kRecv, clsH C kSend] =
      w.count [clsL C kRecv, clsDetC C kRecv, clsH C kSend] + 1 := by
    have heq : (w ++ aRecv 0 ++ d ++ aRecv (100 * e) ++
        gathered (fun i => aRecv (100 * e + i + 1)) (5 * (100 * e) - 1) ++ aRecv (6 * (100 * e)) ++
        gathered (fun i => aRecv (6 * (100 * e) + i + 1)) (2 * (100 * e) - 1) ++ aRecv (8 * (100 * e)) ++
        gathered (fun i => aRecv (8 * (100 * e) + i + 1)) (100 * e - 1)) =
        w ++ (pref8 ++ aRecv (8 * (100 * e)) ++
        gathered (fun i => aRecv (8 * (100 * e) + i + 1)) (100 * e - 1)) := by
      simp only [pref8, List.append_assoc]
    rw [hwfL, heq, List.count_append, hTailPerm.count_eq [clsL C kRecv, clsDetC C kRecv, clsH C kSend],
      List.count_append, hDetNoL]; simp
  have hkLe : laterPExtra o dPrev b ≤ 1 := by unfold laterPExtra; split <;> omega
  have hSum : (b - (199 - dPrev) - laterPExtra o dPrev b) +
      min (b + 1) (200 - dPrev + laterPExtra o dPrev b) = b + 1 := by omega
  exact ⟨hSendEnd, ⟨wf, hRecvEnd, hwfData, hwfH_exact, hwfL_exact⟩, hDetBEnd, hSum, hkLe,
    hRecvNone, hSendSig, hDetBSig, hDetB11, hDetBTape⟩

#print axioms pair_frame0_local
#print axioms silentPairDet_local
#print axioms pair_first_local
#print axioms pair_later_local

end QueueCircuit
