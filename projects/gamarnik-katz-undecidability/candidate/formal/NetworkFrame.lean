import PairLocalFrame

/-! Whole-network frame closure for the compiled Gamarnik-Katz queue network.
Bridges `PairLocalFrame`, `CircuitAuxRouting`, `CircuitLayer`, `ControllerCorrect`,
and `FrameClosure.close_frame` to prove exact Frame 0 initialization and general
Frame `f → f + 1` stepping under both simultaneous-event orders. -/

namespace QueueCircuit

open Challenge QueueLocal QueueController

/-- Compiled gate circuit for a finite register-machine program `P`. -/
def compiledCircuit (P : FinProg) : GateCircuit :=
  lowerSLP (controllerSLP P)

/-- Compiled queue network for a finite register-machine program `P`. -/
abbrev compiledNetwork (P : FinProg) : Network :=
  compileNetwork (compiledCircuit P)

theorem compiledCircuit_nRegs (P : FinProg) : (compiledCircuit P).nRegs = P.nRegs := rfl

/-- Expected `relP` selection for main side `k` from controller state `x`. -/
def relPOfState (x : QueueController.State ℕ ℕ) (k : ℕ) : Option (Fin 3) :=
  expectedRelPSel (x.pair (k / 2)) (decide (k % 2 = 1))

/-- Expected `relQ` bit for main side `k` from controller state `x`. -/
def relQOfState (x : QueueController.State ℕ ℕ) (k : ℕ) : Bool :=
  decide (k % 2 = 1) == (x.pair (k / 2)).sender

private theorem two_mul_div_add_mod_bool (k : ℕ) :
    2 * (k / 2) + (if decide (k % 2 = 1) then 1 else 0) = k := by
  by_cases h : k % 2 = 1
  · simp [h]; omega
  · simp [h]; omega

/-- Build the `CircuitFrameData` for one frame of `compiledCircuit P`. -/
def mkCircuitFrameData (P : FinProg) (hP : P.WF) (p : ℕ) (hp : p < 2)
    (mp : Bool) (x : QueueController.State ℕ ℕ) (hx : StateWF P x)
    (hmp : mp = false → x = allZeroState P)
    (rep : ℕ → Bool → Bool)
    (prevRelP : Option (ℕ → Option (Fin 3)))
    (prevRelQ : Option (ℕ → Bool)) :
    CircuitFrameData (compiledCircuit P) :=
  let y := QueueController.step P.prog P.entry x rep
  let hcc := controllerCircuit_correct P hP mp x hx hmp rep
  { p := p
    hp := hp
    mp := mp
    mi := encodeState P x
    ri := rep
    prevRelP := prevRelP
    prevRelQ := prevRelQ
    curRelP := relPOfState y
    curRelQ := relQOfState y
    hRelP := by
      intro k hk
      have hr : k / 2 < P.nRegs := by
        rw [compiledCircuit_nRegs] at hk; omega
      have hspec := hcc.2.2.1 (k / 2) hr (decide (k % 2 = 1))
      dsimp only at hspec ⊢
      rw [two_mul_div_add_mod_bool k] at hspec
      obtain ⟨b0, b1, b2, hb0, hb1, hb2, hmatch⟩ := hspec
      change relPIndicatorsMatch _ _ _ (expectedRelPSel (y.pair (k / 2)) (decide (k % 2 = 1)))
      dsimp only [compiledCircuit]
      rw [hb0, hb1, hb2]
      exact hmatch
    hRelQ := by
      intro k hk
      have hr : k / 2 < P.nRegs := by
        rw [compiledCircuit_nRegs] at hk; omega
      have hspec := hcc.2.2.2 (k / 2) hr (decide (k % 2 = 1))
      dsimp only at hspec ⊢
      rw [two_mul_div_add_mod_bool k] at hspec
      change ((evalGates mp (encodeState P x) rep (compiledCircuit P).gates).1[(compiledCircuit P).relQOut[k]?.getD 0]?).getD false =
        (decide (k % 2 = 1) == (y.pair (k / 2)).sender)
      dsimp only [compiledCircuit]
      rw [hspec]; rfl }

theorem mkCircuitFrameData_memOut (P : FinProg) (hP : P.WF) (p : ℕ) (hp : p < 2)
    (mp : Bool) (x : QueueController.State ℕ ℕ) (hx : StateWF P x)
    (hmp : mp = false → x = allZeroState P)
    (rep : ℕ → Bool → Bool)
    (prevRelP : Option (ℕ → Option (Fin 3)))
    (prevRelQ : Option (ℕ → Bool)) :
    let D := mkCircuitFrameData P hP p hp mp x hx hmp rep prevRelP prevRelQ
    let y := QueueController.step P.prog P.entry x rep
    ∀ i < (compiledCircuit P).nMem,
      D.pv ((compiledCircuit P).memOut[i]?.getD 0) = encodeState P y i := by
  intro D y i hi
  have hcc := controllerCircuit_correct P hP mp x hx hmp rep
  have h1 := hcc.2.1 i hi
  dsimp only [D, CircuitFrameData.pv, CircuitFrameData.ev, mkCircuitFrameData, compiledCircuit]
  rw [h1]; rfl

theorem compiledCircuit_wf {P : FinProg} (hP : P.WF) :
    (compiledCircuit P).WF ∧ (compiledCircuit P).PresentWF := by
  have hS := controllerSLP_correct P hP (allZeroState P) (stateWF_allZero P) (fun _ _ => false)
  have hL := lowerSLP_correct (controllerSLP P) hS.1 false (fun _ => false) (fun _ _ => false)
  exact ⟨hL.1, lowerSLP_presentWF (controllerSLP P) hS.1⟩

theorem auxInitCut_congr {C : GateCircuit} (D1 D2 : CircuitFrameData C)
    (hp : D1.p = D2.p) (hmp : D1.mp = D2.mp) (hmi : D1.mi = D2.mi)
    (hprP : D1.prevRelP = D2.prevRelP) (hprQ : D1.prevRelQ = D2.prevRelQ) (s : ℕ) :
    auxInitCut C D1 s = auxInitCut C D2 s := by
  unfold auxInitCut
  rw [hp, hmp, hmi, hprP, hprQ]

/-! ### Phase arithmetic and common routing helpers -/

theorem phaseFrom_frame (e p i : ℕ) (he : 0 < e) (hp : p < 2) :
    phaseFrom (1800 * e) (p * 900 * e) i = (p * 900 * e + i) % (1800 * e) := by
  induction i with
  | zero =>
    have hlt : p * 900 * e < 1800 * e := by
      rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega
    simp [phaseFrom, Nat.mod_eq_of_lt hlt]
  | succ i ih =>
    rw [phaseFrom, ih, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]

theorem phaseFrom_frame_lt (e p i : ℕ) (he : 0 < e) (hp : p < 2) (hi : i < 900 * e) :
    phaseFrom (1800 * e) (p * 900 * e) i = p * 900 * e + i := by
  rw [phaseFrom_frame e p i he hp]
  apply Nat.mod_eq_of_lt
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

theorem phaseFrom_frame_end (e p : ℕ) (he : 0 < e) (hp : p < 2) :
    phaseFrom (1800 * e) (p * 900 * e) (900 * e) = (1 - p) * 900 * e := by
  rw [phaseFrom_frame e p (900 * e) he hp]
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · simp only [Nat.zero_mul, Nat.zero_add, Nat.sub_zero, Nat.one_mul]
    exact Nat.mod_eq_of_lt (by omega)
  · simp only [Nat.one_mul, Nat.sub_self, Nat.zero_mul]
    rw [show 900 * e + 900 * e = 1800 * e by omega, Nat.mod_self]

private theorem belongs_clsP (C : GateCircuit) {k s : ℕ} (hk : k < 2 * C.nRegs) :
    belongs (compileNetwork C) s [clsP C k] = decide (stMain C k = s) := by
  have hi := clsP_info C hk
  by_cases h : stMain C k = s <;> simp [belongs, compileNetwork_station C hi.1, hi.2, h]

private theorem belongs_clsQ (C : GateCircuit) {k s : ℕ} (hk : k < 2 * C.nRegs) :
    belongs (compileNetwork C) s [clsQ C k] = decide (stMain C k = s) := by
  have hi := clsQ_info C hk
  by_cases h : stMain C k = s <;> simp [belongs, compileNetwork_station C hi.1, hi.2, h]

private theorem belongs_clsH (C : GateCircuit) {k s : ℕ} (hk : k < 2 * C.nRegs) :
    belongs (compileNetwork C) s [clsH C k] = decide (stMain C k = s) := by
  have hi := clsH_info C hk
  by_cases h : stMain C k = s <;> simp [belongs, compileNetwork_station C hi.1, hi.2, h]

private theorem belongs_clsDetC (C : GateCircuit) {k s : ℕ} (hk : k < 2 * C.nRegs) (t : List ℕ) :
    belongs (compileNetwork C) s (clsDetC C k :: t) = decide (stDet C k = s) := by
  have hi := clsDetC_info C hk
  by_cases h : stDet C k = s <;> simp [belongs, compileNetwork_station C hi.1, hi.2, h]

private theorem belongs_delGate0 {C : GateCircuit} {p g s : ℕ}
    (hp : p < 2) (hg : g < C.gates.length) :
    belongs (compileNetwork C) s (delGate0Route C p g) = decide (stDelGate0 C p g = s) := by
  have hi := clsDelGate0_info C hp hg
  by_cases h : stDelGate0 C p g = s <;>
    simp [belongs, delGate0Route, compileNetwork_station C hi.1, hi.2, h]

private theorem det_mem_lt_gates {C : GateCircuit} (hC : C.WF) {k : ℕ} (hk : k < 2 * C.nRegs) :
    C.nMem + k < C.gates.length :=
  (hC.2.2.2.2.2.2.2.2.2.2 k hk).1

private theorem srcs_main_sorted (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) :
    [stDet C (otherSide k), stRelP C 0 k, stRelP C 1 k, stRelQ C 0 k, stRelQ C 1 k].Pairwise (· < ·) := by
  have hko : otherSide k < 2 * C.nRegs := otherSide_lt hk
  have h12 : stDet C (otherSide k) < stRelP C 0 k := by simp [stDet, stRelP]; omega
  have h23 : stRelP C 0 k < stRelP C 1 k := by simp [stRelP]; omega
  have h34 : stRelP C 1 k < stRelQ C 0 k := by simp [stRelP, stRelQ]; omega
  have h45 : stRelQ C 0 k < stRelQ C 1 k := by simp [stRelQ]; omega
  simp [h12, h23, h34, h45, show stDet C (otherSide k) < stRelP C 1 k by omega,
    show stDet C (otherSide k) < stRelQ C 0 k by omega,
    show stDet C (otherSide k) < stRelQ C 1 k by omega,
    show stRelP C 0 k < stRelQ C 0 k by omega,
    show stRelP C 0 k < stRelQ C 1 k by omega,
    show stRelP C 1 k < stRelQ C 1 k by omega]

private theorem srcs_main_sub (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) :
    ∀ s ∈ [stDet C (otherSide k), stRelP C 0 k, stRelP C 1 k, stRelQ C 0 k, stRelQ C 1 k],
      s < numStations C := by
  have hko : otherSide k < 2 * C.nRegs := otherSide_lt hk
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl <;>
    simp only [stDet, stRelP, stRelQ, numStations] <;> omega

private theorem filter_some_true {α : Type _} (a : α) (p : α → Bool) (h : p a = true) :
    (some a).filter p = some a := by simp [Option.filter, h]

private theorem filter_some_false {α : Type _} (a : α) (p : α → Bool) (h : p a = false) :
    (some a).filter p = none := by simp [Option.filter, h]

private theorem otherSide_eq_iff (a b : ℕ) : otherSide a = b ↔ a = otherSide b := by
  constructor <;> intro h <;> subst h <;> rw [otherSide_invol]

private theorem stMain_inj (C : GateCircuit) {a b : ℕ} : stMain C a = stMain C b ↔ a = b := by
  simp [stMain]

private theorem stDet_inj (C : GateCircuit) {a b : ℕ} : stDet C a = stDet C b ↔ a = b := by
  simp [stDet]

/-- Helper: filterMap over `[stRelP 0 k, stRelP 1 k, stRelQ 0 k, stRelQ 1 k]` for `stMain C k`,
expressed in terms of `D.p`, `D.curRelP k`, `D.prevRelP`, `D.curRelQ k`, `D.prevRelQ`. -/
private theorem main_rel_arrivals {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) {k t : ℕ}
    (hk : k < 2 * C.nRegs) (ht : t < 900 * netE C)
    (v : ℕ → List Service)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2) :
    let N := compileNetwork C
    let cPcur : Option Job :=
      match D.curRelP k with
      | none => if t = 600 * netE C then some [clsP C k] else none
      | some ⟨0, _⟩ => if t = 700 * netE C then some [clsP C k] else none
      | some ⟨1, _⟩ => if t = 800 * netE C then some [clsP C k] else none
      | some ⟨2, _⟩ => none
    let cPprev : Option Job :=
      match D.prevRelP with
      | some sel => if sel k = some 2 ∧ t = 50 * netE C then some [clsP C k] else none
      | none => none
    let cQcur : Option Job :=
      if D.curRelQ k = false ∧ t = 50 * netE C then some [clsQ C k] else none
    let cQprev : Option Job :=
      match D.prevRelQ with
      | some qv => if qv k = true ∧ t = 50 * netE C then some [clsQ C k] else none
      | none => none
    ([stRelP C 0 k, stRelP C 1 k, stRelQ C 0 k, stRelQ C 1 k].filterMap fun s =>
        (completed s (v s)).filter (belongs N (stMain C k))) =
      (if D.p = 0 then [cPcur, cPprev, cQcur, cQprev] else [cPprev, cPcur, cQprev, cQcur]).filterMap id := by
  dsimp only
  have hp := D.hp
  have hm := auxFeed_main_completions hC hP D o hk ht
  have hbP : belongs (compileNetwork C) (stMain C k) [clsP C k] = true := by
    rw [belongs_clsP C hk]; simp
  have hbQ : belongs (compileNetwork C) (stMain C k) [clsQ C k] = true := by
    rw [belongs_clsQ C hk]; simp
  have hbdP0 : 4 * C.nRegs ≤ stRelP C 0 k ∧ stRelP C 0 k < numStations C := by
    simp [stRelP, numStations]; omega
  have hbdP1 : 4 * C.nRegs ≤ stRelP C 1 k ∧ stRelP C 1 k < numStations C := by
    simp [stRelP, numStations]; omega
  have hbdQ0 : 4 * C.nRegs ≤ stRelQ C 0 k ∧ stRelQ C 0 k < numStations C := by
    simp [stRelQ, numStations]; omega
  have hbdQ1 : 4 * C.nRegs ≤ stRelQ C 1 k ∧ stRelQ C 1 k < numStations C := by
    simp [stRelQ, numStations]; omega
  have hfiltP (x : Option Job) (hx : ∀ j, x = some j → j = [clsP C k]) :
      x.filter (belongs (compileNetwork C) (stMain C k)) = x := by
    cases x with
    | none => rfl
    | some j => rw [hx j rfl]; exact filter_some_true _ _ hbP
  have hfiltQ (x : Option Job) (hx : ∀ j, x = some j → j = [clsQ C k]) :
      x.filter (belongs (compileNetwork C) (stMain C k)) = x := by
    cases x with
    | none => rfl
    | some j => rw [hx j rfl]; exact filter_some_true _ _ hbQ
  have hPc : ∀ j, completed (stRelP C D.p k) (auxFeed C D o (stRelP C D.p k) t).2 = some j → j = [clsP C k] := by
    rw [hm.2.1]; intro j hj
    cases hcur : D.curRelP k with
    | none => rw [hcur] at hj; dsimp only at hj; by_cases h : t = 600 * netE C <;> simp [h] at hj; exact hj.symm
    | some i =>
      rcases i with ⟨i, hi⟩
      rw [hcur] at hj
      rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
      · by_cases h : t = 700 * netE C <;> simp [h] at hj; exact hj.symm
      · by_cases h : t = 800 * netE C <;> simp [h] at hj; exact hj.symm
      · cases hj
  have hPp : ∀ j, completed (stRelP C (1 - D.p) k) (auxFeed C D o (stRelP C (1 - D.p) k) t).2 = some j → j = [clsP C k] := by
    rw [hm.2.2.1]; intro j hj
    cases hpr : D.prevRelP with
    | none => rw [hpr] at hj; cases hj
    | some sel => rw [hpr] at hj; dsimp only at hj; by_cases h : sel k = some 2 ∧ t = 50 * netE C <;> simp [h] at hj; exact hj.symm
  have hQc : ∀ j, completed (stRelQ C D.p k) (auxFeed C D o (stRelQ C D.p k) t).2 = some j → j = [clsQ C k] := by
    rw [hm.2.2.2.1]; intro j hj
    by_cases h : D.curRelQ k = false ∧ t = 50 * netE C <;> simp [h] at hj; exact hj.symm
  have hQp : ∀ j, completed (stRelQ C (1 - D.p) k) (auxFeed C D o (stRelQ C (1 - D.p) k) t).2 = some j → j = [clsQ C k] := by
    rw [hm.2.2.2.2]; intro j hj
    cases hpr : D.prevRelQ with
    | none => rw [hpr] at hj; cases hj
    | some qv => rw [hpr] at hj; dsimp only at hj; by_cases h : qv k = true ∧ t = 50 * netE C <;> simp [h] at hj; exact hj.symm
  simp only [List.filterMap_cons, List.filterMap_nil]
  rw [hAux _ hbdP0.1 hbdP0.2, hAux _ hbdP1.1 hbdP1.2, hAux _ hbdQ0.1 hbdQ0.2, hAux _ hbdQ1.1 hbdQ1.2]
  rcases (show D.p = 0 ∨ D.p = 1 by omega) with hp0 | hp1
  · have h1p : 1 - D.p = 1 := by omega
    rw [if_pos hp0]
    simp only [List.filterMap_cons, List.filterMap_nil, id_eq]
    have hA := hfiltP _ hPc; have hB := hfiltP _ hPp
    have hC' := hfiltQ _ hQc; have hD' := hfiltQ _ hQp
    rw [h1p] at hB hD' hm; rw [hp0] at hA hC' hm
    rw [hA, hB, hC', hD', hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]; rfl
  · have h1p : 1 - D.p = 0 := by omega
    rw [if_neg (by omega)]
    simp only [List.filterMap_cons, List.filterMap_nil, id_eq]
    have hA := hfiltP _ hPc; have hB := hfiltP _ hPp
    have hC' := hfiltQ _ hQc; have hD' := hfiltQ _ hQp
    rw [h1p] at hB hD' hm; rw [hp1] at hA hC' hm
    rw [hA, hB, hC', hD', hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2]; rfl

private theorem extAt_main_frame (C : GateCircuit) {p k t : ℕ}
    (hp : p < 2) (hk : k < 2 * C.nRegs) (ht : t < 900 * netE C) :
    extAt (compileNetwork C) (stMain C k) (p * 900 * netE C + t) =
      if t = 0 then [[clsL C k, clsDetC C k, clsH C (otherSide k)]] else [] := by
  rw [extAt_main C hk]
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · by_cases ht0 : t = 0
    · subst ht0; rw [if_pos (Or.inl (by simp)), if_pos rfl]
    · rw [if_neg (by omega), if_neg ht0]
  · by_cases ht0 : t = 0
    · subst ht0; rw [if_pos (Or.inr (by omega)), if_pos rfl]
    · rw [if_neg (by omega), if_neg ht0]

private theorem extAt_det_frame (C : GateCircuit) {p k t : ℕ}
    (hp : p < 2) (hk : k < 2 * C.nRegs) (ht : t < 900 * netE C) :
    extAt (compileNetwork C) (stDet C k) (p * 900 * netE C + t) =
      if t = netE C + 10 then [detProbeRoute C p k] else [] := by
  have he := netE_ge C
  rw [extAt_det C hk]
  rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl
  · by_cases ht10 : t = netE C + 10
    · subst ht10; simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg ht10]
  · by_cases ht10 : t = netE C + 10
    · subst ht10; rw [if_neg (by omega), if_pos (by omega), if_pos rfl]
    · rw [if_neg (by omega), if_neg (by omega), if_neg ht10]

/-! ### Register-pair cut invariant and global `FrameCut` -/

/-- Local cut shape of one register pair `r` at a frame boundary `f ≥ 1`. -/
inductive RegCut where
  | start (n : ℕ) (v0 : List Service)
  | mid (b dPrev : ℕ) (w : List Job) (done rem : ℕ)

/-- True iff the pair starts a new run in the upcoming frame (hence switches). -/
def RegCut.isStart : RegCut → Bool
  | .start _ _ => true
  | .mid _ _ _ _ _ => false

/-- Run length `m` encoded by a `RegCut` under current pair control `pc`. -/
def RegCut.len (pc : PairControl) : RegCut → ℕ
  | .start n _ => n + 2 - pc.cmd.offset
  | .mid _ _ _ done rem => done + rem

/-- Exact station-projection match for register `r` at a frame boundary `z`. -/
def RegCut.Matches (C : GateCircuit) (r : ℕ) (pc : PairControl) (rc : RegCut)
    (z : Challenge.State) : Prop :=
  let N := compileNetwork C
  let e := netE C
  let kOld := 2 * r + if pc.sender then 1 else 0
  let kNew := otherSide kOld
  project N (stDet C kOld) (z.waiting, z.serving) = ([], []) ∧
  project N (stDet C kNew) (z.waiting, z.serving) = ([], []) ∧
  match rc with
  | .start n v0 =>
    advance v0 = [] ∧
    completed (stMain C kNew) v0 = none ∧
    v0.length ≤ 1 ∧
    project N (stMain C kOld) (z.waiting, z.serving) =
      ([], [⟨stMain C kOld, [clsP C kOld], (5 - pc.cmd.offset) * (100 * e) + 1⟩]) ∧
    project N (stMain C kNew) (z.waiting, z.serving) =
      (List.replicate n [clsL C kNew, clsDetC C kNew, clsH C kOld], v0)
  | .mid b dPrev w done rem =>
    dPrev ≤ 1 ∧
    1 ≤ rem ∧
    DataJobs [clsH C kNew] [clsL C kNew, clsDetC C kNew, clsH C kOld] w ∧
    1 ≤ w.count [clsH C kNew] ∧
    b + w.count [clsH C kNew] = rem ∧
    w.count [clsL C kNew, clsDetC C kNew, clsH C kOld] = done ∧
    project N (stMain C kOld) (z.waiting, z.serving) =
      (List.replicate b [clsL C kOld, clsDetC C kOld, clsH C kNew],
        [⟨stMain C kOld, [clsP C kOld], (500 - 100 * pc.cmd.offset) * e + dPrev * e + 1⟩]) ∧
    project N (stMain C kNew) (z.waiting, z.serving) =
      (w, [⟨stMain C kNew, [clsH C kNew], 1⟩])

/-- Whole-network frame-boundary invariant at frame `f ≥ 1`. -/
def FrameCut (P : FinProg) (o : EventOrder) (f : ℕ)
    (x : QueueController.State ℕ ℕ) (rcs : ℕ → RegCut) : Prop :=
  let C := compiledCircuit P
  let N := compiledNetwork P
  let z := (Challenge.step N o)^[f * (900 * netE C)] Challenge.empty
  x.ready = true ∧
  StateWF P x ∧
  z.phase = (f % 2) * 900 * netE C ∧
  (∀ r < P.nRegs, (rcs r).Matches C r (x.pair r) z) ∧
  (∀ D : CircuitFrameData C,
    D.p = f % 2 → D.mp = true → D.mi = encodeState P x →
    D.prevRelP = some (relPOfState x) → D.prevRelQ = some (relQOfState x) →
    ∀ s, 4 * C.nRegs ≤ s → s < numStations C →
      project N s (z.waiting, z.serving) = auxInitCut C D s)

private theorem dataJobs_length_eq_counts {H L : Job} (hne : H ≠ L) {w : List Job}
    (hD : DataJobs H L w) : w.length = w.count H + w.count L := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    have ha := hD a List.mem_cons_self
    have htl : DataJobs H L tl := fun x hx => hD x (List.mem_cons_of_mem _ hx)
    have hrec := ih htl
    rcases ha with rfl | rfl
    · simp [hne, hrec]; omega
    · simp [hne.symm, hrec]; omega

theorem frameCut_start_qPop_ge {P : FinProg} {o : EventOrder} {f : ℕ}
    {x : QueueController.State ℕ ℕ} {rcs : ℕ → RegCut}
    (hf : FrameCut P o f x rcs) {r n : ℕ} {v0 : List Service}
    (hr : r < P.nRegs) (hrc : rcs r = .start n v0) :
    let C := compiledCircuit P
    let N := compiledNetwork P
    let z := (Challenge.step N o)^[f * (900 * netE C)] Challenge.empty
    let kNew := otherSide (2 * r + if (x.pair r).sender then 1 else 0)
    n ≤ qPop (project N (stMain C kNew) (z.waiting, z.serving)) := by
  dsimp only
  have hm := hf.2.2.2.1 r hr
  rw [hrc] at hm
  dsimp only [RegCut.Matches] at hm
  rw [hm.2.2.2.2.2.2]
  simp [qPop]

private theorem auxInitCut_qPop_le (C : GateCircuit) (D : CircuitFrameData C) (s : ℕ) :
    qPop (auxInitCut C D s) ≤ 5 := by
  unfold auxInitCut
  by_cases ha1 : s < 8 * C.nRegs
  · rw [if_pos ha1]; dsimp only
    split_ifs
    · cases D.prevRelP with
      | none => simp [qPop]
      | some sel => exact Nat.le_trans (releaseP_pop_le _ _ _ _ _ _ _ _ _ _ _) (by omega)
    · simp [qPop]
  · rw [if_neg ha1]
    by_cases ha2 : s < 12 * C.nRegs
    · rw [if_pos ha2]; dsimp only
      split_ifs
      · cases D.prevRelQ with
        | none => simp [qPop]
        | some qv => exact Nat.le_trans (gate1_pop_le _ _ _ _ _ _ _ _) (by omega)
      · simp [qPop]
    · rw [if_neg ha2]
      by_cases ha3 : s < 12 * C.nRegs + 2 * C.gates.length
      · rw [if_pos ha3]; simp [qPop]
      · rw [if_neg ha3]
        by_cases ha4 : s < 12 * C.nRegs + 4 * C.gates.length
        · rw [if_pos ha4]; dsimp only
          by_cases hc : (s - (12 * C.nRegs + 2 * C.gates.length)) / C.gates.length = D.p ∧
              (s - (12 * C.nRegs + 2 * C.gates.length)) % C.gates.length < C.nMem ∧ D.mp = true
          · rw [if_pos hc]; exact Nat.le_trans (single_pop_le _ _ _ _ _ _) (by omega)
          · rw [if_neg hc]; simp [qPop]
        · rw [if_neg ha4]; simp [qPop]

theorem frameCut_qPop_le {P : FinProg} (hP : P.WF) {o : EventOrder} {f : ℕ}
    {x : QueueController.State ℕ ℕ} {rcs : ℕ → RegCut}
    (hf : FrameCut P o f x rcs) (B : ℕ)
    (hB : ∀ r < P.nRegs, (rcs r).len (x.pair r) ≤ B) :
    let C := compiledCircuit P
    let N := compiledNetwork P
    let z := (Challenge.step N o)^[f * (900 * netE C)] Challenge.empty
    ∀ s ∈ N.stations, qPop (project N s (z.waiting, z.serving)) ≤ max 5 (B + 4) := by
  have hp : f % 2 < 2 := Nat.mod_lt f (by omega)
  dsimp only [FrameCut, compiledNetwork] at hf ⊢
  set C := compiledCircuit P
  set N := compileNetwork C
  set e := netE C
  set z := (Challenge.step N o)^[f * (900 * e)] Challenge.empty
  let Dcur : CircuitFrameData C := mkCircuitFrameData P hP (f % 2) hp true x hf.2.1
    (fun h => by cases h) (fun _ _ => false) (some (relPOfState x)) (some (relQOfState x))
  have hCn : C.nRegs = P.nRegs := compiledCircuit_nRegs P
  intro s hs
  rw [compileNetwork_stations C, List.mem_range] at hs
  by_cases h1 : s < 2 * C.nRegs
  · set r := s / 2
    have hr : r < P.nRegs := by omega
    have hlenB := hB r hr
    have hm := hf.2.2.2.1 r hr
    set kOld := 2 * r + if (x.pair r).sender then 1 else 0
    set kNew := otherSide kOld
    have hsEq : s = kOld ∨ s = kNew := by
      cases hsnd : (x.pair r).sender <;> simp [kNew, kOld, otherSide, hsnd] <;> omega
    have hMainEq : s = stMain C s := rfl
    cases hrc : rcs r with
    | start n v0 =>
      rw [hrc] at hm hlenB
      dsimp only [RegCut.Matches, RegCut.len] at hm hlenB
      have hoff : (x.pair r).cmd.offset ≤ 3 := by cases (x.pair r).cmd <;> decide
      rcases hsEq with hEq | hEq
      · rw [hMainEq, hEq, hm.2.2.2.2.2.1]; simp [qPop]
      · rw [hMainEq, hEq, hm.2.2.2.2.2.2]; simp [qPop]; omega
    | mid b dPrev w done rem =>
      rw [hrc] at hm hlenB
      dsimp only [RegCut.Matches, RegCut.len] at hm hlenB
      rcases hm with ⟨_, _, _, _, hwD, _, hSum, hDone, hOld, hNew⟩
      have hneHL : [clsH C kNew] ≠ [clsL C kNew, clsDetC C kNew, clsH C kOld] := by simp
      have hwLen := dataJobs_length_eq_counts hneHL hwD
      dsimp only [kNew, kOld] at hwLen
      rcases hsEq with hEq | hEq
      · rw [hMainEq, hEq, hOld]; simp [qPop]; omega
      · rw [hMainEq, hEq, hNew]; simp [qPop]; omega
  · by_cases h2 : s < 4 * C.nRegs
    · set k := s - 2 * C.nRegs
      set r := k / 2
      have hk : k < 2 * C.nRegs := by omega
      have hr : r < P.nRegs := by omega
      have hm := hf.2.2.2.1 r hr
      set kOld := 2 * r + if (x.pair r).sender then 1 else 0
      set kNew := otherSide kOld
      have hkEq : k = kOld ∨ k = kNew := by
        cases hsnd : (x.pair r).sender <;> simp [kNew, kOld, otherSide, hsnd] <;> omega
      have hsDet : s = stDet C k := by unfold stDet; omega
      rcases hkEq with hEq | hEq
      · rw [hsDet, hEq, hm.1]; simp [qPop]
      · rw [hsDet, hEq, hm.2.1]; simp [qPop]
    · rw [hf.2.2.2.2 Dcur rfl rfl rfl rfl rfl s (by omega) hs]
      exact (auxInitCut_qPop_le C Dcur s).trans (le_max_left _ _)

/-! ### Frame 0 whole-network closure -/

/-- Exact local arrival tape for every station during Frame 0. -/
private def frame0Tape (C : GateCircuit) (D0 : CircuitFrameData C) (s t : ℕ) : List Job :=
  if s < 2 * C.nRegs then
    if s % 2 = 0 then frame0PairMain0Tape C (s / 2) t
    else frame0PairMain1Tape C (s / 2) t
  else if s < 4 * C.nRegs then
    frame0PairDetTape C (s - 2 * C.nRegs) t
  else auxTape C D0 s t

theorem frame0_closed {P : FinProg} (hP : P.WF) (o : EventOrder) :
    FrameCut P o 1 (QueueController.initial P.entry) (fun _ => RegCut.start 0 []) := by
  obtain ⟨hC, hPr⟩ := compiledCircuit_wf hP
  have hD0mem := mkCircuitFrameData_memOut P hP 0 (by omega) false (allZeroState P)
    (stateWF_allZero P) (fun _ => rfl) (fun _ _ => true) none none
  dsimp only [FrameCut, compiledNetwork]
  set C := compiledCircuit P
  set N := compileNetwork C
  set e := netE C
  let D0 : CircuitFrameData C := mkCircuitFrameData P hP 0 (by omega) false (allZeroState P)
    (stateWF_allZero P) (fun _ => rfl) (fun _ _ => true) none none
  have hCn : C.nRegs = P.nRegs := compiledCircuit_nRegs P
  have he : 1000 ≤ e := netE_ge C
  have hePos : 0 < e := by omega
  have hy0 : QueueController.step P.prog P.entry (allZeroState P) (fun _ _ => true) =
      QueueController.initial P.entry := by
    simp [QueueController.step, allZeroState]
  have hcurP0 : ∀ k, D0.curRelP k = expectedRelPSel ⟨false, .inc⟩ (decide (k % 2 = 1)) := by
    intro k; dsimp only [D0, mkCircuitFrameData, relPOfState]; rw [hy0]; rfl
  have hcurQ0 : ∀ k, D0.curRelQ k = (decide (k % 2 = 1) == false) := by
    intro k; dsimp only [D0, mkCircuitFrameData, relQOfState]; rw [hy0]; rfl
  have hprojEmpty : ∀ s, project N s (Challenge.empty.waiting, Challenge.empty.serving) = ([], []) := by
    intro s; rfl
  have hAuxEq : ∀ s, 4 * C.nRegs ≤ s → s < numStations C →
      feed N s o (frame0Tape C D0 s) (project N s (Challenge.empty.waiting, Challenge.empty.serving)) =
      auxFeed C D0 o s := by
    intro s hs1 hs2
    have htape : frame0Tape C D0 s = auxTape C D0 s := by
      funext t; unfold frame0Tape; rw [if_neg (by omega), if_neg (by omega)]
    have hD0mp : D0.mp = false := rfl
    have hD0pP : D0.prevRelP = none := rfl
    have hD0pQ : D0.prevRelQ = none := rfl
    have hinit : auxInitCut C D0 s = ([], []) := by
      unfold auxInitCut
      rw [hD0mp, hD0pP, hD0pQ]
      by_cases ha1 : s < 8 * C.nRegs
      · rw [if_pos ha1]; dsimp only; split_ifs <;> rfl
      · rw [if_neg ha1]
        by_cases ha2 : s < 12 * C.nRegs
        · rw [if_pos ha2]; dsimp only; split_ifs <;> rfl
        · rw [if_neg ha2]
          by_cases ha3 : s < 12 * C.nRegs + 2 * C.gates.length
          · rw [if_pos ha3]
          · rw [if_neg ha3]
            by_cases ha4 : s < 12 * C.nRegs + 4 * C.gates.length
            · rw [if_pos ha4]; rw [if_neg (by intro h; cases h.2.2)]
            · rw [if_neg ha4]
    rw [htape, hprojEmpty s, ← hinit]; rfl
  have hMain0Eq : ∀ r < P.nRegs,
      feed N (stMain C (2 * r)) o (frame0Tape C D0 (stMain C (2 * r)))
        (project N (stMain C (2 * r)) (Challenge.empty.waiting, Challenge.empty.serving)) =
      feed N (stMain C (2 * r)) o (frame0PairMain0Tape C r) ([], []) := by
    intro r hr
    have hk : 2 * r < 2 * C.nRegs := by change 2 * r < 2 * P.nRegs; omega
    have htape : frame0Tape C D0 (stMain C (2 * r)) = frame0PairMain0Tape C r := by
      funext t; unfold frame0Tape stMain
      rw [if_pos hk, if_pos (by omega), show 2 * r / 2 = r by omega]
    rw [htape, hprojEmpty]
  have hMain1Eq : ∀ r < P.nRegs,
      feed N (stMain C (2 * r + 1)) o (frame0Tape C D0 (stMain C (2 * r + 1)))
        (project N (stMain C (2 * r + 1)) (Challenge.empty.waiting, Challenge.empty.serving)) =
      feed N (stMain C (2 * r + 1)) o (frame0PairMain1Tape C r) ([], []) := by
    intro r hr
    have hk : 2 * r + 1 < 2 * C.nRegs := by change 2 * r + 1 < 2 * P.nRegs; omega
    have htape : frame0Tape C D0 (stMain C (2 * r + 1)) = frame0PairMain1Tape C r := by
      funext t; unfold frame0Tape stMain
      rw [if_pos hk, if_neg (by omega), show (2 * r + 1) / 2 = r by omega]
    rw [htape, hprojEmpty]
  have hDetEq : ∀ k < 2 * C.nRegs,
      feed N (stDet C k) o (frame0Tape C D0 (stDet C k))
        (project N (stDet C k) (Challenge.empty.waiting, Challenge.empty.serving)) =
      feed N (stDet C k) o (frame0PairDetTape C k) ([], []) := by
    intro k hk
    have htape : frame0Tape C D0 (stDet C k) = frame0PairDetTape C k := by
      funext t; unfold frame0Tape stDet
      rw [if_neg (by omega), if_pos (by omega), show 2 * C.nRegs + k - 2 * C.nRegs = k by omega]
    rw [htape, hprojEmpty]
  -- Routing closure for all stations at every tick `t < 900 * e`.
  have hroute : ∀ t < 900 * e, ∀ s ∈ N.stations,
      frame0Tape C D0 s t =
        waitingAt N s (arrivalsFrom N (phaseFrom N.period Challenge.empty.phase t)
          (fun q => (feed N q o (frame0Tape C D0 q)
            (project N q (Challenge.empty.waiting, Challenge.empty.serving)) t).2)) := by
    intro t ht s hs
    rw [compileNetwork_stations C, List.mem_range] at hs
    have hph : phaseFrom N.period Challenge.empty.phase t = 0 * 900 * e + t := by
      have hper : N.period = 1800 * e := compileNetwork_period C
      have h0 : Challenge.empty.phase = 0 * 900 * e := by simp [Challenge.empty]
      rw [hper, h0]; exact phaseFrom_frame_lt e 0 t hePos (by omega) ht
    rw [hph]
    set v : ℕ → List Service := fun q => (feed N q o (frame0Tape C D0 q)
      (project N q (Challenge.empty.waiting, Challenge.empty.serving)) t).2
    have hvMain : ∀ k < 2 * C.nRegs,
        completed (stMain C k) (v (stMain C k)) =
          if t = e then some [clsDetC C k, clsH C (otherSide k)] else none := by
      intro k hk
      set r := k / 2
      have hr : r < P.nRegs := by change k < 2 * P.nRegs at hk; omega
      have hloc := pair_frame0_local hC o (by rw [hCn]; exact hr)
      dsimp only [v]
      by_cases hev : k % 2 = 0
      · have hkEq : k = 2 * r := by omega
        have hInv : otherSide (2 * r) = 2 * r + 1 := by unfold otherSide; simp
        rw [hkEq, hMain0Eq r hr, hInv]; exact hloc.2.2.2.2.1 t ht
      · have hkEq : k = 2 * r + 1 := by omega
        have hInv : otherSide (2 * r + 1) = 2 * r := by unfold otherSide; simp
        rw [hkEq, hMain1Eq r hr, hInv]; exact hloc.2.2.2.2.2.1 t ht
    have hvDet : ∀ k < 2 * C.nRegs,
        completed (stDet C k) (v (stDet C k)) =
          if t = e + 20 then some [clsH C (otherSide k)]
          else if t = e + 21 then some (delGate0Route C 0 (C.nMem + k)) else none := by
      intro k hk
      set r := k / 2
      have hr : r < P.nRegs := by change k < 2 * P.nRegs at hk; omega
      have hloc := pair_frame0_local hC o (by rw [hCn]; exact hr)
      dsimp only [v]
      by_cases hev : k % 2 = 0
      · have hkEq : k = 2 * r := by omega
        have hInv : otherSide (2 * r) = 2 * r + 1 := by unfold otherSide; simp
        rw [hkEq, hDetEq (2 * r) (by omega), hInv]; exact hloc.2.2.2.2.2.2.1 t ht
      · have hkEq : k = 2 * r + 1 := by omega
        have hInv : otherSide (2 * r + 1) = 2 * r := by unfold otherSide; simp
        rw [hkEq, hDetEq (2 * r + 1) (by omega), hInv]; exact hloc.2.2.2.2.2.2.2.1 t ht
    have hvAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D0 o s' t).2 := by
      intro s' hs1 hs2; dsimp only [v]; rw [hAuxEq s' hs1 hs2]
    by_cases h1 : s < 2 * C.nRegs
    · -- Main station `s = stMain C k`
      set k := s
      have hk : k < 2 * C.nRegs := h1
      have hko : otherSide k < 2 * C.nRegs := otherSide_lt hk
      have hInv : otherSide (otherSide k) = k := otherSide_invol k
      have hws := waitingAt_arrivalsFrom_sorted C (stMain C k) (0 * 900 * e + t) v
        [stDet C (otherSide k), stRelP C 0 k, stRelP C 1 k, stRelQ C 0 k, stRelQ C 1 k]
        (srcs_main_sorted C hk) (srcs_main_sub C hk) (by
          intro q hq hqns j hc
          by_cases hq1 : q < 2 * C.nRegs
          · change completed (stMain C q) (v (stMain C q)) = some j at hc
            rw [hvMain q hq1] at hc; split at hc <;> try simp at hc
            cases hc; rw [belongs_clsDetC C hq1]; simp [stDet, stMain]; omega
          · by_cases hq2 : q < 4 * C.nRegs
            · set k' := q - 2 * C.nRegs
              have hk' : k' < 2 * C.nRegs := by omega
              have hqEq : q = stDet C k' := by unfold stDet; omega
              have hne : k' ≠ otherSide k := by
                intro hEq; apply hqns; simp [hqEq, hEq]
              rw [hqEq, hvDet k' hk'] at hc
              split at hc
              · cases hc
                rw [belongs_clsH C (otherSide_lt hk')]
                have hne' : otherSide k' ≠ k := fun h => hne (by rw [← h, otherSide_invol])
                simp [stMain, hne']
              · split at hc
                · cases hc
                  rw [belongs_delGate0 (by omega) (det_mem_lt_gates hC hk')]
                  simp [stDelGate0, stMain]; omega
                · simp at hc
            · rw [hvAux q (by omega) hq] at hc
              exact (auxFeed_main_completions hC hPr D0 o hk ht).1 q (by omega) hq
                (fun h => hqns (by subst h; simp)) (fun h => hqns (by subst h; simp))
                (fun h => hqns (by subst h; simp)) (fun h => hqns (by subst h; simp)) j hc)
      change frame0Tape C D0 (stMain C k) t = waitingAt N (stMain C k) (arrivalsFrom N (0 * 900 * e + t) v)
      rw [hws]
      change _ = _ ++ extAt N (stMain C k) (0 * 900 * e + t)
      rw [extAt_main_frame C (by omega) hk ht]
      rw [List.filterMap_cons, main_rel_arrivals hC hPr D0 o hk ht v hvAux]
      have hDetPart : (completed (stDet C (otherSide k)) (v (stDet C (otherSide k)))).filter
          (belongs N (stMain C k)) = if t = e + 20 then some [clsH C k] else none := by
        rw [hvDet (otherSide k) hko, hInv]
        by_cases ht20 : t = e + 20
        · rw [if_pos ht20, if_pos ht20]; exact filter_some_true _ _ (by rw [belongs_clsH C hk]; simp)
        · rw [if_neg ht20, if_neg ht20]
          by_cases ht21 : t = e + 21
          · rw [if_pos ht21]
            exact filter_some_false _ _ (by
              rw [belongs_delGate0 (by omega) (det_mem_lt_gates hC hko)]
              simp [stDelGate0, stMain]; omega)
          · rw [if_neg ht21]; rfl
      have hD0p : D0.p = 0 := rfl
      have hD0pP : D0.prevRelP = none := rfl
      have hD0pQ : D0.prevRelQ = none := rfl
      rw [hDetPart, hcurP0 k, hcurQ0 k, hD0pP, hD0pQ, if_pos hD0p]
      unfold frame0Tape stMain
      rw [if_pos hk]
      by_cases hev : k % 2 = 0
      · have hrEq : 2 * (k / 2) = k := by omega
        have hside : decide (k % 2 = 1) = false := by simp [hev]
        have hOS : otherSide k = k + 1 := by unfold otherSide; simp [hev]
        have heE : netE C = e := rfl
        rw [if_pos hev]
        simp only [hside, expectedRelPSel, frame0PairMain0Tape, frame0EvenTape, hrEq, hOS, heE]
        by_cases ht0 : t = 0
        · subst ht0; simp [show e ≠ 0 by omega]
        · by_cases ht20 : t = e + 20
          · subst ht20; simp [show ¬ (e + 20 = 800 * e) by omega]
          · by_cases ht800 : t = 800 * e
            · subst ht800; simp [show e ≠ 0 by omega, show ¬ (800 * e = e + 20) by omega]
            · simp [ht0, ht20, ht800]
      · have hrEq : 2 * (k / 2) + 1 = k := by omega
        have hside : decide (k % 2 = 1) = true := by simp [show k % 2 = 1 by omega]
        have hOS : otherSide k = 2 * (k / 2) := by unfold otherSide; simp [show k % 2 = 1 by omega]; omega
        have heE : netE C = e := rfl
        rw [if_neg hev]
        simp only [hside, expectedRelPSel, frame0PairMain1Tape, frame0OddTape, hrEq, hOS, heE]
        by_cases ht0 : t = 0
        · subst ht0; simp [show e ≠ 0 by omega]
        · by_cases ht20 : t = e + 20
          · subst ht20; simp [show ¬ (e + 20 = 50 * e) by omega]
          · by_cases ht50 : t = 50 * e
            · subst ht50; simp [show e ≠ 0 by omega, show ¬ (50 * e = e + 20) by omega]
            · simp [ht0, ht20, ht50]
    · by_cases h2 : s < 4 * C.nRegs
      · -- Detector station `s = stDet C k`
        set k := s - 2 * C.nRegs
        have hk : k < 2 * C.nRegs := by omega
        have hsEq : s = stDet C k := by unfold stDet; omega
        rw [hsEq]
        have hws := waitingAt_arrivalsFrom_sorted C (stDet C k) (0 * 900 * e + t) v
          [stMain C k] (by simp) (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [stMain, numStations]; omega)
          (by
            intro q hq hqns j hc
            by_cases hq1 : q < 2 * C.nRegs
            · have hne : q ≠ k := fun h => hqns (by simp [stMain, h])
              change completed (stMain C q) (v (stMain C q)) = some j at hc
              rw [hvMain q hq1] at hc; split at hc <;> try simp at hc
              cases hc; rw [belongs_clsDetC C hq1]; simp [stDet, hne]
            · by_cases hq2 : q < 4 * C.nRegs
              · set k' := q - 2 * C.nRegs
                have hk' : k' < 2 * C.nRegs := by omega
                have hqEq : q = stDet C k' := by unfold stDet; omega
                rw [hqEq, hvDet k' hk'] at hc
                split at hc
                · cases hc; have := otherSide_lt hk'; rw [belongs_clsH C (otherSide_lt hk')]; simp [stMain, stDet]; omega
                · split at hc
                  · cases hc; rw [belongs_delGate0 (by omega) (det_mem_lt_gates hC hk')]
                    simp [stDelGate0, stDet]; omega
                  · simp at hc
              · rw [hvAux q (by omega) hq] at hc
                exact auxFeed_not_belongs_det hC hPr D0 o (by omega) hq hk hc)
        rw [hws]
        change frame0Tape C D0 (stDet C k) t = _ ++ extAt N (stDet C k) (0 * 900 * e + t)
        rw [extAt_det_frame C (by omega) hk ht]
        have hDetTap : frame0Tape C D0 (stDet C k) t =
            (if t = e then [[clsDetC C k, clsH C (otherSide k)]] else []) ++
            (if t = e + 10 then [detProbeRoute C 0 k] else []) := by
          unfold frame0Tape stDet
          rw [if_neg (by omega), if_pos (by omega), show 2 * C.nRegs + k - 2 * C.nRegs = k by omega]
          set r := k / 2
          have hr : r < P.nRegs := by change k < 2 * P.nRegs at hk; omega
          have hloc := pair_frame0_local hC o (by rw [hCn]; exact hr)
          by_cases hev : k % 2 = 0
          · have hkEq : k = 2 * r := by omega
            have hInv : otherSide (2 * r) = 2 * r + 1 := by unfold otherSide; simp
            rw [hkEq, hInv]; exact hloc.2.2.2.2.2.2.2.2.1 t ht
          · have hkEq : k = 2 * r + 1 := by omega
            have hInv : otherSide (2 * r + 1) = 2 * r := by unfold otherSide; simp
            rw [hkEq, hInv]; exact hloc.2.2.2.2.2.2.2.2.2 t ht
        rw [hDetTap]
        apply congrArg (· ++ _)
        rw [List.filterMap_cons, List.filterMap_nil, hvMain k hk]
        by_cases hte : t = e
        · rw [if_pos hte, if_pos hte, filter_some_true _ _ (by rw [belongs_clsDetC C hk]; simp)]
        · rw [if_neg hte, if_neg hte]; rfl
      · -- Auxiliary station `s ≥ 4 * C.nRegs`
        have htape : frame0Tape C D0 s t = auxTape C D0 s t := by
          unfold frame0Tape; rw [if_neg (by omega), if_neg (by omega)]
        rw [htape]
        exact auxFeed_routing_closed hC hPr D0 o v (by omega) hs ht hvAux
          (fun k hk j hc => by
            rw [hvMain k hk] at hc; split at hc <;> try simp at hc
            cases hc; rw [belongs_clsDetC C hk]; simp [stDet]; omega)
          (fun k hk => by
            rw [hvDet k hk]
            have hri : D0.ri (k / 2) (decide (k % 2 = 1)) = true := rfl
            rw [hri, if_pos rfl]
            by_cases ht20 : t = e + 20
            · rw [if_pos ht20, if_neg (by omega)]
              exact filter_some_false _ _ (by have := otherSide_lt hk; rw [belongs_clsH C (otherSide_lt hk)]; simp [stMain]; omega)
            · rw [if_neg ht20]
              by_cases ht21 : t = e + 21
              · rw [if_pos ht21, if_pos ht21]; rfl
              · rw [if_neg ht21, if_neg ht21]; rfl)
  -- Close Frame 0 with `FrameClosure.close_frame`.
  have hcl := close_frame o Challenge.empty (900 * e) (frame0Tape C D0) hroute (900 * e) le_rfl
  rw [Nat.one_mul]
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · rw [← hy0]; exact stateWF_step hP (stateWF_allZero P) _
  · rw [iterated_phase]
    have hper : N.period = 1800 * e := compileNetwork_period C
    have h0 : Challenge.empty.phase = 0 * 900 * e := by simp [Challenge.empty]
    rw [hper, h0, phaseFrom_frame_end e 0 hePos (by omega)]
  · intro r hr
    have hloc := pair_frame0_local hC o (by rw [hCn]; exact hr)
    have hk0 : 2 * r < 2 * C.nRegs := by change 2 * r < 2 * P.nRegs; omega
    have hk1 : 2 * r + 1 < 2 * C.nRegs := by change 2 * r + 1 < 2 * P.nRegs; omega
    have hInv0 : otherSide (2 * r) = 2 * r + 1 := by unfold otherSide; simp
    have hstM0 : stMain C (2 * r) ∈ N.stations := by
      rw [compileNetwork_stations C, List.mem_range]; simp [stMain, numStations]; omega
    have hstM1 : stMain C (2 * r + 1) ∈ N.stations := by
      rw [compileNetwork_stations C, List.mem_range]; simp [stMain, numStations]; omega
    have hstD0 : stDet C (2 * r) ∈ N.stations := by
      rw [compileNetwork_stations C, List.mem_range]; simp [stDet, numStations]; omega
    have hstD1 : stDet C (2 * r + 1) ∈ N.stations := by
      rw [compileNetwork_stations C, List.mem_range]; simp [stDet, numStations]; omega
    dsimp only [RegCut.Matches, QueueController.initial]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, hInv0, Command.offset]
    refine ⟨?_, ?_, rfl, rfl, Nat.zero_le _, ?_, ?_⟩
    · rw [← hcl _ hstD0, hDetEq (2 * r) hk0]; exact hloc.2.2.1
    · rw [← hcl _ hstD1, hDetEq (2 * r + 1) hk1]; exact hloc.2.2.2.1
    · rw [← hcl _ hstM0, hMain0Eq r hr, hloc.1, show 400 * e + 1 = (5 - 1) * (100 * e) + 1 by omega]
    · rw [← hcl _ hstM1, hMain1Eq r hr]; exact hloc.2.1
  · intro Dnext hpN hmpN hmiN hprP hprQ s hs1 hs2
    have hstS : s ∈ N.stations := by rw [compileNetwork_stations C, List.mem_range]; exact hs2
    rw [← hcl s hstS, hAuxEq s hs1 hs2]
    exact (auxFeed_terminal_cut hC hPr D0 Dnext o (by simp [D0, mkCircuitFrameData]; omega) hmpN
      (fun i hi => by rw [hmiN, ← hy0]; exact (hD0mem i hi).symm)
      (by rw [hprP]; dsimp only [D0, mkCircuitFrameData]; rw [hy0])
      (by rw [hprQ]; dsimp only [D0, mkCircuitFrameData]; rw [hy0]) hs1 hs2).1

/-! ### General frame `f → f + 1` whole-network closure -/

/-- Exact local arrival tape for every station during Frame `f ≥ 1`. -/
private def stepTape (C : GateCircuit) (o : EventOrder)
    (x y : QueueController.State ℕ ℕ) (rcs : ℕ → RegCut)
    (D : CircuitFrameData C) (s t : ℕ) : List Job :=
  if s < 2 * C.nRegs then
    let r := s / 2
    let kOld := 2 * r + if (x.pair r).sender then 1 else 0
    let kNew := otherSide kOld
    let qMode := (y.pair r).cmd.offset
    match rcs r with
    | .start n v0 =>
      if s = kOld then firstPairRecvTape C o D.p kOld qMode n v0 t
      else firstPairSendTape C kNew qMode t
    | .mid b dPrev _ _ _ =>
      if s = kOld then laterPairSendTape C kOld qMode t
      else laterPairRecvTape C o D.p kNew qMode b dPrev t
  else if s < 4 * C.nRegs then
    let k := s - 2 * C.nRegs
    let r := k / 2
    let kOld := 2 * r + if (x.pair r).sender then 1 else 0
    let kNew := otherSide kOld
    let qMode := (y.pair r).cmd.offset
    match rcs r with
    | .start n v0 =>
      if k = kOld then silentPairDetTape C D.p kOld t
      else firstPairDetBTape C o D.p kNew qMode n v0 t
    | .mid b dPrev _ _ _ =>
      if k = kOld then laterPairDetBTape C o D.p kOld qMode b dPrev t
      else silentPairDetTape C D.p kNew t
  else auxTape C D s t

private theorem cmd_offset_bounds (c : QueueController.Command) :
    1 ≤ c.offset ∧ c.offset ≤ 3 := by
  cases c <;> simp [Command.offset]

private theorem curRelP_sender_emit (e : ℕ) (cmd : QueueController.Command) (t : ℕ) :
    (match expectedRelPSel ⟨s, cmd⟩ s with
     | none => if t = 600 * e then some [clsP C k] else none
     | some ⟨0, _⟩ => if t = 700 * e then some [clsP C k] else none
     | some ⟨1, _⟩ => if t = 800 * e then some [clsP C k] else none
     | some ⟨2, _⟩ => none) =
    if t = (900 - 100 * cmd.offset) * e then some [clsP C k] else none := by
  cases cmd <;> simp [expectedRelPSel, Command.offset]

private theorem curRelP_nonsender_none (s : Bool) (cmd : QueueController.Command) :
    expectedRelPSel ⟨s, cmd⟩ (!s) = some 2 := by
  cases s <;> simp [expectedRelPSel]

private theorem prevRelP_sender_ne_two (s : Bool) (cmd : QueueController.Command) :
    expectedRelPSel ⟨s, cmd⟩ s ≠ some 2 := by
  cases cmd <;> simp [expectedRelPSel]

private theorem finalPExtra_zero_of_lt (o : EventOrder) {qMode n : ℕ}
    (hq : 1 ≤ qMode ∧ qMode ≤ 3) (hn : n < 99) :
    finalPExtra o qMode n = 0 := by
  unfold finalPExtra
  split_ifs <;> omega

private theorem laterPExtra_zero_of_zero (o : EventOrder) {dPrev : ℕ} (hd : dPrev ≤ 1) :
    laterPExtra o dPrev 0 = 0 := by
  unfold laterPExtra
  split_ifs <;> omega

theorem frame_step {P : FinProg} (hP : P.WF) (o : EventOrder) {f : ℕ}
    {x : QueueController.State ℕ ℕ} {rcs : ℕ → RegCut}
    (hf : FrameCut P o f x rcs)
    (hFit : ∀ r < P.nRegs,
      match rcs r with
      | .start n _ => (x.pair r).cmd.offset ≤ n + 1
      | .mid _ _ _ _ _ => True) :
    let C := compiledCircuit P
    let rep : ℕ → Bool → Bool := fun r side => (rcs r).isStart && (side == !(x.pair r).sender)
    let y := QueueController.step P.prog P.entry x rep
    ∃ rcs' : ℕ → RegCut,
      FrameCut P o (f + 1) y rcs' ∧
      (∀ r < P.nRegs,
        match rcs r with
        | .start n _ =>
          let m := n + 2 - (x.pair r).cmd.offset
          let kOld := 2 * r + if (x.pair r).sender then 1 else 0
          if m = 1 then rcs' r = .start 1 [⟨stMain C kOld, [clsH C kOld], 1⟩]
          else ∃ b' dPrev' wf, rcs' r = .mid b' dPrev' wf 1 (m - 1)
        | .mid _ _ _ done rem =>
          let kNew := otherSide (2 * r + if (x.pair r).sender then 1 else 0)
          if rem = 1 then rcs' r = .start (done + 1) [⟨stMain C kNew, [clsH C kNew], 1⟩]
          else ∃ b' dPrev' wf, rcs' r = .mid b' dPrev' wf (done + 1) (rem - 1)) := by
  dsimp only
  obtain ⟨hC, hPr⟩ := compiledCircuit_wf hP
  have hp : f % 2 < 2 := Nat.mod_lt f (by omega)
  set rep : ℕ → Bool → Bool := fun r side => (rcs r).isStart && (side == !(x.pair r).sender)
  set y := QueueController.step P.prog P.entry x rep
  have hDmem := mkCircuitFrameData_memOut P hP (f % 2) hp true x hf.2.1
    (fun h => by cases h) rep (some (relPOfState x)) (some (relQOfState x))
  dsimp only [FrameCut, compiledNetwork] at hf ⊢
  set C := compiledCircuit P
  set N := compileNetwork C
  set e := netE C
  let D : CircuitFrameData C := mkCircuitFrameData P hP (f % 2) hp true x hf.2.1
    (fun h => by cases h) rep (some (relPOfState x)) (some (relQOfState x))
  have hCn : C.nRegs = P.nRegs := compiledCircuit_nRegs P
  set z := (Challenge.step N o)^[f * (900 * e)] Challenge.empty
  have he : 1000 ≤ e := netE_ge C
  have hePos : 0 < e := by omega
  have hSwitch : ∀ r, QueueController.switches x rep r = (rcs r).isStart := by
    intro r; simp [QueueController.switches, rep]
  have hyMid : ∀ r b dPrev w done rem, rcs r = .mid b dPrev w done rem → y.pair r = x.pair r := by
    intro r b dPrev w done rem hrc
    apply QueueController.step_keeps_nonswitch P.prog P.entry x rep r hf.1
    rw [hSwitch r, hrc]; rfl
  have hyStartSender : ∀ r n v0, rcs r = .start n v0 →
      (y.pair r).sender = !(x.pair r).sender := by
    intro r n v0 hrc
    have hsw : QueueController.switches x rep r = true := by rw [hSwitch r, hrc]; rfl
    dsimp only [y, QueueController.step]
    rw [hf.1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    cases P.prog x.pc with
    | halt => simp [QueueController.nextPair, hsw]
    | inc addr next =>
      cases hswA : QueueController.switches x rep addr <;> cases hph : x.phase <;>
        simp [QueueController.runAddressed, hswA, hph, QueueController.nextPair, hsw]
    | dec addr p z =>
      cases hswA : QueueController.switches x rep addr <;> cases hph : x.phase <;>
        simp [QueueController.runAddressed, hswA, hph, QueueController.nextPair, hsw]
  -- Feed identification helpers.
  have hAuxEq : ∀ s, 4 * C.nRegs ≤ s → s < numStations C →
      feed N s o (stepTape C o x y rcs D s) (project N s (z.waiting, z.serving)) =
      auxFeed C D o s := by
    intro s hs1 hs2
    have htape : stepTape C o x y rcs D s = auxTape C D s := by
      funext t; unfold stepTape; rw [if_neg (by omega), if_neg (by omega)]
    rw [htape, hf.2.2.2.2 D rfl rfl rfl rfl rfl s hs1 hs2]; rfl
  have hPairStartFeeds : ∀ r (hr : r < P.nRegs) n v0 (hrc : rcs r = .start n v0),
      let kOld := 2 * r + if (x.pair r).sender then 1 else 0
      let kNew := otherSide kOld
      let pMode := (x.pair r).cmd.offset
      let qMode := (y.pair r).cmd.offset
      feed N (stMain C kOld) o (stepTape C o x y rcs D (stMain C kOld))
        (project N (stMain C kOld) (z.waiting, z.serving)) =
        firstPairRecvFeed C o D.p kOld pMode qMode n v0 ∧
      feed N (stMain C kNew) o (stepTape C o x y rcs D (stMain C kNew))
        (project N (stMain C kNew) (z.waiting, z.serving)) =
        firstPairSendFeed C o kNew qMode n v0 ∧
      feed N (stDet C kOld) o (stepTape C o x y rcs D (stDet C kOld))
        (project N (stDet C kOld) (z.waiting, z.serving)) =
        silentPairDetFeed C o D.p kOld ∧
      feed N (stDet C kNew) o (stepTape C o x y rcs D (stDet C kNew))
        (project N (stDet C kNew) (z.waiting, z.serving)) =
        firstPairDetBFeed C o D.p kNew qMode n v0 := by
    intro r hr n v0 hrc
    dsimp only
    set kOld := 2 * r + if (x.pair r).sender then 1 else 0
    set kNew := otherSide kOld
    have hkOld : kOld < 2 * C.nRegs := by
      change kOld < 2 * P.nRegs; dsimp only [kOld]; cases (x.pair r).sender <;> simp <;> omega
    have hkNew : kNew < 2 * C.nRegs := otherSide_lt hkOld
    have hdivOld : kOld / 2 = r := by dsimp only [kOld]; cases (x.pair r).sender <;> simp; omega
    have hdivNew : kNew / 2 = r := by
      dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp; omega
    have hne : kNew ≠ kOld := by
      dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp
    have hm := hf.2.2.2.1 r hr; rw [hrc] at hm; dsimp only [RegCut.Matches] at hm
    refine ⟨?_, ?_, ?_, ?_⟩
    · have ht : stepTape C o x y rcs D (stMain C kOld) = firstPairRecvTape C o D.p kOld (y.pair r).cmd.offset n v0 := by
        funext t; unfold stepTape stMain; rw [if_pos hkOld]; dsimp only
        rw [hdivOld, hrc]; dsimp only; rw [if_pos rfl]
      rw [ht, hm.2.2.2.2.2.1]; rfl
    · have ht : stepTape C o x y rcs D (stMain C kNew) = firstPairSendTape C kNew (y.pair r).cmd.offset := by
        funext t; unfold stepTape stMain; rw [if_pos hkNew]; dsimp only
        rw [hdivNew, hrc]; dsimp only; rw [if_neg hne]
      rw [ht, hm.2.2.2.2.2.2]; unfold firstPairSendFeed; rw [otherSide_invol]
    · have ht : stepTape C o x y rcs D (stDet C kOld) = silentPairDetTape C D.p kOld := by
        funext t; unfold stepTape stDet
        rw [if_neg (by omega), if_pos (by omega)]; dsimp only
        rw [show 2 * C.nRegs + kOld - 2 * C.nRegs = kOld by omega, hdivOld, hrc]; dsimp only; rw [if_pos rfl]
      rw [ht, hm.1]; rfl
    · have ht : stepTape C o x y rcs D (stDet C kNew) = firstPairDetBTape C o D.p kNew (y.pair r).cmd.offset n v0 := by
        funext t; unfold stepTape stDet
        rw [if_neg (by omega), if_pos (by omega)]; dsimp only
        rw [show 2 * C.nRegs + kNew - 2 * C.nRegs = kNew by omega, hdivNew, hrc]; dsimp only; rw [if_neg hne]
      rw [ht, hm.2.1]; rfl
  have hPairMidFeeds : ∀ r (hr : r < P.nRegs) b dPrev w done rem (hrc : rcs r = .mid b dPrev w done rem),
      let kOld := 2 * r + if (x.pair r).sender then 1 else 0
      let kNew := otherSide kOld
      let qMode := (y.pair r).cmd.offset
      feed N (stMain C kOld) o (stepTape C o x y rcs D (stMain C kOld))
        (project N (stMain C kOld) (z.waiting, z.serving)) =
        laterPairSendFeed C o kOld qMode b dPrev ∧
      feed N (stMain C kNew) o (stepTape C o x y rcs D (stMain C kNew))
        (project N (stMain C kNew) (z.waiting, z.serving)) =
        laterPairRecvFeed C o D.p kNew qMode b dPrev w ∧
      feed N (stDet C kOld) o (stepTape C o x y rcs D (stDet C kOld))
        (project N (stDet C kOld) (z.waiting, z.serving)) =
        laterPairDetBFeed C o D.p kOld qMode b dPrev ∧
      feed N (stDet C kNew) o (stepTape C o x y rcs D (stDet C kNew))
        (project N (stDet C kNew) (z.waiting, z.serving)) =
        silentPairDetFeed C o D.p kNew := by
    intro r hr b dPrev w done rem hrc
    dsimp only
    set kOld := 2 * r + if (x.pair r).sender then 1 else 0
    set kNew := otherSide kOld
    have hkOld : kOld < 2 * C.nRegs := by
      change kOld < 2 * P.nRegs; dsimp only [kOld]; cases (x.pair r).sender <;> simp <;> omega
    have hkNew : kNew < 2 * C.nRegs := otherSide_lt hkOld
    have hdivOld : kOld / 2 = r := by dsimp only [kOld]; cases (x.pair r).sender <;> simp; omega
    have hdivNew : kNew / 2 = r := by
      dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp; omega
    have hne : kNew ≠ kOld := by
      dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp
    have hm := hf.2.2.2.1 r hr; rw [hrc] at hm; dsimp only [RegCut.Matches] at hm
    have hyEq := hyMid r b dPrev w done rem hrc
    refine ⟨?_, ?_, ?_, ?_⟩
    · have ht : stepTape C o x y rcs D (stMain C kOld) = laterPairSendTape C kOld (y.pair r).cmd.offset := by
        funext t; unfold stepTape stMain; rw [if_pos hkOld]; dsimp only
        rw [hdivOld, hrc]; dsimp only; rw [if_pos rfl]
      rw [ht, hm.2.2.2.2.2.2.2.2.1, hyEq]; rfl
    · have ht : stepTape C o x y rcs D (stMain C kNew) = laterPairRecvTape C o D.p kNew (y.pair r).cmd.offset b dPrev := by
        funext t; unfold stepTape stMain; rw [if_pos hkNew]; dsimp only
        rw [hdivNew, hrc]; dsimp only; rw [if_neg hne]
      rw [ht, hm.2.2.2.2.2.2.2.2.2]; rfl
    · have ht : stepTape C o x y rcs D (stDet C kOld) = laterPairDetBTape C o D.p kOld (y.pair r).cmd.offset b dPrev := by
        funext t; unfold stepTape stDet
        rw [if_neg (by omega), if_pos (by omega)]; dsimp only
        rw [show 2 * C.nRegs + kOld - 2 * C.nRegs = kOld by omega, hdivOld, hrc]; dsimp only; rw [if_pos rfl]
      rw [ht, hm.1]; rfl
    · have ht : stepTape C o x y rcs D (stDet C kNew) = silentPairDetTape C D.p kNew := by
        funext t; unfold stepTape stDet
        rw [if_neg (by omega), if_pos (by omega)]; dsimp only
        rw [show 2 * C.nRegs + kNew - 2 * C.nRegs = kNew by omega, hdivNew, hrc]; dsimp only; rw [if_neg hne]
      rw [ht, hm.2.1]; rfl
  -- Main routing closure for all stations at every tick `t < 900 * e`.
  have hroute : ∀ t < 900 * e, ∀ s ∈ N.stations,
      stepTape C o x y rcs D s t =
        waitingAt N s (arrivalsFrom N (phaseFrom N.period z.phase t)
          (fun q => (feed N q o (stepTape C o x y rcs D q)
            (project N q (z.waiting, z.serving)) t).2)) := by
    intro t ht s hs
    rw [compileNetwork_stations C, List.mem_range] at hs
    have hph : phaseFrom N.period z.phase t = D.p * 900 * e + t := by
      have hper : N.period = 1800 * e := compileNetwork_period C
      rw [hper, hf.2.2.1, show D.p = f % 2 from rfl]
      exact phaseFrom_frame_lt e (f % 2) t hePos hp ht
    rw [hph]
    set v : ℕ → List Service := fun q => (feed N q o (stepTape C o x y rcs D q)
      (project N q (z.waiting, z.serving)) t).2
    have hvAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2 := by
      intro s' hs1 hs2; dsimp only [v]; rw [hAuxEq s' hs1 hs2]
    have hvMain : ∀ k < 2 * C.nRegs,
        completed (stMain C k) (v (stMain C k)) = none ∨
        completed (stMain C k) (v (stMain C k)) = some [clsDetC C k, clsH C (otherSide k)] := by
      intro k hk
      set r := k / 2
      have hr : r < P.nRegs := by change k < 2 * P.nRegs at hk; omega
      set kOld := 2 * r + if (x.pair r).sender then 1 else 0
      set kNew := otherSide kOld
      have hkOld : kOld < 2 * C.nRegs := by
        change kOld < 2 * P.nRegs; dsimp only [kOld]; cases (x.pair r).sender <;> simp <;> omega
      have hkEq : k = kOld ∨ k = kNew := by
        dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp <;> omega
      have hfitR := hFit r hr
      have hm := hf.2.2.2.1 r hr
      cases hrc : rcs r with
      | start n v0 =>
        rw [hrc] at hm hfitR; dsimp only [RegCut.Matches] at hm
        have hloc := pair_first_local hC o D.hp hkOld (cmd_offset_bounds (x.pair r).cmd) (cmd_offset_bounds (y.pair r).cmd)
          hfitR hm.2.2.1 hm.2.2.2.1
        have hfs := hPairStartFeeds r hr n v0 hrc
        dsimp only [v]
        rcases hkEq with hEq | hEq
        · rw [hEq, hfs.1]; exact Or.inl (hloc.2.2.2.2.2.1 t ht)
        · rw [hEq, hfs.2.1, otherSide_invol]; exact hloc.2.2.2.2.2.2.1 t ht
      | mid b dPrev w done rem =>
        rw [hrc] at hm; dsimp only [RegCut.Matches] at hm
        have hkNew : kNew < 2 * C.nRegs := otherSide_lt hkOld
        have hloc := pair_later_local (b := b) hC o D.hp hkNew (cmd_offset_bounds (y.pair r).cmd) hm.2.2.1 (by rw [otherSide_invol]; exact hm.2.2.2.2.1) hm.2.2.2.2.2.1
        have hfs := hPairMidFeeds r hr b dPrev w done rem hrc
        dsimp only [v]
        rcases hkEq with hEq | hEq
        · rw [hEq, hfs.1]
          have h1 := hloc.2.2.2.2.2.2.1 t ht
          dsimp only [kNew] at h1; rw [otherSide_invol] at h1; exact h1
        · rw [hEq, hfs.2.1]; exact Or.inl (hloc.2.2.2.2.2.1 t ht)
    have hvDet : ∀ k < 2 * C.nRegs,
        (completed (stDet C k) (v (stDet C k)) = none ∨
         completed (stDet C k) (v (stDet C k)) = some [clsH C (otherSide k)] ∨
         (t = e + (if D.ri (k / 2) (decide (k % 2 = 1)) then 21 else 11) ∧
          completed (stDet C k) (v (stDet C k)) = some (delGate0Route C D.p (C.nMem + k)))) ∧
        (t = e + (if D.ri (k / 2) (decide (k % 2 = 1)) then 21 else 11) →
          completed (stDet C k) (v (stDet C k)) = some (delGate0Route C D.p (C.nMem + k))) := by
      intro k hk
      set r := k / 2
      have hr : r < P.nRegs := by change k < 2 * P.nRegs at hk; omega
      set kOld := 2 * r + if (x.pair r).sender then 1 else 0
      set kNew := otherSide kOld
      have hkOld : kOld < 2 * C.nRegs := by
        change kOld < 2 * P.nRegs; dsimp only [kOld]; cases (x.pair r).sender <;> simp <;> omega
      have hkNew : kNew < 2 * C.nRegs := otherSide_lt hkOld
      have hkEq : k = kOld ∨ k = kNew := by
        cases hsnd : (x.pair r).sender <;> simp [kNew, kOld, otherSide, hsnd] <;> omega
      have hsideOld : decide (kOld % 2 = 1) = (x.pair r).sender := by
        cases hsnd : (x.pair r).sender <;> simp [kOld, hsnd]
      have hsideNew : decide (kNew % 2 = 1) = !(x.pair r).sender := by
        cases hsnd : (x.pair r).sender <;> simp [kNew, kOld, otherSide, hsnd]
      have hfitR := hFit r hr
      have hm := hf.2.2.2.1 r hr
      cases hrc : rcs r with
      | start n v0 =>
        rw [hrc] at hm hfitR; dsimp only [RegCut.Matches] at hm
        have hloc := pair_first_local hC o D.hp hkOld (cmd_offset_bounds (x.pair r).cmd) (cmd_offset_bounds (y.pair r).cmd)
          hfitR hm.2.2.1 hm.2.2.2.1
        have hsil := silentPairDet_local hC o D.hp hkOld
        have hfs := hPairStartFeeds r hr n v0 hrc
        dsimp only [v]
        rcases hkEq with hEq | hEq
        · have hriF : D.ri (k / 2) (decide (k % 2 = 1)) = false := by
            dsimp only [D, mkCircuitFrameData, rep]
            rw [show k / 2 = r from rfl, hEq, hsideOld]
            cases (x.pair r).sender <;> simp
          rw [hriF, if_neg (by simp), hEq, hfs.2.2.1, hsil.2.1 t ht]
          constructor
          · by_cases ht11 : t = e + 11
            · exact Or.inr (Or.inr ⟨ht11, by rw [if_pos ht11]⟩)
            · exact Or.inl (by rw [if_neg ht11])
          · intro ht11; rw [if_pos ht11]
        · have hriT : D.ri (k / 2) (decide (k % 2 = 1)) = true := by
            dsimp only [D, mkCircuitFrameData, rep]; rw [hEq, hsideNew, show kNew / 2 = r by
              dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp; omega, hrc]
            simp [RegCut.isStart]
          rw [hriT, if_pos rfl, hEq, hfs.2.2.2, otherSide_invol]
          exact ⟨hloc.2.2.2.2.2.2.2.1 t ht, fun ht21 => by rw [ht21]; exact hloc.2.2.2.2.2.2.2.2.1⟩
      | mid b dPrev w done rem =>
        rw [hrc] at hm; dsimp only [RegCut.Matches] at hm
        have hloc := pair_later_local (b := b) hC o D.hp hkNew (cmd_offset_bounds (y.pair r).cmd) hm.2.2.1 (by rw [otherSide_invol]; exact hm.2.2.2.2.1) hm.2.2.2.2.2.1
        have hsil := silentPairDet_local hC o D.hp hkNew
        have hfs := hPairMidFeeds r hr b dPrev w done rem hrc
        have hriF : D.ri (k / 2) (decide (k % 2 = 1)) = false := by
          dsimp only [D, mkCircuitFrameData, rep]; rw [show k / 2 = r from rfl, hrc]; simp [RegCut.isStart]
        rw [hriF, if_neg (by simp)]
        dsimp only [v]
        rcases hkEq with hEq | hEq
        · rw [hEq, hfs.2.2.1]
          have h1 := hloc.2.2.2.2.2.2.2.1 t ht
          have h2 := hloc.2.2.2.2.2.2.2.2.1
          rw [otherSide_invol] at h1 h2
          exact ⟨h1, fun ht11 => by rw [ht11]; exact h2⟩
        · rw [hEq, hfs.2.2.2, hsil.2.1 t ht]
          constructor
          · by_cases ht11 : t = e + 11
            · exact Or.inr (Or.inr ⟨ht11, by rw [if_pos ht11]⟩)
            · exact Or.inl (by rw [if_neg ht11])
          · intro ht11; rw [if_pos ht11]
    by_cases h1 : s < 2 * C.nRegs
    · -- Main station `s = stMain C k`
      set k := s
      have hk : k < 2 * C.nRegs := h1
      have hko : otherSide k < 2 * C.nRegs := otherSide_lt hk
      have hInv : otherSide (otherSide k) = k := otherSide_invol k
      have hws := waitingAt_arrivalsFrom_sorted C (stMain C k) (D.p * 900 * e + t) v
        [stDet C (otherSide k), stRelP C 0 k, stRelP C 1 k, stRelQ C 0 k, stRelQ C 1 k]
        (srcs_main_sorted C hk) (srcs_main_sub C hk) (by
          intro q hq hqns j hc
          by_cases hq1 : q < 2 * C.nRegs
          · change completed (stMain C q) (v (stMain C q)) = some j at hc
            rcases hvMain q hq1 with hnone | hsome
            · rw [hnone] at hc; simp at hc
            · rw [hsome] at hc; cases hc; rw [belongs_clsDetC C hq1]; simp [stDet, stMain]; omega
          · by_cases hq2 : q < 4 * C.nRegs
            · set k' := q - 2 * C.nRegs
              have hk' : k' < 2 * C.nRegs := by omega
              have hqEq : q = stDet C k' := by unfold stDet; omega
              have hne : k' ≠ otherSide k := fun hEq => hqns (by simp [hqEq, hEq])
              rw [hqEq] at hc
              rcases (hvDet k' hk').1 with hnone | hH | ⟨_, hDG⟩
              · rw [hnone] at hc; simp at hc
              · rw [hH] at hc; cases hc
                rw [belongs_clsH C (otherSide_lt hk')]
                have hne' : otherSide k' ≠ k := fun h => hne (by rw [← h, otherSide_invol])
                simp [stMain, hne']
              · rw [hDG] at hc; cases hc
                rw [belongs_delGate0 D.hp (det_mem_lt_gates hC hk')]
                simp [stDelGate0, stMain]; omega
            · rw [hvAux q (by omega) hq] at hc
              exact (auxFeed_main_completions hC hPr D o hk ht).1 q (by omega) hq
                (fun h => hqns (by subst h; simp)) (fun h => hqns (by subst h; simp))
                (fun h => hqns (by subst h; simp)) (fun h => hqns (by subst h; simp)) j hc)
      change stepTape C o x y rcs D (stMain C k) t = waitingAt N (stMain C k) (arrivalsFrom N (D.p * 900 * e + t) v)
      rw [hws]
      change _ = _ ++ extAt N (stMain C k) (D.p * 900 * e + t)
      rw [extAt_main_frame C D.hp hk ht]
      rw [List.filterMap_cons, main_rel_arrivals hC hPr D o hk ht v hvAux]
      -- Simplify detector contribution at `stDet C (otherSide k)`.
      have hDetPart : (completed (stDet C (otherSide k)) (v (stDet C (otherSide k)))).filter
          (belongs N (stMain C k)) =
          if completed (stDet C (otherSide k)) (v (stDet C (otherSide k))) = some [clsH C k] then
            some [clsH C k]
          else none := by
        rcases (hvDet (otherSide k) hko).1 with hnone | hH | ⟨_, hDG⟩
        · rw [hnone]; simp
        · rw [hInv] at hH; rw [hH, if_pos rfl]; exact filter_some_true _ _ (by rw [belongs_clsH C hk]; simp)
        · rw [hDG, if_neg (by intro h; have := Option.some.inj h; simp [delGate0Route, gateIn0Route] at this)]
          exact filter_some_false _ _ (by
            rw [belongs_delGate0 D.hp (det_mem_lt_gates hC hko)]
            simp [stDelGate0, stMain]; omega)
      rw [hDetPart]
      set r := k / 2
      have hr : r < P.nRegs := by change k < 2 * P.nRegs at hk; omega
      set kOld := 2 * r + if (x.pair r).sender then 1 else 0
      set kNew := otherSide kOld
      have hkOld : kOld < 2 * C.nRegs := by
        change kOld < 2 * P.nRegs; dsimp only [kOld]; cases (x.pair r).sender <;> simp <;> omega
      have hkNew : kNew < 2 * C.nRegs := otherSide_lt hkOld
      have hkEq : k = kOld ∨ k = kNew := by
        cases hsnd : (x.pair r).sender <;> simp [kNew, kOld, otherSide, hsnd] <;> omega
      have hsideOld : decide (kOld % 2 = 1) = (x.pair r).sender := by
        cases hsnd : (x.pair r).sender <;> simp [kOld, hsnd]
      have hsideNew : decide (kNew % 2 = 1) = !(x.pair r).sender := by
        cases hsnd : (x.pair r).sender <;> simp [kNew, kOld, otherSide, hsnd]
      have hdivOld : kOld / 2 = r := by dsimp only [kOld]; cases (x.pair r).sender <;> simp; omega
      have hdivNew : kNew / 2 = r := by
        dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp; omega
      have hneKO : kNew ≠ kOld := by
        dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp
      cases hrc : rcs r with
      | start n v0 =>
        have hys := hyStartSender r n v0 hrc
        have hfs := hPairStartFeeds r hr n v0 hrc
        rcases hkEq with hEq | hEq
        · -- `k = kOld`: FirstFrame receiver (`firstPairRecvTape`)
          have hside : decide (k % 2 = 1) = (x.pair r).sender := by rw [hEq]; exact hsideOld
          have hcurP : D.curRelP k = some 2 := by
            dsimp only [D, mkCircuitFrameData, relPOfState]
            rw [show k / 2 = r from rfl, hside]
            have hny : (x.pair r).sender = !(y.pair r).sender := by rw [hys, Bool.not_not]
            rw [hny]; exact curRelP_nonsender_none _ _
          have hprevP : relPOfState x k ≠ some 2 := by
            dsimp only [relPOfState]; rw [show k / 2 = r from rfl, hside]
            exact prevRelP_sender_ne_two _ _
          have hcurQ : D.curRelQ k = false := by
            dsimp only [D, mkCircuitFrameData, relQOfState]
            rw [show k / 2 = r from rfl, hside, hys]; cases (x.pair r).sender <;> rfl
          have hprevQ : relQOfState x k = true := by
            dsimp only [relQOfState]; rw [show k / 2 = r from rfl, hside]; simp
          have hdetV : v (stDet C (otherSide k)) = (firstPairDetBFeed C o D.p (otherSide kOld) (y.pair r).cmd.offset n v0 t).2 := by
            dsimp only [v]; rw [hEq, hfs.2.2.2]
          have hDpP : D.prevRelP = some (relPOfState x) := rfl
          have hDpQ : D.prevRelQ = some (relQOfState x) := rfl
          have heE : netE C = e := rfl
          have hprevPF : (relPOfState x kOld = some 2) ↔ False := iff_false_intro (by rwa [← hEq])
          unfold stepTape stMain; rw [if_pos hk]; dsimp only; rw [show k / 2 = r from rfl, hrc]; dsimp only; rw [if_pos hEq]
          rw [hcurP, hcurQ, hDpP, hDpQ]; dsimp only
          rw [hprevQ, hdetV, hEq]
          unfold firstPairRecvTape
          simp only [heE, hprevPF, false_and, true_and, ↓reduceIte]
          have h50 : (if D.p = 0 then [none, none, if t = 50 * e then some [clsQ C kOld] else none, if t = 50 * e then some [clsQ C kOld] else none]
              else [none, none, if t = 50 * e then some [clsQ C kOld] else none, if t = 50 * e then some [clsQ C kOld] else none]).filterMap id ++
              (if t = 0 then [[clsL C kOld, clsDetC C kOld, clsH C (otherSide kOld)]] else []) =
              (if t = 0 then [[clsL C kOld, clsDetC C kOld, clsH C (otherSide kOld)]]
               else if t = 50 * e then [[clsQ C kOld], [clsQ C kOld]] else []) := by
            by_cases hp0 : D.p = 0 <;> by_cases ht0 : t = 0
            · subst ht0; simp [hp0, show e ≠ 0 by omega]
            · by_cases ht50 : t = 50 * e
              · subst ht50; simp [hp0, ht0]
              · simp [hp0, ht0, ht50]
            · subst ht0; simp [hp0, show e ≠ 0 by omega]
            · by_cases ht50 : t = 50 * e
              · subst ht50; simp [hp0, ht0]
              · simp [hp0, ht0, ht50]
          dsimp only [kOld] at h50 ⊢
          by_cases hdet : completed (stDet C (otherSide (2 * r + if (x.pair r).sender = true then 1 else 0)))
              (firstPairDetBFeed C o D.p (otherSide (2 * r + if (x.pair r).sender = true then 1 else 0)) (y.pair r).cmd.offset n v0 t).2 =
              some [clsH C (2 * r + if (x.pair r).sender = true then 1 else 0)]
          · simp only [hdet, ↓reduceIte, List.cons_append, List.nil_append, h50]
          · simp only [hdet, ↓reduceIte, List.nil_append, h50]
        · -- `k = kNew`: FirstFrame sender (`firstPairSendTape`)
          have hside : decide (k % 2 = 1) = !(x.pair r).sender := by rw [hEq]; exact hsideNew
          have hprevP : relPOfState x k = some 2 := by
            dsimp only [relPOfState]; rw [show k / 2 = r from rfl, hside]
            exact curRelP_nonsender_none _ _
          have hcurQ : D.curRelQ k = true := by
            dsimp only [D, mkCircuitFrameData, relQOfState]
            rw [show k / 2 = r from rfl, hside, hys]; simp
          have hprevQ : relQOfState x k = false := by
            dsimp only [relQOfState]; rw [show k / 2 = r from rfl, hside]
            cases (x.pair r).sender <;> rfl
          have hsil := silentPairDet_local hC o D.hp hkOld
          have hdetNone : completed (stDet C (otherSide k)) (v (stDet C (otherSide k))) ≠ some [clsH C k] := by
            dsimp only [v]; rw [hEq, otherSide_invol, hfs.2.2.1, hsil.2.1 t ht]
            split
            · intro h; have := Option.some.inj h; simp [delGate0Route, gateIn0Route] at this
            · simp
          have hcurPEq : (match D.curRelP k with
              | none => if t = 600 * e then some [clsP C k] else none
              | some ⟨0, _⟩ => if t = 700 * e then some [clsP C k] else none
              | some ⟨1, _⟩ => if t = 800 * e then some [clsP C k] else none
              | some ⟨2, _⟩ => none) =
              if t = (900 - 100 * (y.pair r).cmd.offset) * e then some [clsP C k] else none := by
            dsimp only [D, mkCircuitFrameData, relPOfState]
            rw [show k / 2 = r from rfl, hside, ← hys]
            exact curRelP_sender_emit e (y.pair r).cmd t
          have hq600 : 600 * e ≤ (900 - 100 * (y.pair r).cmd.offset) * e := by
            cases (y.pair r).cmd <;> simp [Command.offset] <;> omega
          have hDpP : D.prevRelP = some (relPOfState x) := rfl
          have hDpQ : D.prevRelQ = some (relQOfState x) := rfl
          have heE : netE C = e := rfl
          unfold stepTape stMain; rw [if_pos hk]; dsimp only; rw [show k / 2 = r from rfl, hrc]; dsimp only; rw [if_neg (by rw [hEq]; exact hneKO)]
          rw [if_neg hdetNone, hcurPEq, hcurQ, hDpP, hDpQ]; dsimp only
          rw [hprevP, hprevQ]
          unfold firstPairSendTape
          simp only [heE, true_and, Bool.false_eq_true, false_and, ↓reduceIte, hEq]
          dsimp only [kNew, kOld]
          by_cases hp0 : D.p = 0 <;> by_cases ht0 : t = 0
          · subst ht0; simp [hp0, show e ≠ 0 by omega, show ¬ (0 = (900 - 100 * (y.pair r).cmd.offset) * e) by omega]
          · by_cases ht50 : t = 50 * e
            · subst ht50; simp [hp0, ht0, show ¬ (50 * e = (900 - 100 * (y.pair r).cmd.offset) * e) by omega]
            · by_cases htq : t = (900 - 100 * (y.pair r).cmd.offset) * e
              · subst htq; simp [hp0, ht0, ht50]
              · simp [hp0, ht0, ht50, htq]
          · subst ht0; simp [hp0, show e ≠ 0 by omega, show ¬ (0 = (900 - 100 * (y.pair r).cmd.offset) * e) by omega]
          · by_cases ht50 : t = 50 * e
            · subst ht50; simp [hp0, ht0, show ¬ (50 * e = (900 - 100 * (y.pair r).cmd.offset) * e) by omega]
            · by_cases htq : t = (900 - 100 * (y.pair r).cmd.offset) * e
              · subst htq; simp [hp0, ht0, ht50]
              · simp [hp0, ht0, ht50, htq]
      | mid b dPrev w done rem =>
        have hyEq := hyMid r b dPrev w done rem hrc
        have hfs := hPairMidFeeds r hr b dPrev w done rem hrc
        rcases hkEq with hEq | hEq
        · -- `k = kOld`: LaterFrame sender (`laterPairSendTape`)
          have hside : decide (k % 2 = 1) = (x.pair r).sender := by rw [hEq]; exact hsideOld
          have hprevP : relPOfState x k ≠ some 2 := by
            dsimp only [relPOfState]; rw [show k / 2 = r from rfl, hside]
            exact prevRelP_sender_ne_two _ _
          have hcurQ : D.curRelQ k = true := by
            dsimp only [D, mkCircuitFrameData, relQOfState]
            rw [show k / 2 = r from rfl, hside, hyEq]; simp
          have hprevQ : relQOfState x k = true := by
            dsimp only [relQOfState]; rw [show k / 2 = r from rfl, hside]; simp
          have hsil := silentPairDet_local hC o D.hp hkNew
          have hdetNone : completed (stDet C (otherSide k)) (v (stDet C (otherSide k))) ≠ some [clsH C k] := by
            dsimp only [v]; rw [hEq, hfs.2.2.2, hsil.2.1 t ht]
            split
            · intro h; have := Option.some.inj h; simp [delGate0Route, gateIn0Route] at this
            · simp
          have hcurPEq : (match D.curRelP k with
              | none => if t = 600 * e then some [clsP C k] else none
              | some ⟨0, _⟩ => if t = 700 * e then some [clsP C k] else none
              | some ⟨1, _⟩ => if t = 800 * e then some [clsP C k] else none
              | some ⟨2, _⟩ => none) =
              if t = (900 - 100 * (y.pair r).cmd.offset) * e then some [clsP C k] else none := by
            dsimp only [D, mkCircuitFrameData, relPOfState]
            rw [show k / 2 = r from rfl, hside, hyEq]
            exact curRelP_sender_emit e (x.pair r).cmd t
          have hq600 : 600 * e ≤ (900 - 100 * (y.pair r).cmd.offset) * e := by
            cases (y.pair r).cmd <;> simp [Command.offset] <;> omega
          have hDpP : D.prevRelP = some (relPOfState x) := rfl
          have hDpQ : D.prevRelQ = some (relQOfState x) := rfl
          have heE : netE C = e := rfl
          have hprevPF : (relPOfState x kOld = some 2) ↔ False := iff_false_intro (by rwa [← hEq])
          unfold stepTape stMain; rw [if_pos hk]; dsimp only; rw [show k / 2 = r from rfl, hrc]; dsimp only; rw [if_pos hEq]
          rw [if_neg hdetNone, hcurPEq, hcurQ, hDpP, hDpQ]; dsimp only
          rw [hprevQ, hEq]
          unfold laterPairSendTape
          simp only [heE, hprevPF, true_and, Bool.true_eq_false, false_and, ↓reduceIte]
          dsimp only [kOld]
          by_cases hp0 : D.p = 0 <;> by_cases ht0 : t = 0
          · subst ht0; simp [hp0, show e ≠ 0 by omega, show ¬ (0 = (900 - 100 * (y.pair r).cmd.offset) * e) by omega]
          · by_cases ht50 : t = 50 * e
            · subst ht50; simp [hp0, ht0, show ¬ (50 * e = (900 - 100 * (y.pair r).cmd.offset) * e) by omega]
            · by_cases htq : t = (900 - 100 * (y.pair r).cmd.offset) * e
              · subst htq; simp [hp0, ht0, ht50]
              · simp [hp0, ht0, ht50, htq]
          · subst ht0; simp [hp0, show e ≠ 0 by omega, show ¬ (0 = (900 - 100 * (y.pair r).cmd.offset) * e) by omega]
          · by_cases ht50 : t = 50 * e
            · subst ht50; simp [hp0, ht0, show ¬ (50 * e = (900 - 100 * (y.pair r).cmd.offset) * e) by omega]
            · by_cases htq : t = (900 - 100 * (y.pair r).cmd.offset) * e
              · subst htq; simp [hp0, ht0, ht50]
              · simp [hp0, ht0, ht50, htq]
        · -- `k = kNew`: LaterFrame receiver (`laterPairRecvTape`)
          have hside : decide (k % 2 = 1) = !(x.pair r).sender := by rw [hEq]; exact hsideNew
          have hcurP : D.curRelP k = some 2 := by
            dsimp only [D, mkCircuitFrameData, relPOfState]
            rw [show k / 2 = r from rfl, hside, hyEq]
            exact curRelP_nonsender_none _ _
          have hprevP : relPOfState x k = some 2 := by
            dsimp only [relPOfState]; rw [show k / 2 = r from rfl, hside]
            exact curRelP_nonsender_none _ _
          have hcurQ : D.curRelQ k = false := by
            dsimp only [D, mkCircuitFrameData, relQOfState]
            rw [show k / 2 = r from rfl, hside, hyEq]; cases (x.pair r).sender <;> rfl
          have hprevQ : relQOfState x k = false := by
            dsimp only [relQOfState]; rw [show k / 2 = r from rfl, hside]
            cases (x.pair r).sender <;> rfl
          have hdetV : v (stDet C (otherSide k)) = (laterPairDetBFeed C o D.p (otherSide kNew) (y.pair r).cmd.offset b dPrev t).2 := by
            dsimp only [v]; rw [hEq, otherSide_invol, hfs.2.2.1]
          have hDpP : D.prevRelP = some (relPOfState x) := rfl
          have hDpQ : D.prevRelQ = some (relQOfState x) := rfl
          have heE : netE C = e := rfl
          unfold stepTape stMain; rw [if_pos hk]; dsimp only; rw [show k / 2 = r from rfl, hrc]; dsimp only; rw [if_neg (by rw [hEq]; exact hneKO)]
          rw [hcurP, hcurQ, hDpP, hDpQ]; dsimp only
          rw [hprevP, hprevQ, hdetV, hEq]
          unfold laterPairRecvTape
          simp only [heE, true_and, Bool.false_eq_true, false_and, ↓reduceIte]
          have h50 : (if D.p = 0 then [none, if t = 50 * e then some [clsP C kNew] else none,
                if t = 50 * e then some [clsQ C kNew] else none, none]
              else [if t = 50 * e then some [clsP C kNew] else none, none, none,
                if t = 50 * e then some [clsQ C kNew] else none]).filterMap id ++
              (if t = 0 then [[clsL C kNew, clsDetC C kNew, clsH C (otherSide kNew)]] else []) =
              (if t = 0 then [[clsL C kNew, clsDetC C kNew, clsH C (otherSide kNew)]]
               else if t = 50 * e then [[clsP C kNew], [clsQ C kNew]] else []) := by
            by_cases hp0 : D.p = 0 <;> by_cases ht0 : t = 0
            · subst ht0; simp [hp0, show e ≠ 0 by omega]
            · by_cases ht50 : t = 50 * e
              · subst ht50; simp [hp0, ht0]
              · simp [hp0, ht0, ht50]
            · subst ht0; simp [hp0, show e ≠ 0 by omega]
            · by_cases ht50 : t = 50 * e
              · subst ht50; simp [hp0, ht0]
              · simp [hp0, ht0, ht50]
          dsimp only [kNew, kOld] at h50 ⊢
          by_cases hdet : completed (stDet C (otherSide (otherSide (2 * r + if (x.pair r).sender = true then 1 else 0))))
              (laterPairDetBFeed C o D.p (otherSide (otherSide (2 * r + if (x.pair r).sender = true then 1 else 0))) (y.pair r).cmd.offset b dPrev t).2 =
              some [clsH C (otherSide (2 * r + if (x.pair r).sender = true then 1 else 0))]
          · simp only [hdet, ↓reduceIte, List.cons_append, List.nil_append, h50]
          · simp only [hdet, ↓reduceIte, List.nil_append, h50]
    · by_cases h2 : s < 4 * C.nRegs
      · -- Detector station `s = stDet C k`
        set k := s - 2 * C.nRegs
        have hk : k < 2 * C.nRegs := by omega
        have hsEq : s = stDet C k := by unfold stDet; omega
        rw [hsEq]
        have hws := waitingAt_arrivalsFrom_sorted C (stDet C k) (D.p * 900 * e + t) v
          [stMain C k] (by simp) (fun q hq => by simp only [List.mem_singleton] at hq; subst hq; simp [stMain, numStations]; omega)
          (by
            intro q hq hqns j hc
            by_cases hq1 : q < 2 * C.nRegs
            · have hne : q ≠ k := fun h => hqns (by simp [stMain, h])
              change completed (stMain C q) (v (stMain C q)) = some j at hc
              rcases hvMain q hq1 with hnone | hsome
              · rw [hnone] at hc; simp at hc
              · rw [hsome] at hc; cases hc; rw [belongs_clsDetC C hq1]; simp [stDet, hne]
            · by_cases hq2 : q < 4 * C.nRegs
              · set k' := q - 2 * C.nRegs
                have hk' : k' < 2 * C.nRegs := by omega
                have hqEq : q = stDet C k' := by unfold stDet; omega
                rw [hqEq] at hc
                rcases (hvDet k' hk').1 with hnone | hH | ⟨_, hDG⟩
                · rw [hnone] at hc; simp at hc
                · rw [hH] at hc; cases hc; have := otherSide_lt hk'; rw [belongs_clsH C (otherSide_lt hk')]; simp [stMain, stDet]; omega
                · rw [hDG] at hc; cases hc; rw [belongs_delGate0 D.hp (det_mem_lt_gates hC hk')]
                  simp [stDelGate0, stDet]; omega
              · rw [hvAux q (by omega) hq] at hc
                exact auxFeed_not_belongs_det hC hPr D o (by omega) hq hk hc)
        rw [hws]
        change stepTape C o x y rcs D (stDet C k) t = _ ++ extAt N (stDet C k) (D.p * 900 * e + t)
        rw [extAt_det_frame C D.hp hk ht]
        set r := k / 2
        have hr : r < P.nRegs := by change k < 2 * P.nRegs at hk; omega
        set kOld := 2 * r + if (x.pair r).sender then 1 else 0
        set kNew := otherSide kOld
        have hkOld : kOld < 2 * C.nRegs := by
          change kOld < 2 * P.nRegs; dsimp only [kOld]; cases (x.pair r).sender <;> simp <;> omega
        have hkNew : kNew < 2 * C.nRegs := otherSide_lt hkOld
        have hkEq : k = kOld ∨ k = kNew := by
          dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp <;> omega
        have hneKO : kNew ≠ kOld := by
          dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp
        have hfitR := hFit r hr
        have hm := hf.2.2.2.1 r hr
        unfold stepTape stDet
        rw [if_neg (by omega), if_pos (by omega), show 2 * C.nRegs + k - 2 * C.nRegs = k by omega]
        dsimp only
        rw [List.filterMap_cons, List.filterMap_nil, show k / 2 = r from rfl]
        cases hrc : rcs r with
        | start n v0 =>
          dsimp only
          rw [hrc] at hm hfitR; dsimp only [RegCut.Matches] at hm
          have hloc := pair_first_local hC o D.hp hkOld (cmd_offset_bounds (x.pair r).cmd) (cmd_offset_bounds (y.pair r).cmd)
            hfitR hm.2.2.1 hm.2.2.2.1
          have hsil := silentPairDet_local hC o D.hp hkOld
          have hfs := hPairStartFeeds r hr n v0 hrc
          rcases hkEq with hEq | hEq
          · rw [if_pos hEq, hEq, hsil.2.2 t ht]
            dsimp only [v]; rw [hfs.1, hloc.2.2.2.2.2.1 t ht]; simp
          · rw [if_neg (by rw [hEq]; exact hneKO), hEq]
            have htp := hloc.2.2.2.2.2.2.2.2.2 t ht
            rw [htp]; apply congrArg (· ++ _)
            dsimp only [v]; rw [hfs.2.1]
            rcases hloc.2.2.2.2.2.2.1 t ht with hnone | hsome
            · rw [hnone]; simp
            · rw [hsome, if_pos rfl, filter_some_true _ _ (by rw [belongs_clsDetC C hkNew]; simp [stDet])]
        | mid b dPrev w done rem =>
          dsimp only
          rw [hrc] at hm; dsimp only [RegCut.Matches] at hm
          have hloc := pair_later_local (b := b) hC o D.hp hkNew (cmd_offset_bounds (y.pair r).cmd) hm.2.2.1 (by rw [otherSide_invol]; exact hm.2.2.2.2.1) hm.2.2.2.2.2.1
          have hsil := silentPairDet_local hC o D.hp hkNew
          have hfs := hPairMidFeeds r hr b dPrev w done rem hrc
          rcases hkEq with hEq | hEq
          · rw [if_pos hEq, hEq]
            have htp := hloc.2.2.2.2.2.2.2.2.2 t ht
            rw [otherSide_invol] at htp
            rw [htp]; apply congrArg (· ++ _)
            dsimp only [v]; rw [hfs.1]
            have hsig := hloc.2.2.2.2.2.2.1 t ht
            rw [otherSide_invol] at hsig
            rcases hsig with hnone | hsome
            · rw [hnone]; simp
            · rw [hsome, if_pos rfl, filter_some_true _ _ (by rw [belongs_clsDetC C hkOld]; simp [stDet])]
          · rw [if_neg (by rw [hEq]; exact hneKO), hEq, hsil.2.2 t ht]
            dsimp only [v]; rw [hfs.2.1, hloc.2.2.2.2.2.1 t ht]; simp
      · -- Auxiliary station `s ≥ 4 * C.nRegs`
        have htape : stepTape C o x y rcs D s t = auxTape C D s t := by
          unfold stepTape; rw [if_neg (by omega), if_neg (by omega)]
        rw [htape]
        exact auxFeed_routing_closed hC hPr D o v (by omega) hs ht hvAux
          (fun k hk j hc => by
            rcases hvMain k hk with hnone | hsome
            · rw [hnone] at hc; simp at hc
            · rw [hsome] at hc; cases hc; rw [belongs_clsDetC C hk]; simp [stDet]; omega)
          (fun k hk => by
            have hd := hvDet k hk
            by_cases hteq : t = e + (if D.ri (k / 2) (decide (k % 2 = 1)) then 21 else 11)
            · rw [if_pos hteq, hd.2 hteq]
            · rw [if_neg hteq]
              rcases hd.1 with hnone | hH | ⟨heq', _⟩
              · rw [hnone]; rfl
              · rw [hH]; exact filter_some_false _ _ (by have := otherSide_lt hk; rw [belongs_clsH C (otherSide_lt hk)]; simp [stMain]; omega)
              · exact absurd heq' hteq)
  -- Close Frame `f` with `FrameClosure.close_frame`.
  have hcl := close_frame o z (900 * e) (stepTape C o x y rcs D) hroute (900 * e) le_rfl
  have hzNext : (Challenge.step N o)^[(f + 1) * (900 * e)] Challenge.empty =
      (Challenge.step N o)^[900 * e] z := by
    dsimp only [z]
    rw [show (f + 1) * (900 * e) = 900 * e + f * (900 * e) by ring, Function.iterate_add_apply]
  -- Extract per-register next `RegCut`s cleanly via Classical.choose.
  have hRegNext : ∀ r < P.nRegs, ∃ rc' : RegCut,
      rc'.Matches C r (y.pair r) ((Challenge.step N o)^[900 * e] z) ∧
      (match rcs r with
       | .start n _ =>
         let m := n + 2 - (x.pair r).cmd.offset
         let kOld := 2 * r + if (x.pair r).sender then 1 else 0
         if m = 1 then rc' = .start 1 [⟨stMain C kOld, [clsH C kOld], 1⟩]
         else ∃ b' dPrev' wf, rc' = .mid b' dPrev' wf 1 (m - 1)
       | .mid _ _ _ done rem =>
         let kNew := otherSide (2 * r + if (x.pair r).sender then 1 else 0)
         if rem = 1 then rc' = .start (done + 1) [⟨stMain C kNew, [clsH C kNew], 1⟩]
         else ∃ b' dPrev' wf, rc' = .mid b' dPrev' wf (done + 1) (rem - 1)) := by
    intro r hr
    set kOld := 2 * r + if (x.pair r).sender then 1 else 0
    set kNew := otherSide kOld
    have hkOld : kOld < 2 * C.nRegs := by
      change kOld < 2 * P.nRegs; dsimp only [kOld]; cases (x.pair r).sender <;> simp <;> omega
    have hkNew : kNew < 2 * C.nRegs := otherSide_lt hkOld
    have hstMOld : stMain C kOld ∈ N.stations := by
      rw [compileNetwork_stations C, List.mem_range]; simp [stMain, numStations]; omega
    have hstMNew : stMain C kNew ∈ N.stations := by
      rw [compileNetwork_stations C, List.mem_range]; simp [stMain, numStations]; omega
    have hstDOld : stDet C kOld ∈ N.stations := by
      rw [compileNetwork_stations C, List.mem_range]; simp [stDet, numStations]; omega
    have hstDNew : stDet C kNew ∈ N.stations := by
      rw [compileNetwork_stations C, List.mem_range]; simp [stDet, numStations]; omega
    have hfitR := hFit r hr
    have hm := hf.2.2.2.1 r hr
    cases hrc : rcs r with
    | start n v0 =>
      rw [hrc] at hm hfitR; dsimp only [RegCut.Matches] at hm
      have hys := hyStartSender r n v0 hrc
      have hloc := pair_first_local hC o D.hp hkOld (cmd_offset_bounds (x.pair r).cmd) (cmd_offset_bounds (y.pair r).cmd)
        hfitR hm.2.2.1 hm.2.2.2.1
      have hsil := silentPairDet_local hC o D.hp hkOld
      have hfs := hPairStartFeeds r hr n v0 hrc
      obtain ⟨hSendEnd, ⟨wf, hRecvEnd, hwfD, hwfH, hwfL⟩, hDetBEnd, hSum, hdP_le, _⟩ := hloc
      have hkYOld : 2 * r + (if (y.pair r).sender then 1 else 0) = kNew := by
        rw [hys]; dsimp only [kNew, kOld, otherSide]; cases (x.pair r).sender <;> simp
      have hkYNew : otherSide (2 * r + if (y.pair r).sender then 1 else 0) = kOld := by
        rw [hkYOld, otherSide_invol]
      set m := n + 2 - (x.pair r).cmd.offset
      by_cases hm1 : m = 1
      · refine ⟨.start 1 [⟨stMain C kOld, [clsH C kOld], 1⟩], ?_, by dsimp only; rw [if_pos hm1]⟩
        have hpm := cmd_offset_bounds (x.pair r).cmd
        have hqm := cmd_offset_bounds (y.pair r).cmd
        have hnLt : n < 99 := by omega
        have hdP0 : finalPExtra o (y.pair r).cmd.offset n = 0 := finalPExtra_zero_of_lt o hqm hnLt
        have hdelEq : min (n + 1) (400 - 100 * (y.pair r).cmd.offset + finalPExtra o (y.pair r).cmd.offset n) = n + 1 := by
          rw [hdP0]; omega
        have hwfH0 : wf.count [clsH C kOld] = 0 := by rw [hwfH, hdelEq]; omega
        have hwfRep : wf = List.replicate 1 [clsL C kOld, clsDetC C kOld, clsH C kNew] := by
          have := dataJobs_eq_replicate hwfD hwfH0; rwa [hwfL] at this
        have hb'0 : n - (399 - 100 * (y.pair r).cmd.offset) - finalPExtra o (y.pair r).cmd.offset n = 0 := by
          rw [hdP0]; omega
        dsimp only [RegCut.Matches]; rw [hkYOld, otherSide_invol]
        refine ⟨?_, ?_, by simp [advance], by simp [completed], by simp, ?_, ?_⟩
        · rw [← hcl _ hstDNew, hfs.2.2.2]; exact hDetBEnd
        · rw [← hcl _ hstDOld, hfs.2.2.1]; exact hsil.1
        · rw [← hcl _ hstMNew, hfs.2.1, hSendEnd, hb'0, hdP0]
          simp only [List.replicate_zero, Nat.zero_mul, Nat.add_zero]
          have hrem : (500 - 100 * (y.pair r).cmd.offset) * e + 1 = (5 - (y.pair r).cmd.offset) * (100 * e) + 1 := by
            rcases (show (y.pair r).cmd.offset = 1 ∨ (y.pair r).cmd.offset = 2 ∨ (y.pair r).cmd.offset = 3 by omega) with hq | hq | hq <;>
              rw [hq] <;> omega
          rw [hrem]
        · rw [← hcl _ hstMOld, hfs.1, hRecvEnd, hwfRep]
      · refine ⟨.mid (n - (399 - 100 * (y.pair r).cmd.offset) - finalPExtra o (y.pair r).cmd.offset n)
            (finalPExtra o (y.pair r).cmd.offset n) wf 1 (m - 1), ?_,
            by dsimp only; rw [if_neg hm1]; exact ⟨_, _, _, rfl⟩⟩
        have hpm := cmd_offset_bounds (x.pair r).cmd
        have hqm := cmd_offset_bounds (y.pair r).cmd
        have hwfHPos : 1 ≤ wf.count [clsH C kOld] := by rw [hwfH]; omega
        have hRemEq : (n - (399 - 100 * (y.pair r).cmd.offset) - finalPExtra o (y.pair r).cmd.offset n) +
            wf.count [clsH C kOld] = m - 1 := by rw [hwfH]; omega
        dsimp only [RegCut.Matches]; rw [hkYOld, otherSide_invol]
        refine ⟨?_, ?_, hdP_le, by omega, hwfD, hwfHPos, hRemEq, hwfL, ?_, ?_⟩
        · rw [← hcl _ hstDNew, hfs.2.2.2]; exact hDetBEnd
        · rw [← hcl _ hstDOld, hfs.2.2.1]; exact hsil.1
        · rw [← hcl _ hstMNew, hfs.2.1, hSendEnd]
        · rw [← hcl _ hstMOld, hfs.1, hRecvEnd]
    | mid b dPrev w done rem =>
      rw [hrc] at hm; dsimp only [RegCut.Matches] at hm
      have hyEq := hyMid r b dPrev w done rem hrc
      have hloc := pair_later_local (b := b) hC o D.hp hkNew (cmd_offset_bounds (y.pair r).cmd) hm.2.2.1 (by rw [otherSide_invol]; exact hm.2.2.2.2.1) hm.2.2.2.2.2.1
      have hsil := silentPairDet_local hC o D.hp hkNew
      have hfs := hPairMidFeeds r hr b dPrev w done rem hrc
      obtain ⟨hSendEnd, ⟨wf, hRecvEnd, hwfD, hwfH, hwfL⟩, hDetBEnd, hSum, hk_le, _⟩ := hloc
      dsimp only [kNew] at hSendEnd hwfD hwfL hDetBEnd
      rw [otherSide_invol] at hSendEnd hwfD hwfL hDetBEnd
      have hkYOld : 2 * r + (if (y.pair r).sender then 1 else 0) = kOld := by rw [hyEq]
      have hwHPos' : 1 ≤ w.count [clsH C kNew] := hm.2.2.2.2.2.1
      have hRemIn : b + w.count [clsH C kNew] = rem := hm.2.2.2.2.2.2.1
      have hDoneIn : w.count [clsL C kNew, clsDetC C kNew, clsH C kOld] = done := hm.2.2.2.2.2.2.2.1
      have hwfL0 : wf.count [clsL C kNew, clsDetC C kNew, clsH C kOld] =
          w.count [clsL C kNew, clsDetC C kNew, clsH C kOld] + 1 := hwfL
      by_cases hrem1 : rem = 1
      · refine ⟨.start (done + 1) [⟨stMain C kNew, [clsH C kNew], 1⟩], ?_, by dsimp only; rw [if_pos hrem1]⟩
        have hqm := cmd_offset_bounds (y.pair r).cmd
        have hb0 : b = 0 := by omega
        have hwH1 : w.count [clsH C kNew] = 1 := by omega
        have hk0 : laterPExtra o dPrev b = 0 := by rw [hb0]; exact laterPExtra_zero_of_zero o hm.2.2.1
        have hdel1 : min (b + 1) (200 - dPrev + laterPExtra o dPrev b) = 1 := by rw [hk0, hb0]; omega
        have hwfH0 : wf.count [clsH C kNew] = 0 := by rw [hwfH, hwH1, hdel1]
        have hwfL' : wf.count [clsL C kNew, clsDetC C kNew, clsH C kOld] = done + 1 := by
          rw [hwfL0, hDoneIn]
        have hwfRep : wf = List.replicate (done + 1) [clsL C kNew, clsDetC C kNew, clsH C kOld] := by
          have := dataJobs_eq_replicate hwfD hwfH0; rwa [hwfL'] at this
        have hb'0 : b - (199 - dPrev) - laterPExtra o dPrev b = 0 := by rw [hk0, hb0]; omega
        dsimp only [RegCut.Matches]; rw [hkYOld]
        refine ⟨?_, ?_, by simp [advance], by simp [completed], by simp, ?_, ?_⟩
        · rw [← hcl _ hstDOld, hfs.2.2.1]; exact hDetBEnd
        · rw [← hcl _ hstDNew, hfs.2.2.2]; exact hsil.1
        · rw [← hcl _ hstMOld, hfs.1, hSendEnd, hb'0, hk0]
          simp only [List.replicate_zero, Nat.zero_mul, Nat.add_zero]
          have hrem : (500 - 100 * (y.pair r).cmd.offset) * e + 1 = (5 - (y.pair r).cmd.offset) * (100 * e) + 1 := by
            rcases (show (y.pair r).cmd.offset = 1 ∨ (y.pair r).cmd.offset = 2 ∨ (y.pair r).cmd.offset = 3 by omega) with hq | hq | hq <;>
              rw [hq] <;> omega
          rw [hrem]
        · rw [← hcl _ hstMNew, hfs.2.1, hRecvEnd, hwfRep]
      · refine ⟨.mid (b - (199 - dPrev) - laterPExtra o dPrev b) (laterPExtra o dPrev b) wf (done + 1) (rem - 1),
            ?_, by dsimp only; rw [if_neg hrem1]; exact ⟨_, _, _, rfl⟩⟩
        have hdelGe : b = 0 ∧ min (b + 1) (200 - dPrev + laterPExtra o dPrev b) = 1 ∨
            2 ≤ min (b + 1) (200 - dPrev + laterPExtra o dPrev b) := by
          by_cases hb0 : b = 0
          · left; refine ⟨hb0, ?_⟩; rw [hb0]; omega
          · right; omega
        have hwfHPos : 1 ≤ wf.count [clsH C kNew] := by
          rw [hwfH]
          rcases hdelGe with ⟨hb0, hdel1⟩ | hdel2
          · rw [hdel1]; omega
          · omega
        have hRemEq : (b - (199 - dPrev) - laterPExtra o dPrev b) + wf.count [clsH C kNew] = rem - 1 := by
          rw [hwfH]; omega
        have hwfL' : wf.count [clsL C kNew, clsDetC C kNew, clsH C kOld] = done + 1 := by
          rw [hwfL0, hDoneIn]
        dsimp only [RegCut.Matches]; rw [hkYOld]
        refine ⟨?_, ?_, hk_le, by omega, hwfD, hwfHPos, hRemEq, hwfL', ?_, ?_⟩
        · rw [← hcl _ hstDOld, hfs.2.2.1]; exact hDetBEnd
        · rw [← hcl _ hstDNew, hfs.2.2.2]; exact hsil.1
        · rw [← hcl _ hstMOld, hfs.1, hSendEnd]
        · rw [← hcl _ hstMNew, hfs.2.1, hRecvEnd]
  let rcs' : ℕ → RegCut := fun r =>
    if hr : r < P.nRegs then Classical.choose (hRegNext r hr) else RegCut.start 0 []
  refine ⟨rcs', ?_, ?_⟩
  · rw [hzNext]
    refine ⟨?_, stateWF_step hP hf.2.1 rep, ?_, ?_, ?_⟩
    · dsimp only [y, QueueController.step]
      rw [hf.1]; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases P.prog x.pc with
      | halt => simp
      | inc addr next =>
        cases hswA : QueueController.switches x rep addr <;> cases hph : x.phase <;>
          simp [QueueController.runAddressed, hswA, hph, hf.1]
      | dec addr p z =>
        cases hswA : QueueController.switches x rep addr <;> cases hph : x.phase <;>
          simp [QueueController.runAddressed, hswA, hph, hf.1]
    · rw [iterated_phase]
      have hper : N.period = 1800 * e := compileNetwork_period C
      rw [hper, hf.2.2.1, phaseFrom_frame_end e (f % 2) hePos hp]
      have hpar : 1 - f % 2 = (f + 1) % 2 := by omega
      rw [hpar]
    · intro r hr
      dsimp only [rcs']; rw [dif_pos hr]
      exact (Classical.choose_spec (hRegNext r hr)).1
    · intro Dnext hpN hmpN hmiN hprP hprQ s hs1 hs2
      have hstS : s ∈ N.stations := by rw [compileNetwork_stations C, List.mem_range]; exact hs2
      rw [← hcl s hstS, hAuxEq s hs1 hs2]
      exact (auxFeed_terminal_cut hC hPr D Dnext o (by dsimp only [D, mkCircuitFrameData]; omega) hmpN
        (fun i hi => by rw [hmiN]; exact (hDmem i hi).symm)
        (by rw [hprP]; rfl) (by rw [hprQ]; rfl) hs1 hs2).1
  · intro r hr
    dsimp only [rcs']; rw [dif_pos hr]
    exact (Classical.choose_spec (hRegNext r hr)).2

#print axioms frame0_closed
#print axioms frame_step
#print axioms frameCut_qPop_le
#print axioms frameCut_start_qPop_ge

end QueueCircuit
