import CircuitLayer

namespace QueueCircuit

open Challenge QueueLocal QueueController

/-! ### 1. Exact delay-station completion characterizations on `[0, 900*e)` -/

theorem auxFeed_delGate0_prev_none {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {g t : ℕ} (hg : g < C.gates.length) (ht : t < 900 * netE C) :
    completed (stDelGate0 C (1 - D.p) g) (auxFeed C D o (stDelGate0 C (1 - D.p) g) t).2 = none := by
  rw [auxFeed_delGate0_prev hC D o hg t]
  by_cases hmem : g < C.nMem
  · rw [if_pos hmem]
    have hdurPos := (delGate0Dur_bounds hC hg).1
    dsimp only [delGate0Route]
    rw [single_completed _ _ _ _ _ _ _ hdurPos]
    have hsp := (hC.2.2.2.2.2.2.2.2.2.1 g hmem).2
    have hgmLt : C.memOut[g]?.getD 0 < C.gates.length := by
      have hiLen : g < C.memOut.length := by rw [hC.1]; exact hmem
      have hmem' : C.memOut[g]?.getD 0 ∈ C.memOut := by
        rw [List.getElem?_eq_getElem hiLen]; exact List.getElem_mem hiLen
      exact hC.2.2.2.2.2.2.1 _ hmem'
    have hgb := gateBase_lt C hg
    have hgbM := gateBase_lt C hgmLt
    have hsum : (gateBase C (C.memOut[g]?.getD 0) + if D.pv (C.memOut[g]?.getD 0) then 6 else 16) +
        delGate0Dur C g ≥ 900 * netE C := by
      unfold delGate0Dur; rw [hsp]; dsimp only [originDelayDur]
      cases D.pv (C.memOut[g]?.getD 0) <;> simp <;> omega
    rw [if_neg (by omega)]
  · rw [if_neg hmem]; rfl

theorem auxFeed_delGate0_cur_mem_completed {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {g t : ℕ} (hmem : g < C.nMem) :
    completed (stDelGate0 C D.p g) (auxFeed C D o (stDelGate0 C D.p g) t).2 =
      if D.mp = true ∧ t = gateBase C g + (if D.ce g then 0 else 10) then
        some (gateIn0Route C D.p g)
      else none := by
  have hg := (hC.2.2.2.2.2.2.2.2.2.1 g hmem).1
  have hsp := (hC.2.2.2.2.2.2.2.2.2.1 g hmem).2
  have hdurPos := (delGate0Dur_bounds hC hg).1
  have hgmLt : C.memOut[g]?.getD 0 < C.gates.length := by
    have hiLen : g < C.memOut.length := by rw [hC.1]; exact hmem
    have hmem' : C.memOut[g]?.getD 0 ∈ C.memOut := by
      rw [List.getElem?_eq_getElem hiLen]; exact List.getElem_mem hiLen
    exact hC.2.2.2.2.2.2.1 _ hmem'
  have hgb := gateBase_lt C hg
  have hgbM := gateBase_lt C hgmLt
  have hneEmp : (!(gateIn0Route C D.p g).isEmpty) = true := by simp [gateIn0Route]
  rw [auxFeed_delGate0_cur_mem hC D o hmem t]
  by_cases hmp : D.mp = true
  · rw [if_pos hmp]
    dsimp only [delGate0Route]
    rw [single_completed _ _ _ _ _ _ _ hdurPos]
    have hce : D.ce g = D.mi g := by
      have hev := evalGates_at hC D.mp D.mi D.ri hg
      rw [List.getElem?_eq_getElem hg] at hsp
      rw [Option.some.inj hsp] at hev
      have h2 := hev.2
      simp only [CircuitFrameData.ce, CircuitFrameData.ev, h2, Option.getD_some]
      simp [originEff, hmp]
    have hsum : (900 * netE C + t = (gateBase C (C.memOut[g]?.getD 0) +
        if D.mi g then 6 else 16) + delGate0Dur C g) ↔
        t = gateBase C g + (if D.ce g then 0 else 10) := by
      rw [hce]; unfold delGate0Dur; rw [hsp]; dsimp only [originDelayDur]
      cases D.mi g <;> simp <;> omega
    by_cases ht' : t = gateBase C g + (if D.ce g then 0 else 10)
    · rw [if_pos ⟨rfl, hsum.mpr ht', hneEmp⟩, if_pos ⟨hmp, ht'⟩]
    · rw [if_neg (fun h => ht' (hsum.mp h.2.1)), if_neg (fun h => ht' h.2)]
  · rw [if_neg hmp, if_neg (fun h => hmp h.1)]; rfl

theorem auxFeed_delGate0_cur_nonmem_completed {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) {g t : ℕ}
    (hge : C.nMem ≤ g) (hg : g < C.gates.length) :
    completed (stDelGate0 C D.p g) (auxFeed C D o (stDelGate0 C D.p g) t).2 =
      match C.gates[g]? with
      | some (.unary _) =>
        if t = gateBase C g + (if D.ce g then 0 else 10) then some (gateIn0Route C D.p g) else none
      | some (.nor (.gateProbe g0) _) =>
        if t = gateBase C g + (if D.pv g0 then 0 else 10) then some [clsGateIn0 C D.p g] else none
      | _ => none := by
  have hdurPos := (delGate0Dur_bounds hC hg).1
  have hgb := gateBase_lt C hg
  have he := netE_ge C
  have hneEmp : (!(gateIn0Route C D.p g).isEmpty) = true := by simp [gateIn0Route]
  have hev := evalGates_at hC D.mp D.mi D.ri hg
  have hP' := hP g hg
  have hnor := hC.2.2.2.2.2.1 g hg
  rw [auxFeed_delGate0_cur_nonmem hC hP D o hge hg t, List.getElem?_eq_getElem hg]
  cases hsp : C.gates[g] with
  | const1 => rfl
  | unary src =>
    rw [hsp] at hev hP'
    have hce : D.ce g = originEff D.mp D.mi D.ri D.ev.1 D.ev.2 src := by
      simp [CircuitFrameData.ce, CircuitFrameData.ev, hev.2]
    have hsp' : C.gates[g]? = some (.unary src) := by rw [List.getElem?_eq_getElem hg, hsp]
    cases src with
    | mem i => omega
    | report r side =>
      dsimp only [delGate0Route]
      rw [single_completed _ _ _ _ _ _ _ hdurPos]
      have hceR : D.ce g = !(D.ri r side) := by rw [hce]; simp [originEff]
      have hsum : (netE C + if D.ri r side then 21 else 11) + delGate0Dur C g =
          gateBase C g + (if D.ce g then 0 else 10) := by
        unfold delGate0Dur; rw [hsp']; dsimp only [originDelayDur]; rw [hceR]
        cases D.ri r side <;> simp <;> unfold gateBase <;> omega
      simp [hneEmp, hsum]
    | gateProbe g0 =>
      have hg0 : g0 < g := hC.2.2.2.2.1 g hg (.gateProbe g0) (by rw [hsp]; simp [gateInputs])
      have hgb0 := gateBase_lt C (Nat.lt_trans hg0 hg)
      dsimp only [delGate0Route]
      rw [single_completed _ _ _ _ _ _ _ hdurPos]
      have hceP : D.ce g = D.pv g0 := by rw [hce]; simp [originEff, CircuitFrameData.pv]
      have hsum : (gateBase C g0 + if D.pv g0 then 6 else 16) + delGate0Dur C g =
          gateBase C g + (if D.ce g then 0 else 10) := by
        unfold delGate0Dur; rw [hsp']; dsimp only [originDelayDur]; rw [hceP]
        cases D.pv g0 <;> simp <;> unfold gateBase <;> omega
      simp [hneEmp, hsum]
    | gateCont g0 =>
      have hg0 : g0 < g := hC.2.2.2.2.1 g hg (.gateCont g0) (by rw [hsp]; simp [gateInputs])
      have hgb0 := gateBase_lt C (Nat.lt_trans hg0 hg)
      dsimp only [delGate0Route]
      rw [single_completed _ _ _ _ _ _ _ hdurPos]
      have hceC : D.ce g = D.ce g0 := by rw [hce]; simp [originEff, CircuitFrameData.ce]
      have hsum : (gateBase C g0 + if D.ce g0 then 15 else 25) + delGate0Dur C g =
          gateBase C g + (if D.ce g then 0 else 10) := by
        unfold delGate0Dur; rw [hsp']; dsimp only [originDelayDur]; rw [hceC]
        cases D.ce g0 <;> simp <;> unfold gateBase <;> omega
      simp [hneEmp, hsum]
  | nor s0 s1 =>
    rw [hsp] at hnor
    obtain ⟨g0, g1, rfl, rfl⟩ := hnor
    have hg0 : g0 < g := hC.2.2.2.2.1 g hg (.gateProbe g0) (by rw [hsp]; simp [gateInputs])
    have hsp' : C.gates[g]? = some (.nor (.gateProbe g0) (.gateProbe g1)) := by
      rw [List.getElem?_eq_getElem hg, hsp]
    have hgi : gateIn0Route C D.p g = [clsGateIn0 C D.p g] := by
      unfold gateIn0Route; rw [hsp']
    dsimp only [delGate0Route]
    rw [single_completed _ _ _ _ _ _ _ hdurPos, hgi]
    have hsum : (gateBase C g0 + if D.pv g0 then 6 else 16) + delGate0Dur C g =
        gateBase C g + (if D.pv g0 then 0 else 10) := by
      unfold delGate0Dur; rw [hsp']; dsimp only [originDelayDur]
      cases D.pv g0 <;> simp <;> unfold gateBase <;> omega
    simp [hsum]

theorem auxFeed_delGate1_completed {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {p' g t : ℕ} (hp' : p' < 2) (hg : g < C.gates.length) :
    completed (stDelGate1 C p' g) (auxFeed C D o (stDelGate1 C p' g) t).2 =
      if p' = D.p then
        match C.gates[g]? with
        | some (.nor _ (.gateProbe g1)) =>
          if t = gateBase C g + (if D.pv g1 then 0 else 10) then some [clsGateIn1 C p' g] else none
        | _ => none
      else none := by
  have hdurPos := (delGate1Dur_bounds hC hg).1
  rw [auxFeed_delGate1 hC D o hp' hg t]
  by_cases hpe : p' = D.p
  · rw [if_pos hpe, if_pos hpe]
    cases hsp : C.gates[g]? with
    | none => rfl
    | some sp => cases sp with
      | const1 => rfl
      | unary _ => rfl
      | nor s0 s1 => cases s1 with
        | gateProbe g1 =>
          have hg1 : g1 < g := by
            rw [List.getElem?_eq_getElem hg] at hsp
            exact hC.2.2.2.2.1 g hg (.gateProbe g1) (by rw [Option.some.inj hsp]; simp [gateInputs])
          rw [single_completed _ _ _ _ _ _ _ hdurPos]
          have hsum : (gateBase C g1 + if D.pv g1 then 6 else 16) + delGate1Dur C g =
              gateBase C g + (if D.pv g1 then 0 else 10) := by
            unfold delGate1Dur; rw [hsp]; dsimp only [originDelayDur]
            cases D.pv g1 <;> simp <;> unfold gateBase <;> omega
          simp [hsum]
        | _ => rfl
  · rw [if_neg hpe, if_neg hpe]; rfl

theorem auxFeed_delRelP_completed {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {p' k j t : ℕ} (hp' : p' < 2) (hk : k < 2 * C.nRegs) (hj : j < 3) :
    completed (stDelRelP C p' k j) (auxFeed C D o (stDelRelP C p' k j) t).2 =
      if p' = D.p ∧ t = (if D.curRelP k = some ⟨j, hj⟩ then 600 * netE C - 6 else 600 * netE C + 4) then
        some [clsRelPIn C p' k j]
      else none := by
  have he := netE_ge C
  have hdurPos := (delRelPDur_bounds hC hk j).1
  have hgb := gateBase_lt C (relPGateOf_lt hC hk j)
  rw [auxFeed_delRelP hC D o hp' hk hj t]
  by_cases hpe : p' = D.p
  · rw [if_pos hpe]
    dsimp only
    rw [single_completed _ _ _ _ _ _ _ hdurPos]
    have hmatch := D.hRelP k hk
    have hpvEq : D.pv (relPGateOf C k j) = (D.curRelP k == some ⟨j, hj⟩) := by
      unfold CircuitFrameData.pv CircuitFrameData.ev relPGateOf
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
      · simpa using hmatch.1
      · simpa using hmatch.2.1
      · simpa using hmatch.2.2
    have hsum : (gateBase C (relPGateOf C k j) + if D.pv (relPGateOf C k j) then 6 else 16) +
        delRelPDur C k j =
        (if D.curRelP k = some ⟨j, hj⟩ then 600 * netE C - 6 else 600 * netE C + 4) := by
      rw [hpvEq]; unfold delRelPDur
      by_cases hsel : D.curRelP k = some ⟨j, hj⟩
      · simp [hsel]; omega
      · simp [hsel]; omega
    simp [hpe, hsum]
  · rw [if_neg hpe, if_neg (fun h => hpe h.1)]; rfl

theorem auxFeed_delRelQ_completed {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {p' k t : ℕ} (hp' : p' < 2) (hk : k < 2 * C.nRegs) :
    completed (stDelRelQ C p' k) (auxFeed C D o (stDelRelQ C p' k) t).2 =
      if p' = D.p ∧ t = (if D.curRelQ k then 50 * netE C - 6 else 50 * netE C + 4) then
        some [clsRelQIn C p' k]
      else none := by
  have he := netE_ge C
  have hdurPos := (delRelQDur_bounds hC hk).1
  have hgqLt : C.relQOut[k]?.getD 0 < C.gates.length := by
    have hkLen : k < C.relQOut.length := by rw [hC.2.2.1]; exact hk
    have hmem : C.relQOut[k]?.getD 0 ∈ C.relQOut := by
      rw [List.getElem?_eq_getElem hkLen]; exact List.getElem_mem hkLen
    exact hC.2.2.2.2.2.2.2.2.1 _ hmem
  have hgb := gateBase_lt C hgqLt
  rw [auxFeed_delRelQ hC D o hp' hk t]
  by_cases hpe : p' = D.p
  · rw [if_pos hpe]
    dsimp only
    rw [single_completed _ _ _ _ _ _ _ hdurPos]
    have hpvEq : D.pv (C.relQOut[k]?.getD 0) = D.curRelQ k := D.hRelQ k hk
    have hsum : (gateBase C (C.relQOut[k]?.getD 0) + if D.pv (C.relQOut[k]?.getD 0) then 6 else 16) +
        delRelQDur C k = (if D.curRelQ k then 50 * netE C - 6 else 50 * netE C + 4) := by
      rw [hpvEq]; unfold delRelQDur
      cases D.curRelQ k <;> simp <;> omega
    simp [hpe, hsum]
  · rw [if_neg hpe, if_neg (fun h => hpe h.1)]; rfl

/-! ### 2. Station range bounds and universal auxiliary producer table -/

private theorem stDet_bounds (C : GateCircuit) {k : ℕ} (hk : k < 2 * C.nRegs) :
    2 * C.nRegs ≤ stDet C k ∧ stDet C k < 4 * C.nRegs ∧ stDet C k < numStations C := by
  unfold stDet numStations; omega

private theorem stRelP_bounds (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    4 * C.nRegs ≤ stRelP C p k ∧ stRelP C p k < 8 * C.nRegs := by
  unfold stRelP; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

private theorem stRelQ_bounds (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    8 * C.nRegs ≤ stRelQ C p k ∧ stRelQ C p k < 12 * C.nRegs := by
  unfold stRelQ; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

private theorem stGate_bounds (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    12 * C.nRegs ≤ stGate C p g ∧ stGate C p g < 12 * C.nRegs + 2 * C.gates.length ∧
    stGate C p g < numStations C := by
  unfold stGate numStations; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

private theorem stDelGate0_bounds (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    12 * C.nRegs + 2 * C.gates.length ≤ stDelGate0 C p g ∧
    stDelGate0 C p g < 12 * C.nRegs + 4 * C.gates.length ∧
    stDelGate0 C p g < numStations C := by
  unfold stDelGate0 numStations; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

private theorem stDelGate1_bounds (C : GateCircuit) {p g : ℕ} (hp : p < 2) (hg : g < C.gates.length) :
    12 * C.nRegs + 4 * C.gates.length ≤ stDelGate1 C p g ∧
    stDelGate1 C p g < 12 * C.nRegs + 6 * C.gates.length ∧
    stDelGate1 C p g < numStations C := by
  unfold stDelGate1 numStations; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

private theorem stDelRelP_bounds (C : GateCircuit) {p k j : ℕ} (hp : p < 2)
    (hk : k < 2 * C.nRegs) (hj : j < 3) :
    12 * C.nRegs + 6 * C.gates.length ≤ stDelRelP C p k j ∧
    stDelRelP C p k j < 24 * C.nRegs + 6 * C.gates.length ∧
    stDelRelP C p k j < numStations C := by
  unfold stDelRelP numStations; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

private theorem stDelRelQ_bounds (C : GateCircuit) {p k : ℕ} (hp : p < 2) (hk : k < 2 * C.nRegs) :
    24 * C.nRegs + 6 * C.gates.length ≤ stDelRelQ C p k ∧ stDelRelQ C p k < numStations C := by
  unfold stDelRelQ numStations; rcases (show p = 0 ∨ p = 1 by omega) with rfl | rfl <;> omega

private theorem ite_some_eq {α : Type} {P : Prop} [Decidable P] {x y : α}
    (h : (if P then some x else none) = some y) : P ∧ y = x := by
  by_cases hP : P
  · rw [if_pos hP] at h; injection h with h'; exact ⟨hP, h'.symm⟩
  · rw [if_neg hP] at h; cases h

/-- Complete producer-target table for ALL auxiliary-to-auxiliary transfers during `[0, 900*e)`. -/
theorem auxFeed_belongs_aux_table {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) {s' s t : ℕ} {j : Job}
    (hs'1 : 4 * C.nRegs ≤ s') (hs'2 : s' < numStations C)
    (hs1 : 4 * C.nRegs ≤ s) (ht : t < 900 * netE C)
    (hc : completed s' (auxFeed C D o s' t).2 = some j)
    (hb : belongs (compileNetwork C) s j = true) :
    (∃ k' jIdx, k' < 2 * C.nRegs ∧ jIdx < 3 ∧ s' = stDelRelP C D.p k' jIdx ∧ s = stRelP C D.p k') ∨
    (∃ k', k' < 2 * C.nRegs ∧ s' = stDelRelQ C D.p k' ∧ s = stRelQ C D.p k') ∨
    (∃ g', g' < C.gates.length ∧ (s' = stDelGate0 C D.p g' ∨ s' = stDelGate1 C D.p g') ∧ s = stGate C D.p g') ∨
    (∃ g' g0, g' < C.gates.length ∧ g0 < C.gates.length ∧ s' = stGate C D.p g0 ∧ s = stDelGate0 C D.p g' ∧
      (C.gates[g']? = some (.unary (.gateProbe g0)) ∨
       (∃ s1, C.gates[g']? = some (.nor (.gateProbe g0) s1)) ∨
       C.gates[g']? = some (.unary (.gateCont g0)))) ∨
    (∃ i g0, i < C.nMem ∧ g0 < C.gates.length ∧ C.memOut[i]? = some g0 ∧
      s' = stGate C D.p g0 ∧ s = stDelGate0 C (1 - D.p) i) ∨
    (∃ g' g1, g' < C.gates.length ∧ g1 < C.gates.length ∧ (∃ s0, C.gates[g']? = some (.nor s0 (.gateProbe g1))) ∧
      s' = stGate C D.p g1 ∧ s = stDelGate1 C D.p g') ∨
    (∃ k' jIdx, k' < 2 * C.nRegs ∧ jIdx < 3 ∧ s' = stGate C D.p (relPGateOf C k' jIdx) ∧
      s = stDelRelP C D.p k' jIdx) ∨
    (∃ k' g0, k' < 2 * C.nRegs ∧ g0 < C.gates.length ∧ C.relQOut[k']? = some g0 ∧
      s' = stGate C D.p g0 ∧ s = stDelRelQ C D.p k') := by
  have he := netE_ge C
  have hp := D.hp
  by_cases h1 : s' < 8 * C.nRegs
  · obtain ⟨p', k', hp', hk', rfl⟩ := eq_stRelP_of_range hs'1 h1
    have hjEq : j = [clsP C k'] := by
      by_cases hpe : p' = D.p
      · subst hpe; rw [auxFeed_relP_cur D o hk' t] at hc
        exact releasePState_completed_eq (by omega) (by omega) (by omega) (by omega) hc
      · have hp1 : p' = 1 - D.p := by omega
        subst hp1; rw [auxFeed_relP_prev D o hk' t] at hc
        cases hpr : D.prevRelP with
        | none => rw [hpr] at hc; simp [completed] at hc
        | some sel =>
          rw [hpr] at hc; dsimp only at hc
          exact releasePState_completed_eq (by omega) (by omega) (by omega) (by omega) hc
    subst hjEq
    have hi := clsP_info C hk'
    simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2,
      stMain, beq_iff_eq] at hb
    omega
  by_cases h2 : s' < 12 * C.nRegs
  · obtain ⟨p', k', hp', hk', rfl⟩ := eq_stRelQ_of_range (by omega) h2
    have hjEq : j = [clsQ C k'] := by
      by_cases hpe : p' = D.p
      · subst hpe; rw [auxFeed_relQ_cur D o hk' t] at hc
        exact gate1State_completed_eq_probe (by omega) hc
      · have hp1 : p' = 1 - D.p := by omega
        subst hp1; rw [auxFeed_relQ_prev D o hk' t] at hc
        cases hpr : D.prevRelQ with
        | none => rw [hpr] at hc; simp [completed] at hc
        | some qv =>
          rw [hpr] at hc; dsimp only at hc
          exact gate1State_completed_eq_probe (by omega) hc
    subst hjEq
    have hi := clsQ_info C hk'
    simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2,
      stMain, beq_iff_eq] at hb
    omega
  by_cases h3 : s' < 12 * C.nRegs + 2 * C.gates.length
  · obtain ⟨p', g0, hp', hg0, rfl⟩ := eq_stGate_of_range (by omega) h3
    by_cases hpe : p' = D.p
    · subst hpe; rw [auxFeed_gate_cur_completed hC hP D o hg0 t] at hc
      by_cases ha : t = gateBase C g0 + (if D.pv g0 then 6 else 16) ∧ (!(followProbe C D.p g0).isEmpty) = true
      · rw [if_pos ha] at hc; injection hc with hj; subst hj
        rw [followProbe_belongs_iff hC hp] at hb
        cases hfc : findGateProbeConsumer C g0 with
        | none => rw [hfc] at hb; exact hb.elim
        | some con =>
          rw [hfc] at hb
          have hspec := findGateProbeConsumer_spec hC hfc
          cases con with
          | gate0 g' =>
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g', g0, hspec.1, hg0, rfl, hb,
              hspec.2.elim Or.inl (fun h => Or.inr (Or.inl h))⟩)))
          | gate1 g' =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨g', g0, hspec.1, hg0, hspec.2, rfl, hb⟩)))))
          | mem i =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨i, g0, hspec.1, hg0, hspec.2, rfl, hb⟩))))
          | relP k' jIdx =>
            obtain ⟨hk', hjIdx, hrel⟩ := hspec
            rw [← hrel]
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨k', jIdx, hk', hjIdx, rfl, hb⟩))))))
          | relQ k' =>
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨k', g0, hspec.1, hg0, hspec.2, rfl, hb⟩))))))
      · rw [if_neg ha] at hc
        obtain ⟨_, hj⟩ := ite_some_eq hc
        subst hj
        rw [gateContTail_belongs_iff hC hp] at hb
        obtain ⟨g', hfc, hst⟩ := hb
        obtain ⟨_, hg', hsp'⟩ := findGateContConsumer_gt hC hfc
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨g', g0, hg', hg0, rfl, hst, Or.inr (Or.inr hsp')⟩)))
    · have hp1 : p' = 1 - D.p := by omega
      subst hp1; rw [auxFeed_gate_prev D o hg0 t] at hc; simp [completed] at hc
  by_cases h4 : s' < 12 * C.nRegs + 4 * C.gates.length
  · obtain ⟨p', g', hp', hg', rfl⟩ := eq_stDelGate0_of_range (by omega) h4
    by_cases hpe : p' = D.p
    · subst hpe
      have hjEq : j = gateIn0Route C D.p g' := by
        by_cases hmem : g' < C.nMem
        · rw [auxFeed_delGate0_cur_mem_completed hC D o hmem] at hc
          exact (ite_some_eq hc).2
        · rw [auxFeed_delGate0_cur_nonmem_completed hC hP D o (by omega) hg'] at hc
          cases hsp : C.gates[g']? with
          | none => rw [hsp] at hc; cases hc
          | some sp =>
            rw [hsp] at hc
            cases sp with
            | const1 => cases hc
            | unary _ => exact (ite_some_eq hc).2
            | nor s0 _ => cases s0 with
              | gateProbe _ =>
                have h := (ite_some_eq hc).2
                rw [h]; unfold gateIn0Route; rw [hsp]
              | _ => cases hc
      subst hjEq
      have hi := clsGateIn0_info C hp hg'
      simp only [gateIn0Route, belongs, List.head?_cons, Option.any_some,
        compileNetwork_station C hi.1, hi.2, beq_iff_eq] at hb
      exact Or.inr (Or.inr (Or.inl ⟨g', hg', Or.inl rfl, hb.symm⟩))
    · have hp1 : p' = 1 - D.p := by omega
      subst hp1; rw [auxFeed_delGate0_prev_none hC D o hg' ht] at hc; cases hc
  by_cases h5 : s' < 12 * C.nRegs + 6 * C.gates.length
  · obtain ⟨p', g', hp', hg', rfl⟩ := eq_stDelGate1_of_range (by omega) h5
    rw [auxFeed_delGate1_completed hC D o hp' hg'] at hc
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl] at hc
      have hjEq : j = [clsGateIn1 C D.p g'] := by
        cases hsp : C.gates[g']? with
        | none => rw [hsp] at hc; cases hc
        | some sp =>
          rw [hsp] at hc
          cases sp with
          | const1 => cases hc
          | unary _ => cases hc
          | nor _ s1 => cases s1 with
            | gateProbe _ => exact (ite_some_eq hc).2
            | _ => cases hc
      subst hjEq
      have hi := clsGateIn1_info C hp hg'
      simp only [belongs, List.head?_cons, Option.any_some,
        compileNetwork_station C hi.1, hi.2, beq_iff_eq] at hb
      exact Or.inr (Or.inr (Or.inl ⟨g', hg', Or.inr rfl, hb.symm⟩))
    · rw [if_neg hpe] at hc; cases hc
  by_cases h6 : s' < 24 * C.nRegs + 6 * C.gates.length
  · obtain ⟨p', k', jIdx, hp', hk', hjLt, rfl⟩ := eq_stDelRelP_of_range (by omega) h6
    rw [auxFeed_delRelP_completed hC D o hp' hk' hjLt] at hc
    obtain ⟨⟨rfl, _⟩, hj⟩ := ite_some_eq hc
    subst hj
    have hi := clsRelPIn_info C hp hk' hjLt
    simp only [belongs, List.head?_cons, Option.any_some,
      compileNetwork_station C hi.1, hi.2, beq_iff_eq] at hb
    exact Or.inl ⟨k', jIdx, hk', hjLt, rfl, hb.symm⟩
  · obtain ⟨p', k', hp', hk', rfl⟩ := eq_stDelRelQ_of_range (by omega) hs'2
    rw [auxFeed_delRelQ_completed hC D o hp' hk'] at hc
    obtain ⟨⟨rfl, _⟩, hj⟩ := ite_some_eq hc
    subst hj
    have hi := clsRelQIn_info C hp hk'
    simp only [belongs, List.head?_cons, Option.any_some,
      compileNetwork_station C hi.1, hi.2, beq_iff_eq] at hb
    exact Or.inr (Or.inl ⟨k', hk', rfl, hb.symm⟩)

/-! ### 3. Full auxiliary routing closure (`auxFeed_routing_closed`) -/

private theorem other_det_not_belongs_aux {C : GateCircuit} (hC : C.WF) {p k s : ℕ}
    (hp : p < 2) (hk : k < 2 * C.nRegs) (hne : s ≠ stDelGate0 C p (C.nMem + k)) :
    belongs (compileNetwork C) s (delGate0Route C p (C.nMem + k)) = false := by
  have hg := (hC.2.2.2.2.2.2.2.2.2.2 k hk).1
  have hi := clsDelGate0_info C hp hg
  simp only [delGate0Route, belongs, List.head?_cons, Option.any_some,
    compileNetwork_station C hi.1, hi.2]
  exact beq_false_of_ne (Ne.symm hne)

private theorem filter_ite_false {α : Type} {P : Prop} [Decidable P] {f : α → Bool} {x : α}
    (hf : f x = false) : (if P then some x else none).filter f = none := by
  by_cases h : P <;> simp [h, Option.filter, hf]

/-- Helper: filter a gate's `auxFeed_gate_cur_completed` output onto a single delay target `s`
when `followProbe C D.p g0 = target` belongs to `s` and `gateContTail C D.p g0` does not. -/
private theorem gate_cur_filter_probe {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) {g0 s t : ℕ} {target : Job}
    (hg0 : g0 < C.gates.length) (hfp : followProbe C D.p g0 = target)
    (hne : target ≠ []) (hbT : belongs (compileNetwork C) s target = true)
    (hbC : belongs (compileNetwork C) s (gateContTail C D.p g0) = false) :
    (completed (stGate C D.p g0) (auxFeed C D o (stGate C D.p g0) t).2).filter
      (belongs (compileNetwork C) s) =
      if t = gateBase C g0 + (if D.pv g0 then 6 else 16) then some target else none := by
  rw [auxFeed_gate_cur_completed hC hP D o hg0 t, hfp]
  have hneB : (!target.isEmpty) = true := by cases target with | nil => exact absurd rfl hne | cons _ _ => rfl
  by_cases ha : t = gateBase C g0 + (if D.pv g0 then 6 else 16)
  · rw [if_pos ⟨ha, hneB⟩, if_pos ha]; simp [Option.filter, hbT]
  · rw [if_neg (fun h => ha h.1), if_neg ha]
    exact filter_ite_false hbC

private theorem noMainDet_aux {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (v : ℕ → List Service) {s t : ℕ}
    (hMain : ∀ k < 2 * C.nRegs, ∀ j,
      completed (stMain C k) (v (stMain C k)) = some j →
      belongs (compileNetwork C) s j = false)
    (hDet : ∀ k < 2 * C.nRegs,
      (completed (stDet C k) (v (stDet C k))).filter (belongs (compileNetwork C) s) =
        if t = netE C + (if D.ri (k / 2) (decide (k % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k))).filter (belongs (compileNetwork C) s)
        else none)
    (s' : ℕ) (hs' : s' < 4 * C.nRegs)
    (hnd : ∀ k < 2 * C.nRegs, s' = stDet C k → s ≠ stDelGate0 C D.p (C.nMem + k))
    (j : Job) (hc : completed s' (v s') = some j) :
    belongs (compileNetwork C) s j = false := by
  by_cases hm : s' < 2 * C.nRegs
  · exact hMain s' hm j hc
  · set k := s' - 2 * C.nRegs
    have hk : k < 2 * C.nRegs := by omega
    have hs'Eq : s' = stDet C k := by unfold stDet; omega
    have hd := hDet k hk
    rw [← hs'Eq, hc] at hd
    cases hb : belongs (compileNetwork C) s j with
    | false => rfl
    | true =>
      simp only [Option.filter, hb] at hd
      by_cases ht' : t = netE C + (if D.ri (k / 2) (decide (k % 2 = 1)) then 21 else 11)
      · rw [if_pos ht'] at hd
        simp only [other_det_not_belongs_aux hC D.hp hk (hnd k hk hs'Eq)] at hd; cases hd
      · rw [if_neg ht'] at hd; cases hd

private theorem auxFeed_routing_relP {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) (v : ℕ → List Service) {p' k t : ℕ}
    (hp' : p' < 2) (hk : k < 2 * C.nRegs) (ht : t < 900 * netE C)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2)
    (hMain : ∀ k' < 2 * C.nRegs, ∀ j,
      completed (stMain C k') (v (stMain C k')) = some j →
      belongs (compileNetwork C) (stRelP C p' k) j = false)
    (hDet : ∀ k' < 2 * C.nRegs,
      (completed (stDet C k') (v (stDet C k'))).filter (belongs (compileNetwork C) (stRelP C p' k)) =
        if t = netE C + (if D.ri (k' / 2) (decide (k' % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k'))).filter (belongs (compileNetwork C) (stRelP C p' k))
        else none) :
    auxTape C D (stRelP C p' k) t =
      waitingAt (compileNetwork C) (stRelP C p' k) (arrivalsFrom (compileNetwork C) (D.p * 900 * netE C + t) v) := by
  have he := netE_ge C
  have hp := D.hp
  have hs1 : 4 * C.nRegs ≤ stRelP C p' k := (stRelP_bounds C hp' hk).1
  have hNoMainDet := noMainDet_aux hC D v hMain hDet
  · have hpk : p' * (2 * C.nRegs) + k < 4 * C.nRegs := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hk
    have htape : auxTape C D (stRelP C p' k) t =
        if p' = D.p then
          releasePTape (600 * netE C) [clsRelPProbe C p' k, clsP C k]
            [clsRelPIn C p' k 0] [clsRelPIn C p' k 1] [clsRelPIn C p' k 2] (D.curRelP k) t
        else [] := by
      unfold auxTape stRelP
      rw [if_pos (by omega), show 4 * C.nRegs + p' * (2 * C.nRegs) + k - 4 * C.nRegs =
        p' * (2 * C.nRegs) + k by omega]
      simp only [hdm.1, hdm.2]
    rw [htape]
    have hOther : ∀ s' < numStations C,
        (∀ jIdx < 3, p' = D.p → s' ≠ stDelRelP C D.p k jIdx) →
        ∀ j, completed s' (v s') = some j → belongs (compileNetwork C) (stRelP C p' k) j = false := by
      intro s' hs' hnot j hc
      by_cases hlt : s' < 4 * C.nRegs
      · exact hNoMainDet s' hlt (fun k' hk' _ => by
          have := (stRelP_bounds C hp' hk).2; have := (stDelGate0_bounds C hp (hC.2.2.2.2.2.2.2.2.2.2 k' hk').1).1; omega) j hc
      · rw [hAux s' (by omega) hs'] at hc
        cases hb : belongs (compileNetwork C) (stRelP C p' k) j with
        | false => rfl
        | true =>
          exfalso
          have hB := stRelP_bounds C hp' hk
          rcases auxFeed_belongs_aux_table hC hP D o (by omega) hs' hs1 ht hc hb with
            ⟨k', jIdx, hk', hjIdx, rfl, hst⟩ | ⟨k', hk', _, hst⟩ | ⟨g', hg', _, hst⟩ |
            ⟨g', _, hg', _, _, hst, _⟩ | ⟨i, _, hi, _, _, _, hst⟩ | ⟨g', _, hg', _, _, _, hst⟩ |
            ⟨k', jIdx, hk', hjIdx, _, hst⟩ | ⟨k', _, hk', _, _, _, hst⟩
          · have hpEq : p' = D.p := by
              unfold stRelP at hst
              rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;>
                rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> simp [h0] at hst <;> omega
            subst hpEq
            have hkEq : k' = k := by unfold stRelP at hst; omega
            subst hkEq; exact hnot jIdx hjIdx rfl rfl
          · have := (stRelQ_bounds C hp hk').1; omega
          · have := (stGate_bounds C hp hg').1; omega
          · have := (stDelGate0_bounds C hp hg').1; omega
          · have := (stDelGate0_bounds C (p := 1 - D.p) (by omega) (hC.2.2.2.2.2.2.2.2.2.1 i hi).1).1; omega
          · have := (stDelGate1_bounds C hp hg').1; omega
          · have := (stDelRelP_bounds C hp hk' hjIdx).1; omega
          · have := (stDelRelQ_bounds C hp hk').1; omega
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl]
      let srcs := [stDelRelP C D.p k 0, stDelRelP C D.p k 1, stDelRelP C D.p k 2]
      rw [waitingAt_arrivalsFrom_sorted C (stRelP C D.p k) (D.p * 900 * netE C + t) v srcs]
      · dsimp only [srcs]
        rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_cons, List.filterMap_nil]
        rw [hAux _ (by unfold stDelRelP; omega) (stDelRelP_bounds C hp hk (by omega)).2.2,
            hAux _ (by unfold stDelRelP; omega) (stDelRelP_bounds C hp hk (by omega)).2.2,
            hAux _ (by unfold stDelRelP; omega) (stDelRelP_bounds C hp hk (by omega)).2.2,
            auxFeed_delRelP_completed hC D o hp hk (by omega),
            auxFeed_delRelP_completed hC D o hp hk (by omega),
            auxFeed_delRelP_completed hC D o hp hk (by omega)]
        have hi0 := clsRelPIn_info C hp hk (by omega : 0 < 3)
        have hi1 := clsRelPIn_info C hp hk (by omega : 1 < 3)
        have hi2 := clsRelPIn_info C hp hk (by omega : 2 < 3)
        have hb0 : belongs (compileNetwork C) (stRelP C D.p k) [clsRelPIn C D.p k 0] = true := by
          simp [belongs, compileNetwork_station C hi0.1, hi0.2]
        have hb1 : belongs (compileNetwork C) (stRelP C D.p k) [clsRelPIn C D.p k 1] = true := by
          simp [belongs, compileNetwork_station C hi1.1, hi1.2]
        have hb2 : belongs (compileNetwork C) (stRelP C D.p k) [clsRelPIn C D.p k 2] = true := by
          simp [belongs, compileNetwork_station C hi2.1, hi2.2]
        have hext : extAt (compileNetwork C) (stRelP C D.p k) (D.p * 900 * netE C + t) =
            if t = 600 * netE C - 1 then [[clsRelPProbe C D.p k, clsP C k]] else [] := by
          rw [extAt_relP C hp hk]
          by_cases h' : t = 600 * netE C - 1
          · rw [if_pos (by omega), if_pos h']
          · rw [if_neg (by omega), if_neg h']
        change _ = _ ++ extAt (compileNetwork C) (stRelP C D.p k) (D.p * 900 * netE C + t)
        rw [hext]
        have hFilt : ∀ (j : ℕ) (hj : j < 3) (idx : Fin 3), (⟨j, hj⟩ : Fin 3) = idx →
            belongs (compileNetwork C) (stRelP C D.p k) [clsRelPIn C D.p k j] = true →
            Option.filter (belongs (compileNetwork C) (stRelP C D.p k))
              (if D.p = D.p ∧ t = (if D.curRelP k = some ⟨j, hj⟩ then 600 * netE C - 6 else 600 * netE C + 4)
               then some [clsRelPIn C D.p k j] else none) =
            if t = (if D.curRelP k = some idx then 600 * netE C - 6 else 600 * netE C + 4)
            then some [clsRelPIn C D.p k j] else none := by
          intro j hj idx hidx hbj
          rw [hidx]
          by_cases h' : t = (if D.curRelP k = some idx then 600 * netE C - 6 else 600 * netE C + 4)
          · rw [if_pos ⟨rfl, h'⟩, if_pos h']; simp [Option.filter, hbj]
          · rw [if_neg (fun h => h' h.2), if_neg h']; rfl
        rw [hFilt 0 (by omega) 0 rfl hb0, hFilt 1 (by omega) 1 rfl hb1, hFilt 2 (by omega) 2 rfl hb2]
        unfold releasePTape
        by_cases c0 : t = (if D.curRelP k = some 0 then 600 * netE C - 6 else 600 * netE C + 4)
        · rw [if_pos c0, if_pos c0]
          by_cases c1 : t = (if D.curRelP k = some 1 then 600 * netE C - 6 else 600 * netE C + 4)
          · rw [if_pos c1, if_pos c1]
            by_cases c2 : t = (if D.curRelP k = some 2 then 600 * netE C - 6 else 600 * netE C + 4)
            · rw [if_pos c2, if_pos c2]; simp
            · rw [if_neg c2, if_neg c2]; simp
          · rw [if_neg c1, if_neg c1]
            by_cases c2 : t = (if D.curRelP k = some 2 then 600 * netE C - 6 else 600 * netE C + 4)
            · rw [if_pos c2, if_pos c2]; simp
            · rw [if_neg c2, if_neg c2]; simp
        · rw [if_neg c0, if_neg c0]
          by_cases c1 : t = (if D.curRelP k = some 1 then 600 * netE C - 6 else 600 * netE C + 4)
          · rw [if_pos c1, if_pos c1]
            by_cases c2 : t = (if D.curRelP k = some 2 then 600 * netE C - 6 else 600 * netE C + 4)
            · rw [if_pos c2, if_pos c2]; simp
            · rw [if_neg c2, if_neg c2]; simp
          · rw [if_neg c1, if_neg c1]
            by_cases c2 : t = (if D.curRelP k = some 2 then 600 * netE C - 6 else 600 * netE C + 4)
            · rw [if_pos c2, if_pos c2]; simp
            · rw [if_neg c2, if_neg c2]; simp
      · simp [srcs, stDelRelP]
      · intro q hq; simp only [srcs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl <;> exact (stDelRelP_bounds C hp hk (by omega)).2.2
      · intro s' hs' hns' j hc
        refine hOther s' hs' (fun jIdx hjIdx _ h => ?_) j hc
        rcases (show jIdx = 0 ∨ jIdx = 1 ∨ jIdx = 2 by omega) with rfl | rfl | rfl <;>
          exact hns' (by simp [srcs, h])
    · rw [if_neg hpe]
      rw [waitingAt_arrivalsFrom_sorted C (stRelP C p' k) (D.p * 900 * netE C + t) v []]
      · change [] = [] ++ extAt (compileNetwork C) (stRelP C p' k) (D.p * 900 * netE C + t)
        rw [extAt_relP C hp' hk, if_neg (by
          rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;>
            rcases (show p' = 0 ∨ p' = 1 by omega) with h1' | h1' <;>
            (simp [h0, h1'] at hpe ⊢; try omega))]; rfl
      · exact List.Pairwise.nil
      · intro _ h; cases h
      · intro s' hs' _ j hc
        exact hOther s' hs' (fun _ _ h => absurd h hpe) j hc
private theorem auxFeed_routing_relQ {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) (v : ℕ → List Service) {p' k t : ℕ}
    (hp' : p' < 2) (hk : k < 2 * C.nRegs) (ht : t < 900 * netE C)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2)
    (hMain : ∀ k' < 2 * C.nRegs, ∀ j,
      completed (stMain C k') (v (stMain C k')) = some j →
      belongs (compileNetwork C) (stRelQ C p' k) j = false)
    (hDet : ∀ k' < 2 * C.nRegs,
      (completed (stDet C k') (v (stDet C k'))).filter (belongs (compileNetwork C) (stRelQ C p' k)) =
        if t = netE C + (if D.ri (k' / 2) (decide (k' % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k'))).filter (belongs (compileNetwork C) (stRelQ C p' k))
        else none) :
    auxTape C D (stRelQ C p' k) t =
      waitingAt (compileNetwork C) (stRelQ C p' k) (arrivalsFrom (compileNetwork C) (D.p * 900 * netE C + t) v) := by
  have he := netE_ge C
  have hp := D.hp
  have hs1 : 4 * C.nRegs ≤ stRelQ C p' k := le_trans (by omega) (stRelQ_bounds C hp' hk).1
  have hNoMainDet := noMainDet_aux hC D v hMain hDet
  · have hpk : p' * (2 * C.nRegs) + k < 4 * C.nRegs := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hk
    have htape : auxTape C D (stRelQ C p' k) t =
        if p' = D.p then
          gate1Tape (50 * netE C - 6) [clsRelQProbe C p' k, clsQ C k] [clsRelQIn C p' k] true (D.curRelQ k) t
        else [] := by
      unfold auxTape stRelQ
      rw [if_neg (by omega), if_pos (by omega), show 8 * C.nRegs + p' * (2 * C.nRegs) + k - 8 * C.nRegs =
        p' * (2 * C.nRegs) + k by omega]
      simp only [hdm.1, hdm.2]
    rw [htape]
    have hOther : ∀ s' < numStations C,
        (p' = D.p → s' ≠ stDelRelQ C D.p k) →
        ∀ j, completed s' (v s') = some j → belongs (compileNetwork C) (stRelQ C p' k) j = false := by
      intro s' hs' hnot j hc
      by_cases hlt : s' < 4 * C.nRegs
      · exact hNoMainDet s' hlt (fun k' hk' _ => by
          have := (stRelQ_bounds C hp' hk).2; have := (stDelGate0_bounds C hp (hC.2.2.2.2.2.2.2.2.2.2 k' hk').1).1; omega) j hc
      · rw [hAux s' (by omega) hs'] at hc
        cases hb : belongs (compileNetwork C) (stRelQ C p' k) j with
        | false => rfl
        | true =>
          exfalso
          have hB := stRelQ_bounds C hp' hk
          rcases auxFeed_belongs_aux_table hC hP D o (by omega) hs' hs1 ht hc hb with
            ⟨k', _, hk', _, _, hst⟩ | ⟨k', hk', rfl, hst⟩ | ⟨g', hg', _, hst⟩ |
            ⟨g', _, hg', _, _, hst, _⟩ | ⟨i, _, hi, _, _, _, hst⟩ | ⟨g', _, hg', _, _, _, hst⟩ |
            ⟨k', jIdx, hk', hjIdx, _, hst⟩ | ⟨k', _, hk', _, _, _, hst⟩
          · have := (stRelP_bounds C hp hk').2; omega
          · have hpEq : p' = D.p := by
              unfold stRelQ at hst
              rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;>
                rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> simp [h0] at hst <;> omega
            subst hpEq
            have hkEq : k' = k := by unfold stRelQ at hst; omega
            subst hkEq; exact hnot rfl rfl
          · have := (stGate_bounds C hp hg').1; omega
          · have := (stDelGate0_bounds C hp hg').1; omega
          · have := (stDelGate0_bounds C (p := 1 - D.p) (by omega) (hC.2.2.2.2.2.2.2.2.2.1 i hi).1).1; omega
          · have := (stDelGate1_bounds C hp hg').1; omega
          · have := (stDelRelP_bounds C hp hk' hjIdx).1; omega
          · have := (stDelRelQ_bounds C hp hk').1; omega
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl]
      rw [waitingAt_arrivalsFrom_sorted C (stRelQ C D.p k) (D.p * 900 * netE C + t) v [stDelRelQ C D.p k]]
      · rw [List.filterMap_cons, List.filterMap_nil,
          hAux _ (by unfold stDelRelQ; omega) (stDelRelQ_bounds C hp hk).2,
          auxFeed_delRelQ_completed hC D o hp hk]
        have hi := clsRelQIn_info C hp hk
        have hbQ : belongs (compileNetwork C) (stRelQ C D.p k) [clsRelQIn C D.p k] = true := by
          simp [belongs, compileNetwork_station C hi.1, hi.2]
        have hext : extAt (compileNetwork C) (stRelQ C D.p k) (D.p * 900 * netE C + t) =
            if t = 50 * netE C - 6 + 5 then [[clsRelQProbe C D.p k, clsQ C k]] else [] := by
          rw [extAt_relQ C hp hk]
          by_cases h' : t = 50 * netE C - 6 + 5
          · rw [if_pos (by omega), if_pos h']
          · rw [if_neg (by omega), if_neg h']
        change _ = _ ++ extAt (compileNetwork C) (stRelQ C D.p k) (D.p * 900 * netE C + t)
        rw [hext]
        have htEq2 : (if D.curRelQ k = true then 50 * netE C - 6 else 50 * netE C + 4) =
            (if D.curRelQ k = true then 50 * netE C - 6 else 50 * netE C - 6 + 10) := by
          cases D.curRelQ k
          · simp; omega
          · simp
        rw [htEq2]; unfold gate1Tape
        by_cases c0 : t = (if D.curRelQ k = true then 50 * netE C - 6 else 50 * netE C - 6 + 10)
        · rw [if_pos (⟨rfl, c0⟩ : true = true ∧ _), if_pos (⟨rfl, c0⟩ : D.p = D.p ∧ _)]
          simp [Option.filter, hbQ]
        · rw [if_neg (fun h : true = true ∧ _ => c0 h.2), if_neg (fun h : D.p = D.p ∧ _ => c0 h.2)]
          simp
      · exact List.pairwise_singleton _ _
      · intro q hq; rw [List.mem_singleton.mp hq]; exact (stDelRelQ_bounds C hp hk).2
      · intro s' hs' hns' j hc
        exact hOther s' hs' (fun _ h => hns' (by simp [h])) j hc
    · rw [if_neg hpe]
      rw [waitingAt_arrivalsFrom_sorted C (stRelQ C p' k) (D.p * 900 * netE C + t) v []]
      · change [] = [] ++ extAt (compileNetwork C) (stRelQ C p' k) (D.p * 900 * netE C + t)
        rw [extAt_relQ C hp' hk, if_neg (by
          rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;>
            rcases (show p' = 0 ∨ p' = 1 by omega) with h1' | h1' <;>
            (simp [h0, h1'] at hpe ⊢; try omega))]; rfl
      · exact List.Pairwise.nil
      · intro _ h; cases h
      · intro s' hs' _ j hc
        exact hOther s' hs' (fun h => absurd h hpe) j hc
private theorem auxFeed_routing_gate {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) (v : ℕ → List Service) {p' g t : ℕ}
    (hp' : p' < 2) (hg : g < C.gates.length) (ht : t < 900 * netE C)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2)
    (hMain : ∀ k' < 2 * C.nRegs, ∀ j,
      completed (stMain C k') (v (stMain C k')) = some j →
      belongs (compileNetwork C) (stGate C p' g) j = false)
    (hDet : ∀ k' < 2 * C.nRegs,
      (completed (stDet C k') (v (stDet C k'))).filter (belongs (compileNetwork C) (stGate C p' g)) =
        if t = netE C + (if D.ri (k' / 2) (decide (k' % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k'))).filter (belongs (compileNetwork C) (stGate C p' g))
        else none) :
    auxTape C D (stGate C p' g) t =
      waitingAt (compileNetwork C) (stGate C p' g) (arrivalsFrom (compileNetwork C) (D.p * 900 * netE C + t) v) := by
  have he := netE_ge C
  have hp := D.hp
  have hs1 : 4 * C.nRegs ≤ stGate C p' g := le_trans (by omega) (stGate_bounds C hp' hg).1
  have hNoMainDet := noMainDet_aux hC D v hMain hDet
  · have hpg : p' * C.gates.length + g < 2 * C.gates.length := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hg
    have htape : auxTape C D (stGate C p' g) t =
        if p' = D.p then
          match C.gates[g]? with
          | some .const1 => singleTape (gateBase C g + 5) (gateProbeRoute C p' g) true t
          | some (.unary _) =>
            gate1Tape (gateBase C g) (gateProbeRoute C p' g) (gateIn0Route C p' g)
              (D.mp || decide (C.nMem ≤ g)) (D.ce g) t
          | some (.nor (.gateProbe g0) (.gateProbe g1)) =>
            gate2Tape (gateBase C g) (gateProbeRoute C p' g) [clsGateIn0 C p' g] [clsGateIn1 C p' g]
              (D.pv g0) (D.pv g1) t
          | _ => []
        else [] := by
      unfold auxTape stGate
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 12 * C.nRegs + p' * C.gates.length + g - 12 * C.nRegs = p' * C.gates.length + g by omega]
      simp only [hdm.1, hdm.2]; rfl
    rw [htape]
    have hOther : ∀ s' < numStations C,
        (p' = D.p → s' ≠ stDelGate0 C D.p g ∧ s' ≠ stDelGate1 C D.p g) →
        ∀ j, completed s' (v s') = some j → belongs (compileNetwork C) (stGate C p' g) j = false := by
      intro s' hs' hnot j hc
      by_cases hlt : s' < 4 * C.nRegs
      · exact hNoMainDet s' hlt (fun k' hk' _ => by
          have := (stGate_bounds C hp' hg).2.1; have := (stDelGate0_bounds C hp (hC.2.2.2.2.2.2.2.2.2.2 k' hk').1).1; omega) j hc
      · rw [hAux s' (by omega) hs'] at hc
        cases hb : belongs (compileNetwork C) (stGate C p' g) j with
        | false => rfl
        | true =>
          exfalso
          have hB := stGate_bounds C hp' hg
          rcases auxFeed_belongs_aux_table hC hP D o (by omega) hs' hs1 ht hc hb with
            ⟨k', _, hk', _, _, hst⟩ | ⟨k', hk', _, hst⟩ | ⟨g', hg', hsrc, hst⟩ |
            ⟨g', _, hg', _, _, hst, _⟩ | ⟨i, _, hi, _, _, _, hst⟩ | ⟨g', _, hg', _, _, _, hst⟩ |
            ⟨k', jIdx, hk', hjIdx, _, hst⟩ | ⟨k', _, hk', _, _, _, hst⟩
          · have := (stRelP_bounds C hp hk').2; omega
          · have := (stRelQ_bounds C hp hk').2; omega
          · have hpEq : p' = D.p := by
              unfold stGate at hst
              rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;>
                rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> simp [h0] at hst <;> omega
            subst hpEq
            have hgEq : g' = g := by unfold stGate at hst; omega
            subst hgEq
            rcases hsrc with rfl | rfl
            · exact (hnot rfl).1 rfl
            · exact (hnot rfl).2 rfl
          · have := (stDelGate0_bounds C hp hg').1; omega
          · have := (stDelGate0_bounds C (p := 1 - D.p) (by omega) (hC.2.2.2.2.2.2.2.2.2.1 i hi).1).1; omega
          · have := (stDelGate1_bounds C hp hg').1; omega
          · have := (stDelRelP_bounds C hp hk' hjIdx).1; omega
          · have := (stDelRelQ_bounds C hp hk').1; omega
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl]
      let srcs := [stDelGate0 C D.p g, stDelGate1 C D.p g]
      rw [waitingAt_arrivalsFrom_sorted C (stGate C D.p g) (D.p * 900 * netE C + t) v srcs]
      · dsimp only [srcs]
        rw [List.filterMap_cons, List.filterMap_cons, List.filterMap_nil,
          hAux _ (by unfold stDelGate0; omega) (stDelGate0_bounds C hp hg).2.2,
          hAux _ (by unfold stDelGate1; omega) (stDelGate1_bounds C hp hg).2.2]
        have hext : extAt (compileNetwork C) (stGate C D.p g) (D.p * 900 * netE C + t) =
            if t = gateBase C g + 5 then [gateProbeRoute C D.p g] else [] := by
          rw [extAt_gate C hp hg]
          by_cases h' : t = gateBase C g + 5
          · rw [if_pos (by omega), if_pos h']
          · rw [if_neg (by omega), if_neg h']
        change _ = _ ++ extAt (compileNetwork C) (stGate C D.p g) (D.p * 900 * netE C + t)
        rw [hext]
        have hi0 := clsGateIn0_info C hp hg
        have hi1 := clsGateIn1_info C hp hg
        have hb0 : belongs (compileNetwork C) (stGate C D.p g) (gateIn0Route C D.p g) = true := by
          simp [gateIn0Route, belongs, compileNetwork_station C hi0.1, hi0.2]
        have hb0s : belongs (compileNetwork C) (stGate C D.p g) [clsGateIn0 C D.p g] = true := by
          simp [belongs, compileNetwork_station C hi0.1, hi0.2]
        have hb1 : belongs (compileNetwork C) (stGate C D.p g) [clsGateIn1 C D.p g] = true := by
          simp [belongs, compileNetwork_station C hi1.1, hi1.2]
        rw [auxFeed_delGate1_completed hC D o hp hg, if_pos rfl]
        by_cases hmem : g < C.nMem
        · have hsp := (hC.2.2.2.2.2.2.2.2.2.1 g hmem).2
          rw [auxFeed_delGate0_cur_mem_completed hC D o hmem, hsp]
          dsimp only
          have hpres : (D.mp || decide (C.nMem ≤ g)) = D.mp := by simp [show ¬ C.nMem ≤ g by omega]
          have hceEq : (gateBase C g + if D.ce g = true then 0 else 10) =
              (if D.ce g = true then gateBase C g else gateBase C g + 10) := by cases D.ce g <;> simp
          rw [hpres, hceEq]; unfold gate1Tape
          by_cases c0 : D.mp = true ∧ t = (if D.ce g = true then gateBase C g else gateBase C g + 10)
          · rw [if_pos c0, if_pos c0]; simp [Option.filter, hb0]
          · rw [if_neg c0, if_neg c0]; simp
        · rw [auxFeed_delGate0_cur_nonmem_completed hC hP D o (by omega) hg]
          have hnor := hC.2.2.2.2.2.1 g hg
          rw [List.getElem?_eq_getElem hg]
          cases hsp : C.gates[g] with
          | const1 =>
            dsimp only; unfold singleTape; simp
          | unary src =>
            dsimp only
            have hpres : (D.mp || decide (C.nMem ≤ g)) = true := by simp [show C.nMem ≤ g by omega]
            have hceEq : (gateBase C g + if D.ce g = true then 0 else 10) =
                (if D.ce g = true then gateBase C g else gateBase C g + 10) := by cases D.ce g <;> simp
            rw [hpres, hceEq]; unfold gate1Tape
            by_cases c0 : t = (if D.ce g = true then gateBase C g else gateBase C g + 10)
            · rw [if_pos (⟨rfl, c0⟩ : true = true ∧ _), if_pos c0]; simp [Option.filter, hb0]
            · rw [if_neg (fun h : true = true ∧ _ => c0 h.2), if_neg c0]; simp
          | nor s0 s1 =>
            rw [hsp] at hnor; obtain ⟨g0, g1, rfl, rfl⟩ := hnor
            dsimp only; unfold gate2Tape
            have h0eq : (gateBase C g + if D.pv g0 = true then 0 else 10) =
                (if D.pv g0 = true then gateBase C g else gateBase C g + 10) := by cases D.pv g0 <;> simp
            have h1eq : (gateBase C g + if D.pv g1 = true then 0 else 10) =
                (if D.pv g1 = true then gateBase C g else gateBase C g + 10) := by cases D.pv g1 <;> simp
            rw [h0eq, h1eq]
            by_cases c0 : t = (if D.pv g0 = true then gateBase C g else gateBase C g + 10)
            · rw [if_pos c0, if_pos c0]
              by_cases c1 : t = (if D.pv g1 = true then gateBase C g else gateBase C g + 10)
              · rw [if_pos c1, if_pos c1]; simp [Option.filter, hb0s, hb1]
              · rw [if_neg c1, if_neg c1]; simp [Option.filter, hb0s]
            · rw [if_neg c0, if_neg c0]
              by_cases c1 : t = (if D.pv g1 = true then gateBase C g else gateBase C g + 10)
              · rw [if_pos c1, if_pos c1]; simp [Option.filter, hb1]
              · rw [if_neg c1, if_neg c1]; simp
      · simp [srcs, stDelGate0, stDelGate1]
        rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> omega
      · intro q hq; simp only [srcs, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl
        · exact (stDelGate0_bounds C hp hg).2.2
        · exact (stDelGate1_bounds C hp hg).2.2
      · intro s' hs' hns' j hc
        exact hOther s' hs' (fun _ => ⟨fun h => hns' (by simp [srcs, h]), fun h => hns' (by simp [srcs, h])⟩) j hc
    · rw [if_neg hpe]
      rw [waitingAt_arrivalsFrom_sorted C (stGate C p' g) (D.p * 900 * netE C + t) v []]
      · change [] = [] ++ extAt (compileNetwork C) (stGate C p' g) (D.p * 900 * netE C + t)
        have hgb := gateBase_lt C hg
        rw [extAt_gate C hp' hg, if_neg (by
          rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;>
            rcases (show p' = 0 ∨ p' = 1 by omega) with h1' | h1' <;>
            (simp [h0, h1'] at hpe ⊢; try omega))]; rfl
      · exact List.Pairwise.nil
      · intro _ h; cases h
      · intro s' hs' _ j hc
        exact hOther s' hs' (fun h => absurd h hpe) j hc
private theorem auxFeed_routing_delGate0 {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) (v : ℕ → List Service) {p' g t : ℕ}
    (hp' : p' < 2) (hg : g < C.gates.length) (ht : t < 900 * netE C)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2)
    (hMain : ∀ k' < 2 * C.nRegs, ∀ j,
      completed (stMain C k') (v (stMain C k')) = some j →
      belongs (compileNetwork C) (stDelGate0 C p' g) j = false)
    (hDet : ∀ k' < 2 * C.nRegs,
      (completed (stDet C k') (v (stDet C k'))).filter (belongs (compileNetwork C) (stDelGate0 C p' g)) =
        if t = netE C + (if D.ri (k' / 2) (decide (k' % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k'))).filter (belongs (compileNetwork C) (stDelGate0 C p' g))
        else none) :
    auxTape C D (stDelGate0 C p' g) t =
      waitingAt (compileNetwork C) (stDelGate0 C p' g) (arrivalsFrom (compileNetwork C) (D.p * 900 * netE C + t) v) := by
  have he := netE_ge C
  have hp := D.hp
  have hs1 : 4 * C.nRegs ≤ stDelGate0 C p' g := le_trans (by omega) (stDelGate0_bounds C hp' hg).1
  have hNoMainDet := noMainDet_aux hC D v hMain hDet
  · have hpg : p' * C.gates.length + g < 2 * C.gates.length := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hg
    have htape : auxTape C D (stDelGate0 C p' g) t =
        if p' = D.p then
          if g < C.nMem then []
          else match C.gates[g]? with
          | some (.unary (.report r side)) =>
            singleTape (netE C + if D.ri r side then 21 else 11) (delGate0Route C p' g) true t
          | some (.unary (.gateProbe g0)) =>
            singleTape (gateBase C g0 + if D.pv g0 then 6 else 16) (delGate0Route C p' g) true t
          | some (.unary (.gateCont g0)) =>
            singleTape (gateBase C g0 + if D.ce g0 then 15 else 25) (delGate0Route C p' g) true t
          | some (.nor (.gateProbe g0) _) =>
            singleTape (gateBase C g0 + if D.pv g0 then 6 else 16) (delGate0Route C p' g) true t
          | _ => []
        else if g < C.nMem then
          let gm := C.memOut[g]?.getD 0
          singleTape (gateBase C gm + if D.pv gm then 6 else 16) (delGate0Route C p' g) true t
        else [] := by
      unfold auxTape stDelGate0
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 12 * C.nRegs + 2 * C.gates.length + p' * C.gates.length + g -
          (12 * C.nRegs + 2 * C.gates.length) = p' * C.gates.length + g by omega]
      simp only [hdm.1, hdm.2]; rfl
    rw [htape]
    have hExtNil : extAt (compileNetwork C) (stDelGate0 C p' g) (D.p * 900 * netE C + t) = [] :=
      extAt_delay C (by unfold stDelGate0; omega) _
    have hiDG0 := clsDelGate0_info C hp' hg
    have hbDG0 : belongs (compileNetwork C) (stDelGate0 C p' g) (delGate0Route C p' g) = true := by
      simp [delGate0Route, belongs, compileNetwork_station C hiDG0.1, hiDG0.2]
    have hOtherAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C →
        (p' = D.p → ∀ g0 < C.gates.length, s' = stGate C D.p g0 →
          ¬ (C.gates[g]? = some (.unary (.gateProbe g0)) ∨
             (∃ s1, C.gates[g]? = some (.nor (.gateProbe g0) s1)) ∨
             C.gates[g]? = some (.unary (.gateCont g0)))) →
        (p' = 1 - D.p → ∀ g0 < C.gates.length, s' = stGate C D.p g0 →
          ¬ (g < C.nMem ∧ C.memOut[g]? = some g0)) →
        ∀ j, completed s' (v s') = some j → belongs (compileNetwork C) (stDelGate0 C p' g) j = false := by
      intro s' hs'1 hs'2 hcur hprev j hc
      rw [hAux s' hs'1 hs'2] at hc
      cases hb : belongs (compileNetwork C) (stDelGate0 C p' g) j with
      | false => rfl
      | true =>
        exfalso
        have hB := stDelGate0_bounds C hp' hg
        rcases auxFeed_belongs_aux_table hC hP D o hs'1 hs'2 hs1 ht hc hb with
          ⟨k', _, hk', _, _, hst⟩ | ⟨k', hk', _, hst⟩ | ⟨g', hg', _, hst⟩ |
          ⟨g', g0, hg', hg0, rfl, hst, hsp'⟩ | ⟨i, g0, hi, hg0, hmem, rfl, hst⟩ |
          ⟨g', _, hg', _, _, _, hst⟩ | ⟨k', jIdx, hk', hjIdx, _, hst⟩ | ⟨k', _, hk', _, _, _, hst⟩
        · have := (stRelP_bounds C hp hk').2; omega
        · have := (stRelQ_bounds C hp hk').2; omega
        · have := (stGate_bounds C hp hg').2.1; omega
        · have hpEq : p' = D.p := by
            unfold stDelGate0 at hst
            rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;>
              rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> simp [h0] at hst <;> omega
          have hgEq : g' = g := by subst hpEq; unfold stDelGate0 at hst; omega
          subst hgEq; exact hcur hpEq g0 hg0 rfl hsp'
        · have hpEq : p' = 1 - D.p := by
            have hiLt := (hC.2.2.2.2.2.2.2.2.2.1 i hi).1
            unfold stDelGate0 at hst
            rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;>
              rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> simp [h0] at hst <;> omega
          have hiEq : i = g := by subst hpEq; unfold stDelGate0 at hst; omega
          subst hiEq; exact hprev hpEq g0 hg0 rfl ⟨hi, hmem⟩
        · have := (stDelGate1_bounds C hp hg').1; omega
        · have := (stDelRelP_bounds C hp hk' hjIdx).1; omega
        · have := (stDelRelQ_bounds C hp hk').1; omega
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl]
      by_cases hmem : g < C.nMem
      · rw [if_pos hmem]
        rw [waitingAt_arrivalsFrom_sorted C (stDelGate0 C D.p g) (D.p * 900 * netE C + t) v []]
        · change [] = [] ++ extAt (compileNetwork C) (stDelGate0 C D.p g) (D.p * 900 * netE C + t)
          rw [hExtNil]; rfl
        · exact List.Pairwise.nil
        · intro _ h; cases h
        · intro s' hs' _ j hc
          by_cases hlt : s' < 4 * C.nRegs
          · exact hNoMainDet s' hlt (fun _ _ _ => by unfold stDelGate0; omega) j hc
          · refine hOtherAux s' (by omega) hs' (fun _ g0 _ _ hsp' => ?_) (fun h => by omega) j hc
            have hspG := (hC.2.2.2.2.2.2.2.2.2.1 g hmem).2
            rcases hsp' with h1' | ⟨_, h1'⟩ | h1' <;> rw [hspG] at h1' <;> cases h1'
      · rw [if_neg hmem]
        have hP' := hP g hg
        have hnor := hC.2.2.2.2.2.1 g hg
        rw [List.getElem?_eq_getElem hg]
        cases hsp : C.gates[g] with
        | const1 =>
          dsimp only
          rw [waitingAt_arrivalsFrom_sorted C (stDelGate0 C D.p g) (D.p * 900 * netE C + t) v []]
          · change [] = [] ++ extAt (compileNetwork C) (stDelGate0 C D.p g) (D.p * 900 * netE C + t)
            rw [hExtNil]; rfl
          · exact List.Pairwise.nil
          · intro _ h; cases h
          · intro s' hs' _ j hc
            by_cases hlt : s' < 4 * C.nRegs
            · refine hNoMainDet s' hlt (fun k' hk' _ hst => ?_) j hc
              have hgEq : g = C.nMem + k' := by unfold stDelGate0 at hst; omega
              have hspK := (hC.2.2.2.2.2.2.2.2.2.2 k' hk').2
              rw [← hgEq, List.getElem?_eq_getElem hg, hsp] at hspK; cases hspK
            · refine hOtherAux s' (by omega) hs' (fun _ g0 _ _ hsp' => ?_) (fun h => by omega) j hc
              rcases hsp' with h1' | ⟨_, h1'⟩ | h1' <;>
                rw [List.getElem?_eq_getElem hg, hsp] at h1' <;> cases h1'
        | unary src =>
          rw [hsp] at hP'
          cases src with
          | mem i => omega
          | report r side =>
            rcases hP' with ⟨hr, hgeR⟩
            set k := 2 * r + if side then 1 else 0
            have hk : k < 2 * C.nRegs := by cases side <;> simp [k] <;> omega
            have hdiv : k / 2 = r := by
              cases side
              · simp [k]
              · simp [k]; omega
            have hmod : decide (k % 2 = 1) = side := by cases side <;> simp [k]
            have hgEq : g = C.nMem + k := by simp [k]; omega
            dsimp only
            rw [waitingAt_arrivalsFrom_sorted C (stDelGate0 C D.p g) (D.p * 900 * netE C + t) v [stDet C k]]
            · rw [List.filterMap_cons, List.filterMap_nil, hDet k hk, hdiv, hmod, ← hgEq]
              change _ = _ ++ extAt (compileNetwork C) (stDelGate0 C D.p g) (D.p * 900 * netE C + t)
              rw [hExtNil, List.append_nil]; unfold singleTape
              by_cases c0 : t = netE C + (if D.ri r side = true then 21 else 11)
              · rw [if_pos (⟨rfl, c0⟩ : true = true ∧ _), if_pos c0]; simp [Option.filter, hbDG0]
              · rw [if_neg (fun h : true = true ∧ _ => c0 h.2), if_neg c0]
            · exact List.pairwise_singleton _ _
            · intro q hq; rw [List.mem_singleton.mp hq]; exact (stDet_bounds C hk).2.2
            · intro s' hs' hns' j hc
              by_cases hlt : s' < 4 * C.nRegs
              · refine hNoMainDet s' hlt (fun k' hk' hs'Eq hst => ?_) j hc
                have hkEq : k' = k := by unfold stDelGate0 at hst; omega
                subst hkEq; exact hns' (by simp [hs'Eq])
              · refine hOtherAux s' (by omega) hs' (fun _ g0 _ _ hsp' => ?_) (fun h => by omega) j hc
                rcases hsp' with h1' | ⟨_, h1'⟩ | h1' <;>
                  rw [List.getElem?_eq_getElem hg, hsp] at h1' <;> cases h1'
          | gateProbe g0 =>
            have hg0 : g0 < g := hC.2.2.2.2.1 g hg (.gateProbe g0) (by rw [hsp]; simp [gateInputs])
            have hg0Lt : g0 < C.gates.length := Nat.lt_trans hg0 hg
            have hfp := followProbe_eq_gate0 hC D.p hg (Or.inl (by rw [List.getElem?_eq_getElem hg, hsp]))
            have hneCont : belongs (compileNetwork C) (stDelGate0 C D.p g) (gateContTail C D.p g0) = false := by
              cases hbel : belongs (compileNetwork C) (stDelGate0 C D.p g) (gateContTail C D.p g0) with
              | false => rfl
              | true =>
                rw [gateContTail_belongs_iff hC hp] at hbel
                obtain ⟨g2, hfc, hst2⟩ := hbel
                have hg2 : g2 = g := by unfold stDelGate0 at hst2; omega
                subst hg2
                have hsp2 := (findGateContConsumer_gt hC hfc).2.2
                rw [List.getElem?_eq_getElem hg, hsp] at hsp2; cases hsp2
            dsimp only
            rw [waitingAt_arrivalsFrom_sorted C (stDelGate0 C D.p g) (D.p * 900 * netE C + t) v [stGate C D.p g0]]
            · rw [List.filterMap_cons, List.filterMap_nil,
                hAux _ (by unfold stGate; omega) (stGate_bounds C hp hg0Lt).2.2,
                gate_cur_filter_probe hC hP D o hg0Lt hfp (by simp [delGate0Route]) hbDG0 hneCont]
              change _ = _ ++ extAt (compileNetwork C) (stDelGate0 C D.p g) (D.p * 900 * netE C + t)
              rw [hExtNil, List.append_nil]; unfold singleTape
              by_cases c0 : t = gateBase C g0 + (if D.pv g0 = true then 6 else 16)
              · rw [if_pos ⟨rfl, c0⟩, if_pos c0]
              · rw [if_neg (fun h => c0 h.2), if_neg c0]
            · exact List.pairwise_singleton _ _
            · intro q hq; rw [List.mem_singleton.mp hq]; exact (stGate_bounds C hp hg0Lt).2.2
            · intro s' hs' hns' j hc
              by_cases hlt : s' < 4 * C.nRegs
              · refine hNoMainDet s' hlt (fun k' hk' _ hst => ?_) j hc
                have hgEq : g = C.nMem + k' := by unfold stDelGate0 at hst; omega
                have hspK := (hC.2.2.2.2.2.2.2.2.2.2 k' hk').2
                rw [← hgEq, List.getElem?_eq_getElem hg, hsp] at hspK; cases hspK
              · refine hOtherAux s' (by omega) hs' (fun _ g' _ hs'Eq hsp' => ?_) (fun h => by omega) j hc
                rcases hsp' with h1' | ⟨_, h1'⟩ | h1'
                · rw [List.getElem?_eq_getElem hg, hsp] at h1'
                  cases h1'; exact hns' (by simp [hs'Eq])
                · rw [List.getElem?_eq_getElem hg, hsp] at h1'; cases h1'
                · rw [List.getElem?_eq_getElem hg, hsp] at h1'; cases h1'
          | gateCont g0 =>
            have hg0 : g0 < g := hC.2.2.2.2.1 g hg (.gateCont g0) (by rw [hsp]; simp [gateInputs])
            have hg0Lt : g0 < C.gates.length := Nat.lt_trans hg0 hg
            obtain ⟨hge0, src0, hsp0⟩ := hP'
            have hct := gateContTail_eq_some hC D.p hg (by rw [List.getElem?_eq_getElem hg, hsp])
            have hneProbe : belongs (compileNetwork C) (stDelGate0 C D.p g) (followProbe C D.p g0) = false := by
              cases hbel : belongs (compileNetwork C) (stDelGate0 C D.p g) (followProbe C D.p g0) with
              | false => rfl
              | true =>
                rw [followProbe_belongs_iff hC hp] at hbel
                cases hfc : findGateProbeConsumer C g0 with
                | none => rw [hfc] at hbel; exact hbel.elim
                | some con =>
                  rw [hfc] at hbel
                  have hspCon := findGateProbeConsumer_spec hC hfc
                  have hB := stDelGate0_bounds C hp hg
                  cases con with
                  | gate0 g2 =>
                    have hg2 : g2 = g := by unfold stDelGate0 at hbel; omega
                    subst hg2
                    rcases hspCon.2 with h1' | ⟨_, h1'⟩ <;>
                      rw [List.getElem?_eq_getElem hg, hsp] at h1' <;> cases h1'
                  | gate1 g2 => have := (stDelGate1_bounds C hp hspCon.1).1; omega
                  | mem i =>
                    have hiLt := (hC.2.2.2.2.2.2.2.2.2.1 i hspCon.1).1
                    unfold stDelGate0 at hbel
                    rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> rw [h0] at hbel <;> omega
                  | relP k2 j2 => have := (stDelRelP_bounds C hp hspCon.1 hspCon.2.1).1; omega
                  | relQ k2 => have := (stDelRelQ_bounds C hp hspCon.1).1; omega
            dsimp only
            rw [waitingAt_arrivalsFrom_sorted C (stDelGate0 C D.p g) (D.p * 900 * netE C + t) v [stGate C D.p g0]]
            · rw [List.filterMap_cons, List.filterMap_nil,
                hAux _ (by unfold stGate; omega) (stGate_bounds C hp hg0Lt).2.2,
                auxFeed_gate_cur_completed hC hP D o hg0Lt t, hct]
              change _ = _ ++ extAt (compileNetwork C) (stDelGate0 C D.p g) (D.p * 900 * netE C + t)
              rw [hExtNil, List.append_nil]; unfold singleTape
              have hdisj : gateBase C g0 + (if D.pv g0 = true then 6 else 16) ≠
                  gateBase C g0 + (if D.ce g0 = true then 15 else 25) := by
                cases D.pv g0 <;> cases D.ce g0 <;> simp
              have hneB : (!(delGate0Route C D.p g).isEmpty) = true := by simp [delGate0Route]
              have hu0 : ((match C.gates[g0]? with | some (.unary _) => true | _ => false) : Bool) = true := by
                rw [hsp0]
              by_cases c0 : t = gateBase C g0 + (if D.ce g0 = true then 15 else 25)
              · rw [if_pos ⟨rfl, c0⟩, if_neg (fun h => hdisj (h.1.symm.trans c0)),
                  if_pos ⟨hge0, hu0, c0, hneB⟩]
                simp [Option.filter, hbDG0]
              · rw [if_neg (fun h => c0 h.2)]
                by_cases ha : t = gateBase C g0 + (if D.pv g0 = true then 6 else 16) ∧
                    (!(followProbe C D.p g0).isEmpty) = true
                · rw [if_pos ha]; simp [Option.filter, hneProbe]
                · rw [if_neg ha, if_neg (fun h => c0 h.2.2.1)]; rfl
            · exact List.pairwise_singleton _ _
            · intro q hq; rw [List.mem_singleton.mp hq]; exact (stGate_bounds C hp hg0Lt).2.2
            · intro s' hs' hns' j hc
              by_cases hlt : s' < 4 * C.nRegs
              · refine hNoMainDet s' hlt (fun k' hk' _ hst => ?_) j hc
                have hgEq : g = C.nMem + k' := by unfold stDelGate0 at hst; omega
                have hspK := (hC.2.2.2.2.2.2.2.2.2.2 k' hk').2
                rw [← hgEq, List.getElem?_eq_getElem hg, hsp] at hspK; cases hspK
              · refine hOtherAux s' (by omega) hs' (fun _ g' _ hs'Eq hsp' => ?_) (fun h => by omega) j hc
                rcases hsp' with h1' | ⟨_, h1'⟩ | h1'
                · rw [List.getElem?_eq_getElem hg, hsp] at h1'; cases h1'
                · rw [List.getElem?_eq_getElem hg, hsp] at h1'; cases h1'
                · rw [List.getElem?_eq_getElem hg, hsp] at h1'
                  cases h1'; exact hns' (by simp [hs'Eq])
        | nor s0 s1 =>
          rw [hsp] at hnor; obtain ⟨g0, g1, rfl, rfl⟩ := hnor
          have hg0 : g0 < g := hC.2.2.2.2.1 g hg (.gateProbe g0) (by rw [hsp]; simp [gateInputs])
          have hg0Lt : g0 < C.gates.length := Nat.lt_trans hg0 hg
          have hfp := followProbe_eq_gate0 hC D.p hg
            (Or.inr ⟨.gateProbe g1, by rw [List.getElem?_eq_getElem hg, hsp]⟩)
          have hneCont : belongs (compileNetwork C) (stDelGate0 C D.p g) (gateContTail C D.p g0) = false := by
            cases hbel : belongs (compileNetwork C) (stDelGate0 C D.p g) (gateContTail C D.p g0) with
            | false => rfl
            | true =>
              rw [gateContTail_belongs_iff hC hp] at hbel
              obtain ⟨g2, hfc, hst2⟩ := hbel
              have hg2 : g2 = g := by unfold stDelGate0 at hst2; omega
              subst hg2
              have hsp2 := (findGateContConsumer_gt hC hfc).2.2
              rw [List.getElem?_eq_getElem hg, hsp] at hsp2; cases hsp2
          dsimp only
          rw [waitingAt_arrivalsFrom_sorted C (stDelGate0 C D.p g) (D.p * 900 * netE C + t) v [stGate C D.p g0]]
          · rw [List.filterMap_cons, List.filterMap_nil,
              hAux _ (by unfold stGate; omega) (stGate_bounds C hp hg0Lt).2.2,
              gate_cur_filter_probe hC hP D o hg0Lt hfp (by simp [delGate0Route]) hbDG0 hneCont]
            change _ = _ ++ extAt (compileNetwork C) (stDelGate0 C D.p g) (D.p * 900 * netE C + t)
            rw [hExtNil, List.append_nil]; unfold singleTape
            by_cases c0 : t = gateBase C g0 + (if D.pv g0 = true then 6 else 16)
            · rw [if_pos ⟨rfl, c0⟩, if_pos c0]
            · rw [if_neg (fun h => c0 h.2), if_neg c0]
          · exact List.pairwise_singleton _ _
          · intro q hq; rw [List.mem_singleton.mp hq]; exact (stGate_bounds C hp hg0Lt).2.2
          · intro s' hs' hns' j hc
            by_cases hlt : s' < 4 * C.nRegs
            · refine hNoMainDet s' hlt (fun k' hk' _ hst => ?_) j hc
              have hgEq : g = C.nMem + k' := by unfold stDelGate0 at hst; omega
              have hspK := (hC.2.2.2.2.2.2.2.2.2.2 k' hk').2
              rw [← hgEq, List.getElem?_eq_getElem hg, hsp] at hspK; cases hspK
            · refine hOtherAux s' (by omega) hs' (fun _ g' _ hs'Eq hsp' => ?_) (fun h => by omega) j hc
              rcases hsp' with h1' | ⟨_, h1'⟩ | h1'
              · rw [List.getElem?_eq_getElem hg, hsp] at h1'; cases h1'
              · rw [List.getElem?_eq_getElem hg, hsp] at h1'
                cases h1'; exact hns' (by simp [hs'Eq])
              · rw [List.getElem?_eq_getElem hg, hsp] at h1'; cases h1'
    · have hp1 : p' = 1 - D.p := by omega
      subst hp1; rw [if_neg (by omega)]
      by_cases hmem : g < C.nMem
      · rw [if_pos hmem]
        set gm := C.memOut[g]?.getD 0
        have hgLen : g < C.memOut.length := by rw [hC.1]; exact hmem
        have hgmSome : C.memOut[g]? = some gm := by simp [gm, List.getElem?_eq_getElem hgLen]
        have hgmLt : gm < C.gates.length := hC.2.2.2.2.2.2.1 gm (by
          rw [show gm = C.memOut[g] by simp [gm, List.getElem?_eq_getElem hgLen]]
          exact List.getElem_mem hgLen)
        have hfp := followProbe_eq_mem hC D.p hmem hgmSome
        have hneCont : belongs (compileNetwork C) (stDelGate0 C (1 - D.p) g) (gateContTail C D.p gm) = false := by
          cases hbel : belongs (compileNetwork C) (stDelGate0 C (1 - D.p) g) (gateContTail C D.p gm) with
          | false => rfl
          | true =>
            rw [gateContTail_belongs_iff hC hp] at hbel
            obtain ⟨g2, hfc, hst2⟩ := hbel
            have hg2Lt := (findGateContConsumer_gt hC hfc).2.1
            unfold stDelGate0 at hst2
            rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> rw [h0] at hst2 <;> omega
        rw [waitingAt_arrivalsFrom_sorted C (stDelGate0 C (1 - D.p) g) (D.p * 900 * netE C + t) v [stGate C D.p gm]]
        · rw [List.filterMap_cons, List.filterMap_nil,
            hAux _ (by unfold stGate; omega) (stGate_bounds C hp hgmLt).2.2,
            gate_cur_filter_probe hC hP D o hgmLt hfp (by simp [delGate0Route]) hbDG0 hneCont]
          change _ = _ ++ extAt (compileNetwork C) (stDelGate0 C (1 - D.p) g) (D.p * 900 * netE C + t)
          rw [hExtNil, List.append_nil]; unfold singleTape
          by_cases c0 : t = gateBase C gm + (if D.pv gm = true then 6 else 16)
          · rw [if_pos ⟨rfl, c0⟩, if_pos c0]
          · rw [if_neg (fun h => c0 h.2), if_neg c0]
        · exact List.pairwise_singleton _ _
        · intro q hq; rw [List.mem_singleton.mp hq]; exact (stGate_bounds C hp hgmLt).2.2
        · intro s' hs' hns' j hc
          by_cases hlt : s' < 4 * C.nRegs
          · refine hNoMainDet s' hlt (fun k' hk' _ hst => ?_) j hc
            have hk'Lt := (hC.2.2.2.2.2.2.2.2.2.2 k' hk').1
            unfold stDelGate0 at hst
            rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> rw [h0] at hst <;> omega
          · refine hOtherAux s' (by omega) hs' (fun h => by omega) (fun _ g' _ hs'Eq hm' => ?_) j hc
            have hEq : g' = gm := by rw [hgmSome] at hm'; cases hm'.2; rfl
            subst hEq; exact hns' (by simp [hs'Eq])
      · rw [if_neg hmem]
        rw [waitingAt_arrivalsFrom_sorted C (stDelGate0 C (1 - D.p) g) (D.p * 900 * netE C + t) v []]
        · change [] = [] ++ extAt (compileNetwork C) (stDelGate0 C (1 - D.p) g) (D.p * 900 * netE C + t)
          rw [hExtNil]; rfl
        · exact List.Pairwise.nil
        · intro _ h; cases h
        · intro s' hs' _ j hc
          by_cases hlt : s' < 4 * C.nRegs
          · refine hNoMainDet s' hlt (fun k' hk' _ hst => ?_) j hc
            have hk'Lt := (hC.2.2.2.2.2.2.2.2.2.2 k' hk').1
            unfold stDelGate0 at hst
            rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> rw [h0] at hst <;> omega
          · exact hOtherAux s' (by omega) hs' (fun h => by omega) (fun _ _ _ _ hm' => hmem hm'.1) j hc
private theorem auxFeed_routing_delGate1 {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) (v : ℕ → List Service) {p' g t : ℕ}
    (hp' : p' < 2) (hg : g < C.gates.length) (ht : t < 900 * netE C)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2)
    (hMain : ∀ k' < 2 * C.nRegs, ∀ j,
      completed (stMain C k') (v (stMain C k')) = some j →
      belongs (compileNetwork C) (stDelGate1 C p' g) j = false)
    (hDet : ∀ k' < 2 * C.nRegs,
      (completed (stDet C k') (v (stDet C k'))).filter (belongs (compileNetwork C) (stDelGate1 C p' g)) =
        if t = netE C + (if D.ri (k' / 2) (decide (k' % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k'))).filter (belongs (compileNetwork C) (stDelGate1 C p' g))
        else none) :
    auxTape C D (stDelGate1 C p' g) t =
      waitingAt (compileNetwork C) (stDelGate1 C p' g) (arrivalsFrom (compileNetwork C) (D.p * 900 * netE C + t) v) := by
  have he := netE_ge C
  have hp := D.hp
  have hs1 : 4 * C.nRegs ≤ stDelGate1 C p' g := le_trans (by omega) (stDelGate1_bounds C hp' hg).1
  have hNoMainDet := noMainDet_aux hC D v hMain hDet
  · have hpg : p' * C.gates.length + g < 2 * C.gates.length := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hg
    have htape : auxTape C D (stDelGate1 C p' g) t =
        if p' = D.p then
          match C.gates[g]? with
          | some (.nor _ (.gateProbe g1)) =>
            singleTape (gateBase C g1 + if D.pv g1 then 6 else 16) [clsDelGate1 C p' g, clsGateIn1 C p' g] true t
          | _ => []
        else [] := by
      unfold auxTape stDelGate1
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 12 * C.nRegs + 4 * C.gates.length + p' * C.gates.length + g -
          (12 * C.nRegs + 4 * C.gates.length) = p' * C.gates.length + g by omega]
      simp only [hdm.1, hdm.2]; rfl
    rw [htape]
    have hExtNil : extAt (compileNetwork C) (stDelGate1 C p' g) (D.p * 900 * netE C + t) = [] :=
      extAt_delay C (by unfold stDelGate1; omega) _
    have hOther : ∀ s' < numStations C,
        (p' = D.p → ∀ g1 s0, C.gates[g]? = some (.nor s0 (.gateProbe g1)) → s' ≠ stGate C D.p g1) →
        ∀ j, completed s' (v s') = some j → belongs (compileNetwork C) (stDelGate1 C p' g) j = false := by
      intro s' hs' hnot j hc
      by_cases hlt : s' < 4 * C.nRegs
      · exact hNoMainDet s' hlt (fun k' hk' _ => by
          have := (stDelGate1_bounds C hp' hg).1; have := (stDelGate0_bounds C hp (hC.2.2.2.2.2.2.2.2.2.2 k' hk').1).2.1; omega) j hc
      · rw [hAux s' (by omega) hs'] at hc
        cases hb : belongs (compileNetwork C) (stDelGate1 C p' g) j with
        | false => rfl
        | true =>
          exfalso
          have hB := stDelGate1_bounds C hp' hg
          rcases auxFeed_belongs_aux_table hC hP D o (by omega) hs' hs1 ht hc hb with
            ⟨k', _, hk', _, _, hst⟩ | ⟨k', hk', _, hst⟩ | ⟨g', hg', _, hst⟩ |
            ⟨g', _, hg', _, _, hst, _⟩ | ⟨i, _, hi, _, _, _, hst⟩ |
            ⟨g', g1, hg', _, ⟨s0, hsp'⟩, rfl, hst⟩ | ⟨k', jIdx, hk', hjIdx, _, hst⟩ | ⟨k', _, hk', _, _, _, hst⟩
          · have := (stRelP_bounds C hp hk').2; omega
          · have := (stRelQ_bounds C hp hk').2; omega
          · have := (stGate_bounds C hp hg').2.1; omega
          · have := (stDelGate0_bounds C hp hg').2.1; omega
          · have := (stDelGate0_bounds C (p := 1 - D.p) (by omega) (hC.2.2.2.2.2.2.2.2.2.1 i hi).1).2.1; omega
          · have hpEq : p' = D.p := by
              unfold stDelGate1 at hst
              rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;>
                rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> simp [h0] at hst <;> omega
            have hgEq : g' = g := by subst hpEq; unfold stDelGate1 at hst; omega
            subst hgEq; exact hnot hpEq g1 s0 hsp' rfl
          · have := (stDelRelP_bounds C hp hk' hjIdx).1; omega
          · have := (stDelRelQ_bounds C hp hk').1; omega
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl]
      have hnor := hC.2.2.2.2.2.1 g hg
      rw [List.getElem?_eq_getElem hg]
      cases hsp : C.gates[g] with
      | nor s0 s1 =>
        rw [hsp] at hnor; obtain ⟨g0, g1, rfl, rfl⟩ := hnor
        have hg1 : g1 < g := hC.2.2.2.2.1 g hg (.gateProbe g1) (by rw [hsp]; simp [gateInputs])
        have hg1Lt : g1 < C.gates.length := Nat.lt_trans hg1 hg
        have hfp := followProbe_eq_gate1 hC D.p hg (by rw [List.getElem?_eq_getElem hg, hsp])
        have hiDG1 := clsDelGate1_info C hp hg
        have hbDG1 : belongs (compileNetwork C) (stDelGate1 C D.p g) [clsDelGate1 C D.p g, clsGateIn1 C D.p g] = true := by
          simp [belongs, compileNetwork_station C hiDG1.1, hiDG1.2]
        have hneCont : belongs (compileNetwork C) (stDelGate1 C D.p g) (gateContTail C D.p g1) = false := by
          cases hbel : belongs (compileNetwork C) (stDelGate1 C D.p g) (gateContTail C D.p g1) with
          | false => rfl
          | true =>
            rw [gateContTail_belongs_iff hC hp] at hbel
            obtain ⟨g2, hfc, hst⟩ := hbel
            have := (stDelGate1_bounds C hp hg).1
            have := (stDelGate0_bounds C hp (findGateContConsumer_gt hC hfc).2.1).2.1; omega
        dsimp only
        rw [waitingAt_arrivalsFrom_sorted C (stDelGate1 C D.p g) (D.p * 900 * netE C + t) v [stGate C D.p g1]]
        · rw [List.filterMap_cons, List.filterMap_nil,
            hAux _ (by unfold stGate; omega) (stGate_bounds C hp hg1Lt).2.2,
            gate_cur_filter_probe hC hP D o hg1Lt hfp (by simp) hbDG1 hneCont]
          change _ = _ ++ extAt (compileNetwork C) (stDelGate1 C D.p g) (D.p * 900 * netE C + t)
          rw [hExtNil, List.append_nil]; unfold singleTape
          by_cases c0 : t = gateBase C g1 + (if D.pv g1 = true then 6 else 16)
          · rw [if_pos ⟨rfl, c0⟩, if_pos c0]
          · rw [if_neg (fun h => c0 h.2), if_neg c0]
        · exact List.pairwise_singleton _ _
        · intro q hq; rw [List.mem_singleton.mp hq]; exact (stGate_bounds C hp hg1Lt).2.2
        · intro s' hs' hns' j hc
          refine hOther s' hs' (fun _ g1' _ hsp' => ?_) j hc
          rw [List.getElem?_eq_getElem hg, hsp] at hsp'; cases hsp'
          exact fun h => hns' (by simp [h])
      | const1 =>
        dsimp only
        rw [waitingAt_arrivalsFrom_sorted C (stDelGate1 C D.p g) (D.p * 900 * netE C + t) v []]
        · change [] = [] ++ extAt (compileNetwork C) (stDelGate1 C D.p g) (D.p * 900 * netE C + t)
          rw [hExtNil]; rfl
        · exact List.Pairwise.nil
        · intro _ h; cases h
        · intro s' hs' _ j hc
          refine hOther s' hs' (fun _ _ _ hsp' => ?_) j hc
          rw [List.getElem?_eq_getElem hg, hsp] at hsp'; cases hsp'
      | unary _ =>
        dsimp only
        rw [waitingAt_arrivalsFrom_sorted C (stDelGate1 C D.p g) (D.p * 900 * netE C + t) v []]
        · change [] = [] ++ extAt (compileNetwork C) (stDelGate1 C D.p g) (D.p * 900 * netE C + t)
          rw [hExtNil]; rfl
        · exact List.Pairwise.nil
        · intro _ h; cases h
        · intro s' hs' _ j hc
          refine hOther s' hs' (fun _ _ _ hsp' => ?_) j hc
          rw [List.getElem?_eq_getElem hg, hsp] at hsp'; cases hsp'
    · rw [if_neg hpe]
      rw [waitingAt_arrivalsFrom_sorted C (stDelGate1 C p' g) (D.p * 900 * netE C + t) v []]
      · change [] = [] ++ extAt (compileNetwork C) (stDelGate1 C p' g) (D.p * 900 * netE C + t)
        rw [hExtNil]; rfl
      · exact List.Pairwise.nil
      · intro _ h; cases h
      · intro s' hs' _ j hc
        exact hOther s' hs' (fun h => absurd h hpe) j hc
private theorem auxFeed_routing_delRelP {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) (v : ℕ → List Service) {p' k j t : ℕ}
    (hp' : p' < 2) (hk : k < 2 * C.nRegs) (hj : j < 3) (ht : t < 900 * netE C)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2)
    (hMain : ∀ k' < 2 * C.nRegs, ∀ jb,
      completed (stMain C k') (v (stMain C k')) = some jb →
      belongs (compileNetwork C) (stDelRelP C p' k j) jb = false)
    (hDet : ∀ k' < 2 * C.nRegs,
      (completed (stDet C k') (v (stDet C k'))).filter (belongs (compileNetwork C) (stDelRelP C p' k j)) =
        if t = netE C + (if D.ri (k' / 2) (decide (k' % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k'))).filter (belongs (compileNetwork C) (stDelRelP C p' k j))
        else none) :
    auxTape C D (stDelRelP C p' k j) t =
      waitingAt (compileNetwork C) (stDelRelP C p' k j) (arrivalsFrom (compileNetwork C) (D.p * 900 * netE C + t) v) := by
  have he := netE_ge C
  have hp := D.hp
  have hs1 : 4 * C.nRegs ≤ stDelRelP C p' k j := le_trans (by omega) (stDelRelP_bounds C hp' hk hj).1
  have hNoMainDet := noMainDet_aux hC D v hMain hDet
  · have hpk : p' * (2 * C.nRegs) + k < 4 * C.nRegs := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm1 : ((p' * (2 * C.nRegs) + k) * 3 + j) / 3 = p' * (2 * C.nRegs) + k := by omega
    have hdm2 : ((p' * (2 * C.nRegs) + k) * 3 + j) % 3 = j := by omega
    have hdm3 := div_mod_two_mul (p := p') hk
    have htape : auxTape C D (stDelRelP C p' k j) t =
        if p' = D.p then
          let gj := relPGateOf C k j
          singleTape (gateBase C gj + if D.pv gj then 6 else 16) [clsDelRelP C p' k j, clsRelPIn C p' k j] true t
        else [] := by
      unfold auxTape stDelRelP
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_pos (by omega),
        show 12 * C.nRegs + 6 * C.gates.length + (p' * (2 * C.nRegs) + k) * 3 + j -
          (12 * C.nRegs + 6 * C.gates.length) = (p' * (2 * C.nRegs) + k) * 3 + j by omega]
      simp only [hdm1, hdm2, hdm3.1, hdm3.2]
    rw [htape]
    have hExtNil : extAt (compileNetwork C) (stDelRelP C p' k j) (D.p * 900 * netE C + t) = [] :=
      extAt_delay C (by unfold stDelRelP; omega) _
    have hOther : ∀ s' < numStations C,
        (p' = D.p → s' ≠ stGate C D.p (relPGateOf C k j)) →
        ∀ jb, completed s' (v s') = some jb → belongs (compileNetwork C) (stDelRelP C p' k j) jb = false := by
      intro s' hs' hnot jb hc
      by_cases hlt : s' < 4 * C.nRegs
      · exact hNoMainDet s' hlt (fun k' hk' _ => by
          have := (stDelRelP_bounds C hp' hk hj).1; have := (stDelGate0_bounds C hp (hC.2.2.2.2.2.2.2.2.2.2 k' hk').1).2.1; omega) jb hc
      · rw [hAux s' (by omega) hs'] at hc
        cases hb : belongs (compileNetwork C) (stDelRelP C p' k j) jb with
        | false => rfl
        | true =>
          exfalso
          have hB := stDelRelP_bounds C hp' hk hj
          rcases auxFeed_belongs_aux_table hC hP D o (by omega) hs' hs1 ht hc hb with
            ⟨k', _, hk', _, _, hst⟩ | ⟨k', hk', _, hst⟩ | ⟨g', hg', _, hst⟩ |
            ⟨g', _, hg', _, _, hst, _⟩ | ⟨i, _, hi, _, _, _, hst⟩ |
            ⟨g', _, hg', _, _, _, hst⟩ | ⟨k2, j2, hk2, hj2, rfl, hst⟩ | ⟨k', _, hk', _, _, _, hst⟩
          · have := (stRelP_bounds C hp hk').2; omega
          · have := (stRelQ_bounds C hp hk').2; omega
          · have := (stGate_bounds C hp hg').2.1; omega
          · have := (stDelGate0_bounds C hp hg').2.1; omega
          · have := (stDelGate0_bounds C (p := 1 - D.p) (by omega) (hC.2.2.2.2.2.2.2.2.2.1 i hi).1).2.1; omega
          · have := (stDelGate1_bounds C hp hg').2.1; omega
          · have hpEq : p' = D.p := by
              unfold stDelRelP at hst
              rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;>
                rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> simp [h0] at hst <;> omega
            have hkj : k2 = k ∧ j2 = j := by subst hpEq; unfold stDelRelP at hst; omega
            rcases hkj with ⟨rfl, rfl⟩; exact hnot hpEq rfl
          · have := (stDelRelQ_bounds C hp hk').1; omega
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl]
      set gj := relPGateOf C k j
      have hgjLt := relPGateOf_lt hC hk j
      have hfp := followProbe_eq_relP hC D.p hk hj (rfl : relPGateOf C k j = gj)
      have hiDRP := clsDelRelP_info C hp hk hj
      have hbDRP : belongs (compileNetwork C) (stDelRelP C D.p k j) [clsDelRelP C D.p k j, clsRelPIn C D.p k j] = true := by
        simp [belongs, compileNetwork_station C hiDRP.1, hiDRP.2]
      have hneCont : belongs (compileNetwork C) (stDelRelP C D.p k j) (gateContTail C D.p gj) = false := by
        cases hbel : belongs (compileNetwork C) (stDelRelP C D.p k j) (gateContTail C D.p gj) with
        | false => rfl
        | true =>
          rw [gateContTail_belongs_iff hC hp] at hbel
          obtain ⟨g2, hfc, hst⟩ := hbel
          have := (stDelRelP_bounds C hp hk hj).1
          have := (stDelGate0_bounds C hp (findGateContConsumer_gt hC hfc).2.1).2.1; omega
      rw [waitingAt_arrivalsFrom_sorted C (stDelRelP C D.p k j) (D.p * 900 * netE C + t) v [stGate C D.p gj]]
      · rw [List.filterMap_cons, List.filterMap_nil,
          hAux _ (by unfold stGate; omega) (stGate_bounds C hp hgjLt).2.2,
          gate_cur_filter_probe hC hP D o hgjLt hfp (by simp) hbDRP hneCont]
        change _ = _ ++ extAt (compileNetwork C) (stDelRelP C D.p k j) (D.p * 900 * netE C + t)
        rw [hExtNil, List.append_nil]; unfold singleTape
        by_cases c0 : t = gateBase C gj + (if D.pv gj = true then 6 else 16)
        · rw [if_pos ⟨rfl, c0⟩, if_pos c0]
        · rw [if_neg (fun h => c0 h.2), if_neg c0]
      · exact List.pairwise_singleton _ _
      · intro q hq; rw [List.mem_singleton.mp hq]; exact (stGate_bounds C hp hgjLt).2.2
      · intro s' hs' hns' jb hc
        exact hOther s' hs' (fun _ h => hns' (by simp [h])) jb hc
    · rw [if_neg hpe]
      rw [waitingAt_arrivalsFrom_sorted C (stDelRelP C p' k j) (D.p * 900 * netE C + t) v []]
      · change [] = [] ++ extAt (compileNetwork C) (stDelRelP C p' k j) (D.p * 900 * netE C + t)
        rw [hExtNil]; rfl
      · exact List.Pairwise.nil
      · intro _ h; cases h
      · intro s' hs' _ jb hc
        exact hOther s' hs' (fun h => absurd h hpe) jb hc
private theorem auxFeed_routing_delRelQ {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) (v : ℕ → List Service) {p' k t : ℕ}
    (hp' : p' < 2) (hk : k < 2 * C.nRegs) (ht : t < 900 * netE C)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2)
    (hMain : ∀ k' < 2 * C.nRegs, ∀ jb,
      completed (stMain C k') (v (stMain C k')) = some jb →
      belongs (compileNetwork C) (stDelRelQ C p' k) jb = false)
    (hDet : ∀ k' < 2 * C.nRegs,
      (completed (stDet C k') (v (stDet C k'))).filter (belongs (compileNetwork C) (stDelRelQ C p' k)) =
        if t = netE C + (if D.ri (k' / 2) (decide (k' % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k'))).filter (belongs (compileNetwork C) (stDelRelQ C p' k))
        else none) :
    auxTape C D (stDelRelQ C p' k) t =
      waitingAt (compileNetwork C) (stDelRelQ C p' k) (arrivalsFrom (compileNetwork C) (D.p * 900 * netE C + t) v) := by
  have he := netE_ge C
  have hp := D.hp
  have hs1 : 4 * C.nRegs ≤ stDelRelQ C p' k := le_trans (by omega) (stDelRelQ_bounds C hp' hk).1
  have hNoMainDet := noMainDet_aux hC D v hMain hDet
  · have hpk : p' * (2 * C.nRegs) + k < 4 * C.nRegs := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hk
    have htape : auxTape C D (stDelRelQ C p' k) t =
        if p' = D.p then
          let gq := C.relQOut[k]?.getD 0
          singleTape (gateBase C gq + if D.pv gq then 6 else 16) [clsDelRelQ C p' k, clsRelQIn C p' k] true t
        else [] := by
      unfold auxTape stDelRelQ
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
        if_neg (by omega), if_neg (by omega),
        show 24 * C.nRegs + 6 * C.gates.length + p' * (2 * C.nRegs) + k -
          (24 * C.nRegs + 6 * C.gates.length) = p' * (2 * C.nRegs) + k by omega]
      simp only [hdm.1, hdm.2]
    rw [htape]
    have hExtNil : extAt (compileNetwork C) (stDelRelQ C p' k) (D.p * 900 * netE C + t) = [] :=
      extAt_delay C (by unfold stDelRelQ; omega) _
    set gq := C.relQOut[k]?.getD 0
    have hkLen : k < C.relQOut.length := by rw [hC.2.2.1]; exact hk
    have hgqSome : C.relQOut[k]? = some gq := by simp [gq, List.getElem?_eq_getElem hkLen]
    have hgqLt : gq < C.gates.length := hC.2.2.2.2.2.2.2.2.1 gq (by
      rw [show gq = C.relQOut[k] by simp [gq, List.getElem?_eq_getElem hkLen]]
      exact List.getElem_mem hkLen)
    have hOther : ∀ s' < numStations C,
        (p' = D.p → s' ≠ stGate C D.p gq) →
        ∀ jb, completed s' (v s') = some jb → belongs (compileNetwork C) (stDelRelQ C p' k) jb = false := by
      intro s' hs' hnot jb hc
      by_cases hlt : s' < 4 * C.nRegs
      · exact hNoMainDet s' hlt (fun k' hk' _ => by
          have := (stDelRelQ_bounds C hp' hk).1; have := (stDelGate0_bounds C hp (hC.2.2.2.2.2.2.2.2.2.2 k' hk').1).2.1; omega) jb hc
      · rw [hAux s' (by omega) hs'] at hc
        cases hb : belongs (compileNetwork C) (stDelRelQ C p' k) jb with
        | false => rfl
        | true =>
          exfalso
          have hB := stDelRelQ_bounds C hp' hk
          rcases auxFeed_belongs_aux_table hC hP D o (by omega) hs' hs1 ht hc hb with
            ⟨k', _, hk', _, _, hst⟩ | ⟨k', hk', _, hst⟩ | ⟨g', hg', _, hst⟩ |
            ⟨g', _, hg', _, _, hst, _⟩ | ⟨i, _, hi, _, _, _, hst⟩ |
            ⟨g', _, hg', _, _, _, hst⟩ | ⟨k2, j2, hk2, hj2, _, hst⟩ | ⟨k2, g0, hk2, _, hrel, rfl, hst⟩
          · have := (stRelP_bounds C hp hk').2; omega
          · have := (stRelQ_bounds C hp hk').2; omega
          · have := (stGate_bounds C hp hg').2.1; omega
          · have := (stDelGate0_bounds C hp hg').2.1; omega
          · have := (stDelGate0_bounds C (p := 1 - D.p) (by omega) (hC.2.2.2.2.2.2.2.2.2.1 i hi).1).2.1; omega
          · have := (stDelGate1_bounds C hp hg').2.1; omega
          · have := (stDelRelP_bounds C hp hk2 hj2).2.1; omega
          · have hpEq : p' = D.p := by
              unfold stDelRelQ at hst
              rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;>
                rcases (show D.p = 0 ∨ D.p = 1 by omega) with h0 | h0 <;> simp [h0] at hst <;> omega
            have hkEq : k2 = k := by subst hpEq; unfold stDelRelQ at hst; omega
            subst hkEq
            have hEq : g0 = gq := Option.some.inj (hrel.symm.trans hgqSome)
            exact hnot hpEq (congrArg (stGate C D.p) hEq)
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl]
      have hfp := followProbe_eq_relQ hC D.p hk hgqSome
      have hiDRQ := clsDelRelQ_info C hp hk
      have hbDRQ : belongs (compileNetwork C) (stDelRelQ C D.p k) [clsDelRelQ C D.p k, clsRelQIn C D.p k] = true := by
        simp [belongs, compileNetwork_station C hiDRQ.1, hiDRQ.2]
      have hneCont : belongs (compileNetwork C) (stDelRelQ C D.p k) (gateContTail C D.p gq) = false := by
        cases hbel : belongs (compileNetwork C) (stDelRelQ C D.p k) (gateContTail C D.p gq) with
        | false => rfl
        | true =>
          rw [gateContTail_belongs_iff hC hp] at hbel
          obtain ⟨g2, hfc, hst⟩ := hbel
          have := (stDelRelQ_bounds C hp hk).1
          have := (stDelGate0_bounds C hp (findGateContConsumer_gt hC hfc).2.1).2.1; omega
      rw [waitingAt_arrivalsFrom_sorted C (stDelRelQ C D.p k) (D.p * 900 * netE C + t) v [stGate C D.p gq]]
      · rw [List.filterMap_cons, List.filterMap_nil,
          hAux _ (by unfold stGate; omega) (stGate_bounds C hp hgqLt).2.2,
          gate_cur_filter_probe hC hP D o hgqLt hfp (by simp) hbDRQ hneCont]
        change _ = _ ++ extAt (compileNetwork C) (stDelRelQ C D.p k) (D.p * 900 * netE C + t)
        rw [hExtNil, List.append_nil]; unfold singleTape
        by_cases c0 : t = gateBase C gq + (if D.pv gq = true then 6 else 16)
        · rw [if_pos ⟨rfl, c0⟩, if_pos c0]
        · rw [if_neg (fun h => c0 h.2), if_neg c0]
      · exact List.pairwise_singleton _ _
      · intro q hq; rw [List.mem_singleton.mp hq]; exact (stGate_bounds C hp hgqLt).2.2
      · intro s' hs' hns' jb hc
        exact hOther s' hs' (fun _ h => hns' (by simp [h])) jb hc
    · rw [if_neg hpe]
      rw [waitingAt_arrivalsFrom_sorted C (stDelRelQ C p' k) (D.p * 900 * netE C + t) v []]
      · change [] = [] ++ extAt (compileNetwork C) (stDelRelQ C p' k) (D.p * 900 * netE C + t)
        rw [hExtNil]; rfl
      · exact List.Pairwise.nil
      · intro _ h; cases h
      · intro s' hs' _ jb hc
        exact hOther s' hs' (fun h => absurd h hpe) jb hc

/-- Exact routing closure for ALL 7 auxiliary station families (`4 * C.nRegs ≤ s < numStations C`)
at every tick `t < 900 * netE C` of frame parity `D.p`, under either `EventOrder`. -/
theorem auxFeed_routing_closed {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) (v : ℕ → List Service) {s t : ℕ}
    (hs1 : 4 * C.nRegs ≤ s) (hs2 : s < numStations C) (ht : t < 900 * netE C)
    (hAux : ∀ s', 4 * C.nRegs ≤ s' → s' < numStations C → v s' = (auxFeed C D o s' t).2)
    (hMain : ∀ k < 2 * C.nRegs, ∀ j,
      completed (stMain C k) (v (stMain C k)) = some j →
      belongs (compileNetwork C) s j = false)
    (hDet : ∀ k < 2 * C.nRegs,
      (completed (stDet C k) (v (stDet C k))).filter (belongs (compileNetwork C) s) =
        if t = netE C + (if D.ri (k / 2) (decide (k % 2 = 1)) then 21 else 11) then
          (some (delGate0Route C D.p (C.nMem + k))).filter (belongs (compileNetwork C) s)
        else none) :
    auxTape C D s t =
      waitingAt (compileNetwork C) s (arrivalsFrom (compileNetwork C) (D.p * 900 * netE C + t) v) := by
  by_cases h1 : s < 8 * C.nRegs
  · obtain ⟨p', k, hp', hk, rfl⟩ := eq_stRelP_of_range hs1 h1
    exact auxFeed_routing_relP hC hP D o v hp' hk ht hAux hMain hDet
  by_cases h2 : s < 12 * C.nRegs
  · obtain ⟨p', k, hp', hk, rfl⟩ := eq_stRelQ_of_range (by omega) h2
    exact auxFeed_routing_relQ hC hP D o v hp' hk ht hAux hMain hDet
  by_cases h3 : s < 12 * C.nRegs + 2 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stGate_of_range (by omega) h3
    exact auxFeed_routing_gate hC hP D o v hp' hg ht hAux hMain hDet
  by_cases h4 : s < 12 * C.nRegs + 4 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stDelGate0_of_range (by omega) h4
    exact auxFeed_routing_delGate0 hC hP D o v hp' hg ht hAux hMain hDet
  by_cases h5 : s < 12 * C.nRegs + 6 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stDelGate1_of_range (by omega) h5
    exact auxFeed_routing_delGate1 hC hP D o v hp' hg ht hAux hMain hDet
  by_cases h6 : s < 24 * C.nRegs + 6 * C.gates.length
  · obtain ⟨p', k, j, hp', hk, hj, rfl⟩ := eq_stDelRelP_of_range (by omega) h6
    exact auxFeed_routing_delRelP hC hP D o v hp' hk hj ht hAux hMain hDet
  · obtain ⟨p', k, hp', hk, rfl⟩ := eq_stDelRelQ_of_range (by omega) hs2
    exact auxFeed_routing_delRelQ hC hP D o v hp' hk ht hAux hMain hDet

#print axioms auxFeed_delGate0_prev_none
#print axioms auxFeed_delGate0_cur_mem_completed
#print axioms auxFeed_delGate0_cur_nonmem_completed
#print axioms auxFeed_delGate1_completed
#print axioms auxFeed_delRelP_completed
#print axioms auxFeed_delRelQ_completed
#print axioms auxFeed_belongs_aux_table
#print axioms auxFeed_routing_closed

end QueueCircuit
