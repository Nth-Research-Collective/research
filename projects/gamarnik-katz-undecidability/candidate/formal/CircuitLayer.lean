import CircuitRouting

namespace QueueCircuit

open Challenge QueueLocal QueueController

/-! ### 1. `GateCircuit.PresentWF`, `lowerSLP_presentWF`, and `evalGates_at` -/

/-- Structural presence invariant satisfied by every circuit built by `lowerSLP`:
- `.mem i` appears only at gate `i < C.nMem`;
- `.report r side` appears only at gate `C.nMem + (2 * r + side)`;
- `.gateCont g0` only references a unary gate with `C.nMem ≤ g0`.
Hence every gate `g ≥ C.nMem` always has present input(s), even in Frame 0 (`mp = false`). -/
def GateCircuit.PresentWF (C : GateCircuit) : Prop :=
  ∀ g (hg : g < C.gates.length), match C.gates[g] with
  | .unary (.mem i) => i < C.nMem ∧ g = i
  | .unary (.report r side) => r < C.nRegs ∧ g = C.nMem + (2 * r + if side then 1 else 0)
  | .unary (.gateCont g0) => C.nMem ≤ g0 ∧ ∃ src, C.gates[g0]? = some (.unary src)
  | _ => True

private def CurPresent (nMem : ℕ) (gs : List GateSpec) (cur : List Origin) : Prop :=
  ∀ o ∈ cur, match o with
  | .gateProbe _ => True
  | .gateCont g0 => nMem ≤ g0 ∧ ∃ src, gs[g0]? = some (.unary src)
  | _ => False

private def GatesPresent (nMem nRegs : ℕ) (gs : List GateSpec) : Prop :=
  ∀ g (hg : g < gs.length), match gs[g] with
  | .unary (.mem i) => i < nMem ∧ g = i
  | .unary (.report r side) => r < nRegs ∧ g = nMem + (2 * r + if side then 1 else 0)
  | .unary (.gateCont g0) => nMem ≤ g0 ∧ ∃ src, gs[g0]? = some (.unary src)
  | _ => True

private theorem gatesPresent_append_unary {nMem nRegs : ℕ} {gs : List GateSpec} {o : Origin}
    (hG : GatesPresent nMem nRegs gs)
    (ho : match o with
      | .gateProbe _ => True
      | .gateCont g0 => nMem ≤ g0 ∧ ∃ src, gs[g0]? = some (.unary src)
      | _ => False) :
    GatesPresent nMem nRegs (gs ++ [.unary o]) := by
  intro g hg
  simp only [List.length_append, List.length_cons, List.length_nil] at hg
  by_cases hlt : g < gs.length
  · rw [List.getElem_append_left hlt]
    have hprev := hG g hlt
    cases hsp : gs[g] with
    | const1 => trivial
    | nor _ _ => trivial
    | unary src =>
      rw [hsp] at hprev
      cases src with
      | mem i => exact hprev
      | report r side => exact hprev
      | gateProbe _ => trivial
      | gateCont g0 =>
        obtain ⟨hge, s0, hs0⟩ := hprev
        refine ⟨hge, s0, ?_⟩
        have hg0 : g0 < gs.length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hs0; cases hs0
        rw [List.getElem?_append_left hg0]; exact hs0
  · have heq : g = gs.length := by omega
    subst heq
    rw [List.getElem_append_right (le_refl _)]
    simp only [Nat.sub_self, List.getElem_cons_zero]
    cases o with
    | mem _ => exact ho.elim
    | report _ _ => exact ho.elim
    | gateProbe _ => trivial
    | gateCont g0 =>
      obtain ⟨hge, s0, hs0⟩ := ho
      refine ⟨hge, s0, ?_⟩
      have hg0 : g0 < gs.length := by
        by_contra hc; rw [List.getElem?_eq_none (by omega)] at hs0; cases hs0
      rw [List.getElem?_append_left hg0]; exact hs0

private theorem gatesPresent_append_const1 {nMem nRegs : ℕ} {gs : List GateSpec}
    (hG : GatesPresent nMem nRegs gs) :
    GatesPresent nMem nRegs (gs ++ [.const1]) := by
  intro g hg
  simp only [List.length_append, List.length_cons, List.length_nil] at hg
  by_cases hlt : g < gs.length
  · rw [List.getElem_append_left hlt]
    have hprev := hG g hlt
    cases hsp : gs[g] with
    | const1 => trivial
    | nor _ _ => trivial
    | unary src =>
      rw [hsp] at hprev
      cases src with
      | mem i => exact hprev
      | report r side => exact hprev
      | gateProbe _ => trivial
      | gateCont g0 =>
        obtain ⟨hge, s0, hs0⟩ := hprev
        have hg0 : g0 < gs.length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hs0; cases hs0
        exact ⟨hge, s0, by rw [List.getElem?_append_left hg0]; exact hs0⟩
  · have heq : g = gs.length := by omega
    subst heq
    rw [List.getElem_append_right (le_refl _)]
    simp

private theorem gatesPresent_append_nor {nMem nRegs : ℕ} {gs : List GateSpec} {g0 g1 : ℕ}
    (hG : GatesPresent nMem nRegs gs) :
    GatesPresent nMem nRegs (gs ++ [.nor (.gateProbe g0) (.gateProbe g1)]) := by
  intro g hg
  simp only [List.length_append, List.length_cons, List.length_nil] at hg
  by_cases hlt : g < gs.length
  · rw [List.getElem_append_left hlt]
    have hprev := hG g hlt
    cases hsp : gs[g] with
    | const1 => trivial
    | nor _ _ => trivial
    | unary src =>
      rw [hsp] at hprev
      cases src with
      | mem i => exact hprev
      | report r side => exact hprev
      | gateProbe _ => trivial
      | gateCont gc =>
        obtain ⟨hge, s0, hs0⟩ := hprev
        have hgc : gc < gs.length := by
          by_contra hc; rw [List.getElem?_eq_none (by omega)] at hs0; cases hs0
        exact ⟨hge, s0, by rw [List.getElem?_append_left hgc]; exact hs0⟩
  · have heq : g = gs.length := by omega
    subst heq
    rw [List.getElem_append_right (le_refl _)]
    simp

private theorem curPresent_append_gs {nMem : ℕ} {gs ext : List GateSpec} {cur : List Origin}
    (hC : CurPresent nMem gs cur) : CurPresent nMem (gs ++ ext) cur := by
  intro o ho
  have hp := hC o ho
  cases o with
  | mem _ => exact hp.elim
  | report _ _ => exact hp.elim
  | gateProbe _ => trivial
  | gateCont g0 =>
    obtain ⟨hge, s0, hs0⟩ := hp
    have hg0 : g0 < gs.length := by
      by_contra hc; rw [List.getElem?_eq_none (by omega)] at hs0; cases hs0
    exact ⟨hge, s0, by rw [List.getElem?_append_left hg0]; exact hs0⟩

private theorem tapWire_present {nMem nRegs : ℕ} {gs : List GateSpec} {cur : List Origin} {w : ℕ}
    (hLen : nMem ≤ gs.length) (hw : w < cur.length)
    (hG : GatesPresent nMem nRegs gs) (hCur : CurPresent nMem gs cur) :
    let r := tapWire gs cur w
    nMem ≤ r.1.length ∧ r.2.1.length = cur.length ∧
    GatesPresent nMem nRegs r.1 ∧ CurPresent nMem r.1 r.2.1 := by
  unfold tapWire
  dsimp only
  have hoMem : cur[w]?.getD (.mem 0) ∈ cur := by
    rw [List.getElem?_eq_getElem hw]; exact List.getElem_mem hw
  have hoP := hCur _ hoMem
  have hG1 : GatesPresent nMem nRegs (gs ++ [.unary (cur[w]?.getD (.mem 0))]) :=
    gatesPresent_append_unary hG hoP
  have hG2 : GatesPresent nMem nRegs (gs ++ [.unary (cur[w]?.getD (.mem 0)), .unary (.gateProbe gs.length)]) := by
    have heq : gs ++ [.unary (cur[w]?.getD (.mem 0)), .unary (.gateProbe gs.length)] =
        (gs ++ [.unary (cur[w]?.getD (.mem 0))]) ++ [.unary (.gateProbe gs.length)] := by simp
    rw [heq]
    exact gatesPresent_append_unary hG1 trivial
  refine ⟨by simp; omega, by simp, hG2, ?_⟩
  intro o ho
  rcases List.mem_or_eq_of_mem_set ho with hold | rfl
  · exact curPresent_append_gs hCur o hold
  · refine ⟨hLen, cur[w]?.getD (.mem 0), ?_⟩
    rw [List.getElem?_append_right (le_refl _)]
    simp

theorem lowerSLP_presentWF (S : SLP) (hS : S.WF) : (lowerSLP S).PresentWF := by
  unfold lowerSLP
  set gMem := (List.range S.nMem).map fun i => GateSpec.unary (.mem i)
  set gRep := (List.range (2 * S.nRegs)).map fun k => GateSpec.unary (.report (k / 2) (k % 2 == 1))
  set gMemPos := (List.range S.nMem).map fun i => GateSpec.unary (.gateProbe i)
  set gs0 := gMem ++ gRep ++ gMemPos
  set cur0 : List Origin :=
    (List.range S.nMem).map (fun i => Origin.gateProbe (S.nIn + i)) ++
    (List.range (2 * S.nRegs)).map (fun k => Origin.gateProbe (S.nMem + k))
  have hLen0 : S.nMem ≤ gs0.length := by simp [gs0, gMem, gRep, gMemPos]
  have hCurLen0 : cur0.length = S.nIn := by
    simp [cur0, SLP.nIn]
  have hG0 : GatesPresent S.nMem S.nRegs gs0 := by
    intro g hg
    by_cases h1 : g < S.nMem
    · have hget : gs0[g] = GateSpec.unary (.mem g) := by
        simp only [gs0, List.append_assoc]
        rw [List.getElem_append_left (by simp [gMem]; omega)]
        simp [gMem]
      rw [hget]; exact ⟨h1, rfl⟩
    · by_cases h2 : g < S.nMem + 2 * S.nRegs
      · have hget : gs0[g] = GateSpec.unary (.report ((g - S.nMem) / 2) ((g - S.nMem) % 2 == 1)) := by
          simp only [gs0]
          rw [List.getElem_append_left (by simp [gMem, gRep]; omega)]
          rw [List.getElem_append_right (by simp [gMem]; omega)]
          simp [gMem, gRep]
        rw [hget]
        refine ⟨by omega, ?_⟩
        by_cases hmod : (g - S.nMem) % 2 = 1
        · simp [hmod]; omega
        · have hmod0 : (g - S.nMem) % 2 = 0 := by omega
          simp [hmod0]; omega
      · have hget : gs0[g] = GateSpec.unary (.gateProbe (g - (S.nMem + 2 * S.nRegs))) := by
          simp only [gs0]
          rw [List.getElem_append_right (by simp [gMem, gRep]; omega)]
          simp [gMem, gRep, gMemPos]
        rw [hget]; trivial
  have hCur0 : CurPresent S.nMem gs0 cur0 := by
    intro o ho
    simp only [cur0, List.mem_append, List.mem_map, List.mem_range] at ho
    rcases ho with ⟨i, _, rfl⟩ | ⟨k, _, rfl⟩ <;> trivial
  have hOps : ∀ (ops : List BOp) (gs : List GateSpec) (cur : List Origin),
      S.nMem ≤ gs.length → GatesPresent S.nMem S.nRegs gs → CurPresent S.nMem gs cur →
      opsWF cur.length ops →
      let r := ops.foldl (fun p op => lowerStep p.1 p.2 op) (gs, cur)
      S.nMem ≤ r.1.length ∧ r.2.length = cur.length + ops.length ∧
      GatesPresent S.nMem S.nRegs r.1 ∧ CurPresent S.nMem r.1 r.2 := by
    intro ops
    induction ops with
    | nil => intro gs cur hL hG hCur _; exact ⟨hL, by simp, hG, hCur⟩
    | cons op rest ih =>
      intro gs cur hL hG hCur hIn
      rcases hIn with ⟨hop0, hrest⟩
      have hStep :
          let p1 := lowerStep gs cur op
          S.nMem ≤ p1.1.length ∧ p1.2.length = cur.length + 1 ∧
          GatesPresent S.nMem S.nRegs p1.1 ∧ CurPresent S.nMem p1.1 p1.2 := by
        cases op with
        | const1 =>
          simp only [lowerStep]
          refine ⟨by simp; omega, by simp, gatesPresent_append_const1 hG, ?_⟩
          intro o ho
          rcases List.mem_append.mp ho with h | h
          · exact curPresent_append_gs hCur o h
          · simp only [List.mem_singleton] at h; subst h; trivial
        | not w =>
          have hw : w < cur.length := hop0
          obtain ⟨hL1, hCL1, hG1, hCur1⟩ := tapWire_present hL hw hG hCur
          simp only [lowerStep]
          refine ⟨by simp; omega, by simp [hCL1], gatesPresent_append_unary hG1 trivial, ?_⟩
          intro o ho
          rcases List.mem_append.mp ho with h | h
          · exact curPresent_append_gs hCur1 o h
          · simp only [List.mem_singleton] at h; subst h; trivial
        | nor w0 w1 =>
          have hw0 : w0 < cur.length := hop0.1
          have hw1 : w1 < cur.length := hop0.2
          obtain ⟨hL1, hCL1, hG1, hCur1⟩ := tapWire_present hL hw0 hG hCur
          have hw1' : w1 < (tapWire gs cur w0).2.1.length := by rw [hCL1]; exact hw1
          obtain ⟨hL2, hCL2, hG2, hCur2⟩ := tapWire_present hL1 hw1' hG1 hCur1
          simp only [lowerStep]
          refine ⟨by simp; exact Nat.le_trans hL2 (Nat.le_succ _), by simp [hCL2, hCL1], gatesPresent_append_nor hG2, ?_⟩
          intro o ho
          rcases List.mem_append.mp ho with h | h
          · exact curPresent_append_gs hCur2 o h
          · simp only [List.mem_singleton] at h; subst h; trivial
      simp only [List.foldl_cons]
      obtain ⟨hL', hCL', hG', hCur'⟩ := ih (lowerStep gs cur op).1 (lowerStep gs cur op).2
        hStep.1 hStep.2.2.1 hStep.2.2.2 (by rw [hStep.2.1]; exact hrest)
      exact ⟨hL', by rw [hCL', hStep.2.1]; simp; omega, hG', hCur'⟩
  have h1 := hOps S.ops gs0 cur0 hLen0 hG0 hCur0 (by rw [hCurLen0]; exact hS.1)
  have hTapList : ∀ (ws : List ℕ) (gs : List GateSpec) (cur : List Origin) (outs : List ℕ),
      S.nMem ≤ gs.length → GatesPresent S.nMem S.nRegs gs → CurPresent S.nMem gs cur →
      (∀ w ∈ ws, w < cur.length) →
      let r := ws.foldl (fun (acc : List GateSpec × List Origin × List ℕ) w =>
        let (g', c', out) := tapWire acc.1 acc.2.1 w
        (g', c', acc.2.2 ++ [out])) (gs, cur, outs)
      S.nMem ≤ r.1.length ∧ r.2.1.length = cur.length ∧
      GatesPresent S.nMem S.nRegs r.1 ∧ CurPresent S.nMem r.1 r.2.1 := by
    intro ws
    induction ws with
    | nil => intro gs cur outs hL hG hCur _; exact ⟨hL, rfl, hG, hCur⟩
    | cons w rest ih =>
      intro gs cur outs hL hG hCur hIn
      have hw : w < cur.length := hIn w List.mem_cons_self
      obtain ⟨hL1, hCL1, hG1, hCur1⟩ := tapWire_present hL hw hG hCur
      simp only [List.foldl_cons]
      obtain ⟨hL', hCL', hG', hCur'⟩ := ih _ _ _ hL1 hG1 hCur1
        (fun w' hw' => by rw [hCL1]; exact hIn w' (List.mem_cons_of_mem _ hw'))
      exact ⟨hL', by rw [hCL', hCL1], hG', hCur'⟩
  have hTapTrips : ∀ (ts : List (ℕ × ℕ × ℕ)) (gs : List GateSpec) (cur : List Origin)
      (outs : List (ℕ × ℕ × ℕ)),
      S.nMem ≤ gs.length → GatesPresent S.nMem S.nRegs gs → CurPresent S.nMem gs cur →
      (∀ t ∈ ts, t.1 < cur.length ∧ t.2.1 < cur.length ∧ t.2.2 < cur.length) →
      let r := ts.foldl (fun (acc : List GateSpec × List Origin × List (ℕ × ℕ × ℕ)) t =>
        let (g1, c1, o0) := tapWire acc.1 acc.2.1 t.1
        let (g2, c2, o1) := tapWire g1 c1 t.2.1
        let (g3, c3, o2) := tapWire g2 c2 t.2.2
        (g3, c3, acc.2.2 ++ [(o0, o1, o2)])) (gs, cur, outs)
      S.nMem ≤ r.1.length ∧ r.2.1.length = cur.length ∧
      GatesPresent S.nMem S.nRegs r.1 ∧ CurPresent S.nMem r.1 r.2.1 := by
    intro ts
    induction ts with
    | nil => intro gs cur outs hL hG hCur _; exact ⟨hL, rfl, hG, hCur⟩
    | cons t rest ih =>
      intro gs cur outs hL hG hCur hIn
      have ht := hIn t List.mem_cons_self
      obtain ⟨hL1, hCL1, hG1, hCur1⟩ := tapWire_present hL ht.1 hG hCur
      have ht2 : t.2.1 < (tapWire gs cur t.1).2.1.length := by rw [hCL1]; exact ht.2.1
      obtain ⟨hL2, hCL2, hG2, hCur2⟩ := tapWire_present hL1 ht2 hG1 hCur1
      have ht3 : t.2.2 < (tapWire (tapWire gs cur t.1).1 (tapWire gs cur t.1).2.1 t.2.1).2.1.length := by
        rw [hCL2, hCL1]; exact ht.2.2
      obtain ⟨hL3, hCL3, hG3, hCur3⟩ := tapWire_present hL2 ht3 hG2 hCur2
      simp only [List.foldl_cons]
      obtain ⟨hL', hCL', hG', hCur'⟩ := ih _ _ _ hL3 hG3 hCur3 (fun t' ht' => by
        have h' := hIn t' (List.mem_cons_of_mem _ ht')
        rw [hCL3, hCL2, hCL1]; exact h')
      exact ⟨hL', by rw [hCL', hCL3, hCL2, hCL1], hG', hCur'⟩
  have h2 := hTapList S.memOut _ _ [] h1.1 h1.2.2.1 h1.2.2.2 (fun w hw => by
    rw [h1.2.1, hCurLen0]; exact hS.2.2.2.2.1 w hw)
  have h3 := hTapTrips S.relPOut _ _ [] h2.1 h2.2.2.1 h2.2.2.2 (fun t ht => by
    rw [h2.2.1, h1.2.1, hCurLen0]; exact hS.2.2.2.2.2.1 t ht)
  have h4 := hTapList S.relQOut _ _ [] h3.1 h3.2.2.1 h3.2.2.2 (fun w hw => by
    rw [h3.2.1, h2.2.1, h1.2.1, hCurLen0]; exact hS.2.2.2.2.2.2 w hw)
  exact h4.2.2.1

/-- Exact gate-by-gate evaluation equations for `(evalGates mp mi ri C.gates)`. -/
theorem evalGates_at {C : GateCircuit} (hC : C.WF) (mp : Bool) (mi : ℕ → Bool)
    (ri : ℕ → Bool → Bool) {g : ℕ} (hg : g < C.gates.length) :
    let ev := evalGates mp mi ri C.gates
    match C.gates[g] with
    | .const1 => ev.1[g]? = some true ∧ ev.2[g]? = some false
    | .unary src =>
      let v := originEff mp mi ri ev.1 ev.2 src
      ev.1[g]? = some (!v) ∧ ev.2[g]? = some v
    | .nor s0 s1 =>
      let v0 := originEff mp mi ri ev.1 ev.2 s0
      let v1 := originEff mp mi ri ev.1 ev.2 s1
      ev.1[g]? = some (!(v0 || v1)) ∧ ev.2[g]? = some false := by
  dsimp only
  set pref := C.gates.take g
  set suff := C.gates.drop (g + 1)
  have hsplit : C.gates = (pref ++ [C.gates[g]]) ++ suff := by
    have h1 : C.gates.take g ++ C.gates[g] :: C.gates.drop (g + 1) = C.gates := by
      have := List.take_append_drop g C.gates
      have hd : C.gates.drop g = C.gates[g] :: C.gates.drop (g + 1) := List.drop_eq_getElem_cons hg
      rw [hd] at this; exact this
    simp [pref, suff]
  have hprefLen : pref.length = g := List.length_take_of_le (Nat.le_of_lt hg)
  have hlenPref := evalGates_len mp mi ri pref
  have hpre2 := evalGates_append_prefix mp mi ri (pref ++ [C.gates[g]]) suff
  have hsplit2 : C.gates = pref ++ ([C.gates[g]] ++ suff) := by simpa [List.append_assoc] using hsplit
  have hstepEq : evalGates mp mi ri (pref ++ [C.gates[g]]) =
      match C.gates[g] with
      | .const1 => ((evalGates mp mi ri pref).1 ++ [true], (evalGates mp mi ri pref).2 ++ [false])
      | .unary src =>
        let v := originEff mp mi ri (evalGates mp mi ri pref).1 (evalGates mp mi ri pref).2 src
        ((evalGates mp mi ri pref).1 ++ [!v], (evalGates mp mi ri pref).2 ++ [v])
      | .nor s0 s1 =>
        let v0 := originEff mp mi ri (evalGates mp mi ri pref).1 (evalGates mp mi ri pref).2 s0
        let v1 := originEff mp mi ri (evalGates mp mi ri pref).1 (evalGates mp mi ri pref).2 s1
        ((evalGates mp mi ri pref).1 ++ [!(v0 || v1)], (evalGates mp mi ri pref).2 ++ [false]) := by
    rw [evalGates_eq_foldl, List.foldl_append, ← evalGates_eq_foldl]
    cases hsp : C.gates[g] <;> simp [List.foldl_cons, Bool.not_or]
  have hltG : g < (pref ++ [C.gates[g]]).length := by
    rw [List.length_append, hprefLen]; simp
  have hAt1 : (evalGates mp mi ri C.gates).1[g]? =
      (evalGates mp mi ri (pref ++ [C.gates[g]])).1[g]? := by
    conv_lhs => rw [hsplit]
    exact hpre2.1 g hltG
  have hAt2 : (evalGates mp mi ri C.gates).2[g]? =
      (evalGates mp mi ri (pref ++ [C.gates[g]])).2[g]? := by
    conv_lhs => rw [hsplit]
    exact hpre2.2 g hltG
  have hOrig : ∀ o ∈ gateInputs C.gates[g],
      originEff mp mi ri (evalGates mp mi ri C.gates).1 (evalGates mp mi ri C.gates).2 o =
      originEff mp mi ri (evalGates mp mi ri pref).1 (evalGates mp mi ri pref).2 o := by
    intro o ho
    have hlt := hC.2.2.2.2.1 g hg o ho
    conv_lhs => rw [hsplit2]
    exact originEff_append mp mi ri pref ([C.gates[g]] ++ suff) (by rw [hprefLen]; exact hlt)
  cases hsp : C.gates[g] with
  | const1 =>
    rw [hAt1, hAt2, hstepEq, hsp]
    simp [hlenPref.1, hlenPref.2, hprefLen]
  | unary src =>
    have ho := hOrig src (by simp [gateInputs, hsp])
    rw [hAt1, hAt2, hstepEq, hsp]
    simp [hlenPref.1, hlenPref.2, hprefLen, ho]
  | nor s0 s1 =>
    have ho0 := hOrig s0 (by simp [gateInputs, hsp])
    have ho1 := hOrig s1 (by simp [gateInputs, hsp])
    rw [hAt1, hAt2, hstepEq, hsp]
    simp [hlenPref.1, hlenPref.2, hprefLen, ho0, ho1]

/-! ### 2. Frame 0 empty-start local main-station lemmas (`even` and `odd`) -/

private theorem tick_idle_empty (N : Network) (s : ℕ) (o : EventOrder) :
    tickLocal N s o ([], []) [] = ([], []) := by
  cases o <;> rfl

private theorem tick_finish_idle (N : Network) (s : ℕ) (o : EventOrder) (j : Job) :
    tickLocal N s o ([], [⟨s, j, 1⟩]) [] = ([], []) := by
  cases o <;> rfl

private theorem tick_busy_silent (N : Network) (s : ℕ) (o : EventOrder) (w : List Job)
    (j : Job) (r : ℕ) (hr : 1 < r) :
    tickLocal N s o (w, [⟨s, j, r⟩]) [] = (w, [⟨s, j, r - 1⟩]) := by
  simpa using tick_busy N s o w [] j r hr

/-- Frame 0 local tape for an even main station (`side = false`, becomes receiver in Frame 1):
receives `L` at `0`, `H` at `e + 20`, and `P` at `800 * e`. -/
def frame0EvenTape (e : ℕ) (L H P : Job) (t : ℕ) : List Job :=
  if t = 0 then [L] else if t = e + 20 then [H] else if t = 800 * e then [P] else []

def frame0EvenState (s e : ℕ) (L H P : Job) (t : ℕ) : Queues :=
  if t = 0 then ([], [])
  else if t ≤ e then ([], [⟨s, L, e + 1 - t⟩])
  else if t ≤ e + 20 then ([], [])
  else if t ≤ 101 * e + 20 then ([], [⟨s, H, 101 * e + 21 - t⟩])
  else if t ≤ 800 * e then ([], [])
  else ([], [⟨s, P, 1300 * e + 1 - t⟩])

theorem frame0_main_even {N : Network} {s l h p : ℕ} {lt : Job} (o : EventOrder) (e t : ℕ)
    (he : 1000 ≤ e) (ht : t ≤ 900 * e)
    (hls : N.station l = s) (hlS : N.service l = e)
    (hhs : N.station h = s) (hhS : N.service h = 100 * e)
    (hps : N.station p = s) (hpS : N.service p = 500 * e) :
    feed N s o (frame0EvenTape e (l :: lt) [h] [p]) ([], []) t =
      frame0EvenState s e (l :: lt) [h] [p] t := by
  induction t with
  | zero => simp [feed, frame0EvenState]
  | succ t ih =>
    rw [feed, ih (by omega)]
    unfold frame0EvenTape frame0EvenState
    rcases (show t = 0 ∨ (0 < t ∧ t < e) ∨ t = e ∨ (e < t ∧ t < e + 20) ∨ t = e + 20 ∨
        (e + 20 < t ∧ t < 101 * e + 20) ∨ t = 101 * e + 20 ∨ (101 * e + 20 < t ∧ t < 800 * e) ∨
        t = 800 * e ∨ (800 * e < t ∧ t < 900 * e) by omega) with
      rfl | htr | hte | htr | rfl | htr | rfl | htr | rfl | htr
    · simp only [ite_true, show ¬ (1 : ℕ) = 0 by omega, show (1 : ℕ) ≤ e by omega,
        ite_false, show e + 1 - 1 = e by omega]
      rw [← hlS]; exact tick_release_idle N s l lt o hls
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 800 * e by omega,
        show t ≤ e by omega, show ¬ t + 1 = 0 by omega, show t + 1 ≤ e by omega,
        ite_false, ite_true, show e + 1 - (t + 1) = e + 1 - t - 1 by omega]
      exact tick_busy_silent N s o [] (l :: lt) (e + 1 - t) (by omega)
    · rw [hte]
      simp only [show ¬ e = 0 by omega, show ¬ e = e + 20 by omega, show ¬ e = 800 * e by omega,
        le_refl, show ¬ e + 1 = 0 by omega, show ¬ e + 1 ≤ e by omega, show e + 1 ≤ e + 20 by omega,
        ite_false, ite_true, show e + 1 - e = 1 by omega]
      exact tick_finish_idle N s o (l :: lt)
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 800 * e by omega,
        show ¬ t ≤ e by omega, show t ≤ e + 20 by omega, show ¬ t + 1 = 0 by omega,
        show ¬ t + 1 ≤ e by omega, show t + 1 ≤ e + 20 by omega, ite_false, ite_true]
      exact tick_idle_empty N s o
    · simp only [show ¬ e + 20 = 0 by omega, show ¬ e + 20 ≤ e by omega, le_refl,
        show ¬ e + 20 + 1 = 0 by omega, show ¬ e + 20 + 1 ≤ e by omega,
        show ¬ e + 20 + 1 ≤ e + 20 by omega, show e + 20 + 1 ≤ 101 * e + 20 by omega,
        ite_false, ite_true, show 101 * e + 21 - (e + 20 + 1) = 100 * e by omega]
      rw [← hhS]; exact tick_release_idle N s h [] o hhs
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 800 * e by omega,
        show ¬ t ≤ e by omega, show ¬ t ≤ e + 20 by omega, show t ≤ 101 * e + 20 by omega,
        show ¬ t + 1 = 0 by omega, show ¬ t + 1 ≤ e by omega, show ¬ t + 1 ≤ e + 20 by omega,
        show t + 1 ≤ 101 * e + 20 by omega, ite_false, ite_true,
        show 101 * e + 21 - (t + 1) = 101 * e + 21 - t - 1 by omega]
      exact tick_busy_silent N s o [] [h] (101 * e + 21 - t) (by omega)
    · simp only [show ¬ 101 * e + 20 = 0 by omega, show ¬ 101 * e + 20 = e + 20 by omega,
        show ¬ 101 * e + 20 = 800 * e by omega, show ¬ 101 * e + 20 ≤ e by omega,
        show ¬ 101 * e + 20 ≤ e + 20 by omega, le_refl,
        show ¬ 101 * e + 20 + 1 = 0 by omega, show ¬ 101 * e + 20 + 1 ≤ e by omega,
        show ¬ 101 * e + 20 + 1 ≤ e + 20 by omega, show ¬ 101 * e + 20 + 1 ≤ 101 * e + 20 by omega,
        show 101 * e + 20 + 1 ≤ 800 * e by omega, ite_false, ite_true,
        show 101 * e + 21 - (101 * e + 20) = 1 by omega]
      exact tick_finish_idle N s o [h]
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 800 * e by omega,
        show ¬ t ≤ e by omega, show ¬ t ≤ e + 20 by omega, show ¬ t ≤ 101 * e + 20 by omega,
        show t ≤ 800 * e by omega, show ¬ t + 1 = 0 by omega, show ¬ t + 1 ≤ e by omega,
        show ¬ t + 1 ≤ e + 20 by omega, show ¬ t + 1 ≤ 101 * e + 20 by omega,
        show t + 1 ≤ 800 * e by omega, ite_false, ite_true]
      exact tick_idle_empty N s o
    · simp only [show ¬ 800 * e = 0 by omega, show ¬ 800 * e = e + 20 by omega, le_refl,
        show ¬ 800 * e ≤ e by omega, show ¬ 800 * e ≤ e + 20 by omega,
        show ¬ 800 * e ≤ 101 * e + 20 by omega, show ¬ 800 * e + 1 = 0 by omega,
        show ¬ 800 * e + 1 ≤ e by omega, show ¬ 800 * e + 1 ≤ e + 20 by omega,
        show ¬ 800 * e + 1 ≤ 101 * e + 20 by omega, show ¬ 800 * e + 1 ≤ 800 * e by omega,
        ite_false, ite_true, show 1300 * e + 1 - (800 * e + 1) = 500 * e by omega]
      rw [← hpS]; exact tick_release_idle N s p [] o hps
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 800 * e by omega,
        show ¬ t ≤ e by omega, show ¬ t ≤ e + 20 by omega, show ¬ t ≤ 101 * e + 20 by omega,
        show ¬ t ≤ 800 * e by omega, show ¬ t + 1 = 0 by omega, show ¬ t + 1 ≤ e by omega,
        show ¬ t + 1 ≤ e + 20 by omega, show ¬ t + 1 ≤ 101 * e + 20 by omega,
        show ¬ t + 1 ≤ 800 * e by omega, ite_false,
        show 1300 * e + 1 - (t + 1) = 1300 * e + 1 - t - 1 by omega]
      exact tick_busy_silent N s o [] [p] (1300 * e + 1 - t) (by omega)

theorem frame0_even_completed (s e l h p : ℕ) (lt : Job) (hlt : lt ≠ []) (he : 1000 ≤ e)
    {t : ℕ} (ht : t ≤ 900 * e) :
    completed s (frame0EvenState s e (l :: lt) [h] [p] t).2 =
      if t = e then some lt else none := by
  unfold frame0EvenState
  by_cases h0 : t = 0
  · subst h0; simp [completed, show (0 : ℕ) ≠ e by omega]
  by_cases h1 : t ≤ e
  · rw [if_neg h0, if_pos h1]
    by_cases heq : t = e
    · subst heq; simp [completed, List.isEmpty_iff, hlt]
    · simp [completed, show e + 1 - t ≠ 1 by omega, heq]
  by_cases h2 : t ≤ e + 20
  · rw [if_neg h0, if_neg h1, if_pos h2, if_neg (by omega)]; rfl
  by_cases h3 : t ≤ 101 * e + 20
  · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg (by omega)]
    simp [completed]
  by_cases h4 : t ≤ 800 * e
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg (by omega)]; rfl
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg (by omega)]
    simp [completed]

/-- Frame 0 local tape for an odd main station (`side = true`, becomes sender in Frame 1):
receives `L` at `0`, `H` at `e + 20`, and `Q` at `50 * e`. -/
def frame0OddTape (e : ℕ) (L H Q : Job) (t : ℕ) : List Job :=
  if t = 0 then [L] else if t = e + 20 then [H] else if t = 50 * e then [Q] else []

def frame0OddState (s e : ℕ) (L H Q : Job) (t : ℕ) : Queues :=
  if t = 0 then ([], [])
  else if t ≤ e then ([], [⟨s, L, e + 1 - t⟩])
  else if t ≤ e + 20 then ([], [])
  else if t ≤ 50 * e then ([], [⟨s, H, 101 * e + 21 - t⟩])
  else if t ≤ 101 * e + 20 then ([Q], [⟨s, H, 101 * e + 21 - t⟩])
  else if t ≤ 301 * e + 20 then ([], [⟨s, Q, 301 * e + 21 - t⟩])
  else ([], [])

theorem frame0_main_odd {N : Network} {s l h q : ℕ} {lt : Job} (o : EventOrder) (e t : ℕ)
    (he : 1000 ≤ e)
    (hls : N.station l = s) (hlS : N.service l = e)
    (hhs : N.station h = s) (hhS : N.service h = 100 * e)
    (hqs : N.station q = s) (hqS : N.service q = 200 * e) :
    feed N s o (frame0OddTape e (l :: lt) [h] [q]) ([], []) t =
      frame0OddState s e (l :: lt) [h] [q] t := by
  induction t with
  | zero => simp [feed, frame0OddState]
  | succ t ih =>
    rw [feed, ih]
    unfold frame0OddTape frame0OddState
    rcases (show t = 0 ∨ (0 < t ∧ t < e) ∨ t = e ∨ (e < t ∧ t < e + 20) ∨ t = e + 20 ∨
        (e + 20 < t ∧ t < 50 * e) ∨ t = 50 * e ∨ (50 * e < t ∧ t < 101 * e + 20) ∨
        t = 101 * e + 20 ∨ (101 * e + 20 < t ∧ t < 301 * e + 20) ∨ t = 301 * e + 20 ∨
        301 * e + 20 < t by omega) with
      rfl | htr | hte | htr | rfl | htr | rfl | htr | rfl | htr | rfl | htr
    · simp only [ite_true, show ¬ (1 : ℕ) = 0 by omega, show (1 : ℕ) ≤ e by omega,
        ite_false, show e + 1 - 1 = e by omega]
      rw [← hlS]; exact tick_release_idle N s l lt o hls
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 50 * e by omega,
        show t ≤ e by omega, show ¬ t + 1 = 0 by omega, show t + 1 ≤ e by omega,
        ite_false, ite_true, show e + 1 - (t + 1) = e + 1 - t - 1 by omega]
      exact tick_busy_silent N s o [] (l :: lt) (e + 1 - t) (by omega)
    · rw [hte]
      simp only [show ¬ e = 0 by omega, show ¬ e = e + 20 by omega, show ¬ e = 50 * e by omega,
        le_refl, show ¬ e + 1 = 0 by omega, show ¬ e + 1 ≤ e by omega, show e + 1 ≤ e + 20 by omega,
        ite_false, ite_true, show e + 1 - e = 1 by omega]
      exact tick_finish_idle N s o (l :: lt)
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 50 * e by omega,
        show ¬ t ≤ e by omega, show t ≤ e + 20 by omega, show ¬ t + 1 = 0 by omega,
        show ¬ t + 1 ≤ e by omega, show t + 1 ≤ e + 20 by omega, ite_false, ite_true]
      exact tick_idle_empty N s o
    · simp only [show ¬ e + 20 = 0 by omega, show ¬ e + 20 ≤ e by omega, le_refl,
        show ¬ e + 20 + 1 = 0 by omega, show ¬ e + 20 + 1 ≤ e by omega,
        show ¬ e + 20 + 1 ≤ e + 20 by omega, show e + 20 + 1 ≤ 50 * e by omega,
        ite_false, ite_true, show 101 * e + 21 - (e + 20 + 1) = 100 * e by omega]
      rw [← hhS]; exact tick_release_idle N s h [] o hhs
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 50 * e by omega,
        show ¬ t ≤ e by omega, show ¬ t ≤ e + 20 by omega, show t ≤ 50 * e by omega,
        show ¬ t + 1 = 0 by omega, show ¬ t + 1 ≤ e by omega, show ¬ t + 1 ≤ e + 20 by omega,
        show t + 1 ≤ 50 * e by omega, ite_false, ite_true,
        show 101 * e + 21 - (t + 1) = 101 * e + 21 - t - 1 by omega]
      exact tick_busy_silent N s o [] [h] (101 * e + 21 - t) (by omega)
    · simp only [show ¬ 50 * e = 0 by omega, show ¬ 50 * e = e + 20 by omega, le_refl,
        show ¬ 50 * e ≤ e by omega, show ¬ 50 * e ≤ e + 20 by omega,
        show ¬ 50 * e + 1 = 0 by omega, show ¬ 50 * e + 1 ≤ e by omega,
        show ¬ 50 * e + 1 ≤ e + 20 by omega, show ¬ 50 * e + 1 ≤ 50 * e by omega,
        show 50 * e + 1 ≤ 101 * e + 20 by omega, ite_false, ite_true,
        show 101 * e + 21 - (50 * e + 1) = 101 * e + 21 - 50 * e - 1 by omega]
      simpa using tick_busy N s o [] [[q]] [h] (101 * e + 21 - 50 * e) (by omega)
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 50 * e by omega,
        show ¬ t ≤ e by omega, show ¬ t ≤ e + 20 by omega, show ¬ t ≤ 50 * e by omega,
        show t ≤ 101 * e + 20 by omega, show ¬ t + 1 = 0 by omega, show ¬ t + 1 ≤ e by omega,
        show ¬ t + 1 ≤ e + 20 by omega, show ¬ t + 1 ≤ 50 * e by omega,
        show t + 1 ≤ 101 * e + 20 by omega, ite_false, ite_true,
        show 101 * e + 21 - (t + 1) = 101 * e + 21 - t - 1 by omega]
      exact tick_busy_silent N s o [[q]] [h] (101 * e + 21 - t) (by omega)
    · simp only [show ¬ 101 * e + 20 = 0 by omega, show ¬ 101 * e + 20 = e + 20 by omega,
        show ¬ 101 * e + 20 = 50 * e by omega, show ¬ 101 * e + 20 ≤ e by omega,
        show ¬ 101 * e + 20 ≤ e + 20 by omega, show ¬ 101 * e + 20 ≤ 50 * e by omega, le_refl,
        show ¬ 101 * e + 20 + 1 = 0 by omega, show ¬ 101 * e + 20 + 1 ≤ e by omega,
        show ¬ 101 * e + 20 + 1 ≤ e + 20 by omega, show ¬ 101 * e + 20 + 1 ≤ 50 * e by omega,
        show ¬ 101 * e + 20 + 1 ≤ 101 * e + 20 by omega,
        show 101 * e + 20 + 1 ≤ 301 * e + 20 by omega, ite_false, ite_true,
        show 101 * e + 21 - (101 * e + 20) = 1 by omega,
        show 301 * e + 21 - (101 * e + 20 + 1) = 200 * e by omega]
      rw [← hqS]
      have hstart := tick_start_old_minimum (N := N) (s := s) (c := q) (tail := [])
        (w := [[q]]) (a := []) (v := [⟨s, [h], 1⟩]) o hqs (by simp [advance])
        List.mem_cons_self
        (fun x hx d t hxt _ => by
          rw [List.mem_singleton.mp hx] at hxt ⊢; cases hxt; exact ⟨le_rfl, fun _ => rfl⟩)
        (fun _ hx => by cases hx)
      simpa using hstart
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 50 * e by omega,
        show ¬ t ≤ e by omega, show ¬ t ≤ e + 20 by omega, show ¬ t ≤ 50 * e by omega,
        show ¬ t ≤ 101 * e + 20 by omega, show t ≤ 301 * e + 20 by omega,
        show ¬ t + 1 = 0 by omega, show ¬ t + 1 ≤ e by omega, show ¬ t + 1 ≤ e + 20 by omega,
        show ¬ t + 1 ≤ 50 * e by omega, show ¬ t + 1 ≤ 101 * e + 20 by omega,
        show t + 1 ≤ 301 * e + 20 by omega, ite_false, ite_true,
        show 301 * e + 21 - (t + 1) = 301 * e + 21 - t - 1 by omega]
      exact tick_busy_silent N s o [] [q] (301 * e + 21 - t) (by omega)
    · simp only [show ¬ 301 * e + 20 = 0 by omega, show ¬ 301 * e + 20 = e + 20 by omega,
        show ¬ 301 * e + 20 = 50 * e by omega, show ¬ 301 * e + 20 ≤ e by omega,
        show ¬ 301 * e + 20 ≤ e + 20 by omega, show ¬ 301 * e + 20 ≤ 50 * e by omega,
        show ¬ 301 * e + 20 ≤ 101 * e + 20 by omega, le_refl,
        show ¬ 301 * e + 20 + 1 = 0 by omega, show ¬ 301 * e + 20 + 1 ≤ e by omega,
        show ¬ 301 * e + 20 + 1 ≤ e + 20 by omega, show ¬ 301 * e + 20 + 1 ≤ 50 * e by omega,
        show ¬ 301 * e + 20 + 1 ≤ 101 * e + 20 by omega,
        show ¬ 301 * e + 20 + 1 ≤ 301 * e + 20 by omega, ite_false, ite_true,
        show 301 * e + 21 - (301 * e + 20) = 1 by omega]
      exact tick_finish_idle N s o [q]
    · simp only [show ¬ t = 0 by omega, show ¬ t = e + 20 by omega, show ¬ t = 50 * e by omega,
        show ¬ t ≤ e by omega, show ¬ t ≤ e + 20 by omega, show ¬ t ≤ 50 * e by omega,
        show ¬ t ≤ 101 * e + 20 by omega, show ¬ t ≤ 301 * e + 20 by omega,
        show ¬ t + 1 = 0 by omega, show ¬ t + 1 ≤ e by omega, show ¬ t + 1 ≤ e + 20 by omega,
        show ¬ t + 1 ≤ 50 * e by omega, show ¬ t + 1 ≤ 101 * e + 20 by omega,
        show ¬ t + 1 ≤ 301 * e + 20 by omega, ite_false]
      exact tick_idle_empty N s o

theorem frame0_odd_completed (s e l h q : ℕ) (lt : Job) (hlt : lt ≠ []) (he : 1000 ≤ e)
    (t : ℕ) :
    completed s (frame0OddState s e (l :: lt) [h] [q] t).2 =
      if t = e then some lt else none := by
  unfold frame0OddState
  by_cases h0 : t = 0
  · subst h0; simp [completed, show (0 : ℕ) ≠ e by omega]
  by_cases h1 : t ≤ e
  · rw [if_neg h0, if_pos h1]
    by_cases heq : t = e
    · subst heq; simp [completed, List.isEmpty_iff, hlt]
    · simp [completed, show e + 1 - t ≠ 1 by omega, heq]
  by_cases h2 : t ≤ e + 20
  · rw [if_neg h0, if_neg h1, if_pos h2, if_neg (by omega)]; rfl
  by_cases h3 : t ≤ 50 * e
  · rw [if_neg h0, if_neg h1, if_neg h2, if_pos h3, if_neg (by omega)]; simp [completed]
  by_cases h4 : t ≤ 101 * e + 20
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_pos h4, if_neg (by omega)]; simp [completed]
  by_cases h5 : t ≤ 301 * e + 20
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_pos h5, if_neg (by omega)]
    simp [completed]
  · rw [if_neg h0, if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg (by omega)]; rfl

/-! ### 3. Unified circuit-layer cut states, local tapes, and local feeds -/

/-- Bundles the frame-cut controller inputs/outputs for the 7 non-pair station families
(`stRelP`, `stRelQ`, `stGate`, `stDelGate0`, `stDelGate1`, `stDelRelP`, `stDelRelQ`). -/
structure CircuitFrameData (C : GateCircuit) where
  p : ℕ
  hp : p < 2
  mp : Bool
  mi : ℕ → Bool
  ri : ℕ → Bool → Bool
  prevRelP : Option (ℕ → Option (Fin 3))
  prevRelQ : Option (ℕ → Bool)
  curRelP : ℕ → Option (Fin 3)
  curRelQ : ℕ → Bool
  hRelP : ∀ k < 2 * C.nRegs,
    let ev := (evalGates mp mi ri C.gates).1
    let t := C.relPOut[k]?.getD (0, 0, 0)
    relPIndicatorsMatch (ev[t.1]?.getD false) (ev[t.2.1]?.getD false) (ev[t.2.2]?.getD false) (curRelP k)
  hRelQ : ∀ k < 2 * C.nRegs,
    (evalGates mp mi ri C.gates).1[C.relQOut[k]?.getD 0]?.getD false = curRelQ k

def CircuitFrameData.ev {C : GateCircuit} (D : CircuitFrameData C) : List Bool × List Bool :=
  evalGates D.mp D.mi D.ri C.gates

def CircuitFrameData.pv {C : GateCircuit} (D : CircuitFrameData C) (g : ℕ) : Bool :=
  D.ev.1[g]?.getD false

def CircuitFrameData.ce {C : GateCircuit} (D : CircuitFrameData C) (g : ℕ) : Bool :=
  D.ev.2[g]?.getD false

/-- Auxiliary cut state at frame boundary `t = 0` for any station `s ≥ 4 * C.nRegs`. -/
def auxInitCut (C : GateCircuit) (D : CircuitFrameData C) (s : ℕ) : Queues :=
  let R := C.nRegs
  let G := C.gates.length
  let e := netE C
  if s < 8 * R then
    let pk := s - 4 * R; let p' := pk / (2 * R); let k := pk % (2 * R)
    if p' = 1 - D.p then
      match D.prevRelP with
      | none => ([], [])
      | some sel =>
        releasePState (stRelP C p' k) [clsRelPProbe C p' k, clsP C k]
          [clsRelPIn C p' k 0] [clsRelPIn C p' k 1] [clsRelPIn C p' k 2]
          (600 * e) (100 * e + 5) (200 * e + 5) (350 * e + 5) (sel k) (900 * e)
    else ([], [])
  else if s < 12 * R then
    let pk := s - 8 * R; let p' := pk / (2 * R); let k := pk % (2 * R)
    if p' = 1 - D.p then
      match D.prevRelQ with
      | none => ([], [])
      | some qv =>
        gate1State (stRelQ C p' k) [clsRelQProbe C p' k, clsQ C k]
          [clsRelQIn C p' k] (50 * e - 6) (900 * e + 5) true (qv k) (900 * e)
    else ([], [])
  else if s < 12 * R + 2 * G then ([], [])
  else if s < 12 * R + 4 * G then
    let pg := s - (12 * R + 2 * G); let p' := pg / G; let g := pg % G
    if p' = D.p ∧ g < C.nMem ∧ D.mp = true then
      let gm := C.memOut[g]?.getD 0
      let start := gateBase C gm + (if D.mi g then 6 else 16)
      singleState (stDelGate0 C p' g) (delGate0Route C p' g) start (delGate0Dur C g) true (900 * e)
    else ([], [])
  else ([], [])

/-- Local arrival tape during `[0, 900*e)` for any auxiliary station `s ≥ 4 * C.nRegs`. -/
def auxTape (C : GateCircuit) (D : CircuitFrameData C) (s : ℕ) (t : ℕ) : List Job :=
  let R := C.nRegs
  let G := C.gates.length
  let e := netE C
  if s < 8 * R then
    let pk := s - 4 * R; let p' := pk / (2 * R); let k := pk % (2 * R)
    if p' = D.p then
      releasePTape (600 * e) [clsRelPProbe C p' k, clsP C k]
        [clsRelPIn C p' k 0] [clsRelPIn C p' k 1] [clsRelPIn C p' k 2] (D.curRelP k) t
    else []
  else if s < 12 * R then
    let pk := s - 8 * R; let p' := pk / (2 * R); let k := pk % (2 * R)
    if p' = D.p then
      gate1Tape (50 * e - 6) [clsRelQProbe C p' k, clsQ C k] [clsRelQIn C p' k] true (D.curRelQ k) t
    else []
  else if s < 12 * R + 2 * G then
    let pg := s - 12 * R; let p' := pg / G; let g := pg % G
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
    else []
  else if s < 12 * R + 4 * G then
    let pg := s - (12 * R + 2 * G); let p' := pg / G; let g := pg % G
    if p' = D.p then
      if g < C.nMem then []
      else match C.gates[g]? with
      | some (.unary (.report r side)) =>
        singleTape (e + if D.ri r side then 21 else 11) (delGate0Route C p' g) true t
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
    else []
  else if s < 12 * R + 6 * G then
    let pg := s - (12 * R + 4 * G); let p' := pg / G; let g := pg % G
    if p' = D.p then
      match C.gates[g]? with
      | some (.nor _ (.gateProbe g1)) =>
        singleTape (gateBase C g1 + if D.pv g1 then 6 else 16) [clsDelGate1 C p' g, clsGateIn1 C p' g] true t
      | _ => []
    else []
  else if s < 24 * R + 6 * G then
    let pkj := s - (12 * R + 6 * G); let pk := pkj / 3; let j := pkj % 3
    let p' := pk / (2 * R); let k := pk % (2 * R)
    if p' = D.p then
      let gj := relPGateOf C k j
      singleTape (gateBase C gj + if D.pv gj then 6 else 16) [clsDelRelP C p' k j, clsRelPIn C p' k j] true t
    else []
  else
    let pk := s - (24 * R + 6 * G); let p' := pk / (2 * R); let k := pk % (2 * R)
    if p' = D.p then
      let gq := C.relQOut[k]?.getD 0
      singleTape (gateBase C gq + if D.pv gq then 6 else 16) [clsDelRelQ C p' k, clsRelQIn C p' k] true t
    else []

/-- Local feed evaluation for any auxiliary station `s` from `auxInitCut C D s` on `auxTape C D s`. -/
def auxFeed (C : GateCircuit) (D : CircuitFrameData C) (o : EventOrder) (s t : ℕ) : Queues :=
  feed (compileNetwork C) s o (auxTape C D s) (auxInitCut C D s) t

theorem div_mod_two_mul {m p k : ℕ} (hk : k < m) :
    (p * m + k) / m = p ∧ (p * m + k) % m = k := by
  have hm : 0 < m := Nat.zero_lt_of_lt hk
  constructor
  · rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt hk, Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]

private theorem feed_empty_silent (N : Network) (s : ℕ) (o : EventOrder) (a : ℕ → List Job)
    (t : ℕ) (ha : ∀ i < t, a i = []) :
    feed N s o a ([], []) t = ([], []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [feed, ih (fun i hi => ha i (by omega)), ha t (Nat.lt_succ_self t)]
    exact tick_idle_empty N s o

theorem auxFeed_relP_cur {C : GateCircuit} (D : CircuitFrameData C)
    (o : EventOrder) {k : ℕ} (hk : k < 2 * C.nRegs) (t : ℕ) :
    auxFeed C D o (stRelP C D.p k) t =
      releasePState (stRelP C D.p k) [clsRelPProbe C D.p k, clsP C k]
        [clsRelPIn C D.p k 0] [clsRelPIn C D.p k 1] [clsRelPIn C D.p k 2]
        (600 * netE C) (100 * netE C + 5) (200 * netE C + 5) (350 * netE C + 5) (D.curRelP k) t := by
  have he := netE_ge C
  have hp := D.hp
  have hpk : D.p * (2 * C.nRegs) + k < 4 * C.nRegs := by
    rcases (show D.p = 0 ∨ D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := D.p) hk
  have hinit : auxInitCut C D (stRelP C D.p k) = ([], []) := by
    unfold auxInitCut stRelP
    rw [if_pos (by omega), show 4 * C.nRegs + D.p * (2 * C.nRegs) + k - 4 * C.nRegs =
      D.p * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2, show D.p ≠ 1 - D.p by omega, ite_false]
  have htape : auxTape C D (stRelP C D.p k) =
      releasePTape (600 * netE C) [clsRelPProbe C D.p k, clsP C k]
        [clsRelPIn C D.p k 0] [clsRelPIn C D.p k 1] [clsRelPIn C D.p k 2] (D.curRelP k) := by
    funext i
    unfold auxTape stRelP
    rw [if_pos (by omega), show 4 * C.nRegs + D.p * (2 * C.nRegs) + k - 4 * C.nRegs =
      D.p * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2, ite_true]
  unfold auxFeed
  rw [hinit, htape]
  have hip := clsRelPProbe_info C hp hk
  have hi0 := clsRelPIn_info C hp hk (by omega : 0 < 3)
  have hi1 := clsRelPIn_info C hp hk (by omega : 1 < 3)
  have hi2 := clsRelPIn_info C hp hk (by omega : 2 < 3)
  have hS0 : (compileNetwork C).service (clsRelPIn C D.p k 0) = 100 * netE C + 5 := by
    rw [compileNetwork_service C hi0.1, hi0.2]; rfl
  have hS1 : (compileNetwork C).service (clsRelPIn C D.p k 1) = 200 * netE C + 5 := by
    rw [compileNetwork_service C hi1.1, hi1.2]; rfl
  have hS2 : (compileNetwork C).service (clsRelPIn C D.p k 2) = 350 * netE C + 5 := by
    rw [compileNetwork_service C hi2.1, hi2.2]; rfl
  have hfeed := releaseP_feed (N := compileNetwork C) (s := stRelP C D.p k)
    (p := clsRelPProbe C D.p k) (c0 := clsRelPIn C D.p k 0) (c1 := clsRelPIn C D.p k 1)
    (c2 := clsRelPIn C D.p k 2) (pt := [clsP C k]) o (600 * netE C) (D.curRelP k) t (by omega)
    (by rw [compileNetwork_station C hip.1, hip.2])
    (by rw [compileNetwork_station C hi0.1, hi0.2])
    (by rw [compileNetwork_station C hi1.1, hi1.2])
    (by rw [compileNetwork_station C hi2.1, hi2.2])
    (by rw [compileNetwork_service C hip.1, hip.2])
    (by omega) (by omega) (by omega)
    (by unfold clsRelPProbe clsRelPIn; omega)
    (by unfold clsRelPIn; omega)
    (by unfold clsRelPIn; omega)
  rw [hS0, hS1, hS2] at hfeed
  exact hfeed

theorem auxFeed_relP_prev {C : GateCircuit} (D : CircuitFrameData C)
    (o : EventOrder) {k : ℕ} (hk : k < 2 * C.nRegs) (t : ℕ) :
    auxFeed C D o (stRelP C (1 - D.p) k) t =
      match D.prevRelP with
      | none => ([], [])
      | some sel =>
        releasePState (stRelP C (1 - D.p) k) [clsRelPProbe C (1 - D.p) k, clsP C k]
          [clsRelPIn C (1 - D.p) k 0] [clsRelPIn C (1 - D.p) k 1] [clsRelPIn C (1 - D.p) k 2]
          (600 * netE C) (100 * netE C + 5) (200 * netE C + 5) (350 * netE C + 5)
          (sel k) (900 * netE C + t) := by
  have he := netE_ge C
  have hp' : 1 - D.p < 2 := by have := D.hp; omega
  have hpk : (1 - D.p) * (2 * C.nRegs) + k < 4 * C.nRegs := by
    rcases (show 1 - D.p = 0 ∨ 1 - D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := 1 - D.p) hk
  have htape : auxTape C D (stRelP C (1 - D.p) k) = fun _ => [] := by
    funext i
    unfold auxTape stRelP
    rw [if_pos (by omega), show 4 * C.nRegs + (1 - D.p) * (2 * C.nRegs) + k - 4 * C.nRegs =
      (1 - D.p) * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2, show 1 - D.p ≠ D.p by have := D.hp; omega, ite_false]
  have hinit : auxInitCut C D (stRelP C (1 - D.p) k) =
      match D.prevRelP with
      | none => ([], [])
      | some sel =>
        releasePState (stRelP C (1 - D.p) k) [clsRelPProbe C (1 - D.p) k, clsP C k]
          [clsRelPIn C (1 - D.p) k 0] [clsRelPIn C (1 - D.p) k 1] [clsRelPIn C (1 - D.p) k 2]
          (600 * netE C) (100 * netE C + 5) (200 * netE C + 5) (350 * netE C + 5)
          (sel k) (900 * netE C) := by
    unfold auxInitCut stRelP
    rw [if_pos (by omega), show 4 * C.nRegs + (1 - D.p) * (2 * C.nRegs) + k - 4 * C.nRegs =
      (1 - D.p) * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2, ite_true]
  unfold auxFeed
  rw [hinit, htape]
  cases hpr : D.prevRelP with
  | none => exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)
  | some sel =>
    have hip := clsRelPProbe_info C hp' hk
    have hi0 := clsRelPIn_info C hp' hk (by omega : 0 < 3)
    have hi1 := clsRelPIn_info C hp' hk (by omega : 1 < 3)
    have hi2 := clsRelPIn_info C hp' hk (by omega : 2 < 3)
    have hS0 : (compileNetwork C).service (clsRelPIn C (1 - D.p) k 0) = 100 * netE C + 5 := by
      rw [compileNetwork_service C hi0.1, hi0.2]; rfl
    have hS1 : (compileNetwork C).service (clsRelPIn C (1 - D.p) k 1) = 200 * netE C + 5 := by
      rw [compileNetwork_service C hi1.1, hi1.2]; rfl
    have hS2 : (compileNetwork C).service (clsRelPIn C (1 - D.p) k 2) = 350 * netE C + 5 := by
      rw [compileNetwork_service C hi2.1, hi2.2]; rfl
    have hbase : ∀ u,
        feed (compileNetwork C) (stRelP C (1 - D.p) k) o
          (releasePTape (600 * netE C) [clsRelPProbe C (1 - D.p) k, clsP C k]
            [clsRelPIn C (1 - D.p) k 0] [clsRelPIn C (1 - D.p) k 1] [clsRelPIn C (1 - D.p) k 2]
            (sel k)) ([], []) u =
        releasePState (stRelP C (1 - D.p) k) [clsRelPProbe C (1 - D.p) k, clsP C k]
          [clsRelPIn C (1 - D.p) k 0] [clsRelPIn C (1 - D.p) k 1] [clsRelPIn C (1 - D.p) k 2]
          (600 * netE C) (100 * netE C + 5) (200 * netE C + 5) (350 * netE C + 5) (sel k) u := by
      intro u
      have hf := releaseP_feed (N := compileNetwork C) (s := stRelP C (1 - D.p) k)
        (p := clsRelPProbe C (1 - D.p) k) (c0 := clsRelPIn C (1 - D.p) k 0)
        (c1 := clsRelPIn C (1 - D.p) k 1) (c2 := clsRelPIn C (1 - D.p) k 2)
        (pt := [clsP C k]) o (600 * netE C) (sel k) u (by omega)
        (by rw [compileNetwork_station C hip.1, hip.2])
        (by rw [compileNetwork_station C hi0.1, hi0.2])
        (by rw [compileNetwork_station C hi1.1, hi1.2])
        (by rw [compileNetwork_station C hi2.1, hi2.2])
        (by rw [compileNetwork_service C hip.1, hip.2])
        (by omega) (by omega) (by omega)
        (by unfold clsRelPProbe clsRelPIn; omega)
        (by unfold clsRelPIn; omega)
        (by unfold clsRelPIn; omega)
      rw [hS0, hS1, hS2] at hf; exact hf
    have hshiftTape : (fun i => releasePTape (600 * netE C) [clsRelPProbe C (1 - D.p) k, clsP C k]
        [clsRelPIn C (1 - D.p) k 0] [clsRelPIn C (1 - D.p) k 1] [clsRelPIn C (1 - D.p) k 2]
        (sel k) (900 * netE C + i)) = fun _ => [] := by
      funext i
      unfold releasePTape
      cases sel k with
      | none =>
        simp [show 900 * netE C + i ≠ 600 * netE C + 4 by omega,
              show 900 * netE C + i ≠ 600 * netE C - 1 by omega]
      | some idx =>
        fin_cases idx <;>
        simp [show 900 * netE C + i ≠ 600 * netE C - 6 by omega,
              show 900 * netE C + i ≠ 600 * netE C + 4 by omega,
              show 900 * netE C + i ≠ 600 * netE C - 1 by omega]
    dsimp only
    rw [← hbase (900 * netE C), ← hshiftTape, feed_shift, hbase]

theorem auxFeed_relQ_cur {C : GateCircuit} (D : CircuitFrameData C)
    (o : EventOrder) {k : ℕ} (hk : k < 2 * C.nRegs) (t : ℕ) :
    auxFeed C D o (stRelQ C D.p k) t =
      gate1State (stRelQ C D.p k) [clsRelQProbe C D.p k, clsQ C k]
        [clsRelQIn C D.p k] (50 * netE C - 6) (900 * netE C + 5) true (D.curRelQ k) t := by
  have he := netE_ge C
  have hp := D.hp
  have hpk : D.p * (2 * C.nRegs) + k < 4 * C.nRegs := by
    rcases (show D.p = 0 ∨ D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := D.p) hk
  have hinit : auxInitCut C D (stRelQ C D.p k) = ([], []) := by
    unfold auxInitCut stRelQ
    rw [if_neg (by omega), if_pos (by omega), show 8 * C.nRegs + D.p * (2 * C.nRegs) + k - 8 * C.nRegs =
      D.p * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2, show D.p ≠ 1 - D.p by omega, ite_false]
  have htape : auxTape C D (stRelQ C D.p k) =
      gate1Tape (50 * netE C - 6) [clsRelQProbe C D.p k, clsQ C k] [clsRelQIn C D.p k]
        true (D.curRelQ k) := by
    funext i
    unfold auxTape stRelQ
    rw [if_neg (by omega), if_pos (by omega), show 8 * C.nRegs + D.p * (2 * C.nRegs) + k - 8 * C.nRegs =
      D.p * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2, ite_true]
  unfold auxFeed
  rw [hinit, htape]
  have hip := clsRelQProbe_info C hp hk
  have hii := clsRelQIn_info C hp hk
  have hS : (compileNetwork C).service (clsRelQIn C D.p k) = 900 * netE C + 5 := by
    rw [compileNetwork_service C hii.1, hii.2]
  have hfeed := gate1_feed (N := compileNetwork C) (s := stRelQ C D.p k)
    (p := clsRelQProbe C D.p k) (c := clsRelQIn C D.p k) (pt := [clsQ C k]) (ct := [])
    o (50 * netE C - 6) true (D.curRelQ k) t
    (by rw [compileNetwork_station C hip.1, hip.2])
    (by rw [compileNetwork_station C hii.1, hii.2])
    (by rw [compileNetwork_service C hip.1, hip.2])
    (by omega)
  rw [hS] at hfeed; exact hfeed

theorem auxFeed_relQ_prev {C : GateCircuit} (D : CircuitFrameData C)
    (o : EventOrder) {k : ℕ} (hk : k < 2 * C.nRegs) (t : ℕ) :
    auxFeed C D o (stRelQ C (1 - D.p) k) t =
      match D.prevRelQ with
      | none => ([], [])
      | some qv =>
        gate1State (stRelQ C (1 - D.p) k) [clsRelQProbe C (1 - D.p) k, clsQ C k]
          [clsRelQIn C (1 - D.p) k] (50 * netE C - 6) (900 * netE C + 5) true (qv k)
          (900 * netE C + t) := by
  have he := netE_ge C
  have hp' : 1 - D.p < 2 := by have := D.hp; omega
  have hpk : (1 - D.p) * (2 * C.nRegs) + k < 4 * C.nRegs := by
    rcases (show 1 - D.p = 0 ∨ 1 - D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := 1 - D.p) hk
  have htape : auxTape C D (stRelQ C (1 - D.p) k) = fun _ => [] := by
    funext i
    unfold auxTape stRelQ
    rw [if_neg (by omega), if_pos (by omega), show 8 * C.nRegs + (1 - D.p) * (2 * C.nRegs) + k - 8 * C.nRegs =
      (1 - D.p) * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2, show 1 - D.p ≠ D.p by have := D.hp; omega, ite_false]
  have hinit : auxInitCut C D (stRelQ C (1 - D.p) k) =
      match D.prevRelQ with
      | none => ([], [])
      | some qv =>
        gate1State (stRelQ C (1 - D.p) k) [clsRelQProbe C (1 - D.p) k, clsQ C k]
          [clsRelQIn C (1 - D.p) k] (50 * netE C - 6) (900 * netE C + 5) true (qv k) (900 * netE C) := by
    unfold auxInitCut stRelQ
    rw [if_neg (by omega), if_pos (by omega), show 8 * C.nRegs + (1 - D.p) * (2 * C.nRegs) + k - 8 * C.nRegs =
      (1 - D.p) * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2, ite_true]
  unfold auxFeed
  rw [hinit, htape]
  cases hpr : D.prevRelQ with
  | none => exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)
  | some qv =>
    have hip := clsRelQProbe_info C hp' hk
    have hii := clsRelQIn_info C hp' hk
    have hS : (compileNetwork C).service (clsRelQIn C (1 - D.p) k) = 900 * netE C + 5 := by
      rw [compileNetwork_service C hii.1, hii.2]
    have hbase : ∀ u,
        feed (compileNetwork C) (stRelQ C (1 - D.p) k) o
          (gate1Tape (50 * netE C - 6) [clsRelQProbe C (1 - D.p) k, clsQ C k]
            [clsRelQIn C (1 - D.p) k] true (qv k)) ([], []) u =
        gate1State (stRelQ C (1 - D.p) k) [clsRelQProbe C (1 - D.p) k, clsQ C k]
          [clsRelQIn C (1 - D.p) k] (50 * netE C - 6) (900 * netE C + 5) true (qv k) u := by
      intro u
      have hf := gate1_feed (N := compileNetwork C) (s := stRelQ C (1 - D.p) k)
        (p := clsRelQProbe C (1 - D.p) k) (c := clsRelQIn C (1 - D.p) k)
        (pt := [clsQ C k]) (ct := []) o (50 * netE C - 6) true (qv k) u
        (by rw [compileNetwork_station C hip.1, hip.2])
        (by rw [compileNetwork_station C hii.1, hii.2])
        (by rw [compileNetwork_service C hip.1, hip.2])
        (by omega)
      rw [hS] at hf; exact hf
    have hshiftTape : (fun i => gate1Tape (50 * netE C - 6) [clsRelQProbe C (1 - D.p) k, clsQ C k]
        [clsRelQIn C (1 - D.p) k] true (qv k) (900 * netE C + i)) = fun _ => [] := by
      funext i
      unfold gate1Tape
      cases qv k <;>
      simp [show 900 * netE C + i ≠ 50 * netE C - 6 by omega,
            show 900 * netE C + i ≠ 50 * netE C - 6 + 10 by omega,
            show 900 * netE C + i ≠ 50 * netE C - 6 + 5 by omega]
    dsimp only
    rw [← hbase (900 * netE C), ← hshiftTape, feed_shift, hbase]

/-! ### 4. Gate and delay station feed characterizations -/

theorem auxFeed_gate_cur {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {g : ℕ} (hg : g < C.gates.length) (t : ℕ) :
    auxFeed C D o (stGate C D.p g) t =
      match C.gates[g]? with
      | some .const1 =>
        singleState (stGate C D.p g) (gateProbeRoute C D.p g) (gateBase C g + 5) 1 true t
      | some (.unary _) =>
        gate1State (stGate C D.p g) (gateProbeRoute C D.p g) (gateIn0Route C D.p g)
          (gateBase C g) 15 (D.mp || decide (C.nMem ≤ g)) (D.ce g) t
      | some (.nor (.gateProbe g0) (.gateProbe g1)) =>
        gate2State (stGate C D.p g) (gateProbeRoute C D.p g)
          [clsGateIn0 C D.p g] [clsGateIn1 C D.p g] (gateBase C g) (D.pv g0) (D.pv g1) t
      | _ => ([], []) := by
  have hp := D.hp
  have hpg : D.p * C.gates.length + g < 2 * C.gates.length := by
    rcases (show D.p = 0 ∨ D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := D.p) hg
  have hinit : auxInitCut C D (stGate C D.p g) = ([], []) := by
    unfold auxInitCut stGate
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have htape : auxTape C D (stGate C D.p g) =
      match C.gates[g]? with
      | some .const1 => singleTape (gateBase C g + 5) (gateProbeRoute C D.p g) true
      | some (.unary _) =>
        gate1Tape (gateBase C g) (gateProbeRoute C D.p g) (gateIn0Route C D.p g)
          (D.mp || decide (C.nMem ≤ g)) (D.ce g)
      | some (.nor (.gateProbe g0) (.gateProbe g1)) =>
        gate2Tape (gateBase C g) (gateProbeRoute C D.p g) [clsGateIn0 C D.p g] [clsGateIn1 C D.p g]
          (D.pv g0) (D.pv g1)
      | _ => fun _ => [] := by
    funext i
    unfold auxTape stGate
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + D.p * C.gates.length + g - 12 * C.nRegs = D.p * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2, ite_true]
    cases C.gates[g]? with
    | none => rfl
    | some sp => cases sp with
      | const1 => rfl
      | unary _ => rfl
      | nor s0 s1 => cases s0 <;> cases s1 <;> rfl
  unfold auxFeed
  rw [hinit, htape]
  have hip := clsGateProbe_info C hp hg
  have hi0 := clsGateIn0_info C hp hg
  have hi1 := clsGateIn1_info C hp hg
  have hnor := hC.2.2.2.2.2.1 g hg
  rw [List.getElem?_eq_getElem hg]
  cases hsp : C.gates[g] with
  | const1 =>
    dsimp only
    have hf := single_feed (N := compileNetwork C) (s := stGate C D.p g)
      (c := clsGateProbe C D.p g) (ct := followProbe C D.p g) o (gateBase C g + 5) true t
      (by rw [compileNetwork_station C hip.1, hip.2])
      (by rw [compileNetwork_service C hip.1, hip.2]; omega)
    rw [compileNetwork_service C hip.1, hip.2] at hf
    exact hf
  | unary src =>
    dsimp only
    have hgi : gateIn0Route C D.p g = clsGateIn0 C D.p g :: gateContTail C D.p g := by
      unfold gateIn0Route; rw [List.getElem?_eq_getElem hg, hsp]
    have hf := gate1_feed (N := compileNetwork C) (s := stGate C D.p g)
      (p := clsGateProbe C D.p g) (c := clsGateIn0 C D.p g)
      (pt := followProbe C D.p g) (ct := gateContTail C D.p g)
      o (gateBase C g) (D.mp || decide (C.nMem ≤ g)) (D.ce g) t
      (by rw [compileNetwork_station C hip.1, hip.2])
      (by rw [compileNetwork_station C hi0.1, hi0.2])
      (by rw [compileNetwork_service C hip.1, hip.2])
      (by rw [compileNetwork_service C hi0.1, hi0.2]; omega)
    rw [compileNetwork_service C hi0.1, hi0.2] at hf
    simpa only [← hgi, gateProbeRoute] using hf
  | nor s0 s1 =>
    rw [hsp] at hnor
    obtain ⟨g0, g1, rfl, rfl⟩ := hnor
    dsimp only
    have hf := gate2_feed (N := compileNetwork C) (s := stGate C D.p g)
      (p := clsGateProbe C D.p g) (c0 := clsGateIn0 C D.p g) (c1 := clsGateIn1 C D.p g)
      (pt := followProbe C D.p g) o (gateBase C g) (D.pv g0) (D.pv g1) t
      (by rw [compileNetwork_station C hip.1, hip.2])
      (by rw [compileNetwork_station C hi0.1, hi0.2])
      (by rw [compileNetwork_station C hi1.1, hi1.2])
      (by rw [compileNetwork_service C hip.1, hip.2])
      (by rw [compileNetwork_service C hi0.1, hi0.2])
      (by rw [compileNetwork_service C hi1.1, hi1.2])
      (by unfold clsGateProbe clsGateIn0; omega)
      (by unfold clsGateIn0 clsGateIn1; omega)
    exact hf

theorem auxFeed_gate_prev {C : GateCircuit} (D : CircuitFrameData C)
    (o : EventOrder) {g : ℕ} (hg : g < C.gates.length) (t : ℕ) :
    auxFeed C D o (stGate C (1 - D.p) g) t = ([], []) := by
  have hp' : 1 - D.p < 2 := by have := D.hp; omega
  have hpg : (1 - D.p) * C.gates.length + g < 2 * C.gates.length := by
    rcases (show 1 - D.p = 0 ∨ 1 - D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := 1 - D.p) hg
  have hinit : auxInitCut C D (stGate C (1 - D.p) g) = ([], []) := by
    unfold auxInitCut stGate
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  have htape : auxTape C D (stGate C (1 - D.p) g) = fun _ => [] := by
    funext i
    unfold auxTape stGate
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + (1 - D.p) * C.gates.length + g - 12 * C.nRegs =
        (1 - D.p) * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2, show 1 - D.p ≠ D.p by have := D.hp; omega, ite_false]
  unfold auxFeed
  rw [hinit, htape]
  exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)

/-- Exact completion of `stGate C D.p g` at any tick `t`: probe leaves at
`gateBase g + (if D.pv g then 6 else 16)`, and (for unary gates with `C.nMem ≤ g`)
continuation leaves at `gateBase g + (if D.ce g then 15 else 25)`. -/
theorem auxFeed_gate_cur_completed {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) {g : ℕ} (hg : g < C.gates.length) (t : ℕ) :
    completed (stGate C D.p g) (auxFeed C D o (stGate C D.p g) t).2 =
      if t = gateBase C g + (if D.pv g then 6 else 16) ∧ !(followProbe C D.p g).isEmpty then
        some (followProbe C D.p g)
      else if C.nMem ≤ g ∧ ((match C.gates[g]? with | some (.unary _) => true | _ => false) : Bool) = true ∧
          t = gateBase C g + (if D.ce g then 15 else 25) ∧ !(gateContTail C D.p g).isEmpty then
        some (gateContTail C D.p g)
      else none := by
  rw [auxFeed_gate_cur hC D o hg t]
  have hev := evalGates_at hC D.mp D.mi D.ri hg
  have hnor := hC.2.2.2.2.2.1 g hg
  rw [List.getElem?_eq_getElem hg]
  cases hsp : C.gates[g] with
  | const1 =>
    rw [hsp] at hev
    have hpv : D.pv g = true := by simp [CircuitFrameData.pv, CircuitFrameData.ev, hev.1]
    dsimp only [gateProbeRoute]
    rw [single_completed (stGate C D.p g) (clsGateProbe C D.p g) (followProbe C D.p g)
      (gateBase C g + 5) 1 true t (by omega)]
    simp only [hpv, ite_true, true_and, show gateBase C g + 5 + 1 = gateBase C g + 6 by omega]
    by_cases h1 : t = gateBase C g + 6 ∧ (!(followProbe C D.p g).isEmpty) = true
    · rw [if_pos h1, if_pos h1]
    · rw [if_neg h1, if_neg h1, if_neg]
      simp
  | unary src =>
    rw [hsp] at hev
    have hce : D.ce g = originEff D.mp D.mi D.ri D.ev.1 D.ev.2 src := by
      simp [CircuitFrameData.ce, CircuitFrameData.ev, hev.2]
    have hpv : D.pv g = !(D.ce g) := by
      simp [CircuitFrameData.pv, CircuitFrameData.ev, hev.1, hce]
    have hgi : gateIn0Route C D.p g = clsGateIn0 C D.p g :: gateContTail C D.p g := by
      unfold gateIn0Route; rw [List.getElem?_eq_getElem hg, hsp]
    dsimp only [gateProbeRoute]
    rw [hgi, gate1_completed (stGate C D.p g) (clsGateProbe C D.p g) (clsGateIn0 C D.p g)
      (followProbe C D.p g) (gateContTail C D.p g) (gateBase C g) 15
      (D.mp || decide (C.nMem ≤ g)) (D.ce g) t (by omega)]
    have hMemCont : g < C.nMem → gateContTail C D.p g = [] := by
      intro hlt
      unfold gateContTail
      cases hlen : C.gates.length - g with
      | zero => rfl
      | succ f' =>
        unfold followCont
        cases hf : findGateContConsumer C g with
        | none => rfl
        | some g' =>
          obtain ⟨_, hg', hsp'⟩ := findGateContConsumer_gt hC hf
          have hP' := hP g' hg'
          rw [List.getElem?_eq_getElem hg'] at hsp'
          rw [Option.some.inj hsp'] at hP'
          omega
    by_cases hge : C.nMem ≤ g
    · have hpres : (D.mp || decide (C.nMem ≤ g)) = true := by simp [hge]
      rw [hpres]
      cases hcv : D.ce g
      · simp [hpv, hcv, hge, show gateBase C g + 10 + 15 = gateBase C g + 25 by omega]
      · simp [hpv, hcv, hge, show gateBase C g + 15 + 1 = gateBase C g + 16 by omega]
    · have hlt : g < C.nMem := by omega
      have hctNil : gateContTail C D.p g = [] := hMemCont hlt
      have hctEmp : (!(gateContTail C D.p g).isEmpty) = false := by simp [hctNil]
      cases hmp : D.mp with
      | false =>
        have hP' := hP g hg; rw [hsp] at hP'
        have hsrcMem : src = .mem g := by
          have := (hC.2.2.2.2.2.2.2.2.2.1 g hlt).2
          rw [List.getElem?_eq_getElem hg, hsp] at this
          cases this; rfl
        have hcv : D.ce g = false := by rw [hce, hsrcMem]; simp [originEff, hmp]
        simp [hpv, hcv, hge, hctEmp]
      | true =>
        have hpres : (true || decide (C.nMem ≤ g)) = true := rfl
        rw [hpres]
        cases hcv : D.ce g
        · simp [hpv, hcv, hge, hctEmp]
        · simp [hpv, hcv, hge, hctEmp, show gateBase C g + 15 + 1 = gateBase C g + 16 by omega]
  | nor s0 s1 =>
    rw [hsp] at hnor hev
    obtain ⟨g0, g1, rfl, rfl⟩ := hnor
    have hpv : D.pv g = !(D.pv g0 || D.pv g1) := by
      simp [CircuitFrameData.pv, CircuitFrameData.ev, hev.1, originEff]
    dsimp only [gateProbeRoute]
    rw [gate2_completed (stGate C D.p g) (clsGateProbe C D.p g) (clsGateIn0 C D.p g)
      (clsGateIn1 C D.p g) (followProbe C D.p g) (gateBase C g) (D.pv g0) (D.pv g1) t]
    cases h0 : D.pv g0 <;> cases h1 : D.pv g1 <;>
      simp [hpv, h0, h1]

theorem auxFeed_delGate0_cur_mem {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {g : ℕ} (hg : g < C.nMem) (t : ℕ) :
    auxFeed C D o (stDelGate0 C D.p g) t =
      if D.mp = true then
        let gm := C.memOut[g]?.getD 0
        let start := gateBase C gm + (if D.mi g then 6 else 16)
        singleState (stDelGate0 C D.p g) (delGate0Route C D.p g) start (delGate0Dur C g) true
          (900 * netE C + t)
      else ([], []) := by
  have hgLt : g < C.gates.length := (hC.2.2.2.2.2.2.2.2.2.1 g hg).1
  have hp := D.hp
  have hpg : D.p * C.gates.length + g < 2 * C.gates.length := by
    rcases (show D.p = 0 ∨ D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := D.p) hgLt
  have hinit : auxInitCut C D (stDelGate0 C D.p g) =
      if D.mp = true then
        let gm := C.memOut[g]?.getD 0
        let start := gateBase C gm + (if D.mi g then 6 else 16)
        singleState (stDelGate0 C D.p g) (delGate0Route C D.p g) start (delGate0Dur C g) true (900 * netE C)
      else ([], []) := by
    unfold auxInitCut stDelGate0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + 2 * C.gates.length + D.p * C.gates.length + g -
        (12 * C.nRegs + 2 * C.gates.length) = D.p * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2, hg, true_and]
  have htape : auxTape C D (stDelGate0 C D.p g) = fun _ => [] := by
    funext i
    unfold auxTape stDelGate0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + 2 * C.gates.length + D.p * C.gates.length + g -
        (12 * C.nRegs + 2 * C.gates.length) = D.p * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2, ite_true, hg]
  unfold auxFeed
  rw [hinit, htape]
  cases hmp : D.mp with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)
  | true =>
    simp only [ite_true]
    set gm := C.memOut[g]?.getD 0
    have hgmLt : gm < C.gates.length := by
      have hiLen : g < C.memOut.length := by rw [hC.1]; exact hg
      have hmem : gm ∈ C.memOut := by
        dsimp only [gm]; rw [List.getElem?_eq_getElem hiLen]; exact List.getElem_mem hiLen
      exact hC.2.2.2.2.2.2.1 gm hmem
    have hgb := gateBase_lt C hgmLt
    have he := netE_ge C
    set start := gateBase C gm + (if D.mi g then 6 else 16)
    have hhi := clsDelGate0_info C hp hgLt
    have hdurPos := (delGate0Dur_bounds hC hgLt).1
    have hbase : ∀ u,
        feed (compileNetwork C) (stDelGate0 C D.p g) o
          (singleTape start (delGate0Route C D.p g) true) ([], []) u =
        singleState (stDelGate0 C D.p g) (delGate0Route C D.p g) start (delGate0Dur C g) true u := by
      intro u
      have hf := single_feed (N := compileNetwork C) (s := stDelGate0 C D.p g)
        (c := clsDelGate0 C D.p g) (ct := gateIn0Route C D.p g) o start true u
        (by rw [compileNetwork_station C hhi.1, hhi.2])
        (by rw [compileNetwork_service C hhi.1, hhi.2]; omega)
      rw [compileNetwork_service C hhi.1, hhi.2] at hf
      exact hf
    have hshift : (fun i => singleTape start (delGate0Route C D.p g) true (900 * netE C + i)) =
        fun _ => [] := by
      funext i
      unfold singleTape
      have hlt : start < 900 * netE C := by dsimp only [start]; cases D.mi g <;> simp <;> omega
      simp [show 900 * netE C + i ≠ start by omega]
    rw [← hbase (900 * netE C), ← hshift, feed_shift, hbase]

theorem auxFeed_delGate0_cur_nonmem {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) {g : ℕ} (hge : C.nMem ≤ g) (hg : g < C.gates.length)
    (t : ℕ) :
    auxFeed C D o (stDelGate0 C D.p g) t =
      match C.gates[g]? with
      | some (.unary (.report r side)) =>
        singleState (stDelGate0 C D.p g) (delGate0Route C D.p g)
          (netE C + if D.ri r side then 21 else 11) (delGate0Dur C g) true t
      | some (.unary (.gateProbe g0)) =>
        singleState (stDelGate0 C D.p g) (delGate0Route C D.p g)
          (gateBase C g0 + if D.pv g0 then 6 else 16) (delGate0Dur C g) true t
      | some (.unary (.gateCont g0)) =>
        singleState (stDelGate0 C D.p g) (delGate0Route C D.p g)
          (gateBase C g0 + if D.ce g0 then 15 else 25) (delGate0Dur C g) true t
      | some (.nor (.gateProbe g0) _) =>
        singleState (stDelGate0 C D.p g) (delGate0Route C D.p g)
          (gateBase C g0 + if D.pv g0 then 6 else 16) (delGate0Dur C g) true t
      | _ => ([], []) := by
  have hp := D.hp
  have hpg : D.p * C.gates.length + g < 2 * C.gates.length := by
    rcases (show D.p = 0 ∨ D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := D.p) hg
  have hinit : auxInitCut C D (stDelGate0 C D.p g) = ([], []) := by
    unfold auxInitCut stDelGate0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + 2 * C.gates.length + D.p * C.gates.length + g -
        (12 * C.nRegs + 2 * C.gates.length) = D.p * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2, show ¬ g < C.nMem by omega, false_and, and_false, ite_false]
  have hhi := clsDelGate0_info C hp hg
  have hdurPos := (delGate0Dur_bounds hC hg).1
  have hSingle : ∀ start,
      feed (compileNetwork C) (stDelGate0 C D.p g) o
        (singleTape start (delGate0Route C D.p g) true) ([], []) t =
      singleState (stDelGate0 C D.p g) (delGate0Route C D.p g) start (delGate0Dur C g) true t := by
    intro start
    have hf := single_feed (N := compileNetwork C) (s := stDelGate0 C D.p g)
      (c := clsDelGate0 C D.p g) (ct := gateIn0Route C D.p g) o start true t
      (by rw [compileNetwork_station C hhi.1, hhi.2])
      (by rw [compileNetwork_service C hhi.1, hhi.2]; omega)
    rw [compileNetwork_service C hhi.1, hhi.2] at hf; exact hf
  have htape : auxTape C D (stDelGate0 C D.p g) =
      match C.gates[g]? with
      | some (.unary (.report r side)) =>
        singleTape (netE C + if D.ri r side then 21 else 11) (delGate0Route C D.p g) true
      | some (.unary (.gateProbe g0)) =>
        singleTape (gateBase C g0 + if D.pv g0 then 6 else 16) (delGate0Route C D.p g) true
      | some (.unary (.gateCont g0)) =>
        singleTape (gateBase C g0 + if D.ce g0 then 15 else 25) (delGate0Route C D.p g) true
      | some (.nor (.gateProbe g0) _) =>
        singleTape (gateBase C g0 + if D.pv g0 then 6 else 16) (delGate0Route C D.p g) true
      | _ => fun _ => [] := by
    funext i
    unfold auxTape stDelGate0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + 2 * C.gates.length + D.p * C.gates.length + g -
        (12 * C.nRegs + 2 * C.gates.length) = D.p * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2, ite_true, show ¬ g < C.nMem by omega, ite_false]
    cases C.gates[g]? with
    | none => rfl
    | some sp => cases sp with
      | const1 => rfl
      | unary s => cases s <;> rfl
      | nor s0 _ => cases s0 <;> rfl
  unfold auxFeed
  rw [hinit, htape]
  have hP' := hP g hg
  have hnor := hC.2.2.2.2.2.1 g hg
  rw [List.getElem?_eq_getElem hg]
  cases hsp : C.gates[g] with
  | const1 => exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)
  | unary src =>
    cases src with
    | mem i => rw [hsp] at hP'; omega
    | report r side => exact hSingle _
    | gateProbe g0 => exact hSingle _
    | gateCont g0 => exact hSingle _
  | nor s0 s1 =>
    rw [hsp] at hnor
    obtain ⟨g0, g1, rfl, rfl⟩ := hnor
    exact hSingle _

theorem auxFeed_delGate0_prev {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {g : ℕ} (hg : g < C.gates.length) (t : ℕ) :
    auxFeed C D o (stDelGate0 C (1 - D.p) g) t =
      if g < C.nMem then
        let gm := C.memOut[g]?.getD 0
        singleState (stDelGate0 C (1 - D.p) g) (delGate0Route C (1 - D.p) g)
          (gateBase C gm + if D.pv gm then 6 else 16) (delGate0Dur C g) true t
      else ([], []) := by
  have hp' : 1 - D.p < 2 := by have := D.hp; omega
  have hpg : (1 - D.p) * C.gates.length + g < 2 * C.gates.length := by
    rcases (show 1 - D.p = 0 ∨ 1 - D.p = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := 1 - D.p) hg
  have hinit : auxInitCut C D (stDelGate0 C (1 - D.p) g) = ([], []) := by
    unfold auxInitCut stDelGate0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + 2 * C.gates.length + (1 - D.p) * C.gates.length + g -
        (12 * C.nRegs + 2 * C.gates.length) = (1 - D.p) * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2, show 1 - D.p ≠ D.p by have := D.hp; omega, false_and, ite_false]
  have htape : auxTape C D (stDelGate0 C (1 - D.p) g) =
      if g < C.nMem then
        let gm := C.memOut[g]?.getD 0
        singleTape (gateBase C gm + if D.pv gm then 6 else 16) (delGate0Route C (1 - D.p) g) true
      else fun _ => [] := by
    funext i
    unfold auxTape stDelGate0
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + 2 * C.gates.length + (1 - D.p) * C.gates.length + g -
        (12 * C.nRegs + 2 * C.gates.length) = (1 - D.p) * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2, show 1 - D.p ≠ D.p by have := D.hp; omega, ite_false]
    by_cases hm : g < C.nMem <;> simp [hm]
  unfold auxFeed
  rw [hinit, htape]
  by_cases hm : g < C.nMem
  · rw [if_pos hm, if_pos hm]
    have hhi := clsDelGate0_info C hp' hg
    have hdurPos := (delGate0Dur_bounds hC hg).1
    have hf := single_feed (N := compileNetwork C) (s := stDelGate0 C (1 - D.p) g)
      (c := clsDelGate0 C (1 - D.p) g) (ct := gateIn0Route C (1 - D.p) g) o
      (gateBase C (C.memOut[g]?.getD 0) + if D.pv (C.memOut[g]?.getD 0) then 6 else 16) true t
      (by rw [compileNetwork_station C hhi.1, hhi.2])
      (by rw [compileNetwork_service C hhi.1, hhi.2]; omega)
    rw [compileNetwork_service C hhi.1, hhi.2] at hf; exact hf
  · rw [if_neg hm, if_neg hm]
    exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)

theorem auxFeed_delGate1 {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {p' g : ℕ} (hp' : p' < 2) (hg : g < C.gates.length) (t : ℕ) :
    auxFeed C D o (stDelGate1 C p' g) t =
      if p' = D.p then
        match C.gates[g]? with
        | some (.nor _ (.gateProbe g1)) =>
          singleState (stDelGate1 C p' g) [clsDelGate1 C p' g, clsGateIn1 C p' g]
            (gateBase C g1 + if D.pv g1 then 6 else 16) (delGate1Dur C g) true t
        | _ => ([], [])
      else ([], []) := by
  have hpg : p' * C.gates.length + g < 2 * C.gates.length := by
    rcases (show p' = 0 ∨ p' = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := p') hg
  have hinit : auxInitCut C D (stDelGate1 C p' g) = ([], []) := by
    unfold auxInitCut stDelGate1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have htape : auxTape C D (stDelGate1 C p' g) =
      if p' = D.p then
        match C.gates[g]? with
        | some (.nor _ (.gateProbe g1)) =>
          singleTape (gateBase C g1 + if D.pv g1 then 6 else 16) [clsDelGate1 C p' g, clsGateIn1 C p' g] true
        | _ => fun _ => []
      else fun _ => [] := by
    funext i
    unfold auxTape stDelGate1
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + 4 * C.gates.length + p' * C.gates.length + g -
        (12 * C.nRegs + 4 * C.gates.length) = p' * C.gates.length + g by omega]
    simp only [hdm.1, hdm.2]
    by_cases heq : p' = D.p
    · simp only [heq, ite_true]
      cases C.gates[g]? with
      | none => rfl
      | some sp => cases sp with
        | const1 => rfl
        | unary _ => rfl
        | nor _ s1 => cases s1 <;> rfl
    · simp [heq]
  unfold auxFeed
  rw [hinit, htape]
  by_cases heq : p' = D.p
  · rw [if_pos heq, if_pos heq]
    have hhi := clsDelGate1_info C hp' hg
    have hdurPos := (delGate1Dur_bounds hC hg).1
    have hnor := hC.2.2.2.2.2.1 g hg
    rw [List.getElem?_eq_getElem hg]
    cases hsp : C.gates[g] with
    | const1 => exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)
    | unary _ => exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)
    | nor s0 s1 =>
      rw [hsp] at hnor
      obtain ⟨g0, g1, rfl, rfl⟩ := hnor
      have hf := single_feed (N := compileNetwork C) (s := stDelGate1 C p' g)
        (c := clsDelGate1 C p' g) (ct := [clsGateIn1 C p' g]) o
        (gateBase C g1 + if D.pv g1 then 6 else 16) true t
        (by rw [compileNetwork_station C hhi.1, hhi.2])
        (by rw [compileNetwork_service C hhi.1, hhi.2]; omega)
      rw [compileNetwork_service C hhi.1, hhi.2] at hf; exact hf
  · rw [if_neg heq, if_neg heq]
    exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)

theorem auxFeed_delRelP {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {p' k j : ℕ} (hp' : p' < 2) (hk : k < 2 * C.nRegs) (hj : j < 3) (t : ℕ) :
    auxFeed C D o (stDelRelP C p' k j) t =
      if p' = D.p then
        let gj := relPGateOf C k j
        singleState (stDelRelP C p' k j) [clsDelRelP C p' k j, clsRelPIn C p' k j]
          (gateBase C gj + if D.pv gj then 6 else 16) (delRelPDur C k j) true t
      else ([], []) := by
  have hpk : p' * (2 * C.nRegs) + k < 4 * C.nRegs := by
    rcases (show p' = 0 ∨ p' = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm1 : ((p' * (2 * C.nRegs) + k) * 3 + j) / 3 = p' * (2 * C.nRegs) + k := by omega
  have hdm2 : ((p' * (2 * C.nRegs) + k) * 3 + j) % 3 = j := by omega
  have hdm3 := div_mod_two_mul (p := p') hk
  have hinit : auxInitCut C D (stDelRelP C p' k j) = ([], []) := by
    unfold auxInitCut stDelRelP
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have htape : auxTape C D (stDelRelP C p' k j) =
      if p' = D.p then
        let gj := relPGateOf C k j
        singleTape (gateBase C gj + if D.pv gj then 6 else 16) [clsDelRelP C p' k j, clsRelPIn C p' k j] true
      else fun _ => [] := by
    funext i
    unfold auxTape stDelRelP
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega),
      show 12 * C.nRegs + 6 * C.gates.length + (p' * (2 * C.nRegs) + k) * 3 + j -
        (12 * C.nRegs + 6 * C.gates.length) = (p' * (2 * C.nRegs) + k) * 3 + j by omega]
    simp only [hdm1, hdm2, hdm3.1, hdm3.2]
    by_cases heq : p' = D.p <;> simp [heq]
  unfold auxFeed
  rw [hinit, htape]
  by_cases heq : p' = D.p
  · rw [if_pos heq, if_pos heq]
    have hhi := clsDelRelP_info C hp' hk hj
    have hdurPos := (delRelPDur_bounds hC hk j).1
    have hf := single_feed (N := compileNetwork C) (s := stDelRelP C p' k j)
      (c := clsDelRelP C p' k j) (ct := [clsRelPIn C p' k j]) o
      (gateBase C (relPGateOf C k j) + if D.pv (relPGateOf C k j) then 6 else 16) true t
      (by rw [compileNetwork_station C hhi.1, hhi.2])
      (by rw [compileNetwork_service C hhi.1, hhi.2]; omega)
    rw [compileNetwork_service C hhi.1, hhi.2] at hf; exact hf
  · rw [if_neg heq, if_neg heq]
    exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)

theorem auxFeed_delRelQ {C : GateCircuit} (hC : C.WF) (D : CircuitFrameData C)
    (o : EventOrder) {p' k : ℕ} (hp' : p' < 2) (hk : k < 2 * C.nRegs) (t : ℕ) :
    auxFeed C D o (stDelRelQ C p' k) t =
      if p' = D.p then
        let gq := C.relQOut[k]?.getD 0
        singleState (stDelRelQ C p' k) [clsDelRelQ C p' k, clsRelQIn C p' k]
          (gateBase C gq + if D.pv gq then 6 else 16) (delRelQDur C k) true t
      else ([], []) := by
  have hpk : p' * (2 * C.nRegs) + k < 4 * C.nRegs := by
    rcases (show p' = 0 ∨ p' = 1 by omega) with h | h <;> rw [h] <;> omega
  have hdm := div_mod_two_mul (p := p') hk
  have hinit : auxInitCut C D (stDelRelQ C p' k) = ([], []) := by
    unfold auxInitCut stDelRelQ
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have htape : auxTape C D (stDelRelQ C p' k) =
      if p' = D.p then
        let gq := C.relQOut[k]?.getD 0
        singleTape (gateBase C gq + if D.pv gq then 6 else 16) [clsDelRelQ C p' k, clsRelQIn C p' k] true
      else fun _ => [] := by
    funext i
    unfold auxTape stDelRelQ
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega),
      show 24 * C.nRegs + 6 * C.gates.length + p' * (2 * C.nRegs) + k -
        (24 * C.nRegs + 6 * C.gates.length) = p' * (2 * C.nRegs) + k by omega]
    simp only [hdm.1, hdm.2]
    by_cases heq : p' = D.p <;> simp [heq]
  unfold auxFeed
  rw [hinit, htape]
  by_cases heq : p' = D.p
  · rw [if_pos heq, if_pos heq]
    have hhi := clsDelRelQ_info C hp' hk
    have hdurPos := (delRelQDur_bounds hC hk).1
    have hf := single_feed (N := compileNetwork C) (s := stDelRelQ C p' k)
      (c := clsDelRelQ C p' k) (ct := [clsRelQIn C p' k]) o
      (gateBase C (C.relQOut[k]?.getD 0) + if D.pv (C.relQOut[k]?.getD 0) then 6 else 16) true t
      (by rw [compileNetwork_station C hhi.1, hhi.2])
      (by rw [compileNetwork_service C hhi.1, hhi.2]; omega)
    rw [compileNetwork_service C hhi.1, hhi.2] at hf; exact hf
  · rw [if_neg heq, if_neg heq]
    exact feed_empty_silent _ _ o _ t (fun _ _ => rfl)

/-! ### 5. Exact completions of auxiliary stations and routing closure -/

theorem eq_stRelP_of_range {C : GateCircuit} {s : ℕ}
    (h1 : 4 * C.nRegs ≤ s) (h2 : s < 8 * C.nRegs) :
    ∃ p' k', p' < 2 ∧ k' < 2 * C.nRegs ∧ s = stRelP C p' k' := by
  have hK : 0 < 2 * C.nRegs := by omega
  refine ⟨(s - 4 * C.nRegs) / (2 * C.nRegs), (s - 4 * C.nRegs) % (2 * C.nRegs),
    Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ hK, ?_⟩
  unfold stRelP
  have hd := Nat.div_add_mod (s - 4 * C.nRegs) (2 * C.nRegs)
  rw [Nat.mul_comm] at hd; omega

theorem eq_stRelQ_of_range {C : GateCircuit} {s : ℕ}
    (h1 : 8 * C.nRegs ≤ s) (h2 : s < 12 * C.nRegs) :
    ∃ p' k', p' < 2 ∧ k' < 2 * C.nRegs ∧ s = stRelQ C p' k' := by
  have hK : 0 < 2 * C.nRegs := by omega
  refine ⟨(s - 8 * C.nRegs) / (2 * C.nRegs), (s - 8 * C.nRegs) % (2 * C.nRegs),
    Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ hK, ?_⟩
  unfold stRelQ
  have hd := Nat.div_add_mod (s - 8 * C.nRegs) (2 * C.nRegs)
  rw [Nat.mul_comm] at hd; omega

theorem eq_stGate_of_range {C : GateCircuit} {s : ℕ}
    (h1 : 12 * C.nRegs ≤ s) (h2 : s < 12 * C.nRegs + 2 * C.gates.length) :
    ∃ p' g, p' < 2 ∧ g < C.gates.length ∧ s = stGate C p' g := by
  have hG : 0 < C.gates.length := by omega
  refine ⟨(s - 12 * C.nRegs) / C.gates.length, (s - 12 * C.nRegs) % C.gates.length,
    Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ hG, ?_⟩
  unfold stGate
  have hd := Nat.div_add_mod (s - 12 * C.nRegs) C.gates.length
  rw [Nat.mul_comm] at hd; omega

theorem eq_stDelGate0_of_range {C : GateCircuit} {s : ℕ}
    (h1 : 12 * C.nRegs + 2 * C.gates.length ≤ s) (h2 : s < 12 * C.nRegs + 4 * C.gates.length) :
    ∃ p' g, p' < 2 ∧ g < C.gates.length ∧ s = stDelGate0 C p' g := by
  have hG : 0 < C.gates.length := by omega
  refine ⟨(s - (12 * C.nRegs + 2 * C.gates.length)) / C.gates.length,
    (s - (12 * C.nRegs + 2 * C.gates.length)) % C.gates.length,
    Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ hG, ?_⟩
  unfold stDelGate0
  have hd := Nat.div_add_mod (s - (12 * C.nRegs + 2 * C.gates.length)) C.gates.length
  rw [Nat.mul_comm] at hd; omega

theorem eq_stDelGate1_of_range {C : GateCircuit} {s : ℕ}
    (h1 : 12 * C.nRegs + 4 * C.gates.length ≤ s) (h2 : s < 12 * C.nRegs + 6 * C.gates.length) :
    ∃ p' g, p' < 2 ∧ g < C.gates.length ∧ s = stDelGate1 C p' g := by
  have hG : 0 < C.gates.length := by omega
  refine ⟨(s - (12 * C.nRegs + 4 * C.gates.length)) / C.gates.length,
    (s - (12 * C.nRegs + 4 * C.gates.length)) % C.gates.length,
    Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ hG, ?_⟩
  unfold stDelGate1
  have hd := Nat.div_add_mod (s - (12 * C.nRegs + 4 * C.gates.length)) C.gates.length
  rw [Nat.mul_comm] at hd; omega

theorem eq_stDelRelP_of_range {C : GateCircuit} {s : ℕ}
    (h1 : 12 * C.nRegs + 6 * C.gates.length ≤ s) (h2 : s < 24 * C.nRegs + 6 * C.gates.length) :
    ∃ p' k' j', p' < 2 ∧ k' < 2 * C.nRegs ∧ j' < 3 ∧ s = stDelRelP C p' k' j' := by
  set pkj := s - (12 * C.nRegs + 6 * C.gates.length)
  have hK : 0 < 2 * C.nRegs := by omega
  refine ⟨(pkj / 3) / (2 * C.nRegs), (pkj / 3) % (2 * C.nRegs), pkj % 3,
    Nat.div_lt_of_lt_mul (by omega), Nat.mod_lt _ hK, by omega, ?_⟩
  unfold stDelRelP
  have d1 := Nat.div_add_mod (pkj / 3) (2 * C.nRegs)
  rw [Nat.mul_comm] at d1
  have d2 := Nat.div_add_mod pkj 3
  rw [Nat.mul_comm] at d2
  rw [d1]; omega

theorem eq_stDelRelQ_of_range {C : GateCircuit} {s : ℕ}
    (h1 : 24 * C.nRegs + 6 * C.gates.length ≤ s) (h2 : s < numStations C) :
    ∃ p' k', p' < 2 ∧ k' < 2 * C.nRegs ∧ s = stDelRelQ C p' k' := by
  have hK : 0 < 2 * C.nRegs := by unfold numStations at h2; omega
  refine ⟨(s - (24 * C.nRegs + 6 * C.gates.length)) / (2 * C.nRegs),
    (s - (24 * C.nRegs + 6 * C.gates.length)) % (2 * C.nRegs),
    Nat.div_lt_of_lt_mul (by unfold numStations at h2; omega), Nat.mod_lt _ hK, ?_⟩
  unfold stDelRelQ
  have hd := Nat.div_add_mod (s - (24 * C.nRegs + 6 * C.gates.length)) (2 * C.nRegs)
  rw [Nat.mul_comm] at hd; omega

theorem singleState_completed_eq {s c : ℕ} {ct : Job} {start d : ℕ}
    {present : Bool} {t : ℕ} (hd : 0 < d) {j : Job}
    (hc : completed s (singleState s (c :: ct) start d present t).2 = some j) : j = ct := by
  rw [single_completed s c ct start d present t hd] at hc
  split_ifs at hc
  injection hc with h; exact h.symm

theorem gate1State_completed_eq_probe {s p c : ℕ} {pt : Job} {a d : ℕ}
    {present val : Bool} {t : ℕ} (hd : 10 < d) {j : Job}
    (hc : completed s (gate1State s (p :: pt) [c] a d present val t).2 = some j) : j = pt := by
  rw [gate1_completed s p c pt [] a d present val t hd] at hc
  by_cases ha : t = (if present && val then a + d + 1 else a + 6) ∧ (!pt.isEmpty) = true
  · rw [if_pos ha] at hc; injection hc with h; exact h.symm
  · rw [if_neg ha] at hc; simp at hc

theorem releasePState_completed_eq {s p c0 c1 c2 : ℕ} {pt : Job} {r0 d0 d1 d2 : ℕ}
    {sel : Option (Fin 3)} {t : ℕ} (hr0 : 6 ≤ r0) (hd0 : 10 < d0) (hd1 : 10 < d1) (hd2 : 10 < d2)
    {j : Job}
    (hc : completed s (releasePState s (p :: pt) [c0] [c1] [c2] r0 d0 d1 d2 sel t).2 = some j) :
    j = pt := by
  rw [releaseP_completed s p c0 c1 c2 pt r0 d0 d1 d2 sel t hr0 hd0 hd1 hd2] at hc
  split_ifs at hc
  injection hc with h; exact h.symm

/-- No auxiliary station `s ≥ 4 * C.nRegs` ever emits a job belonging to a detector station. -/
theorem auxFeed_not_belongs_det {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) {s k t : ℕ}
    (hs1 : 4 * C.nRegs ≤ s) (hs2 : s < numStations C) (hk : k < 2 * C.nRegs)
    {j : Job} (hc : completed s (auxFeed C D o s t).2 = some j) :
    belongs (compileNetwork C) (stDet C k) j = false := by
  have he := netE_ge C
  have hp := D.hp
  by_cases h1 : s < 8 * C.nRegs
  · obtain ⟨p', k', hp', hk', rfl⟩ := eq_stRelP_of_range hs1 h1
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
    simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stMain, stDet]
    exact beq_false_of_ne (by omega)
  by_cases h2 : s < 12 * C.nRegs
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
    simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stMain, stDet]
    exact beq_false_of_ne (by omega)
  by_cases h3 : s < 12 * C.nRegs + 2 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stGate_of_range (by omega) h3
    by_cases hpe : p' = D.p
    · subst hpe; rw [auxFeed_gate_cur_completed hC hP D o hg t] at hc
      by_cases ha : t = gateBase C g + (if D.pv g then 6 else 16) ∧ (!(followProbe C D.p g).isEmpty) = true
      · rw [if_pos ha] at hc; injection hc with hj; subst hj
        cases hbel : belongs (compileNetwork C) (stDet C k) (followProbe C D.p g) with
        | false => rfl
        | true =>
          rw [followProbe_belongs_iff hC hp] at hbel
          cases hfc : findGateProbeConsumer C g with
          | none => rw [hfc] at hbel; exact hbel.elim
          | some con =>
            rw [hfc] at hbel
            cases con <;> unfold stDet at hbel <;>
              first | (unfold stDelGate0 at hbel; omega) | (unfold stDelGate1 at hbel; omega) |
                      (unfold stDelRelP at hbel; omega) | (unfold stDelRelQ at hbel; omega)
      · rw [if_neg ha] at hc
        by_cases hb : C.nMem ≤ g ∧
            ((match C.gates[g]? with | some (.unary _) => true | _ => false) : Bool) = true ∧
            t = gateBase C g + (if D.ce g then 15 else 25) ∧ (!(gateContTail C D.p g).isEmpty) = true
        · rw [if_pos hb] at hc; injection hc with hj; subst hj
          cases hbel : belongs (compileNetwork C) (stDet C k) (gateContTail C D.p g) with
          | false => rfl
          | true =>
            rw [gateContTail_belongs_iff hC hp] at hbel
            obtain ⟨g', _, hst⟩ := hbel
            unfold stDet stDelGate0 at hst; omega
        · rw [if_neg hb] at hc; cases hc
    · have hp1 : p' = 1 - D.p := by omega
      subst hp1; rw [auxFeed_gate_prev D o hg t] at hc; simp [completed] at hc
  by_cases h4 : s < 12 * C.nRegs + 4 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stDelGate0_of_range (by omega) h4
    have hdurPos := (delGate0Dur_bounds hC hg).1
    have hjEq : j = gateIn0Route C p' g := by
      by_cases hpe : p' = D.p
      · subst hpe
        by_cases hmem : g < C.nMem
        · rw [auxFeed_delGate0_cur_mem hC D o hmem t] at hc
          by_cases hmp : D.mp = true
          · rw [if_pos hmp] at hc; dsimp only [delGate0Route] at hc
            exact singleState_completed_eq hdurPos hc
          · rw [if_neg hmp] at hc; simp [completed] at hc
        · rw [auxFeed_delGate0_cur_nonmem hC hP D o (by omega) hg t] at hc
          cases hsp : C.gates[g]? with
          | none => rw [hsp] at hc; simp [completed] at hc
          | some sp =>
            rw [hsp] at hc
            cases sp with
            | const1 => simp [completed] at hc
            | unary src =>
              cases src with
              | mem _ => simp [completed] at hc
              | report _ _ => dsimp only [delGate0Route] at hc; exact singleState_completed_eq hdurPos hc
              | gateProbe _ => dsimp only [delGate0Route] at hc; exact singleState_completed_eq hdurPos hc
              | gateCont _ => dsimp only [delGate0Route] at hc; exact singleState_completed_eq hdurPos hc
            | nor s0 _ =>
              cases s0 with
              | gateProbe _ => dsimp only [delGate0Route] at hc; exact singleState_completed_eq hdurPos hc
              | _ => simp [completed] at hc
      · have hp1 : p' = 1 - D.p := by omega
        subst hp1; rw [auxFeed_delGate0_prev hC D o hg t] at hc
        by_cases hmem : g < C.nMem
        · rw [if_pos hmem] at hc; dsimp only [delGate0Route] at hc
          exact singleState_completed_eq hdurPos hc
        · rw [if_neg hmem] at hc; simp [completed] at hc
    subst hjEq
    have hi := clsGateIn0_info C hp' hg
    simp only [gateIn0Route, belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stGate, stDet]
    exact beq_false_of_ne (by omega)
  by_cases h5 : s < 12 * C.nRegs + 6 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stDelGate1_of_range (by omega) h5
    have hdurPos := (delGate1Dur_bounds hC hg).1
    rw [auxFeed_delGate1 hC D o hp' hg t] at hc
    have hjEq : j = [clsGateIn1 C p' g] := by
      by_cases hpe : p' = D.p
      · rw [if_pos hpe] at hc
        cases hsp : C.gates[g]? with
        | none => rw [hsp] at hc; simp [completed] at hc
        | some sp =>
          rw [hsp] at hc
          cases sp with
          | const1 => simp [completed] at hc
          | unary _ => simp [completed] at hc
          | nor _ s1 => cases s1 with
            | gateProbe _ => exact singleState_completed_eq hdurPos hc
            | _ => simp [completed] at hc
      · rw [if_neg hpe] at hc; simp [completed] at hc
    subst hjEq
    have hi := clsGateIn1_info C hp' hg
    simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stGate, stDet]
    exact beq_false_of_ne (by omega)
  by_cases h6 : s < 24 * C.nRegs + 6 * C.gates.length
  · obtain ⟨p', k', jIdx, hp', hk', hjLt, rfl⟩ := eq_stDelRelP_of_range (by omega) h6
    have hdurPos := (delRelPDur_bounds hC hk' jIdx).1
    rw [auxFeed_delRelP hC D o hp' hk' hjLt t] at hc
    have hjEq : j = [clsRelPIn C p' k' jIdx] := by
      by_cases hpe : p' = D.p
      · rw [if_pos hpe] at hc; dsimp only at hc; exact singleState_completed_eq hdurPos hc
      · rw [if_neg hpe] at hc; simp [completed] at hc
    subst hjEq
    have hi := clsRelPIn_info C hp' hk' hjLt
    simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stRelP, stDet]
    exact beq_false_of_ne (by omega)
  · obtain ⟨p', k', hp', hk', rfl⟩ := eq_stDelRelQ_of_range (by omega) hs2
    have hdurPos := (delRelQDur_bounds hC hk').1
    rw [auxFeed_delRelQ hC D o hp' hk' t] at hc
    have hjEq : j = [clsRelQIn C p' k'] := by
      by_cases hpe : p' = D.p
      · rw [if_pos hpe] at hc; dsimp only at hc; exact singleState_completed_eq hdurPos hc
      · rw [if_neg hpe] at hc; simp [completed] at hc
    subst hjEq
    have hi := clsRelQIn_info C hp' hk'
    simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stRelQ, stDet]
    exact beq_false_of_ne (by omega)

/-- Exact routed arrivals into a main station `stMain C k` from ALL auxiliary stations
(only `stRelP C 0 k`, `stRelP C 1 k`, `stRelQ C 0 k`, `stRelQ C 1 k` can route to `stMain C k`). -/
theorem auxFeed_main_completions {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D : CircuitFrameData C) (o : EventOrder) {k t : ℕ}
    (hk : k < 2 * C.nRegs) (ht : t < 900 * netE C) :
    (∀ s, 4 * C.nRegs ≤ s → s < numStations C →
      s ≠ stRelP C 0 k → s ≠ stRelP C 1 k → s ≠ stRelQ C 0 k → s ≠ stRelQ C 1 k →
      ∀ j, completed s (auxFeed C D o s t).2 = some j →
        belongs (compileNetwork C) (stMain C k) j = false) ∧
    completed (stRelP C D.p k) (auxFeed C D o (stRelP C D.p k) t).2 =
      (match D.curRelP k with
       | none => if t = 600 * netE C then some [clsP C k] else none
       | some ⟨0, _⟩ => if t = 700 * netE C then some [clsP C k] else none
       | some ⟨1, _⟩ => if t = 800 * netE C then some [clsP C k] else none
       | some ⟨2, _⟩ => none) ∧
    completed (stRelP C (1 - D.p) k) (auxFeed C D o (stRelP C (1 - D.p) k) t).2 =
      (match D.prevRelP with
       | some sel => if sel k = some 2 ∧ t = 50 * netE C then some [clsP C k] else none
       | none => none) ∧
    completed (stRelQ C D.p k) (auxFeed C D o (stRelQ C D.p k) t).2 =
      (if D.curRelQ k = false ∧ t = 50 * netE C then some [clsQ C k] else none) ∧
    completed (stRelQ C (1 - D.p) k) (auxFeed C D o (stRelQ C (1 - D.p) k) t).2 =
      (match D.prevRelQ with
       | some qv => if qv k = true ∧ t = 50 * netE C then some [clsQ C k] else none
       | none => none) := by
  have he := netE_ge C
  have hp := D.hp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs1 hs2 hneP0 hneP1 hneQ0 hneQ1 j hc
    by_cases h1 : s < 8 * C.nRegs
    · obtain ⟨p', k', hp', hk', rfl⟩ := eq_stRelP_of_range hs1 h1
      have hkNe : k' ≠ k := by
        intro heq; subst heq; rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl
        · exact hneP0 rfl
        · exact hneP1 rfl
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
      simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stMain]
      exact beq_false_of_ne hkNe
    by_cases h2 : s < 12 * C.nRegs
    · obtain ⟨p', k', hp', hk', rfl⟩ := eq_stRelQ_of_range (by omega) h2
      have hkNe : k' ≠ k := by
        intro heq; subst heq; rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl
        · exact hneQ0 rfl
        · exact hneQ1 rfl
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
      simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stMain]
      exact beq_false_of_ne hkNe
    by_cases h3 : s < 12 * C.nRegs + 2 * C.gates.length
    · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stGate_of_range (by omega) h3
      by_cases hpe : p' = D.p
      · subst hpe; rw [auxFeed_gate_cur_completed hC hP D o hg t] at hc
        by_cases ha : t = gateBase C g + (if D.pv g then 6 else 16) ∧ (!(followProbe C D.p g).isEmpty) = true
        · rw [if_pos ha] at hc; injection hc with hj; subst hj
          cases hbel : belongs (compileNetwork C) (stMain C k) (followProbe C D.p g) with
          | false => rfl
          | true =>
            rw [followProbe_belongs_iff hC hp] at hbel
            cases hfc : findGateProbeConsumer C g with
            | none => rw [hfc] at hbel; exact hbel.elim
            | some con =>
              rw [hfc] at hbel
              cases con <;> unfold stMain at hbel <;>
                first | (unfold stDelGate0 at hbel; omega) | (unfold stDelGate1 at hbel; omega) |
                        (unfold stDelRelP at hbel; omega) | (unfold stDelRelQ at hbel; omega)
        · rw [if_neg ha] at hc
          by_cases hb : C.nMem ≤ g ∧
              ((match C.gates[g]? with | some (.unary _) => true | _ => false) : Bool) = true ∧
              t = gateBase C g + (if D.ce g then 15 else 25) ∧ (!(gateContTail C D.p g).isEmpty) = true
          · rw [if_pos hb] at hc; injection hc with hj; subst hj
            cases hbel : belongs (compileNetwork C) (stMain C k) (gateContTail C D.p g) with
            | false => rfl
            | true =>
              rw [gateContTail_belongs_iff hC hp] at hbel
              obtain ⟨g', _, hst⟩ := hbel
              unfold stMain stDelGate0 at hst; omega
          · rw [if_neg hb] at hc; cases hc
      · have hp1 : p' = 1 - D.p := by omega
        subst hp1; rw [auxFeed_gate_prev D o hg t] at hc; simp [completed] at hc
    by_cases h4 : s < 12 * C.nRegs + 4 * C.gates.length
    · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stDelGate0_of_range (by omega) h4
      have hdurPos := (delGate0Dur_bounds hC hg).1
      have hjEq : j = gateIn0Route C p' g := by
        by_cases hpe : p' = D.p
        · subst hpe
          by_cases hmem : g < C.nMem
          · rw [auxFeed_delGate0_cur_mem hC D o hmem t] at hc
            by_cases hmp : D.mp = true
            · rw [if_pos hmp] at hc; dsimp only [delGate0Route] at hc
              exact singleState_completed_eq hdurPos hc
            · rw [if_neg hmp] at hc; simp [completed] at hc
          · rw [auxFeed_delGate0_cur_nonmem hC hP D o (by omega) hg t] at hc
            cases hsp : C.gates[g]? with
            | none => rw [hsp] at hc; simp [completed] at hc
            | some sp =>
              rw [hsp] at hc
              cases sp with
              | const1 => simp [completed] at hc
              | unary src => cases src with
                | mem _ => simp [completed] at hc
                | report _ _ => dsimp only [delGate0Route] at hc; exact singleState_completed_eq hdurPos hc
                | gateProbe _ => dsimp only [delGate0Route] at hc; exact singleState_completed_eq hdurPos hc
                | gateCont _ => dsimp only [delGate0Route] at hc; exact singleState_completed_eq hdurPos hc
              | nor s0 _ => cases s0 with
                | gateProbe _ => dsimp only [delGate0Route] at hc; exact singleState_completed_eq hdurPos hc
                | _ => simp [completed] at hc
        · have hp1 : p' = 1 - D.p := by omega
          subst hp1; rw [auxFeed_delGate0_prev hC D o hg t] at hc
          by_cases hmem : g < C.nMem
          · rw [if_pos hmem] at hc; dsimp only [delGate0Route] at hc
            exact singleState_completed_eq hdurPos hc
          · rw [if_neg hmem] at hc; simp [completed] at hc
      subst hjEq
      have hi := clsGateIn0_info C hp' hg
      simp only [gateIn0Route, belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stGate, stMain]
      exact beq_false_of_ne (by omega)
    by_cases h5 : s < 12 * C.nRegs + 6 * C.gates.length
    · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stDelGate1_of_range (by omega) h5
      have hdurPos := (delGate1Dur_bounds hC hg).1
      rw [auxFeed_delGate1 hC D o hp' hg t] at hc
      have hjEq : j = [clsGateIn1 C p' g] := by
        by_cases hpe : p' = D.p
        · rw [if_pos hpe] at hc
          cases hsp : C.gates[g]? with
          | none => rw [hsp] at hc; simp [completed] at hc
          | some sp =>
            rw [hsp] at hc
            cases sp with
            | const1 => simp [completed] at hc
            | unary _ => simp [completed] at hc
            | nor _ s1 => cases s1 with
              | gateProbe _ => exact singleState_completed_eq hdurPos hc
              | _ => simp [completed] at hc
        · rw [if_neg hpe] at hc; simp [completed] at hc
      subst hjEq
      have hi := clsGateIn1_info C hp' hg
      simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stGate, stMain]
      exact beq_false_of_ne (by omega)
    by_cases h6 : s < 24 * C.nRegs + 6 * C.gates.length
    · obtain ⟨p', k', jIdx, hp', hk', hjLt, rfl⟩ := eq_stDelRelP_of_range (by omega) h6
      have hdurPos := (delRelPDur_bounds hC hk' jIdx).1
      rw [auxFeed_delRelP hC D o hp' hk' hjLt t] at hc
      have hjEq : j = [clsRelPIn C p' k' jIdx] := by
        by_cases hpe : p' = D.p
        · rw [if_pos hpe] at hc; dsimp only at hc; exact singleState_completed_eq hdurPos hc
        · rw [if_neg hpe] at hc; simp [completed] at hc
      subst hjEq
      have hi := clsRelPIn_info C hp' hk' hjLt
      simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stRelP, stMain]
      exact beq_false_of_ne (by omega)
    · obtain ⟨p', k', hp', hk', rfl⟩ := eq_stDelRelQ_of_range (by omega) hs2
      have hdurPos := (delRelQDur_bounds hC hk').1
      rw [auxFeed_delRelQ hC D o hp' hk' t] at hc
      have hjEq : j = [clsRelQIn C p' k'] := by
        by_cases hpe : p' = D.p
        · rw [if_pos hpe] at hc; dsimp only at hc; exact singleState_completed_eq hdurPos hc
        · rw [if_neg hpe] at hc; simp [completed] at hc
      subst hjEq
      have hi := clsRelQIn_info C hp' hk'
      simp only [belongs, List.head?_cons, Option.any_some, compileNetwork_station C hi.1, hi.2, stRelQ, stMain]
      exact beq_false_of_ne (by omega)
  · rw [auxFeed_relP_cur D o hk t,
      releaseP_completed _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
    cases hsel : D.curRelP k with
    | none => simp [releasePTick]
    | some idx =>
      fin_cases idx
      · simp [releasePTick, show 600 * netE C - 5 + (100 * netE C + 5) = 700 * netE C by omega]
      · simp [releasePTick, show 600 * netE C - 5 + (200 * netE C + 5) = 800 * netE C by omega]
      · simp [releasePTick, show t ≠ 600 * netE C - 5 + (350 * netE C + 5) by omega]
  · rw [auxFeed_relP_prev D o hk t]
    cases hpr : D.prevRelP with
    | none => rfl
    | some sel =>
      dsimp only
      rw [releaseP_completed _ _ _ _ _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)]
      cases hsel : sel k with
      | none => simp [releasePTick, show 900 * netE C + t ≠ 600 * netE C by omega]
      | some idx =>
        fin_cases idx
        · simp [releasePTick, show 900 * netE C + t ≠ 600 * netE C - 5 + (100 * netE C + 5) by omega]
        · simp [releasePTick, show 900 * netE C + t ≠ 600 * netE C - 5 + (200 * netE C + 5) by omega]
        · simp [releasePTick, show (900 * netE C + t = 600 * netE C - 5 + (350 * netE C + 5)) ↔
            t = 50 * netE C by omega]
  · rw [auxFeed_relQ_cur D o hk t, gate1_completed _ _ _ _ _ _ _ _ _ _ (by omega)]
    cases hq : D.curRelQ k with
    | false => simp [show 50 * netE C - 6 + 6 = 50 * netE C by omega]
    | true => simp [show t ≠ 50 * netE C - 6 + (900 * netE C + 5) + 1 by omega]
  · rw [auxFeed_relQ_prev D o hk t]
    cases hpr : D.prevRelQ with
    | none => rfl
    | some qv =>
      dsimp only
      rw [gate1_completed _ _ _ _ _ _ _ _ _ _ (by omega)]
      cases hq : qv k with
      | false => simp [show 900 * netE C + t ≠ 50 * netE C - 6 + 6 by omega]
      | true =>
        simp [show (900 * netE C + t = 50 * netE C - 6 + (900 * netE C + 5) + 1) ↔
          t = 50 * netE C by omega]

/-- Terminal auxiliary cut at `t = 900 * e`: matches `auxInitCut C Dnext s` for ANY next-frame
data `Dnext` with `p = 1 - D.p`, `mp = true`, `mi i = D.pv (C.memOut[i]?.getD 0)`,
`prevRelP = some D.curRelP`, `prevRelQ = some D.curRelQ`, and `qPop ≤ 5` on every auxiliary station. -/
theorem auxFeed_terminal_cut {C : GateCircuit} (hC : C.WF) (hP : C.PresentWF)
    (D Dnext : CircuitFrameData C) (o : EventOrder)
    (hpN : Dnext.p = 1 - D.p) (hmpN : Dnext.mp = true)
    (hmiN : ∀ i < C.nMem, Dnext.mi i = D.pv (C.memOut[i]?.getD 0))
    (hprP : Dnext.prevRelP = some D.curRelP)
    (hprQ : Dnext.prevRelQ = some D.curRelQ)
    {s : ℕ} (hs1 : 4 * C.nRegs ≤ s) (hs2 : s < numStations C) :
    auxFeed C D o s (900 * netE C) = auxInitCut C Dnext s ∧
    qPop (auxInitCut C Dnext s) ≤ 5 := by
  have he := netE_ge C
  have hp := D.hp
  have h1p : 1 - Dnext.p = D.p := by omega
  by_cases h1 : s < 8 * C.nRegs
  · obtain ⟨p', k, hp', hk, rfl⟩ := eq_stRelP_of_range hs1 h1
    have hpk : p' * (2 * C.nRegs) + k < 4 * C.nRegs := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hk
    have hcutEq : auxInitCut C Dnext (stRelP C p' k) =
        if p' = D.p then
          releasePState (stRelP C p' k) [clsRelPProbe C p' k, clsP C k]
            [clsRelPIn C p' k 0] [clsRelPIn C p' k 1] [clsRelPIn C p' k 2]
            (600 * netE C) (100 * netE C + 5) (200 * netE C + 5) (350 * netE C + 5)
            (D.curRelP k) (900 * netE C)
        else ([], []) := by
      unfold auxInitCut stRelP
      rw [if_pos (by omega), show 4 * C.nRegs + p' * (2 * C.nRegs) + k - 4 * C.nRegs =
        p' * (2 * C.nRegs) + k by omega]
      simp only [hdm.1, hdm.2, h1p, hprP]
    rw [hcutEq]
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl, auxFeed_relP_cur D o hk]
      exact ⟨rfl, le_trans (releaseP_pop_le _ _ _ _ _ _ _ _ _ _ _) (by omega)⟩
    · have hp1 : p' = 1 - D.p := by omega
      subst hp1; rw [if_neg (by omega), auxFeed_relP_prev D o hk]
      refine ⟨?_, by simp [qPop]⟩
      cases hpr : D.prevRelP with
      | none => rfl
      | some sel =>
        exact releaseP_empty _ _ _ _ _ _ _ _ _ _ (by omega) (by omega)
  by_cases h2 : s < 12 * C.nRegs
  · obtain ⟨p', k, hp', hk, rfl⟩ := eq_stRelQ_of_range (by omega) h2
    have hpk : p' * (2 * C.nRegs) + k < 4 * C.nRegs := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hk
    have hcutEq : auxInitCut C Dnext (stRelQ C p' k) =
        if p' = D.p then
          gate1State (stRelQ C p' k) [clsRelQProbe C p' k, clsQ C k]
            [clsRelQIn C p' k] (50 * netE C - 6) (900 * netE C + 5) true (D.curRelQ k) (900 * netE C)
        else ([], []) := by
      unfold auxInitCut stRelQ
      rw [if_neg (by omega), if_pos (by omega), show 8 * C.nRegs + p' * (2 * C.nRegs) + k - 8 * C.nRegs =
        p' * (2 * C.nRegs) + k by omega]
      simp only [hdm.1, hdm.2, h1p, hprQ]
    rw [hcutEq]
    by_cases hpe : p' = D.p
    · subst hpe; rw [if_pos rfl, auxFeed_relQ_cur D o hk]
      exact ⟨rfl, le_trans (gate1_pop_le _ _ _ _ _ _ _ _) (by omega)⟩
    · have hp1 : p' = 1 - D.p := by omega
      subst hp1; rw [if_neg (by omega), auxFeed_relQ_prev D o hk]
      refine ⟨?_, by simp [qPop]⟩
      cases hpr : D.prevRelQ with
      | none => rfl
      | some qv => exact gate1_empty _ _ _ _ _ _ _ (by omega) (by omega)
  by_cases h3 : s < 12 * C.nRegs + 2 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stGate_of_range (by omega) h3
    have hpg : p' * C.gates.length + g < 2 * C.gates.length := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hcutEq : auxInitCut C Dnext (stGate C p' g) = ([], []) := by
      unfold auxInitCut stGate; rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    rw [hcutEq]
    refine ⟨?_, by simp [qPop]⟩
    have hgb := gateBase_lt C hg
    by_cases hpe : p' = D.p
    · subst hpe; rw [auxFeed_gate_cur hC D o hg]
      cases C.gates[g]? with
      | none => rfl
      | some sp => cases sp with
        | const1 => exact single_empty _ _ _ _ _ (by omega)
        | unary _ => exact gate1_empty _ _ _ _ _ _ _ (by omega) (by omega)
        | nor s0 s1 =>
          cases s0 <;> cases s1 <;> try rfl
          exact gate2_empty _ _ _ _ _ _ _ (by omega)
    · have hp1 : p' = 1 - D.p := by omega
      subst hp1; exact auxFeed_gate_prev D o hg _
  by_cases h4 : s < 12 * C.nRegs + 4 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stDelGate0_of_range (by omega) h4
    have hpg : p' * C.gates.length + g < 2 * C.gates.length := by
      rcases (show p' = 0 ∨ p' = 1 by omega) with rfl | rfl <;> omega
    have hdm := div_mod_two_mul (p := p') hg
    have hcutEq : auxInitCut C Dnext (stDelGate0 C p' g) =
        if p' = 1 - D.p ∧ g < C.nMem then
          let gm := C.memOut[g]?.getD 0
          singleState (stDelGate0 C p' g) (delGate0Route C p' g)
            (gateBase C gm + if D.pv gm then 6 else 16) (delGate0Dur C g) true (900 * netE C)
        else ([], []) := by
      unfold auxInitCut stDelGate0
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
        show 12 * C.nRegs + 2 * C.gates.length + p' * C.gates.length + g -
          (12 * C.nRegs + 2 * C.gates.length) = p' * C.gates.length + g by omega]
      simp only [hdm.1, hdm.2, hpN, hmpN, and_true]
      by_cases hc : p' = 1 - D.p ∧ g < C.nMem
      · rw [if_pos hc, if_pos hc, hmiN g hc.2]
      · rw [if_neg hc, if_neg hc]
    rw [hcutEq]
    have hgb := gateBase_lt C hg
    by_cases hpe : p' = D.p
    · subst hpe
      rw [if_neg (by omega)]
      refine ⟨?_, by simp [qPop]⟩
      by_cases hmem : g < C.nMem
      · rw [auxFeed_delGate0_cur_mem hC D o hmem]
        by_cases hmp : D.mp = true
        · rw [if_pos hmp]
          apply single_empty
          have hsp := (hC.2.2.2.2.2.2.2.2.2.1 g hmem).2
          have hgmLt : C.memOut[g]?.getD 0 < C.gates.length := by
            have hiLen : g < C.memOut.length := by rw [hC.1]; exact hmem
            have hmem' : C.memOut[g]?.getD 0 ∈ C.memOut := by
              rw [List.getElem?_eq_getElem hiLen]; exact List.getElem_mem hiLen
            exact hC.2.2.2.2.2.2.1 _ hmem'
          have hgbM := gateBase_lt C hgmLt
          unfold delGate0Dur; rw [hsp]; dsimp only [originDelayDur]
          cases D.mi g <;> simp <;> omega
        · rw [if_neg hmp]
      · rw [auxFeed_delGate0_cur_nonmem hC hP D o (by omega) hg]
        have hdur := (delGate0Dur_bounds hC hg).2
        have hlt := hC.2.2.2.2.1 g hg
        cases hsp : C.gates[g]? with
        | none => rfl
        | some sp => cases sp with
          | const1 => rfl
          | unary src =>
            cases src with
            | mem _ => rfl
            | report r side =>
              apply single_empty
              unfold delGate0Dur; rw [hsp]; dsimp only [originDelayDur]
              cases D.ri r side <;> simp <;> omega
            | gateProbe g0 =>
              have hg0 : g0 < g := by
                rw [List.getElem?_eq_getElem hg] at hsp
                exact hlt (.gateProbe g0) (by rw [Option.some.inj hsp]; simp [gateInputs])
              have hgb0 := gateBase_lt C (Nat.lt_trans hg0 hg)
              apply single_empty
              unfold delGate0Dur; rw [hsp]; dsimp only [originDelayDur]
              cases D.pv g0 <;> simp <;> omega
            | gateCont g0 =>
              have hg0 : g0 < g := by
                rw [List.getElem?_eq_getElem hg] at hsp
                exact hlt (.gateCont g0) (by rw [Option.some.inj hsp]; simp [gateInputs])
              have hgb0 := gateBase_lt C (Nat.lt_trans hg0 hg)
              apply single_empty
              unfold delGate0Dur; rw [hsp]; dsimp only [originDelayDur]
              cases D.ce g0 <;> simp <;> omega
          | nor s0 _ =>
            cases s0 with
            | gateProbe g0 =>
              have hg0 : g0 < g := by
                rw [List.getElem?_eq_getElem hg] at hsp
                exact hlt (.gateProbe g0) (by rw [Option.some.inj hsp]; simp [gateInputs])
              have hgb0 := gateBase_lt C (Nat.lt_trans hg0 hg)
              apply single_empty
              unfold delGate0Dur; rw [hsp]; dsimp only [originDelayDur]
              cases D.pv g0 <;> simp <;> omega
            | _ => rfl
    · have hp1 : p' = 1 - D.p := by omega
      subst hp1
      rw [auxFeed_delGate0_prev hC D o hg]
      by_cases hmem : g < C.nMem
      · rw [if_pos hmem, if_pos ⟨rfl, hmem⟩]
        exact ⟨rfl, le_trans (single_pop_le _ _ _ _ _ _) (by omega)⟩
      · rw [if_neg hmem, if_neg (by omega)]
        exact ⟨rfl, by simp [qPop]⟩
  by_cases h5 : s < 12 * C.nRegs + 6 * C.gates.length
  · obtain ⟨p', g, hp', hg, rfl⟩ := eq_stDelGate1_of_range (by omega) h5
    have hcutEq : auxInitCut C Dnext (stDelGate1 C p' g) = ([], []) := by
      unfold auxInitCut stDelGate1; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hcutEq, auxFeed_delGate1 hC D o hp' hg]
    refine ⟨?_, by simp [qPop]⟩
    split_ifs
    · cases hsp : C.gates[g]? with
      | none => rfl
      | some sp => cases sp with
        | const1 => rfl
        | unary _ => rfl
        | nor _ s1 => cases s1 with
          | gateProbe g1 =>
            have hg1 : g1 < g := by
              rw [List.getElem?_eq_getElem hg] at hsp
              exact hC.2.2.2.2.1 g hg (.gateProbe g1) (by rw [Option.some.inj hsp]; simp [gateInputs])
            have hgb := gateBase_lt C hg
            have hgb1 := gateBase_lt C (Nat.lt_trans hg1 hg)
            apply single_empty
            unfold delGate1Dur; rw [hsp]; dsimp only [originDelayDur]
            cases D.pv g1 <;> simp <;> omega
          | _ => rfl
    · rfl
  by_cases h6 : s < 24 * C.nRegs + 6 * C.gates.length
  · obtain ⟨p', k, j, hp', hk, hj, rfl⟩ := eq_stDelRelP_of_range (by omega) h6
    have hcutEq : auxInitCut C Dnext (stDelRelP C p' k j) = ([], []) := by
      unfold auxInitCut stDelRelP; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hcutEq, auxFeed_delRelP hC D o hp' hk hj]
    refine ⟨?_, by simp [qPop]⟩
    split_ifs
    · have hgb := gateBase_lt C (relPGateOf_lt hC hk j)
      apply single_empty
      unfold delRelPDur; cases D.pv (relPGateOf C k j) <;> simp <;> omega
    · rfl
  · obtain ⟨p', k, hp', hk, rfl⟩ := eq_stDelRelQ_of_range (by omega) hs2
    have hcutEq : auxInitCut C Dnext (stDelRelQ C p' k) = ([], []) := by
      unfold auxInitCut stDelRelQ; rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    rw [hcutEq, auxFeed_delRelQ hC D o hp' hk]
    refine ⟨?_, by simp [qPop]⟩
    split_ifs
    · have hgqLt : C.relQOut[k]?.getD 0 < C.gates.length := by
        have hkLen : k < C.relQOut.length := by rw [hC.2.2.1]; exact hk
        have hmem : C.relQOut[k]?.getD 0 ∈ C.relQOut := by
          rw [List.getElem?_eq_getElem hkLen]; exact List.getElem_mem hkLen
        exact hC.2.2.2.2.2.2.2.2.1 _ hmem
      have hgb := gateBase_lt C hgqLt
      apply single_empty
      unfold delRelQDur; cases D.pv (C.relQOut[k]?.getD 0) <;> simp <;> omega
    · rfl

#print axioms lowerSLP_presentWF
#print axioms evalGates_at
#print axioms frame0_main_even
#print axioms frame0_main_odd
#print axioms auxFeed_not_belongs_det
#print axioms auxFeed_main_completions
#print axioms auxFeed_terminal_cut

end QueueCircuit
