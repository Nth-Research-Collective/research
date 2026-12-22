import LowerCorrect

namespace QueueCircuit

open QueueController

/-! Proof that `controllerSLP P` is well-formed and computes the exact
next-state bits and `P`/`Q` release selector indicators of
`QueueController.step P.prog P.entry` for every well-formed `P : FinProg`
and every well-formed state `x` (including Frame 0 all-false memory via
`allZeroState P`), composed with `lowerSLP_correct` in `controllerCircuit_correct`. -/

/-- A state with `ready = false` whose `encodeState` is identically `false`. -/
def allZeroState (P : FinProg) : State ℕ ℕ :=
  ⟨false, fun _ => ⟨false, .hold⟩, P.code.length, .first, false, false⟩

theorem encodeState_allZero (P : FinProg) (i : ℕ) :
    encodeState P (allZeroState P) i = false := by
  unfold encodeState allZeroState memCount
  split_ifs with h0 h1 h2 h3 h4 h5 h6 h7 h8 <;> simp
  omega

theorem stateWF_allZero (P : FinProg) : StateWF P (allZeroState P) := by
  intro h; simp [allZeroState] at h

theorem stateWF_step {P : FinProg} (hP : P.WF) {x : State ℕ ℕ} (hx : StateWF P x)
    (rep : ℕ → Bool → Bool) : StateWF P (step P.prog P.entry x rep) := by
  intro _
  unfold step
  cases hr : x.ready with
  | false => simp [initial, hP.2.1]
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have hpc : x.pc < P.code.length := hx hr
    have hprog := hP.2.2 x.pc hpc
    cases hpi : P.prog x.pc with
    | halt => simpa using hpc
    | inc r next =>
      rw [hpi] at hprog
      unfold runAddressed
      cases hsw : switches x rep r <;> cases x.phase <;> simp [hsw, hpc, hprog.2]
    | dec r sp sz =>
      rw [hpi] at hprog
      unfold runAddressed
      cases hsw : switches x rep r <;> cases x.phase <;> cases x.tookZero <;>
        simp [hsw, hpc, hprog.2.1, hprog.2.2]

private def HasVal (nIn : ℕ) (init : List Bool) (ops : List BOp) (w : ℕ) (b : Bool) : Prop :=
  w < nIn + ops.length ∧ (evalOps init ops)[w]? = some b

private theorem HasVal.mono {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    {a b : List BOp} {w : ℕ} {v : Bool} (he : Ext nIn a b) (h : HasVal nIn init a w v) :
    HasVal nIn init b w v :=
  ⟨Nat.lt_of_lt_of_le h.1 (Nat.add_le_add_left (ext_len he) _), by
    rw [ext_eval hinit he h.1]; exact h.2⟩

private theorem hasVal_in {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) {w : ℕ} {b : Bool} (hw : w < nIn) (hb : init[w]? = some b) :
    HasVal nIn init ops w b :=
  ⟨by omega, by rw [evalOps_prefix init ops (by omega)]; exact hb⟩

private theorem encodeState_idxReady (P : FinProg) (x : State ℕ ℕ) :
    encodeState P x idxReady = x.ready := rfl

private theorem encodeState_idxPh1 (P : FinProg) (x : State ℕ ℕ) :
    encodeState P x idxPh1 = (x.phase == .second) := rfl

private theorem encodeState_idxPh2 (P : FinProg) (x : State ℕ ℕ) :
    encodeState P x idxPh2 = (x.phase == .third) := rfl

private theorem encodeState_idxJust (P : FinProg) (x : State ℕ ℕ) :
    encodeState P x idxJust = x.justStarted := rfl

private theorem encodeState_idxTookZero (P : FinProg) (x : State ℕ ℕ) :
    encodeState P x idxTookZero = x.tookZero := rfl

private theorem encodeState_idxSender (P : FinProg) (x : State ℕ ℕ) {r : ℕ} (hr : r < P.nRegs) :
    encodeState P x (idxSender r) = (x.pair r).sender := by
  unfold encodeState idxSender
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_pos (by omega)]
  simp

private theorem encodeState_idxQ1 (P : FinProg) (x : State ℕ ℕ) {r : ℕ} (hr : r < P.nRegs) :
    encodeState P x (idxQ1 P r) = ((x.pair r).cmd == .inc) := by
  unfold encodeState idxQ1
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp [show 5 + P.nRegs + r - 5 - P.nRegs = r by omega]

private theorem encodeState_idxQ3 (P : FinProg) (x : State ℕ ℕ) {r : ℕ} (hr : r < P.nRegs) :
    encodeState P x (idxQ3 P r) = ((x.pair r).cmd == .dec) := by
  unfold encodeState idxQ3
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp [show 5 + 2 * P.nRegs + r - 5 - 2 * P.nRegs = r by omega]

private theorem encodeState_idxPc (P : FinProg) (x : State ℕ ℕ) {l : ℕ} (hl : l < P.code.length) :
    encodeState P x (idxPc P l) = (x.pc == l) := by
  unfold encodeState idxPc memCount
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
  simp [show 5 + 3 * P.nRegs + l - 5 - 3 * P.nRegs = l by omega]

/-- Desired `P` selector choice (`Option (Fin 3)`) for register `r` on `side`
given the next `PairControl` `pc`. -/
def expectedRelPSel (pc : PairControl) (side : Bool) : Option (Fin 3) :=
  if side == pc.sender then
    match pc.cmd with
    | .dec => none
    | .hold => some 0
    | .inc => some 1
  else some 2

def relPIndicatorsMatch (b0 b1 b2 : Bool) (sel : Option (Fin 3)) : Prop :=
  b0 = (sel == some 0) ∧ b1 = (sel == some 1) ∧ b2 = (sel == some 2)

/-! ### Helper Boolean specifications and input-wire lemmas -/

section StageSpecs

variable (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool)

private abbrev nInOf (P : FinProg) : ℕ := memCount P + 2 * P.nRegs
private abbrev initOf (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : List Bool :=
  slpInitVals (memCount P) P.nRegs (encodeState P x) rep

private theorem hinitOf : (initOf P x rep).length = nInOf P :=
  slpInitVals_length (memCount P) P.nRegs (encodeState P x) rep

private theorem hvReady (ops : List BOp) :
    HasVal (nInOf P) (initOf P x rep) ops idxReady x.ready :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxReady])
    (slpInitVals_mem _ _ _ _ (by simp [memCount, idxReady]))

private theorem hvPh1 (ops : List BOp) :
    HasVal (nInOf P) (initOf P x rep) ops idxPh1 (x.phase == .second) :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxPh1]; omega)
    (slpInitVals_mem _ _ _ _ (by simp [memCount, idxPh1]; omega))

private theorem hvPh2 (ops : List BOp) :
    HasVal (nInOf P) (initOf P x rep) ops idxPh2 (x.phase == .third) :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxPh2]; omega)
    (slpInitVals_mem _ _ _ _ (by simp [memCount, idxPh2]; omega))

private theorem hvJust (ops : List BOp) :
    HasVal (nInOf P) (initOf P x rep) ops idxJust x.justStarted :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxJust]; omega)
    (slpInitVals_mem _ _ _ _ (by simp [memCount, idxJust]; omega))

private theorem hvTZ (ops : List BOp) :
    HasVal (nInOf P) (initOf P x rep) ops idxTookZero x.tookZero :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxTookZero]; omega)
    (slpInitVals_mem _ _ _ _ (by simp [memCount, idxTookZero]; omega))

private theorem hvSender (ops : List BOp) {r : ℕ} (hr : r < P.nRegs) :
    HasVal (nInOf P) (initOf P x rep) ops (idxSender r) (x.pair r).sender :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxSender]; omega)
    (by rw [slpInitVals_mem _ _ _ _ (by simp [memCount, idxSender]; omega),
      encodeState_idxSender P x hr])

private theorem hvQ1 (ops : List BOp) {r : ℕ} (hr : r < P.nRegs) :
    HasVal (nInOf P) (initOf P x rep) ops (idxQ1 P r) ((x.pair r).cmd == .inc) :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxQ1]; omega)
    (by rw [slpInitVals_mem _ _ _ _ (by simp [memCount, idxQ1]; omega),
      encodeState_idxQ1 P x hr])

private theorem hvQ3 (ops : List BOp) {r : ℕ} (hr : r < P.nRegs) :
    HasVal (nInOf P) (initOf P x rep) ops (idxQ3 P r) ((x.pair r).cmd == .dec) :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxQ3]; omega)
    (by rw [slpInitVals_mem _ _ _ _ (by simp [memCount, idxQ3]; omega),
      encodeState_idxQ3 P x hr])

private theorem hvPc (ops : List BOp) {l : ℕ} (hl : l < P.code.length) :
    HasVal (nInOf P) (initOf P x rep) ops (idxPc P l) (x.pc == l) :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, memCount, idxPc]; omega)
    (by rw [slpInitVals_mem _ _ _ _ (by simp [memCount, idxPc]; omega),
      encodeState_idxPc P x hl])

private theorem hvRep (ops : List BOp) {r : ℕ} (hr : r < P.nRegs) (side : Bool) :
    HasVal (nInOf P) (initOf P x rep) ops (idxRep P r side) (rep r side) :=
  hasVal_in (hinitOf P x rep) ops (by simp [nInOf, idxRep]; cases side <;> simp <;> omega)
    (slpInitVals_rep _ _ _ _ hr side)

private def swB (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) (r : ℕ) : Bool :=
  x.ready && switches x rep r

private def nsB (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) (r : ℕ) : Bool :=
  x.ready && xor (x.pair r).sender (swB x rep r)

private def isAddrB (P : FinProg) (x : State ℕ ℕ) (r : ℕ) : Bool :=
  (List.range P.code.length).any fun l =>
    match P.prog l with
    | .inc a _ => (a == r) && (x.pc == l)
    | .dec a _ _ => (a == r) && (x.pc == l)
    | .halt => false

private def isIncB (P : FinProg) (x : State ℕ ℕ) : Bool :=
  (List.range P.code.length).any fun l =>
    match P.prog l with | .inc _ _ => x.pc == l | _ => false

private def isDecB (P : FinProg) (x : State ℕ ℕ) : Bool :=
  (List.range P.code.length).any fun l =>
    match P.prog l with | .dec _ _ _ => x.pc == l | _ => false

private def addrSwB (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : Bool :=
  (List.range P.nRegs).any fun r => isAddrB P x r && swB x rep r

private def ph0B (x : State ℕ ℕ) : Bool :=
  !((x.phase == .second) || (x.phase == .third))

private def s1B (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : Bool :=
  ph0B x && addrSwB P x rep

private def s2B (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : Bool :=
  (x.phase == .second) && addrSwB P x rep

private def s3B (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : Bool :=
  (x.phase == .third) && addrSwB P x rep

private def newPh1B (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : Bool :=
  x.ready && (s1B P x rep || ((x.phase == .second) && !addrSwB P x rep))

private def newPh2B (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : Bool :=
  x.ready && (s2B P x rep || ((x.phase == .third) && !addrSwB P x rep))

private def newJustB (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : Bool :=
  x.ready && s1B P x rep

private def newTZB (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) : Bool :=
  x.ready && (if s2B P x rep then x.justStarted else x.tookZero)

private def nq1B (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) (r : ℕ) : Bool :=
  !x.ready || ((!swB x rep r && ((x.pair r).cmd == .inc)) ||
    ((s2B P x rep && isAddrB P x r) && isIncB P x))

private def nq3B (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) (r : ℕ) : Bool :=
  x.ready && ((!swB x rep r && ((x.pair r).cmd == .dec)) ||
    ((s2B P x rep && isAddrB P x r) && (isDecB P x && !x.justStarted)))

private def nq2B (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) (r : ℕ) : Bool :=
  !(nq1B P x rep r || nq3B P x rep r)

private def jumpBit (P : FinProg) (x : State ℕ ℕ) (k l : ℕ) : Bool :=
  match P.prog l with
  | .halt => false
  | .inc _ next => (next == k) && (x.pc == l)
  | .dec _ sp sz =>
    if sp == k && sz == k then x.pc == l
    else if sp == k then (x.pc == l) && !x.tookZero
    else if sz == k then (x.pc == l) && x.tookZero
    else false

private def newPcB (P : FinProg) (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) (k : ℕ) : Bool :=
  if x.ready then
    if s3B P x rep then (List.range P.code.length).any (jumpBit P x k) else x.pc == k
  else k == P.entry

private def sendB (x : State ℕ ℕ) (rep : ℕ → Bool → Bool) (k : ℕ) : Bool :=
  (k % 2 == 1) == nsB x rep (k / 2)

/-! ### Per-stage specifications -/

private theorem slpSw_spec :
    let r := slpSw P
    Ext (nInOf P) [] r.1 ∧ r.2.length = P.nRegs ∧
    ∀ i < P.nRegs, HasVal (nInOf P) (initOf P x rep) r.1 (r.2[i]?.getD 0) (swB x rep i) := by
  have hinit := hinitOf P x rep
  have h := buildMap_spec (nIn := nInOf P) [] P.nRegs
    (fun ops r =>
      let r1 := bMux (nInOf P) ops (idxSender r) (idxRep P r false) (idxRep P r true)
      bAnd (nInOf P) r1.1 idxReady r1.2)
    (fun ops r w => HasVal (nInOf P) (initOf P x rep) ops w (swB x rep r))
    (fun cur r hr _ => by
      have hs := hvSender P x rep cur hr
      have hr0 := hvRep P x rep cur hr false
      have hr1 := hvRep P x rep cur hr true
      obtain ⟨e1, lt1, v1⟩ := bMux_spec hinit cur hs.1 hr0.1 hr1.1 hs.2 hr0.2 hr1.2
      have hR := hvReady P x rep (bMux (nInOf P) cur (idxSender r) (idxRep P r false) (idxRep P r true)).1
      obtain ⟨e2, lt2, v2⟩ := bAnd_spec hinit _ hR.1 lt1 hR.2 v1
      refine ⟨ext_trans e1 e2, lt2, ?_⟩
      have hswEq : (x.ready && if (x.pair r).sender = true then rep r false else rep r true) =
          swB x rep r := by
        simp [swB, switches]; cases (x.pair r).sender <;> rfl
      rw [hswEq] at v2; exact v2)
    (fun he hm => hm.mono hinit he)
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨w, hw, hv⟩ := h.2.2 i hi
  unfold slpSw; dsimp only; rw [hw]; exact hv

private theorem slpNS_spec (ops : List BOp) (swW : List ℕ)
    (hSw : ∀ r < P.nRegs, HasVal (nInOf P) (initOf P x rep) ops (swW[r]?.getD 0) (swB x rep r)) :
    let r := slpNS P ops swW
    Ext (nInOf P) ops r.1 ∧ r.2.length = P.nRegs ∧
    ∀ i < P.nRegs, HasVal (nInOf P) (initOf P x rep) r.1 (r.2[i]?.getD 0) (nsB x rep i) := by
  have hinit := hinitOf P x rep
  have h := buildMap_spec (nIn := nInOf P) ops P.nRegs
    (fun cur r =>
      let r1 := bXor (nInOf P) cur (idxSender r) (swW[r]?.getD 0)
      bAnd (nInOf P) r1.1 idxReady r1.2)
    (fun cur r w => HasVal (nInOf P) (initOf P x rep) cur w (nsB x rep r))
    (fun cur r hr hcur => by
      have hs := hvSender P x rep cur hr
      have hw := (hSw r hr).mono hinit hcur
      obtain ⟨e1, lt1, v1⟩ := bXor_spec hinit cur hs.1 hw.1 hs.2 hw.2
      have hR := hvReady P x rep (bXor (nInOf P) cur (idxSender r) (swW[r]?.getD 0)).1
      obtain ⟨e2, lt2, v2⟩ := bAnd_spec hinit _ hR.1 lt1 hR.2 v1
      exact ⟨ext_trans e1 e2, lt2, v2⟩)
    (fun he hm => hm.mono hinit he)
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨w, hw, hv⟩ := h.2.2 i hi
  unfold slpNS; dsimp only; rw [hw]; exact hv

private theorem slpAddr_spec (ops : List BOp) :
    let r := slpAddr P ops
    Ext (nInOf P) ops r.1 ∧ r.2.length = P.nRegs ∧
    ∀ i < P.nRegs, HasVal (nInOf P) (initOf P x rep) r.1 (r.2[i]?.getD 0) (isAddrB P x i) := by
  have hinit := hinitOf P x rep
  have h := buildMap_spec (nIn := nInOf P) ops P.nRegs
    (fun ops r =>
      bOrList (memCount P + 2 * P.nRegs) ops
        ((List.range P.code.length).filterMap fun l =>
          match P.prog l with
          | .inc a _ => if a == r then some (idxPc P l) else none
          | .dec a _ _ => if a == r then some (idxPc P l) else none
          | .halt => none))
    (fun cur r w => HasVal (nInOf P) (initOf P x rep) cur w (isAddrB P x r))
    (fun cur r _ _ => by
      set ls := (List.range P.code.length).filterMap fun l =>
        match P.prog l with
        | .inc a _ => if a == r then some (idxPc P l) else none
        | .dec a _ _ => if a == r then some (idxPc P l) else none
        | .halt => none
      have hls : ∀ w ∈ ls, w < nInOf P + cur.length := by
        intro w hw
        obtain ⟨l, hl, hmatch⟩ := List.mem_filterMap.mp hw
        have hl' : l < P.code.length := List.mem_range.mp hl
        cases hp : P.prog l with
        | halt => simp [hp] at hmatch
        | inc a _ =>
          simp only [hp] at hmatch; split_ifs at hmatch with ha
          injection hmatch with h'; subst h'; exact (hvPc P x rep cur hl').1
        | dec a _ _ =>
          simp only [hp] at hmatch; split_ifs at hmatch with ha
          injection hmatch with h'; subst h'; exact (hvPc P x rep cur hl').1
      obtain ⟨e1, lt1, v1⟩ := bOrList_spec hinit cur ls hls
      have heq : ls.any (fun w => (evalOps (initOf P x rep) cur)[w]?.getD false) =
          isAddrB P x r := by
        apply Bool.eq_iff_iff.mpr
        simp only [ls, isAddrB, List.any_eq_true, List.mem_filterMap, List.mem_range]
        constructor
        · rintro ⟨w, ⟨l, hl, hmatch⟩, hw⟩
          refine ⟨l, hl, ?_⟩
          cases hp : P.prog l with
          | halt => simp [hp] at hmatch
          | inc a _ =>
            simp only [hp] at hmatch; split_ifs at hmatch with ha
            injection hmatch with h'; subst h'
            rw [(hvPc P x rep cur hl).2] at hw
            simp only [Option.getD_some, beq_iff_eq] at hw
            simp [ha, hw]
          | dec a _ _ =>
            simp only [hp] at hmatch; split_ifs at hmatch with ha
            injection hmatch with h'; subst h'
            rw [(hvPc P x rep cur hl).2] at hw
            simp only [Option.getD_some, beq_iff_eq] at hw
            simp [ha, hw]
        · rintro ⟨l, hl, hmatch⟩
          cases hp : P.prog l with
          | halt => simp [hp] at hmatch
          | inc a _ =>
            simp only [hp, Bool.and_eq_true] at hmatch
            refine ⟨idxPc P l, ⟨l, hl, by simp [hp, hmatch.1]⟩, ?_⟩
            rw [(hvPc P x rep cur hl).2]; exact hmatch.2
          | dec a _ _ =>
            simp only [hp, Bool.and_eq_true] at hmatch
            refine ⟨idxPc P l, ⟨l, hl, by simp [hp, hmatch.1]⟩, ?_⟩
            rw [(hvPc P x rep cur hl).2]; exact hmatch.2
      rw [heq] at v1
      exact ⟨e1, lt1, v1⟩)
    (fun he hm => hm.mono hinit he)
  refine ⟨h.1, h.2.1, fun i hi => ?_⟩
  obtain ⟨w, hw, hv⟩ := h.2.2 i hi
  have hw' : (slpAddr P ops).2[i]? = some w := hw
  rw [hw']; exact hv

private theorem slpInc_spec (ops : List BOp) :
    let r := slpInc P ops
    Ext (nInOf P) ops r.1 ∧ HasVal (nInOf P) (initOf P x rep) r.1 r.2 (isIncB P x) := by
  have hinit := hinitOf P x rep
  unfold slpInc
  set incLs := (List.range P.code.length).filterMap fun l =>
    match P.prog l with | .inc _ _ => some (idxPc P l) | _ => none
  have hls : ∀ w ∈ incLs, w < nInOf P + ops.length := by
    intro w hw; obtain ⟨l, hl, hm⟩ := List.mem_filterMap.mp hw
    cases hp : P.prog l <;> simp [hp] at hm
    subst hm; exact (hvPc P x rep ops (List.mem_range.mp hl)).1
  obtain ⟨e1, lt1, v1⟩ := bOrList_spec hinit ops incLs hls
  have heq : incLs.any (fun w => (evalOps (initOf P x rep) ops)[w]?.getD false) =
      isIncB P x := by
    apply Bool.eq_iff_iff.mpr
    simp only [incLs, isIncB, List.any_eq_true, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨w, ⟨l, hl, hm⟩, hw⟩
      refine ⟨l, hl, ?_⟩
      cases hp : P.prog l <;> simp [hp] at hm
      subst hm; rw [(hvPc P x rep ops hl).2] at hw; exact hw
    · rintro ⟨l, hl, hm⟩
      cases hp : P.prog l <;> simp [hp] at hm
      exact ⟨idxPc P l, ⟨l, hl, by simp [hp]⟩, by rw [(hvPc P x rep ops hl).2]; simp [hm]⟩
  rw [heq] at v1
  exact ⟨e1, lt1, v1⟩

private theorem slpDec_spec (ops : List BOp) :
    let r := slpDec P ops
    Ext (nInOf P) ops r.1 ∧ HasVal (nInOf P) (initOf P x rep) r.1 r.2 (isDecB P x) := by
  have hinit := hinitOf P x rep
  unfold slpDec
  set decLs := (List.range P.code.length).filterMap fun l =>
    match P.prog l with | .dec _ _ _ => some (idxPc P l) | _ => none
  have hls : ∀ w ∈ decLs, w < nInOf P + ops.length := by
    intro w hw; obtain ⟨l, hl, hm⟩ := List.mem_filterMap.mp hw
    cases hp : P.prog l <;> simp [hp] at hm
    subst hm; exact (hvPc P x rep ops (List.mem_range.mp hl)).1
  obtain ⟨e1, lt1, v1⟩ := bOrList_spec hinit ops decLs hls
  have heq : decLs.any (fun w => (evalOps (initOf P x rep) ops)[w]?.getD false) =
      isDecB P x := by
    apply Bool.eq_iff_iff.mpr
    simp only [decLs, isDecB, List.any_eq_true, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨w, ⟨l, hl, hm⟩, hw⟩
      refine ⟨l, hl, ?_⟩
      cases hp : P.prog l <;> simp [hp] at hm
      subst hm; rw [(hvPc P x rep ops hl).2] at hw; exact hw
    · rintro ⟨l, hl, hm⟩
      cases hp : P.prog l <;> simp [hp] at hm
      exact ⟨idxPc P l, ⟨l, hl, by simp [hp]⟩, by rw [(hvPc P x rep ops hl).2]; simp [hm]⟩
  rw [heq] at v1
  exact ⟨e1, lt1, v1⟩

private theorem slpAddrSw_spec (ops : List BOp) (addrW swW : List ℕ)
    (hAddr : ∀ r < P.nRegs, HasVal (nInOf P) (initOf P x rep) ops (addrW[r]?.getD 0) (isAddrB P x r))
    (hSw : ∀ r < P.nRegs, HasVal (nInOf P) (initOf P x rep) ops (swW[r]?.getD 0) (swB x rep r)) :
    let r := slpAddrSw P ops addrW swW
    Ext (nInOf P) ops r.1 ∧ HasVal (nInOf P) (initOf P x rep) r.1 r.2 (addrSwB P x rep) := by
  have hinit := hinitOf P x rep
  unfold slpAddrSw
  set fAS : List BOp → ℕ → List BOp × ℕ := fun cur r =>
    bAnd (nInOf P) cur (addrW[r]?.getD 0) (swW[r]?.getD 0)
  set rAS := buildMap ops P.nRegs fAS
  have hAS : Ext (nInOf P) ops rAS.1 ∧ rAS.2.length = P.nRegs ∧
      ∀ i < P.nRegs, ∃ w, rAS.2[i]? = some w ∧
        HasVal (nInOf P) (initOf P x rep) rAS.1 w (isAddrB P x i && swB x rep i) :=
    buildMap_spec (nIn := nInOf P) ops P.nRegs fAS
      (fun cur r w => HasVal (nInOf P) (initOf P x rep) cur w (isAddrB P x r && swB x rep r))
      (fun cur r hr hcur => by
        have ha := (hAddr r hr).mono hinit hcur
        have hs := (hSw r hr).mono hinit hcur
        obtain ⟨e1, lt1, v1⟩ := bAnd_spec hinit cur ha.1 hs.1 ha.2 hs.2
        exact ⟨e1, lt1, v1⟩)
      (fun he hm => hm.mono hinit he)
  have hAS_bnd : ∀ w ∈ rAS.2, w < nInOf P + rAS.1.length := by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hi' : i < P.nRegs := by rw [hAS.2.1] at hi; exact hi
    obtain ⟨x0, hx0, hv⟩ := hAS.2.2 i hi'
    rw [List.getElem?_eq_getElem hi] at hx0; injection hx0 with h'; subst h'; exact hv.1
  obtain ⟨e1, lt1, v1⟩ := bOrList_spec hinit rAS.1 rAS.2 hAS_bnd
  have heq : rAS.2.any (fun w => (evalOps (initOf P x rep) rAS.1)[w]?.getD false) =
      addrSwB P x rep := by
    apply Bool.eq_iff_iff.mpr
    simp only [addrSwB, List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨w, hw, hval⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      have hi' : i < P.nRegs := by rw [hAS.2.1] at hi; exact hi
      obtain ⟨x0, hx0, hv⟩ := hAS.2.2 i hi'
      rw [List.getElem?_eq_getElem hi] at hx0; injection hx0 with h'; subst h'
      rw [hv.2] at hval; exact ⟨i, hi', hval⟩
    · rintro ⟨i, hi, hval⟩
      obtain ⟨x0, hx0, hv⟩ := hAS.2.2 i hi
      exact ⟨x0, List.mem_of_getElem? hx0, by rw [hv.2]; exact hval⟩
  rw [heq] at v1
  exact ⟨ext_trans hAS.1 e1, lt1, v1⟩

private theorem slpPhases_spec (ops : List BOp) (addrSwW : ℕ)
    (hASw : HasVal (nInOf P) (initOf P x rep) ops addrSwW (addrSwB P x rep)) :
    let ph := slpPhases P ops addrSwW
    Ext (nInOf P) ops ph.ops ∧
    HasVal (nInOf P) (initOf P x rep) ph.ops ph.s2W (s2B P x rep) ∧
    HasVal (nInOf P) (initOf P x rep) ph.ops ph.s3W (s3B P x rep) ∧
    HasVal (nInOf P) (initOf P x rep) ph.ops ph.newPh1W (newPh1B P x rep) ∧
    HasVal (nInOf P) (initOf P x rep) ph.ops ph.newPh2W (newPh2B P x rep) ∧
    HasVal (nInOf P) (initOf P x rep) ph.ops ph.newJustW (newJustB P x rep) ∧
    HasVal (nInOf P) (initOf P x rep) ph.ops ph.newTZW (newTZB P x rep) ∧
    HasVal (nInOf P) (initOf P x rep) ph.ops ph.oneW true ∧
    HasVal (nInOf P) (initOf P x rep) ph.ops ph.zeroW false := by
  have hinit := hinitOf P x rep
  unfold slpPhases
  set rPh0 := bNor (nInOf P) ops idxPh1 idxPh2
  obtain ⟨ePh0, ltPh0, vPh0⟩ := bNor_spec hinit ops (hvPh1 P x rep ops).1 (hvPh2 P x rep ops).1
    (hvPh1 P x rep ops).2 (hvPh2 P x rep ops).2
  have hPh0V : HasVal (nInOf P) (initOf P x rep) rPh0.1 rPh0.2 (ph0B x) := ⟨ltPh0, vPh0⟩
  have hAS1 := hASw.mono hinit ePh0
  set rS1 := bAnd (nInOf P) rPh0.1 rPh0.2 addrSwW
  obtain ⟨eS1, ltS1, vS1⟩ := bAnd_spec hinit rPh0.1 hPh0V.1 hAS1.1 hPh0V.2 hAS1.2
  have hS1V : HasVal (nInOf P) (initOf P x rep) rS1.1 rS1.2 (s1B P x rep) := ⟨ltS1, vS1⟩
  have hAS2 := hAS1.mono hinit eS1
  set rS2 := bAnd (nInOf P) rS1.1 idxPh1 addrSwW
  obtain ⟨eS2, ltS2, vS2⟩ := bAnd_spec hinit rS1.1 (hvPh1 P x rep rS1.1).1 hAS2.1
    (hvPh1 P x rep rS1.1).2 hAS2.2
  have hS2V : HasVal (nInOf P) (initOf P x rep) rS2.1 rS2.2 (s2B P x rep) := ⟨ltS2, vS2⟩
  have hAS3 := hAS2.mono hinit eS2
  set rS3 := bAnd (nInOf P) rS2.1 idxPh2 addrSwW
  obtain ⟨eS3, ltS3, vS3⟩ := bAnd_spec hinit rS2.1 (hvPh2 P x rep rS2.1).1 hAS3.1
    (hvPh2 P x rep rS2.1).2 hAS3.2
  have hS3V : HasVal (nInOf P) (initOf P x rep) rS3.1 rS3.2 (s3B P x rep) := ⟨ltS3, vS3⟩
  have hAS4 := hAS3.mono hinit eS3
  set rNAddrSw := bNot (nInOf P) rS3.1 addrSwW
  obtain ⟨eNAS, ltNAS, vNAS⟩ := bNot_spec hinit rS3.1 hAS4.1 hAS4.2
  have hNASV : HasVal (nInOf P) (initOf P x rep) rNAddrSw.1 rNAddrSw.2 (!addrSwB P x rep) :=
    ⟨ltNAS, vNAS⟩
  set rKeep1 := bAnd (nInOf P) rNAddrSw.1 idxPh1 rNAddrSw.2
  obtain ⟨eK1, ltK1, vK1⟩ := bAnd_spec hinit rNAddrSw.1 (hvPh1 P x rep _).1 hNASV.1
    (hvPh1 P x rep _).2 hNASV.2
  have hS1_K1 := hS1V.mono hinit (ext_trans eS2 (ext_trans eS3 (ext_trans eNAS eK1)))
  set rOr1 := bOr (nInOf P) rKeep1.1 rS1.2 rKeep1.2
  obtain ⟨eO1, ltO1, vO1⟩ := bOr_spec hinit rKeep1.1 hS1_K1.1 ltK1 hS1_K1.2 vK1
  set rNewPh1 := bAnd (nInOf P) rOr1.1 idxReady rOr1.2
  obtain ⟨eNP1, ltNP1, vNP1⟩ := bAnd_spec hinit rOr1.1 (hvReady P x rep _).1 ltO1
    (hvReady P x rep _).2 vO1
  have hNewPh1V : HasVal (nInOf P) (initOf P x rep) rNewPh1.1 rNewPh1.2 (newPh1B P x rep) :=
    ⟨ltNP1, vNP1⟩
  have hNAS_NP1 := hNASV.mono hinit (ext_trans eK1 (ext_trans eO1 eNP1))
  set rKeep2 := bAnd (nInOf P) rNewPh1.1 idxPh2 rNAddrSw.2
  obtain ⟨eK2, ltK2, vK2⟩ := bAnd_spec hinit rNewPh1.1 (hvPh2 P x rep _).1 hNAS_NP1.1
    (hvPh2 P x rep _).2 hNAS_NP1.2
  have hS2_K2 := hS2V.mono hinit (ext_trans eS3 (ext_trans eNAS (ext_trans eK1
    (ext_trans eO1 (ext_trans eNP1 eK2)))))
  set rOr2 := bOr (nInOf P) rKeep2.1 rS2.2 rKeep2.2
  obtain ⟨eO2, ltO2, vO2⟩ := bOr_spec hinit rKeep2.1 hS2_K2.1 ltK2 hS2_K2.2 vK2
  set rNewPh2 := bAnd (nInOf P) rOr2.1 idxReady rOr2.2
  obtain ⟨eNP2, ltNP2, vNP2⟩ := bAnd_spec hinit rOr2.1 (hvReady P x rep _).1 ltO2
    (hvReady P x rep _).2 vO2
  have hNewPh2V : HasVal (nInOf P) (initOf P x rep) rNewPh2.1 rNewPh2.2 (newPh2B P x rep) :=
    ⟨ltNP2, vNP2⟩
  have hS1_NP2 := hS1_K1.mono hinit (ext_trans eO1 (ext_trans eNP1 (ext_trans eK2 (ext_trans eO2 eNP2))))
  set rNewJust := bAnd (nInOf P) rNewPh2.1 idxReady rS1.2
  obtain ⟨eNJ, ltNJ, vNJ⟩ := bAnd_spec hinit rNewPh2.1 (hvReady P x rep _).1 hS1_NP2.1
    (hvReady P x rep _).2 hS1_NP2.2
  have hNewJustV : HasVal (nInOf P) (initOf P x rep) rNewJust.1 rNewJust.2 (newJustB P x rep) :=
    ⟨ltNJ, vNJ⟩
  have hS2_NJ := hS2_K2.mono hinit (ext_trans eO2 (ext_trans eNP2 eNJ))
  set rMuxTZ := bMux (nInOf P) rNewJust.1 rS2.2 idxJust idxTookZero
  obtain ⟨eMTZ, ltMTZ, vMTZ⟩ := bMux_spec hinit rNewJust.1 hS2_NJ.1 (hvJust P x rep _).1
    (hvTZ P x rep _).1 hS2_NJ.2 (hvJust P x rep _).2 (hvTZ P x rep _).2
  set rNewTZ := bAnd (nInOf P) rMuxTZ.1 idxReady rMuxTZ.2
  obtain ⟨eNTZ, ltNTZ, vNTZ⟩ := bAnd_spec hinit rMuxTZ.1 (hvReady P x rep _).1 ltMTZ
    (hvReady P x rep _).2 vMTZ
  have hNewTZV : HasVal (nInOf P) (initOf P x rep) rNewTZ.1 rNewTZ.2 (newTZB P x rep) :=
    ⟨ltNTZ, vNTZ⟩
  set rOne := bConst1 (nInOf P) rNewTZ.1
  obtain ⟨eOne, ltOne, vOne⟩ := bConst1_spec hinit rNewTZ.1
  have hOneV : HasVal (nInOf P) (initOf P x rep) rOne.1 rOne.2 true := ⟨ltOne, vOne⟩
  set rZero := bConst0 (nInOf P) rOne.1
  obtain ⟨eZero, ltZero, vZero⟩ := bConst0_spec hinit rOne.1
  have hZeroV : HasVal (nInOf P) (initOf P x rep) rZero.1 rZero.2 false := ⟨ltZero, vZero⟩
  have eNTZ_Z : Ext (nInOf P) rNewTZ.1 rZero.1 := ext_trans eOne eZero
  have eNJ_Z : Ext (nInOf P) rNewJust.1 rZero.1 := ext_trans eMTZ (ext_trans eNTZ eNTZ_Z)
  have eNP2_Z : Ext (nInOf P) rNewPh2.1 rZero.1 := ext_trans eNJ eNJ_Z
  have eNP1_Z : Ext (nInOf P) rNewPh1.1 rZero.1 := ext_trans eK2 (ext_trans eO2 (ext_trans eNP2 eNP2_Z))
  have eS3_Z : Ext (nInOf P) rS3.1 rZero.1 :=
    ext_trans eNAS (ext_trans eK1 (ext_trans eO1 (ext_trans eNP1 eNP1_Z)))
  have eS2_Z : Ext (nInOf P) rS2.1 rZero.1 := ext_trans eS3 eS3_Z
  have eAll : Ext (nInOf P) ops rZero.1 := ext_trans ePh0 (ext_trans eS1 (ext_trans eS2 eS2_Z))
  exact ⟨eAll, hS2V.mono hinit eS2_Z, hS3V.mono hinit eS3_Z, hNewPh1V.mono hinit eNP1_Z,
    hNewPh2V.mono hinit eNP2_Z, hNewJustV.mono hinit eNJ_Z, hNewTZV.mono hinit eNTZ_Z,
    hOneV.mono hinit eZero, hZeroV⟩

private theorem slpQ_spec (ops : List BOp) (s2W isIncW isDecW : ℕ) (addrW swW : List ℕ)
    (hS2 : HasVal (nInOf P) (initOf P x rep) ops s2W (s2B P x rep))
    (hInc : HasVal (nInOf P) (initOf P x rep) ops isIncW (isIncB P x))
    (hDec : HasVal (nInOf P) (initOf P x rep) ops isDecW (isDecB P x))
    (hAddr : ∀ r < P.nRegs, HasVal (nInOf P) (initOf P x rep) ops (addrW[r]?.getD 0) (isAddrB P x r))
    (hSw : ∀ r < P.nRegs, HasVal (nInOf P) (initOf P x rep) ops (swW[r]?.getD 0) (swB x rep r)) :
    let r := slpQ P ops s2W isIncW isDecW addrW swW
    Ext (nInOf P) ops r.1 ∧ r.2.length = P.nRegs ∧
    ∀ i < P.nRegs,
      let t := r.2[i]?.getD (0, 0, 0)
      HasVal (nInOf P) (initOf P x rep) r.1 t.1 (nq1B P x rep i) ∧
      HasVal (nInOf P) (initOf P x rep) r.1 t.2.1 (nq3B P x rep i) ∧
      HasVal (nInOf P) (initOf P x rep) r.1 t.2.2 (nq2B P x rep i) := by
  have hinit := hinitOf P x rep
  unfold slpQ
  set rNJust := bNot (nInOf P) ops idxJust
  obtain ⟨eNJ, ltNJ, vNJ⟩ := bNot_spec hinit ops (hvJust P x rep ops).1 (hvJust P x rep ops).2
  have hDec1 := hDec.mono hinit eNJ
  set rDecPos := bAnd (nInOf P) rNJust.1 isDecW rNJust.2
  obtain ⟨eDP, ltDP, vDP⟩ := bAnd_spec hinit rNJust.1 hDec1.1 ltNJ hDec1.2 vNJ
  have hDPV : HasVal (nInOf P) (initOf P x rep) rDecPos.1 rDecPos.2 (isDecB P x && !x.justStarted) :=
    ⟨ltDP, vDP⟩
  set rNReady := bNot (nInOf P) rDecPos.1 idxReady
  obtain ⟨eNR, ltNR, vNR⟩ := bNot_spec hinit rDecPos.1 (hvReady P x rep _).1 (hvReady P x rep _).2
  have hNRV : HasVal (nInOf P) (initOf P x rep) rNReady.1 rNReady.2 (!x.ready) := ⟨ltNR, vNR⟩
  have ePre : Ext (nInOf P) ops rNReady.1 := ext_trans eNJ (ext_trans eDP eNR)
  have hQ := buildMap_spec (nIn := nInOf P) rNReady.1 P.nRegs
    (fun cur r =>
      let rS2r := bAnd (nInOf P) cur s2W (addrW[r]?.getD 0)
      let rC1 := bAnd (nInOf P) rS2r.1 rS2r.2 isIncW
      let rC3 := bAnd (nInOf P) rC1.1 rS2r.2 rDecPos.2
      let rNSw := bNot (nInOf P) rC3.1 (swW[r]?.getD 0)
      let rK1 := bAnd (nInOf P) rNSw.1 rNSw.2 (idxQ1 P r)
      let rK3 := bAnd (nInOf P) rK1.1 rNSw.2 (idxQ3 P r)
      let rO1 := bOr (nInOf P) rK3.1 rK1.2 rC1.2
      let rNQ1 := bOr (nInOf P) rO1.1 rNReady.2 rO1.2
      let rO3 := bOr (nInOf P) rNQ1.1 rK3.2 rC3.2
      let rNQ3 := bAnd (nInOf P) rO3.1 idxReady rO3.2
      let rNQ2 := bNor (nInOf P) rNQ3.1 rNQ1.2 rNQ3.2
      (rNQ2.1, (rNQ1.2, rNQ3.2, rNQ2.2)))
    (fun cur r t =>
      HasVal (nInOf P) (initOf P x rep) cur t.1 (nq1B P x rep r) ∧
      HasVal (nInOf P) (initOf P x rep) cur t.2.1 (nq3B P x rep r) ∧
      HasVal (nInOf P) (initOf P x rep) cur t.2.2 (nq2B P x rep r))
    (fun cur r hr hcur => by
      have hs2 := hS2.mono hinit (ext_trans ePre hcur)
      have ha := (hAddr r hr).mono hinit (ext_trans ePre hcur)
      obtain ⟨e1, lt1, v1⟩ := bAnd_spec hinit cur hs2.1 ha.1 hs2.2 ha.2
      have hS2rV : HasVal (nInOf P) (initOf P x rep) _ _ (s2B P x rep && isAddrB P x r) := ⟨lt1, v1⟩
      have hInc' := hInc.mono hinit (ext_trans ePre (ext_trans hcur e1))
      obtain ⟨e2, lt2, v2⟩ := bAnd_spec hinit _ hS2rV.1 hInc'.1 hS2rV.2 hInc'.2
      have hC1V : HasVal (nInOf P) (initOf P x rep) _ _ ((s2B P x rep && isAddrB P x r) && isIncB P x) :=
        ⟨lt2, v2⟩
      have hS2r2 := hS2rV.mono hinit e2
      have hDP' := hDPV.mono hinit (ext_trans eNR (ext_trans hcur (ext_trans e1 e2)))
      obtain ⟨e3, lt3, v3⟩ := bAnd_spec hinit _ hS2r2.1 hDP'.1 hS2r2.2 hDP'.2
      have hC3V : HasVal (nInOf P) (initOf P x rep) _ _
          ((s2B P x rep && isAddrB P x r) && (isDecB P x && !x.justStarted)) := ⟨lt3, v3⟩
      have e13 := ext_trans e1 (ext_trans e2 e3)
      have hSw' := (hSw r hr).mono hinit (ext_trans ePre (ext_trans hcur e13))
      obtain ⟨e4, lt4, v4⟩ := bNot_spec hinit _ hSw'.1 hSw'.2
      have hNSwV : HasVal (nInOf P) (initOf P x rep) _ _ (!swB x rep r) := ⟨lt4, v4⟩
      obtain ⟨e5, lt5, v5⟩ := bAnd_spec hinit _ hNSwV.1 (hvQ1 P x rep _ hr).1 hNSwV.2 (hvQ1 P x rep _ hr).2
      have hK1V : HasVal (nInOf P) (initOf P x rep) _ _ (!swB x rep r && ((x.pair r).cmd == .inc)) :=
        ⟨lt5, v5⟩
      have hNSw5 := hNSwV.mono hinit e5
      obtain ⟨e6, lt6, v6⟩ := bAnd_spec hinit _ hNSw5.1 (hvQ3 P x rep _ hr).1 hNSw5.2 (hvQ3 P x rep _ hr).2
      have hK3V : HasVal (nInOf P) (initOf P x rep) _ _ (!swB x rep r && ((x.pair r).cmd == .dec)) :=
        ⟨lt6, v6⟩
      have hK1_6 := hK1V.mono hinit e6
      have hC1_6 := hC1V.mono hinit (ext_trans e3 (ext_trans e4 (ext_trans e5 e6)))
      obtain ⟨e7, lt7, v7⟩ := bOr_spec hinit _ hK1_6.1 hC1_6.1 hK1_6.2 hC1_6.2
      have hNR7 := hNRV.mono hinit (ext_trans hcur (ext_trans e13 (ext_trans e4
        (ext_trans e5 (ext_trans e6 e7)))))
      obtain ⟨e8, lt8, v8⟩ := bOr_spec hinit _ hNR7.1 lt7 hNR7.2 v7
      have hNQ1V : HasVal (nInOf P) (initOf P x rep) _ _ (nq1B P x rep r) := ⟨lt8, v8⟩
      have hK3_8 := hK3V.mono hinit (ext_trans e7 e8)
      have hC3_8 := hC3V.mono hinit (ext_trans e4 (ext_trans e5 (ext_trans e6 (ext_trans e7 e8))))
      obtain ⟨e9, lt9, v9⟩ := bOr_spec hinit _ hK3_8.1 hC3_8.1 hK3_8.2 hC3_8.2
      obtain ⟨e10, lt10, v10⟩ := bAnd_spec hinit _ (hvReady P x rep _).1 lt9 (hvReady P x rep _).2 v9
      have hNQ3V : HasVal (nInOf P) (initOf P x rep) _ _ (nq3B P x rep r) := ⟨lt10, v10⟩
      have hNQ1_10 := hNQ1V.mono hinit (ext_trans e9 e10)
      obtain ⟨e11, lt11, v11⟩ := bNor_spec hinit _ hNQ1_10.1 hNQ3V.1 hNQ1_10.2 hNQ3V.2
      have eAll : Ext (nInOf P) cur _ :=
        ext_trans e13 (ext_trans e4 (ext_trans e5 (ext_trans e6 (ext_trans e7
          (ext_trans e8 (ext_trans e9 (ext_trans e10 e11)))))))
      exact ⟨eAll, hNQ1_10.mono hinit e11, hNQ3V.mono hinit e11, ⟨lt11, v11⟩⟩)
    (fun he ⟨h1, h2, h3⟩ => ⟨h1.mono hinit he, h2.mono hinit he, h3.mono hinit he⟩)
  refine ⟨ext_trans ePre hQ.1, hQ.2.1, fun i hi => ?_⟩
  obtain ⟨t, ht, hv⟩ := hQ.2.2 i hi
  rw [ht]; exact hv

private theorem slpPc_spec (ops : List BOp) (s3W oneW zeroW : ℕ)
    (hS3 : HasVal (nInOf P) (initOf P x rep) ops s3W (s3B P x rep))
    (hOne : HasVal (nInOf P) (initOf P x rep) ops oneW true)
    (hZero : HasVal (nInOf P) (initOf P x rep) ops zeroW false) :
    let r := slpPc P ops s3W oneW zeroW
    Ext (nInOf P) ops r.1 ∧ r.2.length = P.code.length ∧
    ∀ k < P.code.length, HasVal (nInOf P) (initOf P x rep) r.1 (r.2[k]?.getD 0) (newPcB P x rep k) := by
  have hinit := hinitOf P x rep
  set rNTZ := bNot (memCount P + 2 * P.nRegs) ops idxTookZero
  obtain ⟨eNTZ, ltNTZ, vNTZ⟩ := bNot_spec hinit ops (hvTZ P x rep ops).1 (hvTZ P x rep ops).2
  have hNTZV : HasVal (nInOf P) (initOf P x rep) rNTZ.1 rNTZ.2 (!x.tookZero) := ⟨ltNTZ, vNTZ⟩
  have hPc := buildMap_spec (nIn := nInOf P) rNTZ.1 P.code.length
    (fun ops k =>
      let rJumps := buildMap ops P.code.length fun ops' l =>
        match P.prog l with
        | .halt => (ops', zeroW)
        | .inc _ next => (ops', if next == k then idxPc P l else zeroW)
        | .dec _ sp sz =>
          if sp == k && sz == k then (ops', idxPc P l)
          else if sp == k then bAnd (memCount P + 2 * P.nRegs) ops' (idxPc P l) rNTZ.2
          else if sz == k then bAnd (memCount P + 2 * P.nRegs) ops' (idxPc P l) idxTookZero
          else (ops', zeroW)
      let rJumpK := bOrList (memCount P + 2 * P.nRegs) rJumps.1 rJumps.2
      let rReadyPc := bMux (memCount P + 2 * P.nRegs) rJumpK.1 s3W rJumpK.2 (idxPc P k)
      let initBit := if k == P.entry then oneW else zeroW
      bMux (memCount P + 2 * P.nRegs) rReadyPc.1 idxReady rReadyPc.2 initBit)
    (fun cur k w => HasVal (nInOf P) (initOf P x rep) cur w (newPcB P x rep k))
    (fun cur k hk hcur => by
      set fJ : List BOp → ℕ → List BOp × ℕ := fun ops' l =>
        match P.prog l with
        | .halt => (ops', zeroW)
        | .inc _ next => (ops', if next == k then idxPc P l else zeroW)
        | .dec _ sp sz =>
          if sp == k && sz == k then (ops', idxPc P l)
          else if sp == k then bAnd (memCount P + 2 * P.nRegs) ops' (idxPc P l) rNTZ.2
          else if sz == k then bAnd (memCount P + 2 * P.nRegs) ops' (idxPc P l) idxTookZero
          else (ops', zeroW)
      set rJumps := buildMap cur P.code.length fJ
      have hJ : Ext (nInOf P) cur rJumps.1 ∧ rJumps.2.length = P.code.length ∧
          ∀ l < P.code.length, ∃ w, rJumps.2[l]? = some w ∧
            HasVal (nInOf P) (initOf P x rep) rJumps.1 w (jumpBit P x k l) :=
        buildMap_spec (nIn := nInOf P) cur P.code.length fJ
          (fun ops' l w => HasVal (nInOf P) (initOf P x rep) ops' w (jumpBit P x k l))
          (fun cur' l hl hcur' => by
            have hz := hZero.mono hinit (ext_trans eNTZ (ext_trans hcur hcur'))
            have hpl := hvPc P x rep cur' hl
            have hntz := hNTZV.mono hinit (ext_trans hcur hcur')
            dsimp only [fJ, jumpBit]
            cases hp : P.prog l with
            | halt => exact ⟨ext_refl _ cur', hz⟩
            | inc _ next =>
              by_cases hnk : (next == k) = true
              · simp only [hnk, ite_true, Bool.true_and]; exact ⟨ext_refl _ cur', hpl⟩
              · simp only [Bool.not_eq_true] at hnk
                simp only [hnk, Bool.false_eq_true, ite_false, Bool.false_and]
                exact ⟨ext_refl _ cur', hz⟩
            | dec _ sp sz =>
              dsimp only
              by_cases hboth : (sp == k && sz == k) = true
              · simp only [hboth, ite_true]; exact ⟨ext_refl _ cur', hpl⟩
              · simp only [Bool.not_eq_true] at hboth
                simp only [hboth, Bool.false_eq_true, ite_false]
                by_cases hsp : (sp == k) = true
                · simp only [hsp, ite_true]
                  obtain ⟨e1, lt1, v1⟩ := bAnd_spec hinit cur' hpl.1 hntz.1 hpl.2 hntz.2
                  exact ⟨e1, lt1, v1⟩
                · simp only [Bool.not_eq_true] at hsp
                  simp only [hsp, Bool.false_eq_true, ite_false]
                  by_cases hsz : (sz == k) = true
                  · simp only [hsz, ite_true]
                    obtain ⟨e1, lt1, v1⟩ := bAnd_spec hinit cur' hpl.1 (hvTZ P x rep cur').1
                      hpl.2 (hvTZ P x rep cur').2
                    exact ⟨e1, lt1, v1⟩
                  · simp only [Bool.not_eq_true] at hsz
                    simp only [hsz, Bool.false_eq_true, ite_false]
                    exact ⟨ext_refl _ cur', hz⟩)
          (fun he hm => hm.mono hinit he)
      have hJ_bnd : ∀ w ∈ rJumps.2, w < nInOf P + rJumps.1.length := by
        intro w hw
        obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hw
        have hl' : l < P.code.length := by rw [hJ.2.1] at hl; exact hl
        obtain ⟨x0, hx0, hv⟩ := hJ.2.2 l hl'
        rw [List.getElem?_eq_getElem hl] at hx0; injection hx0 with h'; subst h'; exact hv.1
      set rJumpK := bOrList (memCount P + 2 * P.nRegs) rJumps.1 rJumps.2
      obtain ⟨eJK, ltJK, vJK⟩ := bOrList_spec hinit rJumps.1 rJumps.2 hJ_bnd
      have hJKEq : rJumps.2.any (fun w => (evalOps (initOf P x rep) rJumps.1)[w]?.getD false) =
          (List.range P.code.length).any (jumpBit P x k) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range]
        constructor
        · rintro ⟨w, hw, hval⟩
          obtain ⟨l, hl, rfl⟩ := List.mem_iff_getElem.mp hw
          have hl' : l < P.code.length := by rw [hJ.2.1] at hl; exact hl
          obtain ⟨x0, hx0, hv⟩ := hJ.2.2 l hl'
          rw [List.getElem?_eq_getElem hl] at hx0; injection hx0 with h'; subst h'
          rw [hv.2] at hval; exact ⟨l, hl', hval⟩
        · rintro ⟨l, hl, hval⟩
          obtain ⟨x0, hx0, hv⟩ := hJ.2.2 l hl
          exact ⟨x0, List.mem_of_getElem? hx0, by rw [hv.2]; exact hval⟩
      rw [hJKEq] at vJK
      have hJKV : HasVal (nInOf P) (initOf P x rep) rJumpK.1 rJumpK.2
          ((List.range P.code.length).any (jumpBit P x k)) := ⟨ltJK, vJK⟩
      have hS3' := hS3.mono hinit (ext_trans eNTZ (ext_trans hcur (ext_trans hJ.1 eJK)))
      have hPck := hvPc P x rep rJumpK.1 hk
      set rReadyPc := bMux (memCount P + 2 * P.nRegs) rJumpK.1 s3W rJumpK.2 (idxPc P k)
      obtain ⟨eRP, ltRP, vRP⟩ := bMux_spec hinit rJumpK.1 hS3'.1 hJKV.1 hPck.1 hS3'.2 hJKV.2 hPck.2
      have hInitBit : HasVal (nInOf P) (initOf P x rep) rReadyPc.1
          (if k == P.entry then oneW else zeroW) (k == P.entry) := by
        have eAll : Ext (nInOf P) ops rReadyPc.1 :=
          ext_trans eNTZ (ext_trans hcur (ext_trans hJ.1 (ext_trans eJK eRP)))
        by_cases hke : (k == P.entry) = true
        · simp only [hke, ite_true]; exact hOne.mono hinit eAll
        · simp only [Bool.not_eq_true] at hke; simp only [hke, Bool.false_eq_true, ite_false]
          exact hZero.mono hinit eAll
      obtain ⟨eFin, ltFin, vFin⟩ := bMux_spec hinit rReadyPc.1 (hvReady P x rep _).1 ltRP hInitBit.1
        (hvReady P x rep _).2 vRP hInitBit.2
      exact ⟨ext_trans hJ.1 (ext_trans eJK (ext_trans eRP eFin)), ltFin, vFin⟩)
    (fun he hm => hm.mono hinit he)
  refine ⟨ext_trans eNTZ hPc.1, hPc.2.1, fun k hk => ?_⟩
  obtain ⟨w, hw, hv⟩ := hPc.2.2 k hk
  have hw' : (slpPc P ops s3W oneW zeroW).2[k]? = some w := hw
  rw [hw']; exact hv

private theorem slpRel_spec (ops : List BOp) (nsW : List ℕ) (qW : List (ℕ × ℕ × ℕ))
    (hNS : ∀ r < P.nRegs, HasVal (nInOf P) (initOf P x rep) ops (nsW[r]?.getD 0) (nsB x rep r))
    (hQ : ∀ r < P.nRegs,
      let t := qW[r]?.getD (0, 0, 0)
      HasVal (nInOf P) (initOf P x rep) ops t.1 (nq1B P x rep r) ∧
      HasVal (nInOf P) (initOf P x rep) ops t.2.2 (nq2B P x rep r)) :
    let r := slpRel P ops nsW qW
    Ext (nInOf P) ops r.1 ∧ r.2.length = 2 * P.nRegs ∧
    ∀ k < 2 * P.nRegs, ∃ p, r.2[k]? = some p ∧
      HasVal (nInOf P) (initOf P x rep) r.1 p.1.1 (sendB x rep k && nq2B P x rep (k / 2)) ∧
      HasVal (nInOf P) (initOf P x rep) r.1 p.1.2.1 (sendB x rep k && nq1B P x rep (k / 2)) ∧
      HasVal (nInOf P) (initOf P x rep) r.1 p.1.2.2 (!(sendB x rep k)) ∧
      HasVal (nInOf P) (initOf P x rep) r.1 p.2 (sendB x rep k) := by
  have hinit := hinitOf P x rep
  unfold slpRel
  exact buildMap_spec (nIn := nInOf P) ops (2 * P.nRegs)
    (fun cur k =>
      let r := k / 2
      let side := k % 2 == 1
      let ns := nsW[r]?.getD 0
      let (opsA, sendW) := if side then (cur, ns) else bNot (nInOf P) cur ns
      let rRecv := bNot (nInOf P) opsA sendW
      let (q1w, _, q2w) := qW[r]?.getD (0, 0, 0)
      let rP0 := bAnd (nInOf P) rRecv.1 sendW q2w
      let rP1 := bAnd (nInOf P) rP0.1 sendW q1w
      (rP1.1, ((rP0.2, rP1.2, rRecv.2), sendW)))
    (fun cur k p =>
      HasVal (nInOf P) (initOf P x rep) cur p.1.1 (sendB x rep k && nq2B P x rep (k / 2)) ∧
      HasVal (nInOf P) (initOf P x rep) cur p.1.2.1 (sendB x rep k && nq1B P x rep (k / 2)) ∧
      HasVal (nInOf P) (initOf P x rep) cur p.1.2.2 (!(sendB x rep k)) ∧
      HasVal (nInOf P) (initOf P x rep) cur p.2 (sendB x rep k))
    (fun cur k hk hcur => by
      have hr : k / 2 < P.nRegs := by omega
      have hns := (hNS (k / 2) hr).mono hinit hcur
      set pA := if (k % 2 == 1) then (cur, nsW[k / 2]?.getD 0) else bNot (nInOf P) cur (nsW[k / 2]?.getD 0)
      have hSendStep : Ext (nInOf P) cur pA.1 ∧ HasVal (nInOf P) (initOf P x rep) pA.1 pA.2 (sendB x rep k) := by
        dsimp only [pA, sendB]
        cases hs : (k % 2 == 1) with
        | true =>
          simp only [ite_true, Bool.true_beq]
          exact ⟨ext_refl _ cur, hns⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false, Bool.false_beq]
          obtain ⟨e1, lt1, v1⟩ := bNot_spec hinit cur hns.1 hns.2
          exact ⟨e1, lt1, v1⟩
      obtain ⟨eA, hSendV⟩ := hSendStep
      set rRecv := bNot (nInOf P) pA.1 pA.2
      obtain ⟨eRecv, ltRecv, vRecv⟩ := bNot_spec hinit pA.1 hSendV.1 hSendV.2
      have hRecvV : HasVal (nInOf P) (initOf P x rep) rRecv.1 rRecv.2 (!(sendB x rep k)) :=
        ⟨ltRecv, vRecv⟩
      have hSendR := hSendV.mono hinit eRecv
      have hQr := hQ (k / 2) hr
      have hQ1R := hQr.1.mono hinit (ext_trans hcur (ext_trans eA eRecv))
      have hQ2R := hQr.2.mono hinit (ext_trans hcur (ext_trans eA eRecv))
      set rP0 := bAnd (nInOf P) rRecv.1 pA.2 (qW[k / 2]?.getD (0, 0, 0)).2.2
      obtain ⟨eP0, ltP0, vP0⟩ := bAnd_spec hinit rRecv.1 hSendR.1 hQ2R.1 hSendR.2 hQ2R.2
      have hSendP0 := hSendR.mono hinit eP0
      have hQ1P0 := hQ1R.mono hinit eP0
      obtain ⟨eP1, ltP1, vP1⟩ := bAnd_spec hinit rP0.1 hSendP0.1 hQ1P0.1 hSendP0.2 hQ1P0.2
      have eAll : Ext (nInOf P) cur _ := ext_trans eA (ext_trans eRecv (ext_trans eP0 eP1))
      have hP0V : HasVal (nInOf P) (initOf P x rep) rP0.1 rP0.2 (sendB x rep k && nq2B P x rep (k / 2)) :=
        ⟨ltP0, vP0⟩
      exact ⟨eAll, hP0V.mono hinit eP1, ⟨ltP1, vP1⟩,
        hRecvV.mono hinit (ext_trans eP0 eP1), hSendP0.mono hinit eP1⟩)
    (fun he ⟨a, b, c, d⟩ => ⟨a.mono hinit he, b.mono hinit he, c.mono hinit he, d.mono hinit he⟩)

/-! ### Algebraic equivalence between the Boolean formulas and `QueueController.step` -/

private theorem step_matches_alg (hP : P.WF) (hx : StateWF P x) :
    let y := step P.prog P.entry x rep
    y.ready = true ∧
    (∀ r < P.nRegs, (y.pair r).sender = nsB x rep r) ∧
    (y.phase == .second) = newPh1B P x rep ∧
    (y.phase == .third) = newPh2B P x rep ∧
    y.justStarted = newJustB P x rep ∧
    y.tookZero = newTZB P x rep ∧
    (∀ r < P.nRegs, ((y.pair r).cmd == .inc) = nq1B P x rep r) ∧
    (∀ r < P.nRegs, ((y.pair r).cmd == .dec) = nq3B P x rep r) ∧
    (∀ k < P.code.length, (y.pc == k) = newPcB P x rep k) := by
  set y := step P.prog P.entry x rep
  have hY_ready : y.ready = true := by
    unfold y step
    cases hr : x.ready with
    | false => simp [initial]
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ite_false]
      cases P.prog x.pc with
      | halt => simp
      | inc a next => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp [hr]
      | dec a sp sz => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp [hr]
  have hY_sender : ∀ r < P.nRegs, (y.pair r).sender = nsB x rep r := by
    intro r _
    unfold y step
    cases hr : x.ready with
    | false => simp [initial, nsB, hr]
    | true =>
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, nsB, swB, Bool.true_and]
      have hpair : ∀ (addr : ℕ) (isDec : Bool) (p z : ℕ),
          ((runAddressed x (switches x rep) addr isDec p z).pair r).sender =
            xor (x.pair r).sender (switches x rep r) := by
        intro addr isDec p z
        unfold runAddressed nextPair
        by_cases hEq : r = addr
        · subst hEq
          cases hsr : switches x rep r <;> cases x.phase <;> cases hpr : (x.pair r).sender <;>
            simp [hsr, hpr]
        · cases hsa : switches x rep addr <;> cases x.phase <;> cases hsr : switches x rep r <;>
            cases hpr : (x.pair r).sender <;> simp [hEq, hsr, hpr]
      cases P.prog x.pc with
      | halt =>
        simp only [nextPair]
        cases hsr : switches x rep r <;> cases hpr : (x.pair r).sender <;> simp [hpr]
      | inc addr next => exact hpair addr false next next
      | dec addr sp sz => exact hpair addr true sp sz
  have hAddr_ready : x.ready = true →
      (∀ r < P.nRegs, isAddrB P x r = match P.prog x.pc with
        | .inc a _ => a == r | .dec a _ _ => a == r | .halt => false) ∧
      isIncB P x = (match P.prog x.pc with | .inc _ _ => true | _ => false) ∧
      isDecB P x = (match P.prog x.pc with | .dec _ _ _ => true | _ => false) ∧
      addrSwB P x rep = (match P.prog x.pc with
        | .inc a _ => switches x rep a | .dec a _ _ => switches x rep a | .halt => false) := by
    intro hr
    have hpcLt : x.pc < P.code.length := hx hr
    have hprogWF := hP.2.2 x.pc hpcLt
    have hA : ∀ r < P.nRegs, isAddrB P x r = match P.prog x.pc with
        | .inc a _ => a == r | .dec a _ _ => a == r | .halt => false := by
      intro r _
      apply Bool.eq_iff_iff.mpr
      simp only [isAddrB, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨l, _, hm⟩
        cases hp : P.prog l with
        | halt => simp [hp] at hm
        | inc a _ =>
          simp only [hp, Bool.and_eq_true, beq_iff_eq] at hm
          rw [hm.2, hp]; simp [hm.1]
        | dec a _ _ =>
          simp only [hp, Bool.and_eq_true, beq_iff_eq] at hm
          rw [hm.2, hp]; simp [hm.1]
      · intro hm
        refine ⟨x.pc, hpcLt, ?_⟩
        cases hp : P.prog x.pc with
        | halt => simp [hp] at hm
        | inc a _ => rw [hp] at hm; simp [hm]
        | dec a _ _ => rw [hp] at hm; simp [hm]
    have hI : isIncB P x = (match P.prog x.pc with | .inc _ _ => true | _ => false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [isIncB, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨l, _, hm⟩
        cases hp : P.prog l with
        | inc _ _ => simp only [hp, beq_iff_eq] at hm; rw [hm, hp]
        | _ => simp [hp] at hm
      · intro hm; refine ⟨x.pc, hpcLt, ?_⟩; cases hp : P.prog x.pc <;> simp [hp] at hm ⊢
    have hD : isDecB P x = (match P.prog x.pc with | .dec _ _ _ => true | _ => false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [isDecB, List.any_eq_true, List.mem_range]
      constructor
      · rintro ⟨l, _, hm⟩
        cases hp : P.prog l with
        | dec _ _ _ => simp only [hp, beq_iff_eq] at hm; rw [hm, hp]
        | _ => simp [hp] at hm
      · intro hm; refine ⟨x.pc, hpcLt, ?_⟩; cases hp : P.prog x.pc <;> simp [hp] at hm ⊢
    have hASw : addrSwB P x rep = (match P.prog x.pc with
        | .inc a _ => switches x rep a | .dec a _ _ => switches x rep a | .halt => false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [addrSwB, List.any_eq_true, List.mem_range, Bool.and_eq_true]
      constructor
      · rintro ⟨r, hrLt, har, hsr⟩
        rw [hA r hrLt] at har
        simp only [swB, hr, Bool.true_and] at hsr
        cases hp : P.prog x.pc with
        | halt => simp [hp] at har
        | inc a _ => rw [hp] at har; simp only [beq_iff_eq] at har; subst har; exact hsr
        | dec a _ _ => rw [hp] at har; simp only [beq_iff_eq] at har; subst har; exact hsr
      · intro hm
        cases hp : P.prog x.pc with
        | halt => simp [hp] at hm
        | inc a _ =>
          rw [hp] at hm hprogWF
          exact ⟨a, hprogWF.1, by rw [hA a hprogWF.1, hp]; simp, by simp [swB, hr, hm]⟩
        | dec a _ _ =>
          rw [hp] at hm hprogWF
          exact ⟨a, hprogWF.1, by rw [hA a hprogWF.1, hp]; simp, by simp [swB, hr, hm]⟩
    exact ⟨hA, hI, hD, hASw⟩
  have hY_ph1 : (y.phase == .second) = newPh1B P x rep := by
    unfold y step
    cases hr : x.ready with
    | false => simp [initial, newPh1B, hr]
    | true =>
      obtain ⟨_, _, _, hASw⟩ := hAddr_ready hr
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, newPh1B, s1B, ph0B, Bool.true_and, hASw]
      cases P.prog x.pc with
      | halt => cases x.phase <;> simp
      | inc a _ => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp
      | dec a _ _ => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp
  have hY_ph2 : (y.phase == .third) = newPh2B P x rep := by
    unfold y step
    cases hr : x.ready with
    | false => simp [initial, newPh2B, hr]
    | true =>
      obtain ⟨_, _, _, hASw⟩ := hAddr_ready hr
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, newPh2B, s2B, Bool.true_and, hASw]
      cases P.prog x.pc with
      | halt => cases x.phase <;> simp
      | inc a _ => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp
      | dec a _ _ => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp
  have hY_just : y.justStarted = newJustB P x rep := by
    unfold y step
    cases hr : x.ready with
    | false => simp [initial, newJustB, hr]
    | true =>
      obtain ⟨_, _, _, hASw⟩ := hAddr_ready hr
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, newJustB, s1B, ph0B, Bool.true_and, hASw]
      cases P.prog x.pc with
      | halt => cases x.phase <;> simp
      | inc a _ => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp
      | dec a _ _ => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp
  have hY_tz : y.tookZero = newTZB P x rep := by
    unfold y step
    cases hr : x.ready with
    | false => simp [initial, newTZB, hr]
    | true =>
      obtain ⟨_, _, _, hASw⟩ := hAddr_ready hr
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, newTZB, s2B, Bool.true_and, hASw]
      cases P.prog x.pc with
      | halt => cases x.phase <;> simp
      | inc a _ => simp only [runAddressed]; by_cases hsa : switches x rep a = true <;> cases x.phase <;> simp [hsa]
      | dec a _ _ => simp only [runAddressed]; by_cases hsa : switches x rep a = true <;> cases x.phase <;> simp [hsa]
  have hY_q1 : ∀ r < P.nRegs, ((y.pair r).cmd == .inc) = nq1B P x rep r := by
    intro r hrLt
    unfold y step
    cases hr : x.ready with
    | false => simp [initial, nq1B, hr]
    | true =>
      obtain ⟨hA, hI, _, hASw⟩ := hAddr_ready hr
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, nq1B, s2B, swB,
        Bool.false_or, Bool.true_and, hA r hrLt, hI, hASw]
      cases P.prog x.pc with
      | halt =>
        simp only [nextPair]
        cases switches x rep r <;> cases hcmd : (x.pair r).cmd <;> simp [hcmd]
      | inc a next =>
        simp only [runAddressed, nextPair, addressedCommand]
        by_cases hra : r = a
        · subst hra
          cases hsr : switches x rep r <;> cases x.phase <;> cases hcmd : (x.pair r).cmd <;>
            simp [hsr, hcmd]
        · have hne : (a == r) = false := beq_false_of_ne (Ne.symm hra)
          cases switches x rep a <;> cases hsr : switches x rep r <;> cases x.phase <;>
            cases hcmd : (x.pair r).cmd <;> simp [hra, hne, hsr, hcmd]
      | dec a sp sz =>
        simp only [runAddressed, nextPair, addressedCommand]
        by_cases hra : r = a
        · subst hra
          cases hsr : switches x rep r <;> cases x.phase <;> cases x.justStarted <;>
            cases hcmd : (x.pair r).cmd <;> simp [hsr, hcmd]
        · have hne : (a == r) = false := beq_false_of_ne (Ne.symm hra)
          cases switches x rep a <;> cases hsr : switches x rep r <;> cases x.phase <;>
            cases hcmd : (x.pair r).cmd <;> simp [hra, hne, hsr, hcmd]
  have hY_q3 : ∀ r < P.nRegs, ((y.pair r).cmd == .dec) = nq3B P x rep r := by
    intro r hrLt
    unfold y step
    cases hr : x.ready with
    | false => simp [initial, nq3B, hr]
    | true =>
      obtain ⟨hA, _, hD, hASw⟩ := hAddr_ready hr
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, nq3B, s2B, swB,
        Bool.true_and, hA r hrLt, hD, hASw]
      cases P.prog x.pc with
      | halt =>
        simp only [nextPair]
        cases switches x rep r <;> cases hcmd : (x.pair r).cmd <;> simp [hcmd]
      | inc a next =>
        simp only [runAddressed, nextPair, addressedCommand]
        by_cases hra : r = a
        · subst hra
          cases hsr : switches x rep r <;> cases x.phase <;> cases hcmd : (x.pair r).cmd <;>
            simp [hsr, hcmd]
        · have hne : (a == r) = false := beq_false_of_ne (Ne.symm hra)
          cases switches x rep a <;> cases hsr : switches x rep r <;> cases x.phase <;>
            cases hcmd : (x.pair r).cmd <;> simp [hra, hne, hsr, hcmd]
      | dec a sp sz =>
        simp only [runAddressed, nextPair, addressedCommand]
        by_cases hra : r = a
        · subst hra
          cases hsr : switches x rep r <;> cases x.phase <;> cases x.justStarted <;>
            cases hcmd : (x.pair r).cmd <;> simp [hsr, hcmd]
        · have hne : (a == r) = false := beq_false_of_ne (Ne.symm hra)
          cases switches x rep a <;> cases hsr : switches x rep r <;> cases x.phase <;>
            cases hcmd : (x.pair r).cmd <;> simp [hra, hne, hsr, hcmd]
  have hY_pc : ∀ k < P.code.length, (y.pc == k) = newPcB P x rep k := by
    intro k hk
    unfold y step
    cases hr : x.ready with
    | false =>
      simp only [initial, newPcB, hr, Bool.not_false, ite_true, Bool.false_eq_true, ite_false]
      apply Bool.eq_iff_iff.mpr; simp only [beq_iff_eq]; exact eq_comm
    | true =>
      have hpcLt : x.pc < P.code.length := hx hr
      obtain ⟨_, _, _, hASw⟩ := hAddr_ready hr
      have hJumpEq : (List.range P.code.length).any (jumpBit P x k) =
          match P.prog x.pc with
          | .halt => false
          | .inc _ next => next == k
          | .dec _ sp sz => if x.tookZero then sz == k else sp == k := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.any_eq_true, List.mem_range]
        constructor
        · rintro ⟨l, _, hl⟩
          dsimp only [jumpBit] at hl
          cases hp : P.prog l with
          | halt => simp [hp] at hl
          | inc _ next =>
            simp only [hp, Bool.and_eq_true, beq_iff_eq] at hl
            rw [hl.2, hp]; simp [hl.1]
          | dec _ sp sz =>
            simp only [hp] at hl
            split_ifs at hl with h1 h2 h3
            · simp only [beq_iff_eq] at hl; rw [hl, hp]
              simp only [Bool.and_eq_true] at h1; cases x.tookZero <;> simp [h1.1, h1.2]
            · simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hl
              rw [hl.1, hp, hl.2]; simp [h2]
            · simp only [Bool.and_eq_true, beq_iff_eq] at hl
              rw [hl.1, hp, hl.2]; simp [h3]
        · intro hm
          refine ⟨x.pc, hpcLt, ?_⟩
          dsimp only [jumpBit]
          cases hp : P.prog x.pc with
          | halt => simp [hp] at hm
          | inc _ next => rw [hp] at hm; simp [hm]
          | dec _ sp sz =>
            rw [hp] at hm
            cases htz : x.tookZero <;> simp only [htz, ite_true, Bool.false_eq_true, ite_false] at hm ⊢
            · by_cases hsz : (sz == k) = true <;> simp [hm, hsz]
            · by_cases hsp : (sp == k) = true <;> simp [hm, hsp]
      simp only [hr, Bool.not_true, Bool.false_eq_true, ite_false, newPcB, s3B, ite_true, hASw, hJumpEq]
      cases P.prog x.pc with
      | halt => cases x.phase <;> simp
      | inc a next => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> simp
      | dec a sp sz => simp only [runAddressed]; cases switches x rep a <;> cases x.phase <;> cases x.tookZero <;> simp
  exact ⟨hY_ready, hY_sender, hY_ph1, hY_ph2, hY_just, hY_tz, hY_q1, hY_q3, hY_pc⟩

end StageSpecs

/-! ### Main theorems -/

/-- Main SLP correctness theorem: for any well-formed `FinProg`, `controllerSLP P`
is well-formed and computes the exact next memory bits and `P`/`Q` release
selector indicators of `QueueController.step P.prog P.entry`. -/
theorem controllerSLP_correct (P : FinProg) (hP : P.WF) (x : State ℕ ℕ) (hx : StateWF P x)
    (rep : ℕ → Bool → Bool) :
    let S := controllerSLP P
    let vals := evalOps (slpInitVals S.nMem S.nRegs (encodeState P x) rep) S.ops
    let y := step P.prog P.entry x rep
    S.WF ∧
    (∀ i < S.nMem, vals[S.memOut[i]?.getD 0]? = some (encodeState P y i)) ∧
    (∀ r < P.nRegs, ∀ side : Bool,
      let k := 2 * r + if side then 1 else 0
      let t := S.relPOut[k]?.getD (0, 0, 0)
      ∃ b0 b1 b2, vals[t.1]? = some b0 ∧ vals[t.2.1]? = some b1 ∧ vals[t.2.2]? = some b2 ∧
        relPIndicatorsMatch b0 b1 b2 (expectedRelPSel (y.pair r) side)) ∧
    (∀ r < P.nRegs, ∀ side : Bool,
      let k := 2 * r + if side then 1 else 0
      vals[S.relQOut[k]?.getD 0]? = some (side == (y.pair r).sender)) := by
  have hinit := hinitOf P x rep
  -- Bind every stage of `controllerSLP P` AFTER `obtain` so `set` folds into `e*/l*/v*` too.
  obtain ⟨eSw, lSw, vSw⟩ := slpSw_spec P x rep
  set rSw := slpSw P
  obtain ⟨eNS, lNS, vNS⟩ := slpNS_spec P x rep rSw.1 rSw.2 vSw
  set rNS := slpNS P rSw.1 rSw.2
  obtain ⟨eAddr, lAddr, vAddr⟩ := slpAddr_spec P x rep rNS.1
  set rAddr := slpAddr P rNS.1
  obtain ⟨eInc, vInc⟩ := slpInc_spec P x rep rAddr.1
  set rInc := slpInc P rAddr.1
  obtain ⟨eDec, vDec⟩ := slpDec_spec P x rep rInc.1
  set rDec := slpDec P rInc.1
  have eAddr_Dec : Ext (nInOf P) rAddr.1 rDec.1 := ext_trans eInc eDec
  have eSw_Dec : Ext (nInOf P) rSw.1 rDec.1 := ext_trans eNS (ext_trans eAddr eAddr_Dec)
  obtain ⟨eASw, vASw⟩ := slpAddrSw_spec P x rep rDec.1 rAddr.2 rSw.2
    (fun r hr => (vAddr r hr).mono hinit eAddr_Dec)
    (fun r hr => (vSw r hr).mono hinit eSw_Dec)
  set rAddrSw := slpAddrSw P rDec.1 rAddr.2 rSw.2
  obtain ⟨ePh, vS2, vS3, vNP1, vNP2, vNJ, vNTZ, vOne, vZero⟩ :=
    slpPhases_spec P x rep rAddrSw.1 rAddrSw.2 vASw
  set ph := slpPhases P rAddrSw.1 rAddrSw.2
  have eDec_Ph : Ext (nInOf P) rDec.1 ph.ops := ext_trans eASw ePh
  obtain ⟨eQ, lQ, vQ⟩ := slpQ_spec P x rep ph.ops ph.s2W rInc.2 rDec.2 rAddr.2 rSw.2
    vS2 (vInc.mono hinit (ext_trans eDec eDec_Ph)) (vDec.mono hinit eDec_Ph)
    (fun r hr => (vAddr r hr).mono hinit (ext_trans eAddr_Dec eDec_Ph))
    (fun r hr => (vSw r hr).mono hinit (ext_trans eSw_Dec eDec_Ph))
  set rQ := slpQ P ph.ops ph.s2W rInc.2 rDec.2 rAddr.2 rSw.2
  obtain ⟨ePc, lPc, vPc⟩ := slpPc_spec P x rep rQ.1 ph.s3W ph.oneW ph.zeroW
    (vS3.mono hinit eQ) (vOne.mono hinit eQ) (vZero.mono hinit eQ)
  set rPc := slpPc P rQ.1 ph.s3W ph.oneW ph.zeroW
  have ePh_Pc : Ext (nInOf P) ph.ops rPc.1 := ext_trans eQ ePc
  have eNS_Pc : Ext (nInOf P) rNS.1 rPc.1 :=
    ext_trans eAddr (ext_trans eAddr_Dec (ext_trans eDec_Ph ePh_Pc))
  obtain ⟨eRel, lRel, vRel⟩ := slpRel_spec P x rep rPc.1 rNS.2 rQ.2
    (fun r hr => (vNS r hr).mono hinit eNS_Pc)
    (fun r hr => ⟨(vQ r hr).1.mono hinit ePc, (vQ r hr).2.2.mono hinit ePc⟩)
  set rRel := slpRel P rPc.1 rNS.2 rQ.2
  have e0_F : Ext (nInOf P) [] rRel.1 := ext_trans eSw (ext_trans eNS (ext_trans eNS_Pc eRel))
  have ePh_F : Ext (nInOf P) ph.ops rRel.1 := ext_trans ePh_Pc eRel
  have eNS_F : Ext (nInOf P) rNS.1 rRel.1 := ext_trans eNS_Pc eRel
  have eQ_F : Ext (nInOf P) rQ.1 rRel.1 := ext_trans ePc eRel
  obtain ⟨hY_ready, hY_sender, hY_ph1, hY_ph2, hY_just, hY_tz, hY_q1, hY_q3, hY_pc⟩ :=
    step_matches_alg P x rep hP hx
  set y := step P.prog P.entry x rep
  set memOut : List ℕ :=
    [ph.oneW, ph.newPh1W, ph.newPh2W, ph.newJustW, ph.newTZW] ++
    rNS.2 ++ rQ.2.map (fun t => t.1) ++ rQ.2.map (fun t => t.2.1) ++ rPc.2
  have hMemLen : memOut.length = memCount P := by
    simp [memOut, memCount, lNS, lQ, lPc]; omega
  have hMemGet : ∀ i < memCount P,
      HasVal (nInOf P) (initOf P x rep) rRel.1 (memOut[i]?.getD 0) (encodeState P y i) := by
    intro i hi
    have hL5 : ([ph.oneW, ph.newPh1W, ph.newPh2W, ph.newJustW, ph.newTZW] : List ℕ).length = 5 := rfl
    have hLq1 : (rQ.2.map (fun t => t.1)).length = P.nRegs := by simp [lQ]
    have hLq3 : (rQ.2.map (fun t => t.2.1)).length = P.nRegs := by simp [lQ]
    by_cases h0 : i = 0
    · subst h0
      simp only [memOut, List.cons_append, List.getElem?_cons_zero, Option.getD_some]
      rw [show encodeState P y 0 = y.ready from rfl, hY_ready]; exact vOne.mono hinit ePh_F
    by_cases h1 : i = 1
    · subst h1
      simp only [memOut, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [show encodeState P y 1 = (y.phase == .second) from rfl, hY_ph1]; exact vNP1.mono hinit ePh_F
    by_cases h2 : i = 2
    · subst h2
      simp only [memOut, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [show encodeState P y 2 = (y.phase == .third) from rfl, hY_ph2]; exact vNP2.mono hinit ePh_F
    by_cases h3 : i = 3
    · subst h3
      simp only [memOut, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [show encodeState P y 3 = y.justStarted from rfl, hY_just]; exact vNJ.mono hinit ePh_F
    by_cases h4 : i = 4
    · subst h4
      simp only [memOut, List.cons_append, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      rw [show encodeState P y 4 = y.tookZero from rfl, hY_tz]; exact vNTZ.mono hinit ePh_F
    by_cases h5 : i < 5 + P.nRegs
    · have hr : i - 5 < P.nRegs := by omega
      have hidx : memOut[i]? = rNS.2[i - 5]? := by
        simp only [memOut, List.append_assoc]
        rw [List.getElem?_append_right (by rw [hL5]; omega), hL5,
          List.getElem?_append_left (by omega : i - 5 < rNS.2.length)]
      rw [hidx, show encodeState P y i = (y.pair (i - 5)).sender from by
          have := encodeState_idxSender P y hr; simpa [idxSender, show 5 + (i - 5) = i by omega] using this,
        hY_sender (i - 5) hr]
      exact (vNS (i - 5) hr).mono hinit eNS_F
    by_cases h6 : i < 5 + 2 * P.nRegs
    · have hr : i - 5 - P.nRegs < P.nRegs := by omega
      have hidx : memOut[i]?.getD 0 = (rQ.2[i - 5 - P.nRegs]?.getD (0, 0, 0)).1 := by
        simp only [memOut, List.append_assoc]
        rw [List.getElem?_append_right (by rw [hL5]; omega), hL5,
          List.getElem?_append_right (by omega : rNS.2.length ≤ i - 5),
          List.getElem?_append_left (by simp [hLq1, lNS]; omega), List.getElem?_map]
        rw [show i - 5 - rNS.2.length = i - 5 - P.nRegs by omega,
          List.getElem?_eq_getElem (by omega : i - 5 - P.nRegs < rQ.2.length)]
        rfl
      rw [hidx, show encodeState P y i = ((y.pair (i - 5 - P.nRegs)).cmd == .inc) from by
          have := encodeState_idxQ1 P y hr
          simpa [idxQ1, show 5 + P.nRegs + (i - 5 - P.nRegs) = i by omega] using this,
        hY_q1 (i - 5 - P.nRegs) hr]
      exact (vQ (i - 5 - P.nRegs) hr).1.mono hinit eQ_F
    by_cases h7 : i < 5 + 3 * P.nRegs
    · have hr : i - 5 - 2 * P.nRegs < P.nRegs := by omega
      have hidx : memOut[i]?.getD 0 = (rQ.2[i - 5 - 2 * P.nRegs]?.getD (0, 0, 0)).2.1 := by
        simp only [memOut, List.append_assoc]
        rw [List.getElem?_append_right (by rw [hL5]; omega), hL5,
          List.getElem?_append_right (by omega : rNS.2.length ≤ i - 5),
          List.getElem?_append_right (by simp [hLq1, lNS]; omega),
          List.getElem?_append_left (by simp [hLq1, hLq3, lNS]; omega), List.getElem?_map]
        rw [show i - 5 - rNS.2.length - (rQ.2.map fun t => t.1).length = i - 5 - 2 * P.nRegs by omega,
          List.getElem?_eq_getElem (by omega : i - 5 - 2 * P.nRegs < rQ.2.length)]
        rfl
      rw [hidx, show encodeState P y i = ((y.pair (i - 5 - 2 * P.nRegs)).cmd == .dec) from by
          have := encodeState_idxQ3 P y hr
          simpa [idxQ3, show 5 + 2 * P.nRegs + (i - 5 - 2 * P.nRegs) = i by omega] using this,
        hY_q3 (i - 5 - 2 * P.nRegs) hr]
      exact (vQ (i - 5 - 2 * P.nRegs) hr).2.1.mono hinit eQ_F
    · have hl : i - 5 - 3 * P.nRegs < P.code.length := by simp [memCount] at hi; omega
      have hidx : memOut[i]? = rPc.2[i - 5 - 3 * P.nRegs]? := by
        simp only [memOut, List.append_assoc]
        rw [List.getElem?_append_right (by rw [hL5]; omega), hL5,
          List.getElem?_append_right (by omega : rNS.2.length ≤ i - 5),
          List.getElem?_append_right (by simp [hLq1, lNS]; omega),
          List.getElem?_append_right (by simp [hLq1, hLq3, lNS]; omega)]
        congr 1; omega
      rw [hidx, show encodeState P y i = (y.pc == i - 5 - 3 * P.nRegs) from by
          have := encodeState_idxPc P y hl
          simpa [idxPc, show 5 + 3 * P.nRegs + (i - 5 - 3 * P.nRegs) = i by omega] using this,
        hY_pc (i - 5 - 3 * P.nRegs) hl]
      exact (vPc (i - 5 - 3 * P.nRegs) hl).mono hinit eRel
  have hS : controllerSLP P =
      ⟨memCount P, P.nRegs, rRel.1, memOut, rRel.2.map Prod.fst, rRel.2.map Prod.snd⟩ := rfl
  dsimp only
  rw [hS]
  dsimp only [SLP.WF, SLP.nIn]
  refine ⟨⟨e0_F.wf trivial, hMemLen, by simp [lRel], by simp [lRel], ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    have hi' : i < memCount P := by omega
    have h := (hMemGet i hi').1
    rw [List.getElem?_eq_getElem hi] at h; exact h
  · intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < 2 * P.nRegs := by rw [lRel] at hk; exact hk
    obtain ⟨x0, hx0, ha, hb, hc, _⟩ := vRel k hk'
    rw [List.getElem?_eq_getElem hk] at hx0
    have h' : rRel.2[k] = x0 := Option.some.inj hx0
    rw [h']
    exact ⟨ha.1, hb.1, hc.1⟩
  · intro w hw
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hw
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hp
    have hk' : k < 2 * P.nRegs := by rw [lRel] at hk; exact hk
    obtain ⟨x0, hx0, _, _, _, hd⟩ := vRel k hk'
    rw [List.getElem?_eq_getElem hk] at hx0
    have h' : rRel.2[k] = x0 := Option.some.inj hx0
    rw [h']
    exact hd.1
  · exact fun i hi => (hMemGet i hi).2
  · intro r hr side
    set k := 2 * r + if side then 1 else 0
    have hk : k < 2 * P.nRegs := by cases side <;> simp [k] <;> omega
    have hkDiv : k / 2 = r := by cases side with | false => simp [k] | true => simp [k]; omega
    have hkMod : (k % 2 == 1) = side := by cases side <;> simp [k]
    obtain ⟨p, hp, ha, hb, hc, _⟩ := vRel k hk
    have hget : (rRel.2.map Prod.fst)[k]?.getD (0, 0, 0) = p.1 := by
      rw [List.getElem?_map, hp]; rfl
    rw [hget]
    refine ⟨sendB x rep k && nq2B P x rep (k / 2), sendB x rep k && nq1B P x rep (k / 2),
      !(sendB x rep k), ha.2, hb.2, hc.2, ?_⟩
    rw [hkDiv]
    have hsendEq : sendB x rep k = (side == (y.pair r).sender) := by
      simp only [sendB, hkDiv, hkMod, hY_sender r hr]
    have hq1Eq : nq1B P x rep r = ((y.pair r).cmd == .inc) := (hY_q1 r hr).symm
    have hq3Eq : nq3B P x rep r = ((y.pair r).cmd == .dec) := (hY_q3 r hr).symm
    have hq2Eq : nq2B P x rep r = ((y.pair r).cmd == .hold) := by
      simp only [nq2B, hq1Eq, hq3Eq]; cases (y.pair r).cmd <;> rfl
    simp only [relPIndicatorsMatch, expectedRelPSel, hsendEq, hq1Eq, hq2Eq]
    cases (side == (y.pair r).sender) <;> cases (y.pair r).cmd <;> decide
  · intro r hr side
    set k := 2 * r + if side then 1 else 0
    have hk : k < 2 * P.nRegs := by cases side <;> simp [k] <;> omega
    have hkDiv : k / 2 = r := by cases side with | false => simp [k] | true => simp [k]; omega
    have hkMod : (k % 2 == 1) = side := by cases side <;> simp [k]
    obtain ⟨p, hp, _, _, _, hd⟩ := vRel k hk
    have hget : (rRel.2.map Prod.snd)[k]?.getD 0 = p.2 := by
      rw [List.getElem?_map, hp]; rfl
    rw [hget, hd.2]
    simp only [sendB, hkDiv, hkMod, hY_sender r hr]

/-- End-to-end linear-use gate circuit correctness for `lowerSLP (controllerSLP P)`.
Covers both Frame 0 (`memPresent = false`, matching `allZeroState P`) and later frames
(`memPresent = true`, matching any `StateWF P x`). -/
theorem controllerCircuit_correct (P : FinProg) (hP : P.WF) (memPresent : Bool)
    (x : State ℕ ℕ) (hx : StateWF P x) (hmp : memPresent = false → x = allZeroState P)
    (rep : ℕ → Bool → Bool) :
    let C := lowerSLP (controllerSLP P)
    let pv := (evalGates memPresent (encodeState P x) rep C.gates).1
    let y := step P.prog P.entry x rep
    C.WF ∧
    (∀ i < C.nMem, pv[C.memOut[i]?.getD 0]? = some (encodeState P y i)) ∧
    (∀ r < P.nRegs, ∀ side : Bool,
      let k := 2 * r + if side then 1 else 0
      let t := C.relPOut[k]?.getD (0, 0, 0)
      ∃ b0 b1 b2, pv[t.1]? = some b0 ∧ pv[t.2.1]? = some b1 ∧ pv[t.2.2]? = some b2 ∧
        relPIndicatorsMatch b0 b1 b2 (expectedRelPSel (y.pair r) side)) ∧
    (∀ r < P.nRegs, ∀ side : Bool,
      let k := 2 * r + if side then 1 else 0
      pv[C.relQOut[k]?.getD 0]? = some (side == (y.pair r).sender)) := by
  have hS := controllerSLP_correct P hP x hx rep
  have hL := lowerSLP_correct (controllerSLP P) hS.1 memPresent (encodeState P x) rep
  have hmemEq : (fun i => memPresent && encodeState P x i) = encodeState P x := by
    funext i
    cases hmp' : memPresent with
    | true => simp
    | false => rw [hmp hmp', encodeState_allZero]; rfl
  dsimp only at hS hL ⊢
  rw [hmemEq] at hL
  refine ⟨hL.1, ?_, ?_, ?_⟩
  · intro i hi
    have h1 := hL.2.1 i hi
    have h2 := hS.2.1 i hi
    rw [h1]; exact h2
  · intro r hr side
    set k := 2 * r + if side then 1 else 0
    have hk : k < 2 * (controllerSLP P).nRegs := by
      change k < 2 * P.nRegs; cases side <;> simp [k] <;> omega
    obtain ⟨h1, h2, h3⟩ := hL.2.2.1 k hk
    obtain ⟨b0, b1, b2, hb0, hb1, hb2, hmatch⟩ := hS.2.2.1 r hr side
    exact ⟨b0, b1, b2, by rw [h1]; exact hb0, by rw [h2]; exact hb1, by rw [h3]; exact hb2, hmatch⟩
  · intro r hr side
    set k := 2 * r + if side then 1 else 0
    have hk : k < 2 * (controllerSLP P).nRegs := by
      change k < 2 * P.nRegs; cases side <;> simp [k] <;> omega
    have h1 := hL.2.2.2 k hk
    have h2 := hS.2.2.2 r hr side
    rw [h1]; exact h2

#print axioms controllerCircuit_correct

end QueueCircuit
