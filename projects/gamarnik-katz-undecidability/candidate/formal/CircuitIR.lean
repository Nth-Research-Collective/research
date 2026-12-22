import ControllerSpec

namespace QueueCircuit

open QueueController

/-! Straight-line Boolean program (`SLP`) and linear-use `GateCircuit` IR
compiling `QueueController.frame` for any finite register program `FinProg`. -/

structure FinProg where
  nRegs : ℕ
  code : List (Instr ℕ ℕ)
  entry : ℕ
  deriving DecidableEq

def FinProg.prog (P : FinProg) (l : ℕ) : Instr ℕ ℕ :=
  P.code[l]?.getD .halt

def FinProg.WF (P : FinProg) : Prop :=
  0 < P.nRegs ∧ P.entry < P.code.length ∧
  ∀ l < P.code.length, match P.prog l with
    | .halt => True
    | .inc r next => r < P.nRegs ∧ next < P.code.length
    | .dec r sp sz => r < P.nRegs ∧ sp < P.code.length ∧ sz < P.code.length

/-! ### 1. Straight-line Boolean programs (`SLP`) -/

inductive BOp where
  | const1
  | not (w : ℕ)
  | nor (w0 w1 : ℕ)
  deriving DecidableEq

def evalOp (vals : List Bool) : BOp → Bool
  | .const1 => true
  | .not w => !(vals[w]?.getD false)
  | .nor w0 w1 => !((vals[w0]?.getD false) || (vals[w1]?.getD false))

def evalOps (vals : List Bool) : List BOp → List Bool
  | [] => vals
  | op :: ops => evalOps (vals ++ [evalOp vals op]) ops

theorem evalOps_length (vals : List Bool) (ops : List BOp) :
    (evalOps vals ops).length = vals.length + ops.length := by
  induction ops generalizing vals with
  | nil => simp [evalOps]
  | cons op ops ih =>
    simp only [evalOps, ih, List.length_append, List.length_cons, List.length_nil]
    omega

theorem evalOps_append (vals : List Bool) (ops1 ops2 : List BOp) :
    evalOps vals (ops1 ++ ops2) = evalOps (evalOps vals ops1) ops2 := by
  induction ops1 generalizing vals with
  | nil => rfl
  | cons op ops1 ih => simp [evalOps, ih]

theorem evalOps_prefix (vals : List Bool) (ops : List BOp) {w : ℕ} (hw : w < vals.length) :
    (evalOps vals ops)[w]? = vals[w]? := by
  induction ops generalizing vals with
  | nil => rfl
  | cons op ops ih =>
    rw [evalOps, ih (vals ++ [evalOp vals op]) (by simp; omega), List.getElem?_append_left hw]

theorem evalOps_snoc_last (vals : List Bool) (op : BOp) :
    (evalOps vals [op])[vals.length]? = some (evalOp vals op) := by
  simp [evalOps]

def opWF (bound : ℕ) : BOp → Prop
  | .const1 => True
  | .not w => w < bound
  | .nor w0 w1 => w0 < bound ∧ w1 < bound

def opsWF (nIn : ℕ) : List BOp → Prop
  | [] => True
  | op :: ops => opWF nIn op ∧ opsWF (nIn + 1) ops

theorem opsWF_append {nIn : ℕ} {ops1 ops2 : List BOp}
    (h1 : opsWF nIn ops1) (h2 : opsWF (nIn + ops1.length) ops2) :
    opsWF nIn (ops1 ++ ops2) := by
  induction ops1 generalizing nIn with
  | nil => simpa using h2
  | cons op ops1 ih =>
    refine ⟨h1.1, ih h1.2 ?_⟩
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2

theorem opsWF_snoc {nIn : ℕ} {ops : List BOp} {op : BOp}
    (h : opsWF nIn ops) (hop : opWF (nIn + ops.length) op) :
    opsWF nIn (ops ++ [op]) :=
  opsWF_append h ⟨hop, trivial⟩

/-! ### 2. `SLP` combinators with exact evaluation lemmas -/

abbrev WireVal (vals : List Bool) (w : ℕ) (b : Bool) : Prop :=
  vals[w]? = some b

def bPush (nIn : ℕ) (ops : List BOp) (op : BOp) : List BOp × ℕ :=
  (ops ++ [op], nIn + ops.length)

def bConst1 (nIn : ℕ) (ops : List BOp) : List BOp × ℕ :=
  bPush nIn ops .const1

def bNot (nIn : ℕ) (ops : List BOp) (w : ℕ) : List BOp × ℕ :=
  bPush nIn ops (.not w)

def bConst0 (nIn : ℕ) (ops : List BOp) : List BOp × ℕ :=
  let r1 := bConst1 nIn ops
  bNot nIn r1.1 r1.2

def bNor (nIn : ℕ) (ops : List BOp) (w0 w1 : ℕ) : List BOp × ℕ :=
  bPush nIn ops (.nor w0 w1)

def bOr (nIn : ℕ) (ops : List BOp) (w0 w1 : ℕ) : List BOp × ℕ :=
  let r1 := bNor nIn ops w0 w1
  bNot nIn r1.1 r1.2

def bAnd (nIn : ℕ) (ops : List BOp) (w0 w1 : ℕ) : List BOp × ℕ :=
  let r1 := bNot nIn ops w0
  let r2 := bNot nIn r1.1 w1
  bNor nIn r2.1 r1.2 r2.2

def bXor (nIn : ℕ) (ops : List BOp) (w0 w1 : ℕ) : List BOp × ℕ :=
  let r1 := bNot nIn ops w0
  let r2 := bNot nIn r1.1 w1
  let r3 := bAnd nIn r2.1 w0 r2.2
  let r4 := bAnd nIn r3.1 r1.2 w1
  bOr nIn r4.1 r3.2 r4.2

def bMux (nIn : ℕ) (ops : List BOp) (c t f : ℕ) : List BOp × ℕ :=
  let r1 := bNot nIn ops c
  let r2 := bAnd nIn r1.1 c t
  let r3 := bAnd nIn r2.1 r1.2 f
  bOr nIn r3.1 r2.2 r3.2

def bOrList (nIn : ℕ) (ops : List BOp) : List ℕ → List BOp × ℕ
  | [] => bConst0 nIn ops
  | w :: ws =>
    let r1 := bOrList nIn ops ws
    bOr nIn r1.1 w r1.2

/-- Extends `ops` to `ops'` while preserving all earlier wires and WF. -/
structure Ext (nIn : ℕ) (ops ops' : List BOp) : Prop where
  isPrefix : ∃ tail, ops' = ops ++ tail
  wf : opsWF nIn ops → opsWF nIn ops'

theorem ext_refl (nIn : ℕ) (ops : List BOp) : Ext nIn ops ops :=
  ⟨⟨[], by simp⟩, id⟩

theorem ext_trans {nIn : ℕ} {a b c : List BOp}
    (h1 : Ext nIn a b) (h2 : Ext nIn b c) : Ext nIn a c := by
  rcases h1.isPrefix with ⟨t1, rfl⟩
  rcases h2.isPrefix with ⟨t2, rfl⟩
  exact ⟨⟨t1 ++ t2, by simp [List.append_assoc]⟩, fun hw => h2.wf (h1.wf hw)⟩

theorem ext_len {nIn : ℕ} {a b : List BOp} (h : Ext nIn a b) : a.length ≤ b.length := by
  rcases h.isPrefix with ⟨t, rfl⟩; simp

theorem ext_eval {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    {a b : List BOp} (h : Ext nIn a b) {w : ℕ} (hw : w < nIn + a.length) :
    (evalOps init b)[w]? = (evalOps init a)[w]? := by
  rcases h.isPrefix with ⟨t, rfl⟩
  rw [evalOps_append, evalOps_prefix _ _ (by rw [evalOps_length, hinit]; exact hw)]

theorem bPush_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) (op : BOp) (hop : opWF (nIn + ops.length) op) :
    let r := bPush nIn ops op
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some (evalOp (evalOps init ops) op) := by
  refine ⟨⟨⟨[op], rfl⟩, fun h => opsWF_snoc h hop⟩, by simp [bPush], ?_⟩
  simp only [bPush, evalOps_append]
  have hl : (evalOps init ops).length = nIn + ops.length := by rw [evalOps_length, hinit]
  rw [← hl]
  exact evalOps_snoc_last (evalOps init ops) op

theorem bConst1_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) :
    let r := bConst1 nIn ops
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some true :=
  bPush_spec hinit ops .const1 trivial

theorem bNot_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) {w : ℕ} {b : Bool} (hw : w < nIn + ops.length)
    (hv : (evalOps init ops)[w]? = some b) :
    let r := bNot nIn ops w
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some (!b) := by
  have h := bPush_spec hinit ops (.not w) hw
  simpa [bNot, evalOp, hv] using h

theorem bConst0_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) :
    let r := bConst0 nIn ops
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some false := by
  obtain ⟨e1, lt1, v1⟩ := bConst1_spec hinit ops
  obtain ⟨e2, lt2, v2⟩ := bNot_spec hinit (bConst1 nIn ops).1 lt1 v1
  exact ⟨ext_trans e1 e2, lt2, by simpa [bConst0] using v2⟩

theorem bNor_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) {w0 w1 : ℕ} {b0 b1 : Bool}
    (hw0 : w0 < nIn + ops.length) (hw1 : w1 < nIn + ops.length)
    (hv0 : (evalOps init ops)[w0]? = some b0) (hv1 : (evalOps init ops)[w1]? = some b1) :
    let r := bNor nIn ops w0 w1
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some (!(b0 || b1)) := by
  have h := bPush_spec hinit ops (.nor w0 w1) ⟨hw0, hw1⟩
  simpa [bNor, evalOp, hv0, hv1] using h

theorem bOr_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) {w0 w1 : ℕ} {b0 b1 : Bool}
    (hw0 : w0 < nIn + ops.length) (hw1 : w1 < nIn + ops.length)
    (hv0 : (evalOps init ops)[w0]? = some b0) (hv1 : (evalOps init ops)[w1]? = some b1) :
    let r := bOr nIn ops w0 w1
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some (b0 || b1) := by
  obtain ⟨e1, lt1, v1⟩ := bNor_spec hinit ops hw0 hw1 hv0 hv1
  obtain ⟨e2, lt2, v2⟩ := bNot_spec hinit (bNor nIn ops w0 w1).1 lt1 v1
  exact ⟨ext_trans e1 e2, lt2, by simpa [bOr, Bool.not_not] using v2⟩

theorem bAnd_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) {w0 w1 : ℕ} {b0 b1 : Bool}
    (hw0 : w0 < nIn + ops.length) (hw1 : w1 < nIn + ops.length)
    (hv0 : (evalOps init ops)[w0]? = some b0) (hv1 : (evalOps init ops)[w1]? = some b1) :
    let r := bAnd nIn ops w0 w1
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some (b0 && b1) := by
  obtain ⟨e1, lt1, v1⟩ := bNot_spec hinit ops hw0 hv0
  have hw1' : w1 < nIn + (bNot nIn ops w0).1.length := Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left (ext_len e1) _)
  have hv1' : (evalOps init (bNot nIn ops w0).1)[w1]? = some b1 := by rw [ext_eval hinit e1 hw1, hv1]
  obtain ⟨e2, lt2, v2⟩ := bNot_spec hinit (bNot nIn ops w0).1 hw1' hv1'
  have lt1' : (bNot nIn ops w0).2 < nIn + (bNot nIn (bNot nIn ops w0).1 w1).1.length :=
    Nat.lt_of_lt_of_le lt1 (Nat.add_le_add_left (ext_len e2) _)
  have v1' : (evalOps init (bNot nIn (bNot nIn ops w0).1 w1).1)[(bNot nIn ops w0).2]? = some (!b0) := by
    rw [ext_eval hinit e2 lt1, v1]
  obtain ⟨e3, lt3, v3⟩ := bNor_spec hinit _ lt1' lt2 v1' v2
  refine ⟨ext_trans (ext_trans e1 e2) e3, lt3, ?_⟩
  cases b0 <;> cases b1 <;> simpa [bAnd] using v3

theorem bXor_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) {w0 w1 : ℕ} {b0 b1 : Bool}
    (hw0 : w0 < nIn + ops.length) (hw1 : w1 < nIn + ops.length)
    (hv0 : (evalOps init ops)[w0]? = some b0) (hv1 : (evalOps init ops)[w1]? = some b1) :
    let r := bXor nIn ops w0 w1
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some (xor b0 b1) := by
  let r1 := bNot nIn ops w0
  obtain ⟨e1, lt1, v1⟩ := bNot_spec hinit ops hw0 hv0
  have hw1_1 : w1 < nIn + r1.1.length := Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left (ext_len e1) _)
  let r2 := bNot nIn r1.1 w1
  obtain ⟨e2, lt2, v2⟩ := bNot_spec hinit r1.1 hw1_1 (by rw [ext_eval hinit e1 hw1, hv1])
  have e12 := ext_trans e1 e2
  have hw0_2 : w0 < nIn + r2.1.length := Nat.lt_of_lt_of_le hw0 (Nat.add_le_add_left (ext_len e12) _)
  let r3 := bAnd nIn r2.1 w0 r2.2
  obtain ⟨e3, lt3, v3⟩ := bAnd_spec hinit r2.1 hw0_2 lt2 (by rw [ext_eval hinit e12 hw0, hv0]) v2
  have e23 := ext_trans e2 e3
  have e13 := ext_trans e1 e23
  have lt1_3 : r1.2 < nIn + r3.1.length := Nat.lt_of_lt_of_le lt1 (Nat.add_le_add_left (ext_len e23) _)
  have hw1_3 : w1 < nIn + r3.1.length := Nat.lt_of_lt_of_le hw1 (Nat.add_le_add_left (ext_len e13) _)
  let r4 := bAnd nIn r3.1 r1.2 w1
  obtain ⟨e4, lt4, v4⟩ := bAnd_spec hinit r3.1 lt1_3 hw1_3
    (by rw [ext_eval hinit e23 lt1, v1]) (by rw [ext_eval hinit e13 hw1, hv1])
  have lt3_4 : r3.2 < nIn + r4.1.length := Nat.lt_of_lt_of_le lt3 (Nat.add_le_add_left (ext_len e4) _)
  obtain ⟨e5, lt5, v5⟩ := bOr_spec hinit r4.1 lt3_4 lt4 (by rw [ext_eval hinit e4 lt3, v3]) v4
  refine ⟨ext_trans (ext_trans e13 e4) e5, lt5, ?_⟩
  cases b0 <;> cases b1 <;> simpa [bXor, r1, r2, r3, r4] using v5

theorem bMux_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) {c t f : ℕ} {bc bt bf : Bool}
    (hc : c < nIn + ops.length) (ht : t < nIn + ops.length) (hf : f < nIn + ops.length)
    (vc : (evalOps init ops)[c]? = some bc)
    (vt : (evalOps init ops)[t]? = some bt)
    (vf : (evalOps init ops)[f]? = some bf) :
    let r := bMux nIn ops c t f
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some (if bc then bt else bf) := by
  let r1 := bNot nIn ops c
  obtain ⟨e1, lt1, v1⟩ := bNot_spec hinit ops hc vc
  have hc1 : c < nIn + r1.1.length := Nat.lt_of_lt_of_le hc (Nat.add_le_add_left (ext_len e1) _)
  have ht1 : t < nIn + r1.1.length := Nat.lt_of_lt_of_le ht (Nat.add_le_add_left (ext_len e1) _)
  let r2 := bAnd nIn r1.1 c t
  obtain ⟨e2, lt2, v2⟩ := bAnd_spec hinit r1.1 hc1 ht1
    (by rw [ext_eval hinit e1 hc, vc]) (by rw [ext_eval hinit e1 ht, vt])
  have e12 := ext_trans e1 e2
  have lt1_2 : r1.2 < nIn + r2.1.length := Nat.lt_of_lt_of_le lt1 (Nat.add_le_add_left (ext_len e2) _)
  have hf2 : f < nIn + r2.1.length := Nat.lt_of_lt_of_le hf (Nat.add_le_add_left (ext_len e12) _)
  let r3 := bAnd nIn r2.1 r1.2 f
  obtain ⟨e3, lt3, v3⟩ := bAnd_spec hinit r2.1 lt1_2 hf2
    (by rw [ext_eval hinit e2 lt1, v1]) (by rw [ext_eval hinit e12 hf, vf])
  have lt2_3 : r2.2 < nIn + r3.1.length := Nat.lt_of_lt_of_le lt2 (Nat.add_le_add_left (ext_len e3) _)
  obtain ⟨e4, lt4, v4⟩ := bOr_spec hinit r3.1 lt2_3 lt3 (by rw [ext_eval hinit e3 lt2, v2]) v3
  refine ⟨ext_trans (ext_trans e12 e3) e4, lt4, ?_⟩
  cases bc <;> cases bt <;> cases bf <;> simpa [bMux, r1, r2, r3] using v4

theorem bOrList_spec {nIn : ℕ} {init : List Bool} (hinit : init.length = nIn)
    (ops : List BOp) (ws : List ℕ) (hws : ∀ w ∈ ws, w < nIn + ops.length) :
    let r := bOrList nIn ops ws
    Ext nIn ops r.1 ∧ r.2 < nIn + r.1.length ∧
    (evalOps init r.1)[r.2]? = some (ws.any fun w => (evalOps init ops)[w]?.getD false) := by
  induction ws with
  | nil =>
    simpa [bOrList] using bConst0_spec hinit ops
  | cons w ws ih =>
    have hw : w < nIn + ops.length := hws w (by simp)
    have hws' : ∀ u ∈ ws, u < nIn + ops.length := fun u hu => hws u (List.mem_cons_of_mem _ hu)
    obtain ⟨e1, lt1, v1⟩ := ih hws'
    have hw1 : w < nIn + (bOrList nIn ops ws).1.length :=
      Nat.lt_of_lt_of_le hw (Nat.add_le_add_left (ext_len e1) _)
    have hvw : (evalOps init ops)[w]? = some ((evalOps init ops)[w]?.getD false) := by
      have hlen : w < (evalOps init ops).length := by rw [evalOps_length, hinit]; exact hw
      simp [List.getElem?_eq_getElem hlen]
    have hvw1 : (evalOps init (bOrList nIn ops ws).1)[w]? =
        some ((evalOps init ops)[w]?.getD false) := by
      rw [ext_eval hinit e1 hw]; exact hvw
    obtain ⟨e2, lt2, v2⟩ := bOr_spec hinit (bOrList nIn ops ws).1 hw1 lt1 hvw1 v1
    exact ⟨ext_trans e1 e2, lt2, by simpa [bOrList] using v2⟩

/-! ### 3. Compiling `QueueController.frame` for `P : FinProg` into an `SLP` -/

structure SLP where
  nMem : ℕ
  nRegs : ℕ
  ops : List BOp
  memOut : List ℕ
  relPOut : List (ℕ × ℕ × ℕ)
  relQOut : List ℕ

def SLP.nIn (S : SLP) : ℕ := S.nMem + 2 * S.nRegs

def SLP.WF (S : SLP) : Prop :=
  opsWF S.nIn S.ops ∧
  S.memOut.length = S.nMem ∧
  S.relPOut.length = 2 * S.nRegs ∧
  S.relQOut.length = 2 * S.nRegs ∧
  (∀ w ∈ S.memOut, w < S.nIn + S.ops.length) ∧
  (∀ t ∈ S.relPOut, t.1 < S.nIn + S.ops.length ∧ t.2.1 < S.nIn + S.ops.length ∧
    t.2.2 < S.nIn + S.ops.length) ∧
  (∀ w ∈ S.relQOut, w < S.nIn + S.ops.length)

def slpInitVals (nMem nRegs : ℕ) (memIn : ℕ → Bool) (repIn : ℕ → Bool → Bool) : List Bool :=
  (List.range nMem).map memIn ++
  (List.range (2 * nRegs)).map (fun k => repIn (k / 2) (k % 2 == 1))

theorem slpInitVals_length (nMem nRegs : ℕ) (memIn : ℕ → Bool) (repIn : ℕ → Bool → Bool) :
    (slpInitVals nMem nRegs memIn repIn).length = nMem + 2 * nRegs := by
  simp [slpInitVals]

theorem slpInitVals_mem (nMem nRegs : ℕ) (memIn : ℕ → Bool) (repIn : ℕ → Bool → Bool)
    {i : ℕ} (hi : i < nMem) :
    (slpInitVals nMem nRegs memIn repIn)[i]? = some (memIn i) := by
  rw [slpInitVals, List.getElem?_append_left (by simp [hi])]
  simp [hi]

theorem slpInitVals_rep (nMem nRegs : ℕ) (memIn : ℕ → Bool) (repIn : ℕ → Bool → Bool)
    {r : ℕ} (hr : r < nRegs) (side : Bool) :
    (slpInitVals nMem nRegs memIn repIn)[nMem + (2 * r + if side then 1 else 0)]? =
      some (repIn r side) := by
  have hk : 2 * r + (if side then 1 else 0) < 2 * nRegs := by cases side <;> simp <;> omega
  rw [slpInitVals, List.getElem?_append_right (by simp)]
  simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left,
    List.getElem?_map, List.getElem?_range hk, Option.map_some]
  cases side <;> simp [show (2 * r + 1) / 2 = r by omega, show (2 * r + 1) % 2 = 1 by omega]

/-! Memory layout for `P : FinProg` -/
def memCount (P : FinProg) : ℕ := 5 + 3 * P.nRegs + P.code.length
def idxReady : ℕ := 0
def idxPh1 : ℕ := 1
def idxPh2 : ℕ := 2
def idxJust : ℕ := 3
def idxTookZero : ℕ := 4
def idxSender (r : ℕ) : ℕ := 5 + r
def idxQ1 (P : FinProg) (r : ℕ) : ℕ := 5 + P.nRegs + r
def idxQ3 (P : FinProg) (r : ℕ) : ℕ := 5 + 2 * P.nRegs + r
def idxPc (P : FinProg) (l : ℕ) : ℕ := 5 + 3 * P.nRegs + l
def idxRep (P : FinProg) (r : ℕ) (side : Bool) : ℕ :=
  memCount P + (2 * r + if side then 1 else 0)

def encodeState (P : FinProg) (x : State ℕ ℕ) (i : ℕ) : Bool :=
  if i = 0 then x.ready
  else if i = 1 then x.phase == .second
  else if i = 2 then x.phase == .third
  else if i = 3 then x.justStarted
  else if i = 4 then x.tookZero
  else if i < 5 + P.nRegs then (x.pair (i - 5)).sender
  else if i < 5 + 2 * P.nRegs then (x.pair (i - 5 - P.nRegs)).cmd == .inc
  else if i < 5 + 3 * P.nRegs then (x.pair (i - 5 - 2 * P.nRegs)).cmd == .dec
  else if i < memCount P then x.pc == (i - 5 - 3 * P.nRegs)
  else false

def StateWF (P : FinProg) (x : State ℕ ℕ) : Prop :=
  x.ready = true → x.pc < P.code.length

/-- Build a list of `m` wires by folding a step function over `0 .. m - 1`. -/
def buildMap (ops : List BOp) (m : ℕ) (f : List BOp → ℕ → List BOp × α) :
    List BOp × List α :=
  (List.range m).foldl
    (fun (acc : List BOp × List α) i =>
      let r := f acc.1 i
      (r.1, acc.2 ++ [r.2]))
    (ops, [])

theorem buildMap_spec {nIn : ℕ} {α : Type} (ops : List BOp) (m : ℕ)
    (f : List BOp → ℕ → List BOp × α) (Inv : List BOp → ℕ → α → Prop)
    (hstep : ∀ cur i, i < m → Ext nIn ops cur →
      let r := f cur i
      Ext nIn cur r.1 ∧ Inv r.1 i r.2)
    (hmono : ∀ {a b i x}, Ext nIn a b → Inv a i x → Inv b i x) :
    let r := buildMap ops m f
    Ext nIn ops r.1 ∧ r.2.length = m ∧
    ∀ i < m, ∃ x, r.2[i]? = some x ∧ Inv r.1 i x := by
  suffices ∀ l : List ℕ, (∀ i ∈ l, i < m) →
      ∀ (cur : List BOp) (xs : List α), Ext nIn ops cur →
        let res := l.foldl (fun (acc : List BOp × List α) i =>
          let r := f acc.1 i; (r.1, acc.2 ++ [r.2])) (cur, xs)
        Ext nIn cur res.1 ∧ res.2.length = xs.length + l.length ∧
        (∀ j < xs.length, res.2[j]? = xs[j]?) ∧
        (∀ k (hk : k < l.length), ∃ x, res.2[xs.length + k]? = some x ∧ Inv res.1 l[k] x) by
    have h := this (List.range m) (fun i hi => List.mem_range.mp hi) ops [] (ext_refl nIn ops)
    refine ⟨h.1, by simpa [buildMap] using h.2.1, fun i hi => ?_⟩
    obtain ⟨x, hx, hinv⟩ := h.2.2.2 i (by simpa using hi)
    exact ⟨x, by simpa [buildMap] using hx, by simpa [buildMap] using hinv⟩
  intro l
  induction l with
  | nil =>
    intro _ cur xs _
    exact ⟨ext_refl nIn cur, by simp, fun _ _ => rfl, fun k hk => by simp at hk⟩
  | cons a l ih =>
    intro hl cur xs hcur
    have ha : a < m := hl a (by simp)
    obtain ⟨ea, inva⟩ := hstep cur a ha hcur
    have h1 := ih (fun i hi => hl i (List.mem_cons_of_mem _ hi)) (f cur a).1 (xs ++ [(f cur a).2])
      (ext_trans hcur ea)
    refine ⟨ext_trans ea h1.1, by simp [List.foldl_cons, h1.2.1]; omega, ?_, ?_⟩
    · intro j hj
      simp only [List.foldl_cons]
      rw [h1.2.2.1 j (by simp; omega), List.getElem?_append_left hj]
    · intro k hk
      cases k with
      | zero =>
        refine ⟨(f cur a).2, ?_, hmono h1.1 inva⟩
        simp only [List.foldl_cons, Nat.add_zero]
        rw [h1.2.2.1 xs.length (by simp)]
        simp
      | succ k =>
        obtain ⟨x, hx, hinv⟩ := h1.2.2.2 k (by simpa using hk)
        refine ⟨x, ?_, hinv⟩
        simp only [List.foldl_cons]
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hx

def slpSw (P : FinProg) : List BOp × List ℕ :=
  let nIn := memCount P + 2 * P.nRegs
  buildMap [] P.nRegs fun ops r =>
    let r1 := bMux nIn ops (idxSender r) (idxRep P r false) (idxRep P r true)
    bAnd nIn r1.1 idxReady r1.2

def slpNS (P : FinProg) (ops : List BOp) (swW : List ℕ) : List BOp × List ℕ :=
  let nIn := memCount P + 2 * P.nRegs
  buildMap ops P.nRegs fun ops r =>
    let r1 := bXor nIn ops (idxSender r) (swW[r]?.getD 0)
    bAnd nIn r1.1 idxReady r1.2

def slpAddr (P : FinProg) (ops : List BOp) : List BOp × List ℕ :=
  let nIn := memCount P + 2 * P.nRegs
  buildMap ops P.nRegs fun ops r =>
    let ls := (List.range P.code.length).filterMap fun l =>
      match P.prog l with
      | .inc a _ => if a == r then some (idxPc P l) else none
      | .dec a _ _ => if a == r then some (idxPc P l) else none
      | .halt => none
    bOrList nIn ops ls

def slpInc (P : FinProg) (ops : List BOp) : List BOp × ℕ :=
  let nIn := memCount P + 2 * P.nRegs
  let incLs := (List.range P.code.length).filterMap fun l =>
    match P.prog l with | .inc _ _ => some (idxPc P l) | _ => none
  bOrList nIn ops incLs

def slpDec (P : FinProg) (ops : List BOp) : List BOp × ℕ :=
  let nIn := memCount P + 2 * P.nRegs
  let decLs := (List.range P.code.length).filterMap fun l =>
    match P.prog l with | .dec _ _ _ => some (idxPc P l) | _ => none
  bOrList nIn ops decLs

def slpAddrSw (P : FinProg) (ops : List BOp) (addrW swW : List ℕ) : List BOp × ℕ :=
  let nIn := memCount P + 2 * P.nRegs
  let rAS := buildMap ops P.nRegs fun ops r =>
    bAnd nIn ops (addrW[r]?.getD 0) (swW[r]?.getD 0)
  bOrList nIn rAS.1 rAS.2

structure PhaseWires where
  ops : List BOp
  s2W : ℕ
  s3W : ℕ
  newPh1W : ℕ
  newPh2W : ℕ
  newJustW : ℕ
  newTZW : ℕ
  oneW : ℕ
  zeroW : ℕ

def slpPhases (P : FinProg) (ops : List BOp) (addrSwW : ℕ) : PhaseWires :=
  let nIn := memCount P + 2 * P.nRegs
  let rPh0 := bNor nIn ops idxPh1 idxPh2
  let rS1 := bAnd nIn rPh0.1 rPh0.2 addrSwW
  let rS2 := bAnd nIn rS1.1 idxPh1 addrSwW
  let rS3 := bAnd nIn rS2.1 idxPh2 addrSwW
  let rNAddrSw := bNot nIn rS3.1 addrSwW
  let rKeep1 := bAnd nIn rNAddrSw.1 idxPh1 rNAddrSw.2
  let rOr1 := bOr nIn rKeep1.1 rS1.2 rKeep1.2
  let rNewPh1 := bAnd nIn rOr1.1 idxReady rOr1.2
  let rKeep2 := bAnd nIn rNewPh1.1 idxPh2 rNAddrSw.2
  let rOr2 := bOr nIn rKeep2.1 rS2.2 rKeep2.2
  let rNewPh2 := bAnd nIn rOr2.1 idxReady rOr2.2
  let rNewJust := bAnd nIn rNewPh2.1 idxReady rS1.2
  let rMuxTZ := bMux nIn rNewJust.1 rS2.2 idxJust idxTookZero
  let rNewTZ := bAnd nIn rMuxTZ.1 idxReady rMuxTZ.2
  let rOne := bConst1 nIn rNewTZ.1
  let rZero := bConst0 nIn rOne.1
  ⟨rZero.1, rS2.2, rS3.2, rNewPh1.2, rNewPh2.2, rNewJust.2, rNewTZ.2, rOne.2, rZero.2⟩

def slpQ (P : FinProg) (ops : List BOp) (s2W isIncW isDecW : ℕ) (addrW swW : List ℕ) :
    List BOp × List (ℕ × ℕ × ℕ) :=
  let nIn := memCount P + 2 * P.nRegs
  let rNJust := bNot nIn ops idxJust
  let rDecPos := bAnd nIn rNJust.1 isDecW rNJust.2
  let rNReady := bNot nIn rDecPos.1 idxReady
  buildMap rNReady.1 P.nRegs fun ops r =>
    let rS2r := bAnd nIn ops s2W (addrW[r]?.getD 0)
    let rC1 := bAnd nIn rS2r.1 rS2r.2 isIncW
    let rC3 := bAnd nIn rC1.1 rS2r.2 rDecPos.2
    let rNSw := bNot nIn rC3.1 (swW[r]?.getD 0)
    let rK1 := bAnd nIn rNSw.1 rNSw.2 (idxQ1 P r)
    let rK3 := bAnd nIn rK1.1 rNSw.2 (idxQ3 P r)
    let rO1 := bOr nIn rK3.1 rK1.2 rC1.2
    let rNQ1 := bOr nIn rO1.1 rNReady.2 rO1.2
    let rO3 := bOr nIn rNQ1.1 rK3.2 rC3.2
    let rNQ3 := bAnd nIn rO3.1 idxReady rO3.2
    let rNQ2 := bNor nIn rNQ3.1 rNQ1.2 rNQ3.2
    (rNQ2.1, (rNQ1.2, rNQ3.2, rNQ2.2))

def slpPc (P : FinProg) (ops : List BOp) (s3W oneW zeroW : ℕ) : List BOp × List ℕ :=
  let nIn := memCount P + 2 * P.nRegs
  let rNTZ := bNot nIn ops idxTookZero
  buildMap rNTZ.1 P.code.length fun ops k =>
    let rJumps := buildMap ops P.code.length fun ops' l =>
      match P.prog l with
      | .halt => (ops', zeroW)
      | .inc _ next => (ops', if next == k then idxPc P l else zeroW)
      | .dec _ sp sz =>
        if sp == k && sz == k then (ops', idxPc P l)
        else if sp == k then bAnd nIn ops' (idxPc P l) rNTZ.2
        else if sz == k then bAnd nIn ops' (idxPc P l) idxTookZero
        else (ops', zeroW)
    let rJumpK := bOrList nIn rJumps.1 rJumps.2
    let rReadyPc := bMux nIn rJumpK.1 s3W rJumpK.2 (idxPc P k)
    let initBit := if k == P.entry then oneW else zeroW
    bMux nIn rReadyPc.1 idxReady rReadyPc.2 initBit

def slpRel (P : FinProg) (ops : List BOp) (nsW : List ℕ) (qW : List (ℕ × ℕ × ℕ)) :
    List BOp × List ((ℕ × ℕ × ℕ) × ℕ) :=
  let nIn := memCount P + 2 * P.nRegs
  buildMap ops (2 * P.nRegs) fun ops k =>
    let r := k / 2
    let side := k % 2 == 1
    let ns := nsW[r]?.getD 0
    let (opsA, sendW) := if side then (ops, ns) else bNot nIn ops ns
    let rRecv := bNot nIn opsA sendW
    let (q1w, _, q2w) := qW[r]?.getD (0, 0, 0)
    let rP0 := bAnd nIn rRecv.1 sendW q2w
    let rP1 := bAnd nIn rP0.1 sendW q1w
    (rP1.1, ((rP0.2, rP1.2, rRecv.2), sendW))

/-- Compile `QueueController.frame P.prog P.entry` into a straight-line Boolean program. -/
def controllerSLP (P : FinProg) : SLP :=
  let rSw := slpSw P
  let rNS := slpNS P rSw.1 rSw.2
  let rAddr := slpAddr P rNS.1
  let rInc := slpInc P rAddr.1
  let rDec := slpDec P rInc.1
  let rAddrSw := slpAddrSw P rDec.1 rAddr.2 rSw.2
  let ph := slpPhases P rAddrSw.1 rAddrSw.2
  let rQ := slpQ P ph.ops ph.s2W rInc.2 rDec.2 rAddr.2 rSw.2
  let rPc := slpPc P rQ.1 ph.s3W ph.oneW ph.zeroW
  let rRel := slpRel P rPc.1 rNS.2 rQ.2
  let memOut : List ℕ :=
    [ph.oneW, ph.newPh1W, ph.newPh2W, ph.newJustW, ph.newTZW] ++
    rNS.2 ++ rQ.2.map (fun t => t.1) ++ rQ.2.map (fun t => t.2.1) ++ rPc.2
  ⟨memCount P, P.nRegs, rRel.1, memOut, rRel.2.map Prod.fst, rRel.2.map Prod.snd⟩

/-! ### 4. Linear-use `GateCircuit` IR and lowering from `SLP` -/

inductive Origin where
  | mem (idx : ℕ)
  | report (r : ℕ) (side : Bool)
  | gateProbe (g : ℕ)
  | gateCont (g : ℕ)
  deriving DecidableEq

inductive GateSpec where
  | const1
  | unary (src : Origin)
  | nor (src0 src1 : Origin)
  deriving DecidableEq

structure GateCircuit where
  nMem : ℕ
  nRegs : ℕ
  gates : List GateSpec
  memOut : List ℕ          -- gate indices (each outputs via `.gateProbe g`)
  relPOut : List (ℕ × ℕ × ℕ) -- gate indices (each outputs via `.gateProbe g`)
  relQOut : List ℕ         -- gate indices (each outputs via `.gateProbe g`)

def tapWire (gs : List GateSpec) (cur : List Origin) (w : ℕ) :
    List GateSpec × List Origin × ℕ :=
  let o := cur[w]?.getD (.mem 0)
  let g1 := gs.length
  let g2 := g1 + 1
  (gs ++ [.unary o, .unary (.gateProbe g1)], cur.set w (.gateCont g1), g2)

def lowerStep (gs : List GateSpec) (cur : List Origin) :
    BOp → List GateSpec × List Origin
  | .const1 =>
    let g := gs.length
    (gs ++ [.const1], cur ++ [.gateProbe g])
  | .not w =>
    let (gs1, cur1, gCopy) := tapWire gs cur w
    let g := gs1.length
    (gs1 ++ [.unary (.gateProbe gCopy)], cur1 ++ [.gateProbe g])
  | .nor w0 w1 =>
    let (gs1, cur1, g0) := tapWire gs cur w0
    let (gs2, cur2, g1) := tapWire gs1 cur1 w1
    let g := gs2.length
    (gs2 ++ [.nor (.gateProbe g0) (.gateProbe g1)], cur2 ++ [.gateProbe g])

def lowerSLP (S : SLP) : GateCircuit :=
  -- Gates `0 .. nMem - 1`: `.unary (.mem i)` -> probe = `!(present && mem[i])`
  let gMem := (List.range S.nMem).map fun i => GateSpec.unary (.mem i)
  -- Gates `nMem .. nMem + 2*nRegs - 1`: `.unary (.report r side)` -> probe = `rep[r, side]`
  let gRep := (List.range (2 * S.nRegs)).map fun k =>
    GateSpec.unary (.report (k / 2) (k % 2 == 1))
  -- Gates `nIn .. nIn + nMem - 1`: `.unary (.gateProbe i)` -> probe = `present && mem[i]`
  let gMemPos := (List.range S.nMem).map fun i => GateSpec.unary (.gateProbe i)
  let gs0 := gMem ++ gRep ++ gMemPos
  let cur0 : List Origin :=
    (List.range S.nMem).map (fun i => Origin.gateProbe (S.nIn + i)) ++
    (List.range (2 * S.nRegs)).map (fun k => Origin.gateProbe (S.nMem + k))
  let (gs1, cur1) := S.ops.foldl (fun p op => lowerStep p.1 p.2 op) (gs0, cur0)
  let (gs2, cur2, memGs) := S.memOut.foldl
    (fun (acc : List GateSpec × List Origin × List ℕ) w =>
      let (g', c', out) := tapWire acc.1 acc.2.1 w
      (g', c', acc.2.2 ++ [out]))
    (gs1, cur1, [])
  let (gs3, cur3, relPGs) := S.relPOut.foldl
    (fun (acc : List GateSpec × List Origin × List (ℕ × ℕ × ℕ)) t =>
      let (g1, c1, o0) := tapWire acc.1 acc.2.1 t.1
      let (g2, c2, o1) := tapWire g1 c1 t.2.1
      let (g3, c3, o2) := tapWire g2 c2 t.2.2
      (g3, c3, acc.2.2 ++ [(o0, o1, o2)]))
    (gs2, cur2, [])
  let (gs4, _, relQGs) := S.relQOut.foldl
    (fun (acc : List GateSpec × List Origin × List ℕ) w =>
      let (g', c', out) := tapWire acc.1 acc.2.1 w
      (g', c', acc.2.2 ++ [out]))
    (gs3, cur3, [])
  ⟨S.nMem, S.nRegs, gs4, memGs, relPGs, relQGs⟩

/-! ### 5. Exact semantics of `GateCircuit` -/

/-- Effective value of an origin `(present, val)` yields `present && val`. -/
def originEff (memPresent : Bool) (memIn : ℕ → Bool) (repIn : ℕ → Bool → Bool)
    (probeVal : List Bool) (contEff : List Bool) : Origin → Bool
  | .mem i => memPresent && memIn i
  | .report r side => !(repIn r side)
  | .gateProbe g => probeVal[g]?.getD false
  | .gateCont g => contEff[g]?.getD false

def evalGates (memPresent : Bool) (memIn : ℕ → Bool) (repIn : ℕ → Bool → Bool) :
    List GateSpec → List Bool × List Bool
  | [] => ([], [])
  | gs =>
    gs.foldl (fun (acc : List Bool × List Bool) spec =>
      let (pv, ce) := acc
      match spec with
      | .const1 => (pv ++ [true], ce ++ [false])
      | .unary src =>
        let v := originEff memPresent memIn repIn pv ce src
        (pv ++ [!v], ce ++ [v])
      | .nor s0 s1 =>
        let v0 := originEff memPresent memIn repIn pv ce s0
        let v1 := originEff memPresent memIn repIn pv ce s1
        (pv ++ [!(v0 || v1)], ce ++ [false])) ([], [])

theorem evalGates_eq_foldl (mp : Bool) (mi : ℕ → Bool) (ri : ℕ → Bool → Bool)
    (gs : List GateSpec) :
    evalGates mp mi ri gs =
    gs.foldl (fun (acc : List Bool × List Bool) spec =>
      let (pv, ce) := acc
      match spec with
      | .const1 => (pv ++ [true], ce ++ [false])
      | .unary src =>
        let v := originEff mp mi ri pv ce src
        (pv ++ [!v], ce ++ [v])
      | .nor s0 s1 =>
        let v0 := originEff mp mi ri pv ce s0
        let v1 := originEff mp mi ri pv ce s1
        (pv ++ [!(v0 || v1)], ce ++ [false])) ([], []) := by
  cases gs <;> rfl

/-- Consumer-list helper for linearity and acyclicity of a `GateCircuit`. -/
def gateInputs : GateSpec → List Origin
  | .const1 => []
  | .unary s => [s]
  | .nor s0 s1 => [s0, s1]

def originLt (g : ℕ) : Origin → Prop
  | .mem _ => True
  | .report _ _ => True
  | .gateProbe k => k < g
  | .gateCont k => k < g

def originAlwaysPresent : Origin → Prop
  | .mem _ => False
  | .report _ _ => True
  | .gateProbe _ => True
  | .gateCont _ => False

def GateCircuit.allConsumed (C : GateCircuit) : List Origin :=
  (C.gates.flatMap gateInputs) ++
  C.memOut.map Origin.gateProbe ++
  (C.relPOut.flatMap fun t => [.gateProbe t.1, .gateProbe t.2.1, .gateProbe t.2.2]) ++
  C.relQOut.map Origin.gateProbe

def GateCircuit.WF (C : GateCircuit) : Prop :=
  C.memOut.length = C.nMem ∧
  C.relPOut.length = 2 * C.nRegs ∧
  C.relQOut.length = 2 * C.nRegs ∧
  C.allConsumed.Nodup ∧
  (∀ g (hg : g < C.gates.length), ∀ o ∈ gateInputs C.gates[g], originLt g o) ∧
  (∀ g (hg : g < C.gates.length), match C.gates[g] with
    | .nor s0 s1 => ∃ g0 g1, s0 = .gateProbe g0 ∧ s1 = .gateProbe g1
    | _ => True) ∧
  (∀ g ∈ C.memOut, g < C.gates.length) ∧
  (∀ t ∈ C.relPOut, t.1 < C.gates.length ∧ t.2.1 < C.gates.length ∧ t.2.2 < C.gates.length) ∧
  (∀ g ∈ C.relQOut, g < C.gates.length) ∧
  (∀ i < C.nMem, i < C.gates.length ∧ C.gates[i]? = some (.unary (.mem i))) ∧
  (∀ k < 2 * C.nRegs, C.nMem + k < C.gates.length ∧
    C.gates[C.nMem + k]? = some (.unary (.report (k / 2) (k % 2 == 1))))

/-! ### 6. Fast `decide +kernel` sanity check of `controllerSLP` + `lowerSLP` -/

private def testProg : FinProg :=
  ⟨1, [.inc 0 1, .halt], 0⟩

private def testSLP : SLP := controllerSLP testProg

-- Verify setup (Frame 0, all-false memory) matches `QueueController.initial` on `testProg`.
example :
    let vals := evalOps (slpInitVals testSLP.nMem testSLP.nRegs (fun _ => false) (fun _ _ => true))
      testSLP.ops
    let nextMem := testSLP.memOut.map (fun w => vals[w]?.getD false)
    let expected := (List.range (memCount testProg)).map
      (encodeState testProg (QueueController.initial testProg.entry))
    nextMem = expected := by
  decide +kernel

-- Verify active transition (`ready = true`, `R0` switches at `phase = first`) matches `QueueController.step`.
example :
    let x := QueueController.initial testProg.entry
    let rep : ℕ → Bool → Bool := fun r side => r == 0 && side == true
    let vals := evalOps (slpInitVals testSLP.nMem testSLP.nRegs (encodeState testProg x) rep)
      testSLP.ops
    let nextMem := testSLP.memOut.map (fun w => vals[w]?.getD false)
    let y := QueueController.step testProg.prog testProg.entry x rep
    let expected := (List.range (memCount testProg)).map (encodeState testProg y)
    nextMem = expected := by
  decide +kernel

end QueueCircuit
