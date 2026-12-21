import Streaming

namespace BinaryCRA

open Challenge (Expr Value Valuation evalExpr step cost Bounded Admissible)
open Counter (Op Cfg)
open Margins (Block origin guard ready value)
open Streaming

/-! ### 13-symbol macro alphabet and 4-bit binary code -/

inductive Sym where
  | op (a : Op Bool)
  | field (c : Bool)
  | slack1
  | slack2
  | sep
  | hash
  | scale
  deriving DecidableEq

def symToNat : Sym → ℕ
  | .op (.inc false) => 0
  | .op (.inc true) => 1
  | .op (.dec false) => 2
  | .op (.dec true) => 3
  | .op (.zero false) => 4
  | .op (.zero true) => 5
  | .field false => 6
  | .field true => 7
  | .slack1 => 8
  | .slack2 => 9
  | .sep => 10
  | .hash => 11
  | .scale => 12

def natToSym : ℕ → Option Sym
  | 0 => some (.op (.inc false))
  | 1 => some (.op (.inc true))
  | 2 => some (.op (.dec false))
  | 3 => some (.op (.dec true))
  | 4 => some (.op (.zero false))
  | 5 => some (.op (.zero true))
  | 6 => some (.field false)
  | 7 => some (.field true)
  | 8 => some .slack1
  | 9 => some .slack2
  | 10 => some .sep
  | 11 => some .hash
  | 12 => some .scale
  | _ => none

def encode4 (s : Sym) : List Bool :=
  let c := symToNat s
  [(c / 8) % 2 == 1, (c / 4) % 2 == 1, (c / 2) % 2 == 1, c % 2 == 1]

def bitNat (b : Bool) : ℕ := if b then 1 else 0

theorem encode4_decode (s : Sym) :
    match encode4 s with
    | [b0, b1, b2, b3] =>
      let p1 := 1 + bitNat b0
      let p2 := 2 * p1 + 1 + bitNat b1
      let p3 := 2 * p2 + 1 + bitNat b2
      p1 < 7 ∧ p2 < 7 ∧ 7 ≤ p3 ∧ p3 < 15 ∧
        natToSym (2 * (p3 - 7) + bitNat b3) = some s
    | _ => False := by
  cases s with
  | op a =>
    cases a with
    | inc i | dec i | zero i => cases i <;> dsimp only [encode4, symToNat] <;> decide
  | field c => cases c <;> dsimp only [encode4, symToNat] <;> decide
  | slack1 | slack2 | sep | hash | scale => dsimp only [encode4, symToNat]; decide

/-! ### Finite DFA over two-counter operations -/

structure OpDFA where
  size : ℕ
  hpos : 0 < size
  step : Fin size → Op Bool → Fin size
  accept : Fin size → Bool

def OpDFA.eval (D : OpDFA) (q : Fin D.size) (w : List (Op Bool)) : Fin D.size :=
  w.foldl D.step q

def OpDFA.accepts (D : OpDFA) (w : List (Op Bool)) : Prop :=
  D.accept (D.eval ⟨0, D.hpos⟩ w) = true

theorem OpDFA.eval_append (D : OpDFA) (q : Fin D.size) (u v : List (Op Bool)) :
    D.eval q (u ++ v) = D.eval (D.eval q u) v := by
  simp [OpDFA.eval]

/-! ### Macro parser states and flat indexing -/

inductive MacroState (N : ℕ) where
  | boundary (q : Fin N) (z0 z1 : Bool) (act : Active)
  | inFields (q : Fin N) (op : Op Bool) (nz0 nz1 : Bool) (act : Active)
  | waitSlack2 (q : Fin N) (op : Op Bool) (nz0 nz1 : Bool) (act : Active)
  | suffix (act : Active)
  | sink
  deriving DecidableEq

def boolToNat (b : Bool) : ℕ := if b then 0 else 1
def natToBool (n : ℕ) : Bool := n == 0

theorem natToBool_boolToNat (b : Bool) : natToBool (boolToNat b) = b := by
  cases b <;> rfl

def actToNat (a : Active) : ℕ :=
  (if a.neg then 4 else 0) + (if a.zero then 2 else 0) + (if a.pos then 1 else 0)

def natToAct (n : ℕ) : Active :=
  ⟨(n / 4) % 2 == 1, (n / 2) % 2 == 1, n % 2 == 1⟩

theorem actToNat_lt (a : Active) : actToNat a < 8 := by
  cases a with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem natToAct_actToNat (a : Active) : natToAct (actToNat a) = a := by
  cases a with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

def opToNat : Op Bool → ℕ
  | .inc false => 0
  | .inc true => 1
  | .dec false => 2
  | .dec true => 3
  | .zero false => 4
  | .zero true => 5

def natToOp : ℕ → Op Bool
  | 0 => .inc false
  | 1 => .inc true
  | 2 => .dec false
  | 3 => .dec true
  | 4 => .zero false
  | _ => .zero true

theorem opToNat_lt (a : Op Bool) : opToNat a < 6 := by
  cases a with
  | inc i | dec i | zero i => cases i <;> decide

theorem natToOp_opToNat (a : Op Bool) : natToOp (opToNat a) = a := by
  cases a with
  | inc i | dec i | zero i => cases i <;> decide

def macroSize (N : ℕ) : ℕ := 416 * N + 9

def macroToNat {N : ℕ} : MacroState N → ℕ
  | .boundary q z0 z1 act =>
      q.val * 32 + boolToNat z0 * 16 + boolToNat z1 * 8 + actToNat act
  | .inFields q op nz0 nz1 act =>
      32 * N + q.val * 192 + opToNat op * 32 +
        boolToNat nz0 * 16 + boolToNat nz1 * 8 + actToNat act
  | .waitSlack2 q op nz0 nz1 act =>
      224 * N + q.val * 192 + opToNat op * 32 +
        boolToNat nz0 * 16 + boolToNat nz1 * 8 + actToNat act
  | .suffix act =>
      416 * N + actToNat act
  | .sink =>
      416 * N + 8

theorem macroToNat_lt {N : ℕ} (m : MacroState N) : macroToNat m < macroSize N := by
  cases m with
  | boundary q z0 z1 act =>
    have hq := q.isLt
    have ha := actToNat_lt act
    have hz0 : boolToNat z0 < 2 := by cases z0 <;> decide
    have hz1 : boolToNat z1 < 2 := by cases z1 <;> decide
    dsimp only [macroToNat, macroSize]; omega
  | inFields q op nz0 nz1 act =>
    have hq := q.isLt
    have ho := opToNat_lt op
    have ha := actToNat_lt act
    have hz0 : boolToNat nz0 < 2 := by cases nz0 <;> decide
    have hz1 : boolToNat nz1 < 2 := by cases nz1 <;> decide
    dsimp only [macroToNat, macroSize]; omega
  | waitSlack2 q op nz0 nz1 act =>
    have hq := q.isLt
    have ho := opToNat_lt op
    have ha := actToNat_lt act
    have hz0 : boolToNat nz0 < 2 := by cases nz0 <;> decide
    have hz1 : boolToNat nz1 < 2 := by cases nz1 <;> decide
    dsimp only [macroToNat, macroSize]; omega
  | suffix act =>
    have ha := actToNat_lt act
    dsimp only [macroToNat, macroSize]; omega
  | sink =>
    dsimp only [macroToNat, macroSize]; omega

def natToMacro (N : ℕ) (n : ℕ) : MacroState N :=
  if h1 : n < 32 * N then
    .boundary ⟨n / 32, by omega⟩ (natToBool ((n % 32) / 16))
      (natToBool ((n % 16) / 8)) (natToAct (n % 8))
  else if h2 : n < 224 * N then
    let r := n - 32 * N
    .inFields ⟨r / 192, by omega⟩ (natToOp ((r % 192) / 32))
      (natToBool ((r % 32) / 16)) (natToBool ((r % 16) / 8)) (natToAct (r % 8))
  else if h3 : n < 416 * N then
    let r := n - 224 * N
    .waitSlack2 ⟨r / 192, by omega⟩ (natToOp ((r % 192) / 32))
      (natToBool ((r % 32) / 16)) (natToBool ((r % 16) / 8)) (natToAct (r % 8))
  else if n < 416 * N + 8 then
    .suffix (natToAct (n - 416 * N))
  else
    .sink

theorem natToMacro_macroToNat {N : ℕ} (m : MacroState N) :
    natToMacro N (macroToNat m) = m := by
  cases m with
  | boundary q z0 z1 act =>
    have hq := q.isLt
    have ha := actToNat_lt act
    have hz0 : boolToNat z0 < 2 := by cases z0 <;> decide
    have hz1 : boolToNat z1 < 2 := by cases z1 <;> decide
    dsimp only [macroToNat, natToMacro]
    set n := q.val * 32 + boolToNat z0 * 16 + boolToNat z1 * 8 + actToNat act
    have hlt : n < 32 * N := by omega
    rw [dite_eq_left_of_eq_true (eq_true hlt)]
    have hq' : n / 32 = q.val := by omega
    have hz0' : n % 32 / 16 = boolToNat z0 := by omega
    have hz1' : n % 16 / 8 = boolToNat z1 := by omega
    have ha' : n % 8 = actToNat act := by omega
    simp only [hq', hz0', hz1', ha', natToBool_boolToNat, natToAct_actToNat, Fin.eta]
  | inFields q op nz0 nz1 act =>
    have hq := q.isLt
    have ho := opToNat_lt op
    have ha := actToNat_lt act
    have hz0 : boolToNat nz0 < 2 := by cases nz0 <;> decide
    have hz1 : boolToNat nz1 < 2 := by cases nz1 <;> decide
    dsimp only [macroToNat, natToMacro]
    set r := q.val * 192 + opToNat op * 32 + boolToNat nz0 * 16 + boolToNat nz1 * 8 + actToNat act
    set n := 32 * N + q.val * 192 + opToNat op * 32 + boolToNat nz0 * 16 + boolToNat nz1 * 8 + actToNat act
    have hn : n = 32 * N + r := by omega
    have hr : r < 192 * N := by omega
    have h1 : ¬ (n < 32 * N) := by omega
    have h2 : n < 224 * N := by omega
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_left_of_eq_true (eq_true h2)]
    have hsub : n - 32 * N = r := by omega
    have hq' : r / 192 = q.val := by omega
    have ho' : r % 192 / 32 = opToNat op := by omega
    have hz0' : r % 32 / 16 = boolToNat nz0 := by omega
    have hz1' : r % 16 / 8 = boolToNat nz1 := by omega
    have ha' : r % 8 = actToNat act := by omega
    simp only [hsub, hq', ho', hz0', hz1', ha', natToOp_opToNat, natToBool_boolToNat,
      natToAct_actToNat, Fin.eta]
  | waitSlack2 q op nz0 nz1 act =>
    have hq := q.isLt
    have ho := opToNat_lt op
    have ha := actToNat_lt act
    have hz0 : boolToNat nz0 < 2 := by cases nz0 <;> decide
    have hz1 : boolToNat nz1 < 2 := by cases nz1 <;> decide
    dsimp only [macroToNat, natToMacro]
    set r := q.val * 192 + opToNat op * 32 + boolToNat nz0 * 16 + boolToNat nz1 * 8 + actToNat act
    set n := 224 * N + q.val * 192 + opToNat op * 32 + boolToNat nz0 * 16 + boolToNat nz1 * 8 + actToNat act
    have hn : n = 224 * N + r := by omega
    have hr : r < 192 * N := by omega
    have h1 : ¬ (n < 32 * N) := by omega
    have h2 : ¬ (n < 224 * N) := by omega
    have h3 : n < 416 * N := by omega
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
      dite_eq_left_of_eq_true (eq_true h3)]
    have hsub : n - 224 * N = r := by omega
    have hq' : r / 192 = q.val := by omega
    have ho' : r % 192 / 32 = opToNat op := by omega
    have hz0' : r % 32 / 16 = boolToNat nz0 := by omega
    have hz1' : r % 16 / 8 = boolToNat nz1 := by omega
    have ha' : r % 8 = actToNat act := by omega
    simp only [hsub, hq', ho', hz0', hz1', ha', natToOp_opToNat, natToBool_boolToNat,
      natToAct_actToNat, Fin.eta]
  | suffix act =>
    have ha := actToNat_lt act
    dsimp only [macroToNat, natToMacro]
    have h1 : ¬ (416 * N + actToNat act < 32 * N) := by omega
    have h2 : ¬ (416 * N + actToNat act < 224 * N) := by omega
    have h3 : ¬ (416 * N + actToNat act < 416 * N) := by omega
    have h4 : 416 * N + actToNat act < 416 * N + 8 := by omega
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
      dite_eq_right_of_eq_false (eq_false h3), ite_eq_left_iff.mpr (fun h => absurd h4 h)]
    have hsub : 416 * N + actToNat act - 416 * N = actToNat act := by omega
    rw [hsub, natToAct_actToNat]
  | sink =>
    dsimp only [macroToNat, natToMacro]
    have h1 : ¬ (416 * N + 8 < 32 * N) := by omega
    have h2 : ¬ (416 * N + 8 < 224 * N) := by omega
    have h3 : ¬ (416 * N + 8 < 416 * N) := by omega
    have h4 : ¬ (416 * N + 8 < 416 * N + 8) := by omega
    rw [dite_eq_right_of_eq_false (eq_false h1), dite_eq_right_of_eq_false (eq_false h2),
      dite_eq_right_of_eq_false (eq_false h3), ite_eq_right_iff.mpr (fun h => absurd h h4)]

/-! ### Macro transition and output -/

def guardBool (a : Op Bool) (z0 z1 : Bool) : Bool :=
  match a with
  | .zero false => z0
  | .zero true => z1
  | _ => true

def macroStep (D : OpDFA) : MacroState D.size → Sym → MacroState D.size × Update
  | .boundary q z0 z1 act, .op a =>
      if guardBool a z0 z1 then
        (.inFields (D.step q a) a true true act, updId)
      else
        (.sink, updSink)
  | .boundary q _ _ act, .hash =>
      if D.accept q then
        (.suffix act, updId)
      else
        (.sink, updSink)
  | .inFields q op _ nz1 act, .field false =>
      (.inFields q op false nz1 act, updField false)
  | .inFields q op nz0 _ act, .field true =>
      (.inFields q op nz0 false act, updField true)
  | .inFields q op nz0 nz1 act, .slack1 =>
      (.waitSlack2 q op nz0 nz1 act, updSlack1)
  | .inFields q op nz0 nz1 act, .sep =>
      (.boundary q nz0 nz1 (act.step op), updSep op act)
  | .waitSlack2 q op nz0 nz1 act, .slack2 =>
      (.inFields q op nz0 nz1 act, updSlack2)
  | .suffix act, .scale =>
      (.suffix act, updScale act)
  | _, _ =>
      (.sink, updSink)

def macroOut {N : ℕ} : MacroState N → Expr 12
  | .suffix act => outAccept act
  | _ => outNonAccept

theorem updateOK_macroStep (D : OpDFA) (m : MacroState D.size) (s : Sym) :
    updateOK (macroStep D m s).2 = true := by
  cases m with
  | boundary q z0 z1 act =>
    cases s with
    | op a =>
      dsimp only [macroStep]
      split <;> [exact updateOK_updId; exact updateOK_updSink]
    | hash =>
      dsimp only [macroStep]
      split <;> [exact updateOK_updId; exact updateOK_updSink]
    | _ => exact updateOK_updSink
  | inFields q op nz0 nz1 act =>
    cases s with
    | field c => cases c <;> exact updateOK_updField _
    | slack1 => exact updateOK_updSlack1
    | sep => exact updateOK_updSep op act
    | _ => exact updateOK_updSink
  | waitSlack2 q op nz0 nz1 act =>
    cases s with
    | slack2 => exact updateOK_updSlack2
    | _ => exact updateOK_updSink
  | suffix act =>
    cases s with
    | scale => exact updateOK_updScale act
    | _ => exact updateOK_updSink
  | sink =>
    exact updateOK_updSink

theorem qNegNonpos_macroStep (D : OpDFA) (m : MacroState D.size) (s : Sym)
    {v : Valuation 12} (h : QNegNonpos v) :
    QNegNonpos (applyUpdate (macroStep D m s).2 v) := by
  cases m with
  | boundary q z0 z1 act =>
    cases s with
    | op a =>
      dsimp only [macroStep]
      split <;> [exact qNegNonpos_updId h; exact qNegNonpos_updSink v]
    | hash =>
      dsimp only [macroStep]
      split <;> [exact qNegNonpos_updId h; exact qNegNonpos_updSink v]
    | _ => exact qNegNonpos_updSink v
  | inFields q op nz0 nz1 act =>
    cases s with
    | field c => cases c <;> exact qNegNonpos_updField _ h
    | slack1 => exact qNegNonpos_updSlack1 h
    | sep => exact qNegNonpos_updSep op act v
    | _ => exact qNegNonpos_updSink v
  | waitSlack2 q op nz0 nz1 act =>
    cases s with
    | slack2 => exact qNegNonpos_updSlack2 h
    | _ => exact qNegNonpos_updSink v
  | suffix act =>
    cases s with
    | scale => exact qNegNonpos_updScale act h
    | _ => exact qNegNonpos_updSink v
  | sink =>
    exact qNegNonpos_updSink v

theorem unitOutput_macroOut {N : ℕ} (m : MacroState N) :
    Challenge.unitOutput (macroOut m) = true := by
  cases m with
  | suffix act => exact unitOutput_outAccept act
  | _ => exact unitOutput_outNonAccept

/-! ### 4-bit binary CRA compilation -/

def binSize (N : ℕ) : ℕ := 15 * macroSize N

def binIdx {N : ℕ} (m : MacroState N) (p : Fin 15) : ℕ :=
  15 * macroToNat m + p.val

theorem binIdx_lt {N : ℕ} (m : MacroState N) (p : Fin 15) :
    binIdx m p < binSize N := by
  have hm := macroToNat_lt m
  have hp := p.isLt
  unfold binIdx binSize; omega

def binEdge (D : OpDFA) (m : MacroState D.size) (p : ℕ) (b : Bool) : Challenge.Edge 12 :=
  if p < 7 then
    (15 * macroToNat m + (2 * p + 1 + bitNat b), updId)
  else
    let code := 2 * (p - 7) + bitNat b
    match natToSym code with
    | some sym =>
        let res := macroStep D m sym
        (15 * macroToNat res.1, res.2)
    | none =>
        (15 * macroToNat (MacroState.sink : MacroState D.size), updSink)

def binOut {N : ℕ} (m : MacroState N) (p : ℕ) : Expr 12 :=
  if p == 0 then macroOut m else outNonAccept

def rowOf (D : OpDFA) (idx : ℕ) : Challenge.Row 12 :=
  let m := natToMacro D.size (idx / 15)
  let p := idx % 15
  (binEdge D m p false, binEdge D m p true, binOut m p)

def compileDFA (D : OpDFA) : Challenge.Code 12 :=
  (List.range (binSize D.size)).map (rowOf D)

theorem compileDFA_length (D : OpDFA) :
    (compileDFA D).length = binSize D.size := by
  simp [compileDFA]

theorem binEdge_ok (D : OpDFA) (m : MacroState D.size) (p : ℕ) (hp : p < 15) (b : Bool) :
    Challenge.edgeOK (binSize D.size) (binEdge D m p b) = true := by
  dsimp only [binEdge]
  split
  · rename_i hlt
    rw [edgeOK_iff, Bool.and_eq_true, decide_eq_true_eq]
    have hm := macroToNat_lt m
    have hb : bitNat b < 2 := by cases b <;> decide
    exact ⟨by dsimp only [binSize]; omega, updateOK_updId⟩
  · cases hsym : natToSym (2 * (p - 7) + bitNat b) with
    | none =>
      rw [edgeOK_iff, Bool.and_eq_true, decide_eq_true_eq]
      have hm := macroToNat_lt (MacroState.sink : MacroState D.size)
      exact ⟨by dsimp only [binSize]; omega, updateOK_updSink⟩
    | some sym =>
      rw [edgeOK_iff, Bool.and_eq_true, decide_eq_true_eq]
      have hm := macroToNat_lt (macroStep D m sym).1
      exact ⟨by dsimp only [binSize]; omega, updateOK_macroStep D m sym⟩

theorem admissible_compileDFA (D : OpDFA) : Admissible (compileDFA D) := by
  unfold Admissible
  rw [compileDFA_length]
  have hne : (!(compileDFA D).isEmpty) = true := by
    simp [compileDFA, binSize, macroSize]
  rw [hne, Bool.true_and, List.all_eq_true]
  intro row hrow
  obtain ⟨idx, hidx, rfl⟩ := List.mem_map.mp hrow
  have hp : idx % 15 < 15 := Nat.mod_lt _ (by decide)
  simp only [rowOf, Bool.and_eq_true]
  refine ⟨⟨binEdge_ok D _ _ hp false, binEdge_ok D _ _ hp true⟩, ?_⟩
  unfold binOut
  split
  · exact unitOutput_macroOut _
  · exact unitOutput_outNonAccept

theorem getElem?_compileDFA (D : OpDFA) (m : MacroState D.size) (p : Fin 15) :
    (compileDFA D)[binIdx m p]? =
      some (binEdge D m p.val false, binEdge D m p.val true, binOut m p.val) := by
  have hlt := binIdx_lt m p
  have hdiv : binIdx m p / 15 = macroToNat m := by
    have hp := p.isLt
    unfold binIdx; omega
  have hmod : binIdx m p % 15 = p.val := by
    have hp := p.isLt
    unfold binIdx; omega
  simp [compileDFA, hlt, rowOf, hdiv, hmod, natToMacro_macroToNat]

theorem step_compileDFA (D : OpDFA) (m : MacroState D.size) (p : Fin 15)
    (v : Valuation 12) (b : Bool) :
    step (compileDFA D) (binIdx m p, v) b =
      let e := binEdge D m p.val b
      (e.1, applyUpdate e.2 v) := by
  unfold step
  rw [getElem?_compileDFA]
  cases b <;> rfl

theorem applyUpdate_updId (v : Valuation 12) : applyUpdate updId v = v := by
  funext i
  simp [updId, applyUpdate_updDiag]

theorem step_encode4 (D : OpDFA) (m : MacroState D.size) (v : Valuation 12) (s : Sym) :
    (encode4 s).foldl (step (compileDFA D)) (binIdx m 0, v) =
      let res := macroStep D m s
      (binIdx res.1 0, applyUpdate res.2 v) := by
  have hdec := encode4_decode s
  cases he : encode4 s with
  | nil => simp [he] at hdec
  | cons b0 r1 =>
    cases r1 with
    | nil => simp [he] at hdec
    | cons b1 r2 =>
      cases r2 with
      | nil => simp [he] at hdec
      | cons b2 r3 =>
        cases r3 with
        | nil => simp [he] at hdec
        | cons b3 r4 =>
          cases r4 with
          | cons _ _ => simp [he] at hdec
          | nil =>
            simp only [he] at hdec
            obtain ⟨hp1, hp2, hp3lo, hp3hi, hsym⟩ := hdec
            let p1 : Fin 15 := ⟨1 + bitNat b0, by omega⟩
            let p2 : Fin 15 := ⟨2 * (1 + bitNat b0) + 1 + bitNat b1, by omega⟩
            let p3 : Fin 15 := ⟨2 * (2 * (1 + bitNat b0) + 1 + bitNat b1) + 1 + bitNat b2, hp3hi⟩
            simp only [List.foldl_cons, List.foldl_nil]
            have h0 : step (compileDFA D) (binIdx m 0, v) b0 = (binIdx m p1, v) := by
              rw [step_compileDFA]
              simp [binEdge, binIdx, p1, applyUpdate_updId]
            have h1 : step (compileDFA D) (binIdx m p1, v) b1 = (binIdx m p2, v) := by
              rw [step_compileDFA]
              simp [binEdge, binIdx, p1, p2, hp1, applyUpdate_updId]
            have h2 : step (compileDFA D) (binIdx m p2, v) b2 = (binIdx m p3, v) := by
              rw [step_compileDFA]
              simp [binEdge, binIdx, p2, p3, hp2, applyUpdate_updId]
            have h3 : step (compileDFA D) (binIdx m p3, v) b3 =
                (binIdx (macroStep D m s).1 0, applyUpdate (macroStep D m s).2 v) := by
              rw [step_compileDFA]
              have hnot : ¬ (p3.val < 7) := by dsimp only [p3]; omega
              simp [binEdge, hnot, p3, hsym, binIdx]
            rw [h0, h1, h2, h3]

/-! ### Soundness: reachable invariant on all binary words -/

theorem ready_append_singleton (bs : List Block) (b : Block) :
    ready origin (bs ++ [b]) ↔ ready origin bs ∧ Margins.guard b.op (lastX bs) := by
  suffices h : ∀ x : Cfg Bool,
      ready x (bs ++ [b]) ↔ ready x bs ∧ Margins.guard b.op (match bs with | [] => x | _ => lastX bs) by
    cases bs with
    | nil => exact h origin
    | cons _ _ => exact h origin
  induction bs with
  | nil => intro x; simp [ready]
  | cons a rest ih =>
    intro x
    cases rest with
    | nil => simp [ready, lastX]
    | cons c cs =>
      have h := ih a.fields
      simpa [ready, lastX, and_assoc] using Iff.and Iff.rfl h

def ReachInv (D : OpDFA) : MacroState D.size → Valuation 12 → Prop
  | .boundary q z0 z1 act, v =>
      ∃ bs : List Block,
        D.eval ⟨0, D.hpos⟩ (bs.map Block.op) = q ∧
        ready origin bs ∧
        z0 = decide (lastX bs false = 0) ∧
        z1 = decide (lastX bs true = 0) ∧
        BoundaryInv bs act v
  | .inFields q op nz0 nz1 act, v =>
      ∃ bs y s_h,
        D.eval ⟨0, D.hpos⟩ (bs.map Block.op ++ [op]) = q ∧
        ready origin bs ∧
        guard op (lastX bs) ∧
        nz0 = decide (y false = 0) ∧
        nz1 = decide (y true = 0) ∧
        BlockInv bs act op y s_h v
  | .waitSlack2 q op nz0 nz1 act, v =>
      ∃ bs y s_h vPrev,
        D.eval ⟨0, D.hpos⟩ (bs.map Block.op ++ [op]) = q ∧
        ready origin bs ∧
        guard op (lastX bs) ∧
        nz0 = decide (y false = 0) ∧
        nz1 = decide (y true = 0) ∧
        BlockInv bs act op y s_h vPrev ∧
        v = applyUpdate updSlack1 vPrev
  | .suffix act, v =>
      ∃ bs U,
        D.accepts (bs.map Block.op) ∧
        ready origin bs ∧
        SuffixInv bs act U v
  | .sink, _ => True

private theorem guard_of_guardBool (a : Op Bool) (x : Cfg Bool)
    (h : guardBool a (decide (x false = 0)) (decide (x true = 0)) = true) :
    Margins.guard a x := by
  cases a with
  | inc _ => trivial
  | dec _ => trivial
  | zero i =>
    cases i <;> simpa [guardBool, Margins.guard] using h

theorem reachInv_macroStep (D : OpDFA) (m : MacroState D.size) (s : Sym)
    (v : Valuation 12) (h : ReachInv D m v) :
    ReachInv D (macroStep D m s).1 (applyUpdate (macroStep D m s).2 v) := by
  cases m with
  | boundary q z0 z1 act =>
    obtain ⟨bs, hq, hready, hz0, hz1, hinv⟩ := h
    cases s with
    | op a =>
      dsimp only [macroStep]
      split
      · rename_i hg
        subst hz0 hz1
        refine ⟨bs, origin, 0, ?_, hready, guard_of_guardBool a (lastX bs) hg,
          by simp [origin], by simp [origin], boundaryInv_enterBlock a hinv⟩
        rw [OpDFA.eval_append, hq]
        rfl
      · trivial
    | hash =>
      dsimp only [macroStep]
      split
      · rename_i hacc
        refine ⟨bs, 0, ?_, hready, boundaryInv_enterSuffix hinv⟩
        simpa [OpDFA.accepts, hq] using hacc
      · trivial
    | _ => trivial
  | inFields q op nz0 nz1 act =>
    obtain ⟨bs, y, s_h, hq, hready, hguard, hz0, hz1, hinv⟩ := h
    cases s with
    | field c =>
      cases c with
      | false =>
        refine ⟨bs, Function.update y false (y false + 1), s_h, hq, hready, hguard,
          ?_, ?_, blockInv_field false hinv⟩
        · simp [Function.update]
        · simpa [Function.update] using hz1
      | true =>
        refine ⟨bs, Function.update y true (y true + 1), s_h, hq, hready, hguard,
          ?_, ?_, blockInv_field true hinv⟩
        · simpa [Function.update] using hz0
        · simp [Function.update]
    | slack1 =>
      exact ⟨bs, y, s_h, v, hq, hready, hguard, hz0, hz1, hinv, rfl⟩
    | sep =>
      refine ⟨bs ++ [⟨op, y, s_h⟩], ?_, ?_, ?_, ?_, blockInv_sep hinv⟩
      · simpa [List.map_append] using hq
      · exact (ready_append_singleton bs ⟨op, y, s_h⟩).mpr ⟨hready, hguard⟩
      · simpa [lastX_append_singleton] using hz0
      · simpa [lastX_append_singleton] using hz1
    | _ => trivial
  | waitSlack2 q op nz0 nz1 act =>
    obtain ⟨bs, y, s_h, vPrev, hq, hready, hguard, hz0, hz1, hinv, rfl⟩ := h
    cases s with
    | slack2 =>
      exact ⟨bs, y, s_h + 1, hq, hready, hguard, hz0, hz1, blockInv_slackPair hinv⟩
    | _ => trivial
  | suffix act =>
    obtain ⟨bs, U, hacc, hready, hinv⟩ := h
    cases s with
    | scale =>
      exact ⟨bs, U + 1, hacc, hready, suffixInv_scale hinv⟩
    | _ => trivial
  | sink =>
    trivial

theorem reach_all_words (D : OpDFA) (w : List Bool) :
    ∃ (m : MacroState D.size) (p : Fin 15) (v : Valuation 12),
      w.foldl (step (compileDFA D)) (0, fun _ => 0) = (binIdx m p, v) ∧
      QNegNonpos v ∧ ReachInv D m v := by
  suffices ∀ (w : List Bool) (m : MacroState D.size) (p : Fin 15) (v : Valuation 12),
      QNegNonpos v → ReachInv D m v →
      ∃ (m' : MacroState D.size) (p' : Fin 15) (v' : Valuation 12),
        w.foldl (step (compileDFA D)) (binIdx m p, v) = (binIdx m' p', v') ∧
        QNegNonpos v' ∧ ReachInv D m' v' by
    have hinit : binIdx (MacroState.boundary ⟨0, D.hpos⟩ true true Active.empty) 0 = 0 := by
      simp [binIdx, macroToNat, boolToNat, actToNat, Active.empty]
    have hreach : ReachInv D (MacroState.boundary ⟨0, D.hpos⟩ true true Active.empty) (fun _ => 0) :=
      ⟨[], rfl, trivial, by simp [lastX, origin], by simp [lastX, origin], boundaryInv_init⟩
    simpa [hinit] using this w (.boundary ⟨0, D.hpos⟩ true true Active.empty) 0 (fun _ => 0)
      qNegNonpos_init hreach
  intro w
  induction w with
  | nil =>
    intro m p v hq hr
    exact ⟨m, p, v, rfl, hq, hr⟩
  | cons b w ih =>
    intro m p v hq hr
    rw [List.foldl_cons, step_compileDFA]
    dsimp only [binEdge]
    split
    · rename_i hlt
      have hb : bitNat b < 2 := by cases b <;> decide
      let p1 : Fin 15 := ⟨2 * p.val + 1 + bitNat b, by omega⟩
      have hidx : 15 * macroToNat m + (2 * p.val + 1 + bitNat b) = binIdx m p1 := rfl
      dsimp only
      rw [hidx, applyUpdate_updId]
      exact ih m p1 v hq hr
    · cases hsym : natToSym (2 * (p.val - 7) + bitNat b) with
      | none =>
        have hidx : 15 * macroToNat (MacroState.sink : MacroState D.size) =
            binIdx (MacroState.sink : MacroState D.size) 0 := by simp [binIdx]
        dsimp only
        rw [hidx]
        exact ih .sink 0 (applyUpdate updSink v) (qNegNonpos_updSink v) trivial
      | some sym =>
        have hidx : 15 * macroToNat (macroStep D m sym).1 =
            binIdx (macroStep D m sym).1 0 := by simp [binIdx]
        dsimp only
        rw [hidx]
        exact ih (macroStep D m sym).1 0 (applyUpdate (macroStep D m sym).2 v)
          (qNegNonpos_macroStep D m sym hq) (reachInv_macroStep D m sym v hr)

theorem cost_pos_implies_run (D : OpDFA) (w : List Bool)
    (hpos : (0 : Value) < cost (compileDFA D) w) :
    ∃ bs U, D.accepts (bs.map Block.op) ∧ ready origin bs ∧
      cost (compileDFA D) w = (value (U : ℤ) bs : Value) ∧ 0 < value (U : ℤ) bs := by
  obtain ⟨m, p, v, hfold, hq, hr⟩ := reach_all_words D w
  have hcost : cost (compileDFA D) w = evalExpr v (binOut m p.val) := by
    unfold cost
    rw [hfold]
    dsimp only
    rw [getElem?_compileDFA]
    rfl
  rw [hcost] at hpos ⊢
  by_cases hp : p.val = 0
  · cases m with
    | suffix act =>
      obtain ⟨bs, U, hacc, hready, hinv⟩ := hr
      have heval : evalExpr v (binOut (MacroState.suffix act : MacroState D.size) p.val) =
          (value (U : ℤ) bs : Value) := by
        simpa [binOut, hp, macroOut] using suffixInv_output hinv
      rw [heval] at hpos ⊢
      exact ⟨bs, U, hacc, hready, rfl, WithTop.coe_lt_coe.mp hpos⟩
    | boundary _ _ _ _ | inFields _ _ _ _ _ | waitSlack2 _ _ _ _ _ | sink =>
      simp only [binOut, hp, beq_self_eq_true, ↓reduceIte, macroOut] at hpos
      exact absurd (lt_of_lt_of_le hpos (eval_outNonAccept_nonpos hq)) (lt_irrefl _)
  · have hle : evalExpr v (binOut m p.val) ≤ (0 : Value) := by
      have hp' : (p.val == 0) = false := beq_false_of_ne hp
      simpa [binOut, hp'] using eval_outNonAccept_nonpos hq
    exact absurd (lt_of_lt_of_le hpos hle) (lt_irrefl _)

/-! ### Completeness: encoding a valid trace attains its exact margin -/

def encodeBlock (b : Block) : List Sym :=
  [Sym.op b.op] ++
  List.replicate (b.fields false) (Sym.field false) ++
  List.replicate (b.fields true) (Sym.field true) ++
  (List.replicate b.slack [Sym.slack1, Sym.slack2]).flatten ++
  [Sym.sep]

def encodeSyms (bs : List Block) (U : ℕ) : List Sym :=
  bs.flatMap encodeBlock ++ [Sym.hash] ++ List.replicate U Sym.scale

def encodeTrace (bs : List Block) (U : ℕ) : List Bool :=
  (encodeSyms bs U).flatMap encode4

private theorem foldl_flatMap_encode4 (D : OpDFA) (syms : List Sym)
    (m : MacroState D.size) (v : Valuation 12) :
    (syms.flatMap encode4).foldl (step (compileDFA D)) (binIdx m 0, v) =
      let res := syms.foldl (fun p s =>
        let r := macroStep D p.1 s
        (r.1, applyUpdate r.2 p.2)) (m, v)
      (binIdx res.1 0, res.2) := by
  induction syms generalizing m v with
  | nil => rfl
  | cons s syms ih =>
    simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons]
    rw [step_encode4]
    exact ih (macroStep D m s).1 (applyUpdate (macroStep D m s).2 v)

private def macroRun (D : OpDFA) (syms : List Sym) (m : MacroState D.size) (v : Valuation 12) :
    MacroState D.size × Valuation 12 :=
  syms.foldl (fun p s => let r := macroStep D p.1 s; (r.1, applyUpdate r.2 p.2)) (m, v)

private theorem macroRun_append (D : OpDFA) (u v : List Sym)
    (m : MacroState D.size) (val : Valuation 12) :
    macroRun D (u ++ v) m val =
      let r := macroRun D u m val
      macroRun D v r.1 r.2 := by
  simp [macroRun]

private theorem macroRun_field_false (D : OpDFA) (n : ℕ)
    (bs : List Block) (act : Active) (q : Fin D.size) (op : Op Bool) (y : Cfg Bool)
    (nz0 nz1 : Bool) (s_h : ℕ) (v : Valuation 12)
    (hz0 : nz0 = decide (y false = 0)) (hinv : BlockInv bs act op y s_h v) :
    ∃ v',
      macroRun D (List.replicate n (Sym.field false)) (.inFields q op nz0 nz1 act) v =
        (.inFields q op (decide (y false + n = 0)) nz1 act, v') ∧
      BlockInv bs act op (Function.update y false (y false + n)) s_h v' := by
  induction n generalizing y nz0 v with
  | zero =>
    refine ⟨v, ?_, ?_⟩
    · simp [macroRun, hz0]
    · have : Function.update y false (y false + 0) = y := by
        funext i; cases i <;> simp [Function.update]
      simpa [this] using hinv
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [macroRun, List.foldl_cons, macroStep]
    have hinv1 := blockInv_field false hinv
    have hz1 : false = decide (Function.update y false (y false + 1) false = 0) := by
      simp [Function.update]
    obtain ⟨v', hrun, hinv'⟩ := ih (Function.update y false (y false + 1)) false _ hz1 hinv1
    have hupd : Function.update (Function.update y false (y false + 1)) false
        (Function.update y false (y false + 1) false + n) =
        Function.update y false (y false + (n + 1)) := by
      funext i; cases i <;> (simp [Function.update]; try omega)
    have hdec : decide (Function.update y false (y false + 1) false + n = 0) =
        decide (y false + (n + 1) = 0) := by
      simp [Function.update, add_assoc]
    rw [hupd] at hinv'
    rw [hdec] at hrun
    exact ⟨v', hrun, hinv'⟩

private theorem macroRun_field_true (D : OpDFA) (n : ℕ)
    (bs : List Block) (act : Active) (q : Fin D.size) (op : Op Bool) (y : Cfg Bool)
    (nz0 nz1 : Bool) (s_h : ℕ) (v : Valuation 12)
    (hz1 : nz1 = decide (y true = 0)) (hinv : BlockInv bs act op y s_h v) :
    ∃ v',
      macroRun D (List.replicate n (Sym.field true)) (.inFields q op nz0 nz1 act) v =
        (.inFields q op nz0 (decide (y true + n = 0)) act, v') ∧
      BlockInv bs act op (Function.update y true (y true + n)) s_h v' := by
  induction n generalizing y nz1 v with
  | zero =>
    refine ⟨v, ?_, ?_⟩
    · simp [macroRun, hz1]
    · have : Function.update y true (y true + 0) = y := by
        funext i; cases i <;> simp [Function.update]
      simpa [this] using hinv
  | succ n ih =>
    rw [List.replicate_succ]
    simp only [macroRun, List.foldl_cons, macroStep]
    have hinv1 := blockInv_field true hinv
    have hz1' : false = decide (Function.update y true (y true + 1) true = 0) := by
      simp [Function.update]
    obtain ⟨v', hrun, hinv'⟩ := ih (Function.update y true (y true + 1)) false _ hz1' hinv1
    have hupd : Function.update (Function.update y true (y true + 1)) true
        (Function.update y true (y true + 1) true + n) =
        Function.update y true (y true + (n + 1)) := by
      funext i; cases i <;> (simp [Function.update]; try omega)
    have hdec : decide (Function.update y true (y true + 1) true + n = 0) =
        decide (y true + (n + 1) = 0) := by
      simp [Function.update, add_assoc]
    rw [hupd] at hinv'
    rw [hdec] at hrun
    exact ⟨v', hrun, hinv'⟩

private theorem macroRun_slacks (D : OpDFA) (n : ℕ)
    (bs : List Block) (act : Active) (q : Fin D.size) (op : Op Bool) (y : Cfg Bool)
    (nz0 nz1 : Bool) (s_h : ℕ) (v : Valuation 12)
    (hinv : BlockInv bs act op y s_h v) :
    ∃ v',
      macroRun D (List.replicate n [Sym.slack1, Sym.slack2]).flatten (.inFields q op nz0 nz1 act) v =
        (.inFields q op nz0 nz1 act, v') ∧
      BlockInv bs act op y (s_h + n) v' := by
  induction n generalizing s_h v with
  | zero => exact ⟨v, rfl, by simpa using hinv⟩
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    simp only [macroRun, List.foldl_append, List.foldl_cons, List.foldl_nil, macroStep]
    obtain ⟨v', hrun, hinv'⟩ := ih (s_h + 1) _ (blockInv_slackPair hinv)
    refine ⟨v', hrun, ?_⟩
    simpa [add_assoc, add_comm, add_left_comm] using hinv'

private theorem macroRun_scale (D : OpDFA) (U : ℕ)
    (bs : List Block) (act : Active) (u0 : ℕ) (v : Valuation 12)
    (hinv : SuffixInv bs act u0 v) :
    ∃ v',
      macroRun D (List.replicate U Sym.scale) (.suffix act) v = (.suffix act, v') ∧
      SuffixInv bs act (u0 + U) v' := by
  induction U generalizing u0 v with
  | zero => exact ⟨v, rfl, by simpa using hinv⟩
  | succ U ih =>
    rw [List.replicate_succ]
    simp only [macroRun, List.foldl_cons, macroStep]
    obtain ⟨v', hrun, hinv'⟩ := ih (u0 + 1) _ (suffixInv_scale hinv)
    refine ⟨v', hrun, ?_⟩
    simpa [add_assoc, add_comm, add_left_comm] using hinv'

private theorem macroRun_block (D : OpDFA) (bs : List Block) (b : Block)
    (q : Fin D.size) (act : Active) (v : Valuation 12)
    (hg : guard b.op (lastX bs)) (hinv : BoundaryInv bs act v) :
    ∃ v',
      macroRun D (encodeBlock b)
        (.boundary q (decide (lastX bs false = 0)) (decide (lastX bs true = 0)) act) v =
        (.boundary (D.step q b.op) (decide (b.fields false = 0)) (decide (b.fields true = 0))
          (act.step b.op), v') ∧
      BoundaryInv (bs ++ [b]) (act.step b.op) v' := by
  have hgb : guardBool b.op (decide (lastX bs false = 0)) (decide (lastX bs true = 0)) = true := by
    cases hb : b.op with
    | inc _ => rfl
    | dec _ => rfl
    | zero i =>
      rw [hb] at hg
      cases i <;> simpa [guardBool, Margins.guard] using hg
  unfold encodeBlock
  rw [macroRun_append, macroRun_append, macroRun_append, macroRun_append]
  have hstep1 : macroRun D [Sym.op b.op]
      (.boundary q (decide (lastX bs false = 0)) (decide (lastX bs true = 0)) act) v =
      (.inFields (D.step q b.op) b.op true true act, applyUpdate updId v) := by
    simp [macroRun, macroStep, hgb]
  rw [hstep1]
  have hb0 := boundaryInv_enterBlock b.op hinv
  obtain ⟨v1, h1, hinv1⟩ := macroRun_field_false D (b.fields false) bs act (D.step q b.op) b.op
    origin true true 0 _ (by simp [origin]) hb0
  rw [h1]
  have hz1 : true = decide (Function.update origin false (origin false + b.fields false) true = 0) := by
    simp [origin, Function.update]
  obtain ⟨v2, h2, hinv2⟩ := macroRun_field_true D (b.fields true) bs act (D.step q b.op) b.op
    (Function.update origin false (origin false + b.fields false)) _ true 0 v1 hz1 hinv1
  rw [h2]
  have hcfg : Function.update (Function.update origin false (origin false + b.fields false))
      true (Function.update origin false (origin false + b.fields false) true + b.fields true) =
      b.fields := by
    funext i; cases i <;> simp [origin, Function.update]
  rw [hcfg] at hinv2
  obtain ⟨v3, h3, hinv3⟩ := macroRun_slacks D b.slack bs act (D.step q b.op) b.op b.fields
    _ _ 0 v2 hinv2
  rw [h3]
  have hdec0 : decide (origin false + b.fields false = 0) = decide (b.fields false = 0) := by
    simp [origin]
  have hdec1 : decide (Function.update origin false (origin false + b.fields false) true +
      b.fields true = 0) = decide (b.fields true = 0) := by
    simp [origin, Function.update]
  have hinv3' : BlockInv bs act b.op b.fields b.slack v3 := by simpa using hinv3
  have hsep := blockInv_sep hinv3'
  refine ⟨applyUpdate (updSep b.op act) v3, ?_, ?_⟩
  · simp [macroRun, macroStep, origin]
  · exact hsep

private theorem macroRun_blocks (D : OpDFA) (bs : List Block) :
    ∀ (pre : List Block) (q : Fin D.size) (act : Active) (v : Valuation 12),
      ready (lastX pre) bs → BoundaryInv pre act v →
      ∃ act' v',
        macroRun D (bs.flatMap encodeBlock)
          (.boundary q (decide (lastX pre false = 0)) (decide (lastX pre true = 0)) act) v =
          (.boundary (D.eval q (bs.map Block.op))
            (decide (lastX (pre ++ bs) false = 0))
            (decide (lastX (pre ++ bs) true = 0)) act', v') ∧
        BoundaryInv (pre ++ bs) act' v' := by
  induction bs with
  | nil =>
    intro pre q act v _ hinv
    exact ⟨act, v, by simp [macroRun, OpDFA.eval], by simpa using hinv⟩
  | cons b bs ih =>
    intro pre q act v hready hinv
    obtain ⟨hg, hready'⟩ := hready
    obtain ⟨v1, h1, hinv1⟩ := macroRun_block D pre b q act v hg hinv
    have hlast : lastX (pre ++ [b]) = b.fields := lastX_append_singleton pre b
    rw [List.flatMap_cons, macroRun_append, h1]
    have hready1 : ready (lastX (pre ++ [b])) bs := by simpa [hlast] using hready'
    have h1' : (MacroState.boundary (D.step q b.op)
        (decide (b.fields false = 0)) (decide (b.fields true = 0)) (act.step b.op)) =
        (.boundary (D.step q b.op)
          (decide (lastX (pre ++ [b]) false = 0))
          (decide (lastX (pre ++ [b]) true = 0)) (act.step b.op)) := by
      simp [hlast]
    rw [h1']
    obtain ⟨act', v', h2, hinv'⟩ := ih (pre ++ [b]) (D.step q b.op) (act.step b.op) v1 hready1 hinv1
    refine ⟨act', v', ?_, ?_⟩
    · simpa [OpDFA.eval, List.append_assoc] using h2
    · simpa [List.append_assoc] using hinv'

theorem cost_encodeTrace (D : OpDFA) (bs : List Block) (U : ℕ)
    (hacc : D.accepts (bs.map Block.op)) (hready : ready origin bs) :
    cost (compileDFA D) (encodeTrace bs U) = (value (U : ℤ) bs : Value) := by
  have hinit : (0 : ℕ) = binIdx (MacroState.boundary ⟨0, D.hpos⟩ true true Active.empty) 0 := by
    simp [binIdx, macroToNat, boolToNat, actToNat, Active.empty]
  unfold cost encodeTrace
  rw [hinit, foldl_flatMap_encode4]
  change (compileDFA D)[binIdx (macroRun D (encodeSyms bs U)
      (.boundary ⟨0, D.hpos⟩ true true Active.empty) (fun _ => 0)).1 0]?.elim ⊤
    (fun row => evalExpr (macroRun D (encodeSyms bs U)
      (.boundary ⟨0, D.hpos⟩ true true Active.empty) (fun _ => 0)).2 row.2.2) =
    (value (U : ℤ) bs : Value)
  have htrue : (MacroState.boundary ⟨0, D.hpos⟩ true true Active.empty) =
      (.boundary ⟨0, D.hpos⟩ (decide (lastX [] false = 0)) (decide (lastX [] true = 0))
        Active.empty) := by
    simp [lastX, origin]
  obtain ⟨act', v1, h1, hinv1⟩ :=
    macroRun_blocks D bs [] ⟨0, D.hpos⟩ Active.empty (fun _ => 0) hready boundaryInv_init
  simp only [List.nil_append] at h1 hinv1
  have hhash : macroRun D [Sym.hash]
      (.boundary (D.eval ⟨0, D.hpos⟩ (bs.map Block.op))
        (decide (lastX bs false = 0)) (decide (lastX bs true = 0)) act') v1 =
      (.suffix act', applyUpdate updId v1) := by
    simp [macroRun, macroStep, show D.accept (D.eval ⟨0, D.hpos⟩ (bs.map Block.op)) = true from hacc]
  obtain ⟨v2, h2, hinv2⟩ := macroRun_scale D U bs act' 0 _ (boundaryInv_enterSuffix hinv1)
  have hfull : macroRun D (encodeSyms bs U)
      (.boundary ⟨0, D.hpos⟩ true true Active.empty) (fun _ => 0) = (.suffix act', v2) := by
    unfold encodeSyms
    rw [htrue, macroRun_append, macroRun_append, h1, hhash, h2]
  rw [hfull, getElem?_compileDFA]
  have hinv2' : SuffixInv bs act' U v2 := by simpa using hinv2
  simpa [binOut, macroOut] using suffixInv_output hinv2'

/-! ### Main equivalence for any finite DFA over two-counter ops -/

theorem bounded_compileDFA_iff (D : OpDFA) :
    Bounded (compileDFA D) ↔
      ¬ ∃ w, D.accepts w ∧ ∃ d, Counter.run w origin = some d := by
  constructor
  · rintro ⟨B, hB⟩ ⟨w, hacc, d, hrun⟩
    obtain ⟨U, bs, _, hbs, hready, hval⟩ := Margins.amplify w d hrun (B + 1) (by omega)
    have hcost := cost_encodeTrace D bs U (hbs ▸ hacc) hready
    have hlt := hB (encodeTrace bs U)
    rw [hcost, hval] at hlt
    have : ((B + 1 : ℕ) : ℤ) < (B : ℤ) := WithTop.coe_lt_coe.mp hlt
    omega
  · intro hno
    refine ⟨1, fun w => ?_⟩
    by_contra hge
    have hpos : (0 : Value) < cost (compileDFA D) w := by
      have hle : ((1 : ℤ) : Value) ≤ cost (compileDFA D) w := le_of_not_gt hge
      exact lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (by decide : (0 : ℤ) < 1)) hle
    obtain ⟨bs, U, hacc, hready, _, hvalpos⟩ := cost_pos_implies_run D w hpos
    obtain ⟨d, hrun⟩ := Margins.decode (U : ℤ) bs hready hvalpos
    exact hno ⟨bs.map Block.op, hacc, d, hrun⟩

/-! ### Accepted and rejected binary word controls -/

def acceptAllDFA : OpDFA where
  size := 1
  hpos := by decide
  step _ _ := 0
  accept _ := true

theorem control_empty_accepted :
    cost (compileDFA acceptAllDFA) (encodeTrace [] 5) = (5 : Value) := by
  simpa [Margins.empty_value] using
    cost_encodeTrace acceptAllDFA [] 5 rfl trivial

theorem control_inc_accepted :
    cost (compileDFA acceptAllDFA)
      (encodeTrace [⟨.inc false, fun i => if i then 0 else 3, 1⟩] 3) = (1 : Value) := by
  simpa [Margins.increment_control] using
    cost_encodeTrace acceptAllDFA [⟨.inc false, fun i => if i then 0 else 3, 1⟩] 3 rfl ⟨trivial, trivial⟩

theorem control_truncated_bits_rejected :
    cost (compileDFA acceptAllDFA) [true, false] ≤ (0 : Value) := by
  have h1 : step (compileDFA acceptAllDFA) (0, fun _ => 0) true =
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 2, fun _ => 0) := by
    change step (compileDFA acceptAllDFA)
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 0, fun _ => 0) true = _
    rw [step_compileDFA]
    simp [binEdge, binIdx, bitNat, applyUpdate_updId]
  have h2 : step (compileDFA acceptAllDFA)
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 2, fun _ => 0) false =
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 5, fun _ => 0) := by
    rw [step_compileDFA]
    simp [binEdge, binIdx, bitNat, applyUpdate_updId]
  have hcost : cost (compileDFA acceptAllDFA) [true, false] =
      evalExpr (fun _ => 0) outNonAccept := by
    unfold cost
    simp only [List.foldl_cons, List.foldl_nil, h1, h2, getElem?_compileDFA]
    rfl
  rw [hcost]
  exact eval_outNonAccept_nonpos qNegNonpos_init

theorem control_invalid_code_rejected :
    cost (compileDFA acceptAllDFA) [true, true, true, true] ≤ (0 : Value) := by
  have h1 : step (compileDFA acceptAllDFA) (0, fun _ => 0) true =
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 2, fun _ => 0) := by
    change step (compileDFA acceptAllDFA)
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 0, fun _ => 0) true = _
    rw [step_compileDFA]; simp [binEdge, binIdx, bitNat, applyUpdate_updId]
  have h2 : step (compileDFA acceptAllDFA)
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 2, fun _ => 0) true =
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 6, fun _ => 0) := by
    rw [step_compileDFA]; simp [binEdge, binIdx, bitNat, applyUpdate_updId]
  have h3 : step (compileDFA acceptAllDFA)
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 6, fun _ => 0) true =
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 14, fun _ => 0) := by
    rw [step_compileDFA]; simp [binEdge, binIdx, bitNat, applyUpdate_updId]
  have h4 : step (compileDFA acceptAllDFA)
      (binIdx (MacroState.boundary ⟨0, acceptAllDFA.hpos⟩ true true Active.empty) 14, fun _ => 0) true =
      (binIdx (MacroState.sink : MacroState acceptAllDFA.size) 0, applyUpdate updSink (fun _ => 0)) := by
    rw [step_compileDFA]; simp [binEdge, binIdx, bitNat, natToSym]
  have hcost : cost (compileDFA acceptAllDFA) [true, true, true, true] =
      evalExpr (applyUpdate updSink (fun _ => 0)) outNonAccept := by
    unfold cost
    simp only [List.foldl_cons, List.foldl_nil, h1, h2, h3, h4, getElem?_compileDFA]
    rfl
  rw [hcost]
  exact eval_outNonAccept_nonpos (qNegNonpos_updSink _)

def decOnlyDFA : OpDFA where
  size := 3
  hpos := by decide
  step q a := if q.val = 0 ∧ a = .dec false then 1 else 2
  accept q := q.val == 1

theorem control_dec_only_bounded : Bounded (compileDFA decOnlyDFA) := by
  rw [bounded_compileDFA_iff]
  rintro ⟨w, hacc, d, hrun⟩
  cases w with
  | nil => simp [OpDFA.accepts, OpDFA.eval, decOnlyDFA] at hacc
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases ha : a = .dec false
      · subst ha
        simp [Counter.run, Counter.step, origin] at hrun
      · simp [OpDFA.accepts, OpDFA.eval, decOnlyDFA, ha] at hacc
    | cons b more =>
      let q0 : Fin decOnlyDFA.size := ⟨0, decOnlyDFA.hpos⟩
      let q2 : Fin decOnlyDFA.size := ⟨2, by decide⟩
      have h2 : ∀ xs, decOnlyDFA.eval q2 xs = q2 := by
        intro xs
        induction xs with
        | nil => rfl
        | cons x xs ih =>
          change decOnlyDFA.eval (decOnlyDFA.step q2 x) xs = q2
          have hs : decOnlyDFA.step q2 x = q2 := by
            apply Fin.ext; simp [decOnlyDFA, q2]
          rw [hs, ih]
      have htwo : decOnlyDFA.eval q0 (a :: b :: more) = q2 := by
        change decOnlyDFA.eval (decOnlyDFA.step (decOnlyDFA.step q0 a) b) more = q2
        have hab : decOnlyDFA.step (decOnlyDFA.step q0 a) b = q2 := by
          apply Fin.ext
          by_cases ha : a = .dec false <;> simp [decOnlyDFA, q0, q2, ha]
        rw [hab, h2]
      unfold OpDFA.accepts at hacc
      change decOnlyDFA.accept (decOnlyDFA.eval q0 (a :: b :: more)) = true at hacc
      rw [htwo] at hacc
      simp [decOnlyDFA, q2] at hacc

end BinaryCRA

#print axioms BinaryCRA.admissible_compileDFA
#print axioms BinaryCRA.cost_pos_implies_run
#print axioms BinaryCRA.cost_encodeTrace
#print axioms BinaryCRA.bounded_compileDFA_iff
#print axioms BinaryCRA.control_empty_accepted
#print axioms BinaryCRA.control_inc_accepted
#print axioms BinaryCRA.control_truncated_bits_rejected
#print axioms BinaryCRA.control_invalid_code_rejected
#print axioms BinaryCRA.control_dec_only_bounded
