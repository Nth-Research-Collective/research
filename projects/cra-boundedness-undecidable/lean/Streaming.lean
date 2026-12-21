import Challenge
import Margins

namespace Streaming

open Challenge (Expr Value Valuation evalExpr unitUpdate unitOutput inputs)
open Counter (Op Cfg)
open Margins (Block Key keys sign intercept slope localMargin slacks origin)

inductive Slope where
  | neg
  | zero
  | pos
  deriving DecidableEq

def Slope.val : Slope → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

def Slope.ofInt : ℤ → Slope
  | -1 => .neg
  | 1 => .pos
  | _ => .zero

theorem Slope.val_ofInt_slope (a : Op Bool) (k : Key) :
    (Slope.ofInt (slope a k)).val = slope a k := by
  rcases Margins.slope_range a k with h | h | h <;> simp [h, Slope.ofInt, Slope.val]

def regP : Key → Fin 12
  | (false, false) => 0
  | (false, true) => 1
  | (true, false) => 2
  | (true, true) => 3

def regQ : Key → Fin 12
  | (false, false) => 4
  | (false, true) => 5
  | (true, false) => 6
  | (true, true) => 7

def regA : Slope → Fin 12
  | .neg => 8
  | .zero => 9
  | .pos => 10

def regH : Fin 12 := 11

structure Active where
  neg : Bool
  zero : Bool
  pos : Bool
  deriving DecidableEq

def Active.empty : Active := ⟨false, false, false⟩

def Active.get (a : Active) : Slope → Bool
  | .neg => a.neg
  | .zero => a.zero
  | .pos => a.pos

def slopeKeys (op : Op Bool) (s : Slope) : List Key :=
  keys.filter fun k => Slope.ofInt (slope op k) == s

def Active.step (op : Op Bool) (a : Active) : Active :=
  ⟨a.neg || !(slopeKeys op .neg).isEmpty,
   a.zero || !(slopeKeys op .zero).isEmpty,
   a.pos || !(slopeKeys op .pos).isEmpty⟩

theorem Active.get_step (op : Op Bool) (a : Active) (s : Slope) :
    (a.step op).get s = (a.get s || !(slopeKeys op s).isEmpty) := by
  cases s <;> rfl

abbrev Update := List (Expr 12)

def applyUpdate (u : Update) (v : Valuation 12) : Valuation 12 :=
  fun i => (u[i.val]?).elim ⊤ (evalExpr v)

def updateOK (u : Update) : Bool :=
  decide (u.length = 12) && u.all unitUpdate && decide ((u.flatMap inputs).Nodup)

theorem edgeOK_iff (n q : ℕ) (u : Update) :
    Challenge.edgeOK n (q, u) = (decide (q < n) && updateOK u) := by
  simp [Challenge.edgeOK, updateOK, Bool.and_assoc]

def updDiag (f : Fin 12 → ℤ) : Update :=
  (List.finRange 12).map fun i => .inr [(i, f i)]

theorem applyUpdate_updDiag (f : Fin 12 → ℤ) (v : Valuation 12) (i : Fin 12) :
    applyUpdate (updDiag f) v i = v i + (f i : Value) := by
  simp [applyUpdate, updDiag, evalExpr]

def updId : Update := updDiag fun _ => 0

def updSink : Update := List.replicate 12 (.inl 0)

def fieldDelta (c : Bool) (r : Fin 12) : ℤ :=
  match c, r.val with
  | false, 0 => -1
  | false, 1 => 1
  | false, 4 => 1
  | false, 5 => -1
  | true, 2 => -1
  | true, 3 => 1
  | true, 6 => 1
  | true, 7 => -1
  | _, _ => 0

def updField (c : Bool) : Update := updDiag (fieldDelta c)

def slack1Delta (r : Fin 12) : ℤ :=
  if r.val < 4 then 1 else if r = regH then -1 else 0

def updSlack1 : Update := updDiag slack1Delta

def slack2Delta (r : Fin 12) : ℤ :=
  if r = regH then -1 else 0

def updSlack2 : Update := updDiag slack2Delta

def sepAccExpr (op : Op Bool) (act : Active) (s : Slope) : Expr 12 :=
  let ts := (if act.get s then [(regA s, (0 : ℤ))] else []) ++
    (slopeKeys op s).map fun k => (regP k, (0 : ℤ))
  if ts.isEmpty then .inl 0 else .inr ts

def updSep (op : Op Bool) (act : Active) : Update :=
  [ .inr [(regQ (false, false), 0)],
    .inr [(regQ (false, true), 0)],
    .inr [(regQ (true, false), 0)],
    .inr [(regQ (true, true), 0)],
    .inl 0, .inl 0, .inl 0, .inl 0,
    sepAccExpr op act .neg,
    sepAccExpr op act .zero,
    sepAccExpr op act .pos,
    .inr [(regH, 0)] ]

def scaleDelta (act : Active) (r : Fin 12) : ℤ :=
  if r = regA .neg then (if act.neg then -1 else 0)
  else if r = regA .pos then (if act.pos then 1 else 0)
  else if r = regH then 1
  else 0

def updScale (act : Active) : Update := updDiag (scaleDelta act)

def outNonAccept : Expr 12 := .inr [(regQ (false, true), 0)]

def activeTerms (act : Active) : List (Fin 12 × ℤ) :=
  (if act.neg then [(regA .neg, (0 : ℤ))] else []) ++
  (if act.zero then [(regA .zero, (0 : ℤ))] else []) ++
  (if act.pos then [(regA .pos, (0 : ℤ))] else [])

def outAccept (act : Active) : Expr 12 :=
  .inr ((regH, 0) :: activeTerms act)

theorem updateOK_updId : updateOK updId = true := by decide
theorem updateOK_updSink : updateOK updSink = true := by decide
theorem updateOK_updField (c : Bool) : updateOK (updField c) = true := by cases c <;> decide
theorem updateOK_updSlack1 : updateOK updSlack1 = true := by decide
theorem updateOK_updSlack2 : updateOK updSlack2 = true := by decide
theorem updateOK_updSep (op : Op Bool) (act : Active) : updateOK (updSep op act) = true := by
  cases op with
  | inc i | dec i | zero i =>
    cases i <;> cases act with
    | mk a b c => cases a <;> cases b <;> cases c <;> decide
theorem updateOK_updScale (act : Active) : updateOK (updScale act) = true := by
  cases act with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

theorem unitOutput_outNonAccept : unitOutput outNonAccept = true := by decide
theorem unitOutput_outAccept (act : Active) : unitOutput (outAccept act) = true := by
  cases act with
  | mk a b c => cases a <;> cases b <;> cases c <;> decide

/-- A nonpositive invariant on `regQ (false, true)` preserved by every update. -/
def QNegNonpos (v : Valuation 12) : Prop :=
  v (regQ (false, true)) ≤ (0 : Value)

theorem qNegNonpos_init : QNegNonpos (fun _ => (0 : Value)) := le_rfl

private theorem val_add_nonpos {x : Value} {c : ℤ} (hx : x ≤ (0 : Value)) (hc : c ≤ 0) :
    x + (c : Value) ≤ (0 : Value) := by
  induction x using WithTop.recTopCoe with
  | top => simp at hx
  | coe z =>
    have hz : z ≤ 0 := WithTop.coe_le_coe.mp hx
    rw [← WithTop.coe_add]
    exact WithTop.coe_le_coe.mpr (by omega)

theorem qNegNonpos_updId {v : Valuation 12} (h : QNegNonpos v) :
    QNegNonpos (applyUpdate updId v) := by
  simpa [QNegNonpos, updId, applyUpdate_updDiag] using h

theorem qNegNonpos_updSink (v : Valuation 12) :
    QNegNonpos (applyUpdate updSink v) := by
  simp [QNegNonpos, applyUpdate, updSink, regQ, evalExpr]

theorem qNegNonpos_updField (c : Bool) {v : Valuation 12} (h : QNegNonpos v) :
    QNegNonpos (applyUpdate (updField c) v) := by
  cases c
  · simpa [QNegNonpos, updField, applyUpdate_updDiag, fieldDelta, regQ] using
      val_add_nonpos h (by decide : (-1 : ℤ) ≤ 0)
  · simpa [QNegNonpos, updField, applyUpdate_updDiag, fieldDelta, regQ] using h

theorem qNegNonpos_updSlack1 {v : Valuation 12} (h : QNegNonpos v) :
    QNegNonpos (applyUpdate updSlack1 v) := by
  simpa [QNegNonpos, updSlack1, applyUpdate_updDiag, slack1Delta, regQ, regH] using h

theorem qNegNonpos_updSlack2 {v : Valuation 12} (h : QNegNonpos v) :
    QNegNonpos (applyUpdate updSlack2 v) := by
  simpa [QNegNonpos, updSlack2, applyUpdate_updDiag, slack2Delta, regQ, regH] using h

theorem qNegNonpos_updSep (op : Op Bool) (act : Active) (v : Valuation 12) :
    QNegNonpos (applyUpdate (updSep op act) v) := by
  simp [QNegNonpos, applyUpdate, updSep, regQ, evalExpr]

theorem qNegNonpos_updScale (act : Active) {v : Valuation 12} (h : QNegNonpos v) :
    QNegNonpos (applyUpdate (updScale act) v) := by
  unfold QNegNonpos at h ⊢
  rw [updScale, applyUpdate_updDiag]
  simpa [scaleDelta, regQ, regA, regH] using h

theorem eval_outNonAccept_nonpos {v : Valuation 12} (h : QNegNonpos v) :
    evalExpr v outNonAccept ≤ (0 : Value) := by
  simpa [outNonAccept, evalExpr, QNegNonpos] using h

/-! ### Value and list-minimum helpers -/

def listMin (xs : List ℤ) : Value :=
  xs.foldr (fun z acc => min (z : Value) acc) ⊤

theorem listMin_nil : listMin [] = ⊤ := rfl

theorem listMin_cons (z : ℤ) (xs : List ℤ) :
    listMin (z :: xs) = min (z : Value) (listMin xs) := rfl

theorem listMin_append (xs ys : List ℤ) :
    listMin (xs ++ ys) = min (listMin xs) (listMin ys) := by
  induction xs with
  | nil => simp [listMin]
  | cons z xs ih =>
    rw [List.cons_append, listMin_cons, listMin_cons, ih, min_assoc]

theorem le_listMin_iff (a : Value) (xs : List ℤ) :
    a ≤ listMin xs ↔ ∀ z ∈ xs, a ≤ (z : Value) := by
  induction xs with
  | nil => simp [listMin]
  | cons z xs ih =>
    rw [listMin_cons, le_min_iff, ih]
    simp

theorem listMin_le_of_mem {z : ℤ} {xs : List ℤ} (h : z ∈ xs) :
    listMin xs ≤ (z : Value) := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl | h'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h')

private theorem foldl_min_eq (v : Valuation 12) (ts : List (Fin 12 × ℤ)) (init : Value) :
    ts.foldl (fun acc p => min acc (v p.1 + (p.2 : Value))) init =
      min init (ts.foldr (fun p acc => min (v p.1 + (p.2 : Value)) acc) ⊤) := by
  induction ts generalizing init with
  | nil => simp
  | cons p ts ih =>
    simp only [List.foldl_cons, List.foldr_cons, ih, min_assoc]

theorem evalExpr_inr (v : Valuation 12) (ts : List (Fin 12 × ℤ)) :
    evalExpr v (.inr ts) =
      ts.foldr (fun p acc => min (v p.1 + (p.2 : Value)) acc) ⊤ := by
  simpa [evalExpr] using foldl_min_eq v ts ⊤

private theorem min_add_right_val (a b : Value) (c : ℤ) :
    min a b + (c : Value) = min (a + (c : Value)) (b + (c : Value)) := by
  induction a using WithTop.recTopCoe with
  | top => simp
  | coe x =>
    induction b using WithTop.recTopCoe with
    | top => simp
    | coe y =>
      rw [← WithTop.coe_min, ← WithTop.coe_add, ← WithTop.coe_add, ← WithTop.coe_add,
        ← WithTop.coe_min]
      congr 1
      exact min_add x y c

theorem listMin_add (xs : List ℤ) (c : ℤ) :
    listMin xs + (c : Value) = listMin (xs.map (· + c)) := by
  induction xs with
  | nil => simp [listMin]
  | cons x xs ih =>
    simp only [listMin_cons, List.map_cons, min_add_right_val, ih]
    rfl

/-! ### Streaming invariant across blocks and suffix -/

def lastX : List Block → Cfg Bool
  | [] => origin
  | [b] => b.fields
  | _ :: b :: bs => lastX (b :: bs)

theorem lastX_append_singleton (bs : List Block) (b : Block) :
    lastX (bs ++ [b]) = b.fields := by
  induction bs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simpa [lastX] using ih

def pairs : Cfg Bool → List Block → List (Cfg Bool × Block)
  | _, [] => []
  | x, b :: bs => (x, b) :: pairs b.fields bs

theorem pairs_append_singleton (x : Cfg Bool) (bs : List Block) (b : Block) :
    pairs x (bs ++ [b]) = pairs x bs ++ [(match bs with | [] => x | _ => lastX bs, b)] := by
  induction bs generalizing x with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil => rfl
    | cons c cs =>
      have h := ih a.fields
      simpa [pairs, lastX] using congrArg ((x, a) :: ·) h

theorem pairs_origin_append (bs : List Block) (b : Block) :
    pairs origin (bs ++ [b]) = pairs origin bs ++ [(lastX bs, b)] := by
  rw [pairs_append_singleton]
  cases bs <;> rfl

theorem locals_eq_pairs (U : ℤ) (x : Cfg Bool) (bs : List Block) :
    Margins.locals U x bs =
      (pairs x bs).flatMap fun p => keys.map (localMargin U p.1 p.2) := by
  induction bs generalizing x with
  | nil => rfl
  | cons b bs ih => simp [Margins.locals, pairs, ih]

theorem slacks_append_singleton (bs : List Block) (b : Block) :
    slacks (bs ++ [b]) = slacks bs + (b.slack : ℤ) := by
  induction bs with
  | nil => simp [slacks]
  | cons x xs ih => simp [slacks, ih, add_assoc]

def slopeIntercepts (bs : List Block) (s : Slope) : List ℤ :=
  (pairs origin bs).flatMap fun p =>
    (slopeKeys p.2.op s).map (intercept p.1 p.2)

theorem slopeIntercepts_nil (s : Slope) : slopeIntercepts [] s = [] := rfl

theorem slopeIntercepts_append_singleton (bs : List Block) (b : Block) (s : Slope) :
    slopeIntercepts (bs ++ [b]) s =
      slopeIntercepts bs s ++ (slopeKeys b.op s).map (intercept (lastX bs) b) := by
  simp [slopeIntercepts, pairs_origin_append]

/-- Invariant at a block boundary after processing `bs`. -/
structure BoundaryInv (bs : List Block) (act : Active) (v : Valuation 12) : Prop where
  regP_eq : ∀ k : Key, v (regP k) = ((sign k.2 * (lastX bs k.1 : ℤ) : ℤ) : Value)
  regQ_eq : ∀ k : Key, v (regQ k) = (0 : Value)
  regH_eq : v regH = ((-2 * slacks bs : ℤ) : Value)
  act_iff : ∀ s : Slope, act.get s = true ↔ slopeIntercepts bs s ≠ []
  regA_eq : ∀ s : Slope, act.get s = true → v (regA s) = listMin (slopeIntercepts bs s)

/-- Invariant inside a block after reading `op`, field counts `y`, and `s_h` full slack ticks. -/
structure BlockInv (bs : List Block) (act : Active) (op : Op Bool) (y : Cfg Bool)
    (s_h : ℕ) (v : Valuation 12) : Prop where
  regP_eq : ∀ k : Key,
    v (regP k) = (intercept (lastX bs) ⟨op, y, s_h⟩ k : Value)
  regQ_eq : ∀ k : Key, v (regQ k) = ((sign k.2 * (y k.1 : ℤ) : ℤ) : Value)
  regH_eq : v regH = ((-2 * (slacks bs + (s_h : ℤ)) : ℤ) : Value)
  act_iff : ∀ s : Slope, act.get s = true ↔ slopeIntercepts bs s ≠ []
  regA_eq : ∀ s : Slope, act.get s = true → v (regA s) = listMin (slopeIntercepts bs s)

/-- Invariant in the scale suffix after `U` scale ticks. -/
structure SuffixInv (bs : List Block) (act : Active) (U : ℕ) (v : Valuation 12) : Prop where
  regH_eq : v regH = (((U : ℤ) - 2 * slacks bs : ℤ) : Value)
  act_iff : ∀ s : Slope, act.get s = true ↔ slopeIntercepts bs s ≠ []
  regA_eq : ∀ s : Slope, act.get s = true →
    v (regA s) = listMin ((slopeIntercepts bs s).map (· + s.val * (U : ℤ)))

theorem boundaryInv_init : BoundaryInv [] Active.empty (fun _ => (0 : Value)) where
  regP_eq k := by simp [lastX, origin]
  regQ_eq _ := rfl
  regH_eq := by simp [slacks]
  act_iff s := by cases s <;> simp [Active.empty, Active.get, slopeIntercepts, pairs]
  regA_eq s h := by cases s <;> simp [Active.empty, Active.get] at h

theorem boundaryInv_enterBlock {bs : List Block} {act : Active} {v : Valuation 12}
    (op : Op Bool) (h : BoundaryInv bs act v) :
    BlockInv bs act op origin 0 (applyUpdate updId v) where
  regP_eq k := by
    rw [updId, applyUpdate_updDiag, h.regP_eq k]
    simp [intercept, origin]
  regQ_eq k := by
    rw [updId, applyUpdate_updDiag, h.regQ_eq k]
    simp [origin]
  regH_eq := by
    rw [updId, applyUpdate_updDiag, h.regH_eq]
    simp
  act_iff := h.act_iff
  regA_eq s hs := by
    rw [updId, applyUpdate_updDiag, h.regA_eq s hs]
    simp

theorem blockInv_field {bs : List Block} {act : Active} {op : Op Bool} {y : Cfg Bool}
    {s_h : ℕ} {v : Valuation 12} (c : Bool) (h : BlockInv bs act op y s_h v) :
    BlockInv bs act op (Function.update y c (y c + 1)) s_h (applyUpdate (updField c) v) where
  regP_eq k := by
    rw [updField, applyUpdate_updDiag, h.regP_eq k]
    rw [← WithTop.coe_add]
    congr 1
    obtain ⟨i, neg⟩ := k
    cases c <;> cases i <;> cases neg <;>
      simp [intercept, sign, fieldDelta, regP, Function.update] <;> omega
  regQ_eq k := by
    rw [updField, applyUpdate_updDiag, h.regQ_eq k]
    rw [← WithTop.coe_add]
    congr 1
    obtain ⟨i, neg⟩ := k
    cases c <;> cases i <;> cases neg <;>
      simp [sign, fieldDelta, regQ, Function.update] <;> omega
  regH_eq := by
    rw [updField, applyUpdate_updDiag, h.regH_eq]
    cases c <;> simp [fieldDelta, regH]
  act_iff := h.act_iff
  regA_eq s hs := by
    rw [updField, applyUpdate_updDiag, h.regA_eq s hs]
    cases c <;> cases s <;> simp [fieldDelta, regA]

theorem blockInv_slackPair {bs : List Block} {act : Active} {op : Op Bool} {y : Cfg Bool}
    {s_h : ℕ} {v : Valuation 12} (h : BlockInv bs act op y s_h v) :
    BlockInv bs act op y (s_h + 1) (applyUpdate updSlack2 (applyUpdate updSlack1 v)) where
  regP_eq k := by
    rw [updSlack2, applyUpdate_updDiag, updSlack1, applyUpdate_updDiag, h.regP_eq k]
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    congr 1
    obtain ⟨i, neg⟩ := k
    cases i <;> cases neg <;> simp [intercept, slack1Delta, slack2Delta, regP, regH] <;> omega
  regQ_eq k := by
    rw [updSlack2, applyUpdate_updDiag, updSlack1, applyUpdate_updDiag, h.regQ_eq k]
    obtain ⟨i, neg⟩ := k
    cases i <;> cases neg <;> simp [slack1Delta, slack2Delta, regQ, regH]
  regH_eq := by
    rw [updSlack2, applyUpdate_updDiag, updSlack1, applyUpdate_updDiag, h.regH_eq]
    rw [← WithTop.coe_add, ← WithTop.coe_add]
    congr 1
    simp [slack1Delta, slack2Delta, regH]
    omega
  act_iff := h.act_iff
  regA_eq s hs := by
    rw [updSlack2, applyUpdate_updDiag, updSlack1, applyUpdate_updDiag, h.regA_eq s hs]
    cases s <;> simp [slack1Delta, slack2Delta, regA, regH]

private theorem foldr_map_regP (v : Valuation 12) (b : Block) (x : Cfg Bool)
    (hp : ∀ k : Key, v (regP k) = (intercept x b k : Value)) (ks : List Key) :
    (ks.map fun k => (regP k, (0 : ℤ))).foldr
        (fun p acc => min (v p.1 + (p.2 : Value)) acc) ⊤ =
      listMin (ks.map (intercept x b)) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp [listMin_cons, hp k, ih]

theorem blockInv_sep {bs : List Block} {act : Active} {op : Op Bool} {y : Cfg Bool}
    {s_h : ℕ} {v : Valuation 12} (h : BlockInv bs act op y s_h v) :
    BoundaryInv (bs ++ [⟨op, y, s_h⟩]) (act.step op) (applyUpdate (updSep op act) v) := by
  let b : Block := ⟨op, y, s_h⟩
  refine
    { regP_eq := fun k => ?_
      regQ_eq := fun k => ?_
      regH_eq := ?_
      act_iff := fun s => ?_
      regA_eq := fun s hs => ?_ }
  · rw [lastX_append_singleton]
    obtain ⟨i, neg⟩ := k
    cases i <;> cases neg <;>
      simpa [applyUpdate, updSep, regP, evalExpr] using h.regQ_eq _
  · obtain ⟨i, neg⟩ := k
    cases i <;> cases neg <;> simp [applyUpdate, updSep, regQ, evalExpr]
  · rw [slacks_append_singleton]
    simpa [applyUpdate, updSep, regH, evalExpr] using h.regH_eq
  · rw [Active.get_step, slopeIntercepts_append_singleton, Bool.or_eq_true,
      h.act_iff s, Bool.not_eq_true', List.isEmpty_eq_false_iff]
    simp only [ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff, not_and_or]
  · have hstep : act.get s = true ∨ (slopeKeys op s).isEmpty = false := by
      simpa [Active.get_step] using hs
    have hreg : applyUpdate (updSep op act) v (regA s) = evalExpr v (sepAccExpr op act s) := by
      cases s <;> rfl
    rw [hreg, slopeIntercepts_append_singleton, listMin_append]
    unfold sepAccExpr
    by_cases hact : act.get s = true
    · simp only [hact, ↓reduceIte, List.cons_append, List.nil_append, List.isEmpty_cons,
        Bool.false_eq_true, evalExpr_inr, List.foldr_cons]
      have h0 : v (regA s) + ((0 : ℤ) : Value) = listMin (slopeIntercepts bs s) := by
        simpa using h.regA_eq s hact
      rw [h0, foldr_map_regP v b (lastX bs) h.regP_eq]
    · have hne : (slopeKeys op s).isEmpty = false := by
        rcases hstep with ha | hk
        · exact absurd ha hact
        · exact hk
      have hempty : slopeIntercepts bs s = [] := by
        by_contra hne'
        exact hact ((h.act_iff s).mpr hne')
      have hmapne : ((slopeKeys op s).map fun k => (regP k, (0 : ℤ))).isEmpty = false := by
        simp [List.isEmpty_map, hne]
      simp only [hact, Bool.false_eq_true, ↓reduceIte, List.nil_append, hmapne, evalExpr_inr]
      rw [hempty, listMin_nil, min_top_left, foldr_map_regP v b (lastX bs) h.regP_eq]

theorem boundaryInv_enterSuffix {bs : List Block} {act : Active} {v : Valuation 12}
    (h : BoundaryInv bs act v) :
    SuffixInv bs act 0 (applyUpdate updId v) where
  regH_eq := by
    rw [updId, applyUpdate_updDiag, h.regH_eq]
    simp
  act_iff := h.act_iff
  regA_eq s hs := by
    rw [updId, applyUpdate_updDiag, h.regA_eq s hs]
    simp

theorem suffixInv_scale {bs : List Block} {act : Active} {U : ℕ} {v : Valuation 12}
    (h : SuffixInv bs act U v) :
    SuffixInv bs act (U + 1) (applyUpdate (updScale act) v) where
  regH_eq := by
    rw [updScale, applyUpdate_updDiag, h.regH_eq, ← WithTop.coe_add]
    congr 1
    simp [scaleDelta, regH, regA]
    omega
  act_iff := h.act_iff
  regA_eq s hs := by
    rw [updScale, applyUpdate_updDiag, h.regA_eq s hs]
    have hdelta : scaleDelta act (regA s) = s.val := by
      cases s <;> simp [scaleDelta, regA, regH, Slope.val] <;>
        simp [Active.get] at hs <;> simp [hs]
    rw [hdelta, listMin_add, List.map_map]
    congr 1
    refine List.map_congr_left fun z _ => ?_
    simp only [Function.comp_apply]
    push_cast
    ring

private theorem eval_outAccept_eq (act : Active) (v : Valuation 12) :
    evalExpr v (outAccept act) =
      min (v regH)
        (min (if act.neg then v (regA .neg) else ⊤)
          (min (if act.zero then v (regA .zero) else ⊤)
            (if act.pos then v (regA .pos) else ⊤))) := by
  cases act with
  | mk a b c =>
    cases a <;> cases b <;> cases c <;>
      simp [outAccept, activeTerms, evalExpr_inr]

theorem suffixInv_output {bs : List Block} {act : Active} {U : ℕ} {v : Valuation 12}
    (h : SuffixInv bs act U v) :
    evalExpr v (outAccept act) = (Margins.value (U : ℤ) bs : Value) := by
  have hterm (s : Slope) :
      (if act.get s then v (regA s) else ⊤) =
        listMin ((slopeIntercepts bs s).map (· + s.val * (U : ℤ))) := by
    by_cases hs : act.get s = true
    · simp [hs, h.regA_eq s hs]
    · have hempty : slopeIntercepts bs s = [] := by
        by_contra hne
        exact hs ((h.act_iff s).mpr hne)
      simp [hs, hempty, listMin]
  have hout : evalExpr v (outAccept act) =
      min (((U : ℤ) - 2 * slacks bs : ℤ) : Value)
        (min (listMin ((slopeIntercepts bs .neg).map (· + Slope.neg.val * (U : ℤ))))
          (min (listMin ((slopeIntercepts bs .zero).map (· + Slope.zero.val * (U : ℤ))))
            (listMin ((slopeIntercepts bs .pos).map (· + Slope.pos.val * (U : ℤ)))))) := by
    rw [eval_outAccept_eq, h.regH_eq]
    exact congrArg (min (((U : ℤ) - 2 * slacks bs : ℤ) : Value))
      (congrArg₂ min (hterm .neg) (congrArg₂ min (hterm .zero) (hterm .pos)))
  rw [hout]
  apply le_antisymm
  · have hle : ∀ m ∈ Margins.locals (U : ℤ) origin bs,
        min (((U : ℤ) - 2 * slacks bs : ℤ) : Value)
          (min (listMin ((slopeIntercepts bs .neg).map (· + Slope.neg.val * (U : ℤ))))
            (min (listMin ((slopeIntercepts bs .zero).map (· + Slope.zero.val * (U : ℤ))))
              (listMin ((slopeIntercepts bs .pos).map (· + Slope.pos.val * (U : ℤ)))))) ≤
          (m : Value) := by
      intro m hm
      rw [locals_eq_pairs] at hm
      obtain ⟨⟨x, b⟩, hxb, hm'⟩ := List.mem_flatMap.mp hm
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hm'
      let s := Slope.ofInt (slope b.op k)
      have hmem_int : intercept x b k ∈ slopeIntercepts bs s := by
        refine List.mem_flatMap.mpr ⟨⟨x, b⟩, hxb, List.mem_map.mpr ⟨k, ?_, rfl⟩⟩
        simp [slopeKeys, hk, s]
      have hmem_map : localMargin (U : ℤ) x b k ∈
          (slopeIntercepts bs s).map (· + s.val * (U : ℤ)) := by
        refine List.mem_map.mpr ⟨intercept x b k, hmem_int, ?_⟩
        rw [localMargin, Slope.val_ofInt_slope]
      have hml := listMin_le_of_mem hmem_map
      cases hs : s with
      | neg =>
        rw [hs] at hml
        exact (min_le_right _ _).trans ((min_le_left _ _).trans hml)
      | zero =>
        rw [hs] at hml
        exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans hml))
      | pos =>
        rw [hs] at hml
        exact (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans hml))
    have hfin : min (((U : ℤ) - 2 * slacks bs : ℤ) : Value)
        (min (listMin ((slopeIntercepts bs .neg).map (· + Slope.neg.val * (U : ℤ))))
          (min (listMin ((slopeIntercepts bs .zero).map (· + Slope.zero.val * (U : ℤ))))
            (listMin ((slopeIntercepts bs .pos).map (· + Slope.pos.val * (U : ℤ)))))) ≠ ⊤ := by
      intro htop
      have : (((U : ℤ) - 2 * slacks bs : ℤ) : Value) = ⊤ :=
        top_unique (htop ▸ min_le_left _ _)
      exact WithTop.coe_ne_top this
    generalize hLHS : min (((U : ℤ) - 2 * slacks bs : ℤ) : Value)
        (min (listMin ((slopeIntercepts bs .neg).map (· + Slope.neg.val * (U : ℤ))))
          (min (listMin ((slopeIntercepts bs .zero).map (· + Slope.zero.val * (U : ℤ))))
            (listMin ((slopeIntercepts bs .pos).map (· + Slope.pos.val * (U : ℤ)))))) = lhs at hle hfin ⊢
    induction lhs using WithTop.recTopCoe with
    | top => exact absurd rfl hfin
    | coe z =>
      apply WithTop.coe_le_coe.mpr
      refine (Margins.le_value z (U : ℤ) bs).mpr ⟨?_, ?_⟩
      · exact WithTop.coe_le_coe.mp (hLHS ▸ min_le_left _ _)
      · intro m hm
        exact WithTop.coe_le_coe.mp (hle m hm)
  · obtain ⟨hglob, hloc⟩ := (Margins.le_value (Margins.value (U : ℤ) bs) (U : ℤ) bs).mp le_rfl
    have hslope (s : Slope) :
        (Margins.value (U : ℤ) bs : Value) ≤
          listMin ((slopeIntercepts bs s).map (· + s.val * (U : ℤ))) := by
      rw [le_listMin_iff]
      intro z hz
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
      obtain ⟨⟨x, b⟩, hxb, hw'⟩ := List.mem_flatMap.mp hw
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hw'
      have hk' := List.mem_filter.mp hk
      have hsval : s.val = slope b.op k := by
        have heq : Slope.ofInt (slope b.op k) = s := by simpa using hk'.2
        rw [← heq, Slope.val_ofInt_slope]
      have hm : localMargin (U : ℤ) x b k ∈ Margins.locals (U : ℤ) origin bs := by
        rw [locals_eq_pairs]
        exact List.mem_flatMap.mpr ⟨⟨x, b⟩, hxb, List.mem_map.mpr ⟨k, hk'.1, rfl⟩⟩
      have hlm : intercept x b k + s.val * (U : ℤ) = localMargin (U : ℤ) x b k := by
        rw [hsval, localMargin]
      rw [hlm]
      exact WithTop.coe_le_coe.mpr (hloc _ hm)
    exact le_min (WithTop.coe_le_coe.mpr hglob)
      (le_min (hslope .neg) (le_min (hslope .zero) (hslope .pos)))

/-! ### Controls -/

theorem empty_trace_control :
    let v0 : Valuation 12 := fun _ => 0
    let v1 := applyUpdate updId v0
    let v2 := (applyUpdate (updScale Active.empty))^[5] v1
    evalExpr v2 (outAccept Active.empty) = (5 : Value) := by
  dsimp only
  have h : SuffixInv [] Active.empty 5 ((applyUpdate (updScale Active.empty))^[5] (applyUpdate updId (fun _ => 0))) := by
    have h0 := boundaryInv_enterSuffix boundaryInv_init
    have h1 := suffixInv_scale h0
    have h2 := suffixInv_scale h1
    have h3 := suffixInv_scale h2
    have h4 := suffixInv_scale h3
    exact suffixInv_scale h4
  simpa [Margins.empty_value] using suffixInv_output h

theorem split_slack_control :
    let v0 : Valuation 12 := fun _ => 0
    let v1 := applyUpdate updSlack1 v0
    let v2 := applyUpdate updSlack2 v1
    QNegNonpos v1 ∧ v2 (regP (false, false)) = (1 : Value) ∧ v2 regH = (-2 : Value) := by
  refine ⟨qNegNonpos_updSlack1 qNegNonpos_init, ?_, ?_⟩
  · simp [updSlack1, updSlack2, applyUpdate_updDiag, slack1Delta, slack2Delta, regP, regH]
  · simp [updSlack1, updSlack2, applyUpdate_updDiag, slack1Delta, slack2Delta, regH]
    rfl

theorem single_inc_control :
    let v0 : Valuation 12 := fun _ => 0
    let v1 := applyUpdate updId v0
    let v2 := (applyUpdate (updField false))^[3] v1
    let v3 := applyUpdate updSlack2 (applyUpdate updSlack1 v2)
    let act1 := Active.empty.step (.inc false)
    let v4 := applyUpdate (updSep (.inc false) Active.empty) v3
    let v5 := applyUpdate updId v4
    let v6 := (applyUpdate (updScale act1))^[3] v5
    evalExpr v6 (outAccept act1) = (1 : Value) := by
  dsimp only
  have hb0 := boundaryInv_enterBlock (.inc false) boundaryInv_init
  have hb1 := blockInv_field false hb0
  have hb2 := blockInv_field false hb1
  have hb3 := blockInv_field false hb2
  have hbs := blockInv_slackPair hb3
  have hsep := blockInv_sep hbs
  have hs0 := boundaryInv_enterSuffix hsep
  have hs1 := suffixInv_scale hs0
  have hs2 := suffixInv_scale hs1
  have hs3 := suffixInv_scale hs2
  have hout := suffixInv_output hs3
  have hcfg : Function.update origin false (origin false + 1 + 1 + 1) =
      (fun i => if i then 0 else 3) := by
    funext i; cases i <;> rfl
  simpa [hcfg, Margins.increment_control] using hout

end Streaming

#print axioms Streaming.updateOK_updId
#print axioms Streaming.updateOK_updSink
#print axioms Streaming.updateOK_updField
#print axioms Streaming.updateOK_updSlack1
#print axioms Streaming.updateOK_updSlack2
#print axioms Streaming.updateOK_updSep
#print axioms Streaming.updateOK_updScale
#print axioms Streaming.unitOutput_outNonAccept
#print axioms Streaming.unitOutput_outAccept
#print axioms Streaming.qNegNonpos_updSep
#print axioms Streaming.boundaryInv_init
#print axioms Streaming.blockInv_field
#print axioms Streaming.blockInv_slackPair
#print axioms Streaming.blockInv_sep
#print axioms Streaming.suffixInv_scale
#print axioms Streaming.suffixInv_output
#print axioms Streaming.empty_trace_control
#print axioms Streaming.split_slack_control
#print axioms Streaming.single_inc_control
