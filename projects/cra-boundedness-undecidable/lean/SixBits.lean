import SixMacro

namespace SixBits

open SixMacro
open SixUpdates (Action)

def codeOf : Symbol → ℕ
  | .move false false => 0
  | .move false true => 1
  | .move true false => 2
  | .move true true => 3
  | .test false => 4
  | .test true => 5
  | .field => 6
  | .slack1 => 7
  | .slack2 => 8
  | .commit => 9
  | .enter => 10
  | .close => 11
  | .seal => 12
  | .scale => 13

def symbolOf : ℕ → Option Symbol
  | 0 => some (.move false false)
  | 1 => some (.move false true)
  | 2 => some (.move true false)
  | 3 => some (.move true true)
  | 4 => some (.test false)
  | 5 => some (.test true)
  | 6 => some .field
  | 7 => some .slack1
  | 8 => some .slack2
  | 9 => some .commit
  | 10 => some .enter
  | 11 => some .close
  | 12 => some .seal
  | 13 => some .scale
  | _ => none

def bits4 (k : ℕ) : List Bool :=
  [decide (k / 8 % 2 = 1), decide (k / 4 % 2 = 1), decide (k / 2 % 2 = 1), decide (k % 2 = 1)]

def encode (s : Symbol) : List Bool := bits4 (codeOf s)

abbrev Partial := Fin 15

/-- A node of the binary decoding tree. Root 0 marks a symbol boundary.
    `some none` marks an unused four-bit code. -/
def advanceBit (p : Partial) (b : Bool) : Partial × Option (Option Symbol) :=
  let q := 2 * p.val + 1 + b.toNat
  if h : q < 15 then (⟨q, h⟩, none) else (0, some (symbolOf (q - 15)))

def readBits : Partial → List Bool → Partial × List (Option Symbol)
  | p, [] => (p, [])
  | p, b :: bs =>
    let (q, tok) := advanceBit p b
    let (r, toks) := readBits q bs
    (r, tok.toList ++ toks)

theorem read_encode (s : Symbol) : readBits 0 (encode s) = (0, [some s]) := by
  cases s with
  | move j p => cases j <;> cases p <;> decide
  | test j => cases j <;> decide
  | _ => decide

theorem read_append (p : Partial) (u v : List Bool) :
    readBits p (u ++ v) =
      let (q, ts) := readBits p u
      let (r, ss) := readBits q v
      (r, ts ++ ss) := by
  induction u generalizing p with
  | nil => rfl
  | cons b bs ih => simp [readBits, ih, List.append_assoc]

theorem read_encoded_word (ss : List Symbol) :
    readBits 0 (ss.flatMap encode) = (0, ss.map some) := by
  induction ss with
  | nil => rfl
  | cons s ss ih => simp [read_append, read_encode, ih]

structure Config (n : ℕ) where
  state : State n
  cursor : Partial
  deriving DecidableEq

def start (D : BinaryCRA.OpDFA) : Config D.size := ⟨initial D, 0⟩

def deliver (D : BinaryCRA.OpDFA) (q : State D.size) : Option Symbol → State D.size × Action
  | none => dead D.size
  | some sym => advance D q sym

def consume (D : BinaryCRA.OpDFA) (q : Config D.size) (b : Bool) : Config D.size × Action :=
  let (p, out) := advanceBit q.cursor b
  match out with
  | none => (⟨q.state, p⟩, .stay)
  | some tok =>
    let (s, a) := deliver D q.state tok
    (⟨s, p⟩, a)

def evalBits {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α) :
    (Config D.size × α) → List Bool → (Config D.size × α) :=
  List.foldl fun (q, v) b =>
    let (r, a) := consume D q b
    (r, f v a)

def evalTokens {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α) :
    (State D.size × α) → List (Option Symbol) → (State D.size × α) :=
  List.foldl fun (q, v) tok =>
    let (r, a) := deliver D q tok
    (r, f v a)

theorem evalBits_cons {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α)
    (q : Config D.size) (v : α) (b : Bool) (bits : List Bool) :
    evalBits D f (q, v) (b :: bits) =
      let (r, a) := consume D q b
      evalBits D f (r, f v a) bits := rfl

theorem evalTokens_cons {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α)
    (q : State D.size) (v : α) (tok : Option Symbol) (toks : List (Option Symbol)) :
    evalTokens D f (q, v) (tok :: toks) =
      let (r, a) := deliver D q tok
      evalTokens D f (r, f v a) toks := rfl

/-- Decoding commutes with register evaluation on every bit string. The
    incomplete code leaves the registers unchanged. -/
theorem eval_bits_eq {α : Type} (D : BinaryCRA.OpDFA) (f : α → Action → α)
    (hf : ∀ v, f v .stay = v) (q : Config D.size) (v : α) (bits : List Bool) :
    evalBits D f (q, v) bits =
      let (p, toks) := readBits q.cursor bits
      let (s, w) := evalTokens D f (q.state, v) toks
      (⟨s, p⟩, w) := by
  induction bits generalizing q v with
  | nil => rfl
  | cons b bits ih =>
    obtain ⟨s, p⟩ := q
    cases hb : advanceBit p b with
    | mk r o =>
      cases o with
      | none => simp [evalBits_cons, readBits, consume, hb, hf, ih]
      | some tok =>
        cases ht : deliver D s tok with
        | mk t a => simp [evalBits_cons, evalTokens_cons, readBits, consume, hb, ht, ih]

def out {n : ℕ} (q : Config n) : SixTable.Output :=
  match output q.state with
  | .final a => if q.cursor = 0 then .final a else .zero
  | o => o

theorem out_partial_scale {n : ℕ} (q : Config n) (h : q.state.phase = .scaling)
    (hp : q.cursor ≠ 0) : out q = .zero := by
  simp [out, output, h, hp]

theorem decoder_controls :
    readBits 0 (bits4 14) = (0, [none]) ∧
    readBits 0 (bits4 15) = (0, [none]) ∧
    readBits 0 ((encode .scale).take 3) = (13, []) := by decide

private def controlDFA : BinaryCRA.OpDFA :=
  ⟨1, by decide, fun q _ => q, fun _ => true⟩

private def controlTrial : SixTrials.Trial := ⟨[.change false true 1 0], [(0, 0)]⟩

private def controlOut (w : List Bool) : SixTable.Output :=
  out (evalBits controlDFA (fun (_ : Unit) _ => ()) (start controlDFA, ()) w).1

/-- A complete trial permits the suffix. A partial suffix symbol selects
    scratch. An unused code and an early separator both enter the sink. -/
theorem grammar_controls :
    let w := (trialWord controlTrial ++ [Symbol.seal]).flatMap encode
    controlOut w = .final true ∧
    controlOut (w ++ (encode .scale).take 3) = .zero ∧
    controlOut (w ++ bits4 15) = .zero ∧
    controlOut ([.move false true, .seal].flatMap encode) = .zero := by decide

end SixBits

#print axioms SixBits.read_encoded_word
#print axioms SixBits.out_partial_scale
#print axioms SixBits.decoder_controls
#print axioms SixBits.eval_bits_eq
#print axioms SixBits.grammar_controls
