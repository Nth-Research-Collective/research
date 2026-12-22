import Mathlib.Tactic

/-! Total finite-state transition for revised Algorithm 1. This module does
not assert that a queue circuit realizes the transition. -/

namespace QueueController

inductive Instr (Reg Label : Type) where
  | halt
  | inc (addr : Reg) (next : Label)
  | dec (addr : Reg) (nextIfPos nextIfZero : Label)
  deriving DecidableEq

inductive Phase where
  | first | second | third
  deriving DecidableEq

inductive Command where
  | inc | hold | dec
  deriving DecidableEq

def Command.offset : Command → ℕ
  | .inc => 1
  | .hold => 2
  | .dec => 3

structure PairControl where
  sender : Bool
  cmd : Command
  deriving DecidableEq

structure State (Reg Label : Type) where
  ready : Bool
  pair : Reg → PairControl
  pc : Label
  phase : Phase
  justStarted : Bool
  tookZero : Bool

def initial (entry : Label) : State Reg Label :=
  ⟨true, fun _ => ⟨false,.inc⟩, entry,.first,false,false⟩

def cold (entry : Label) : State Reg Label :=
  { initial entry with ready := false }

/-- `reports r side` is the detector report of that side. The boundary
report comes from the side opposite the old sender. -/
def switches (x : State Reg Label) (reports : Reg → Bool → Bool) (r : Reg) : Bool :=
  reports r (!(x.pair r).sender)

def nextPair (old : PairControl) (isSwitch : Bool) (cmd : Command) : PairControl :=
  if isSwitch then ⟨!old.sender, cmd⟩ else old

def addressedCommand (phase : Phase) (isDec wasJustStarted : Bool) : Command :=
  match phase with
  | .first | .third => .hold
  | .second => if !isDec then .inc else if wasJustStarted then .hold else .dec

def runAddressed [DecidableEq Reg] (x : State Reg Label) (started : Reg → Bool)
    (addr : Reg) (isDec : Bool) (succPos succZero : Label) : State Reg Label :=
  let pairs := fun r => nextPair (x.pair r) (started r)
    (if r = addr then addressedCommand x.phase isDec x.justStarted else .hold)
  let y := { x with pair := pairs, justStarted := false }
  if started addr then
    match x.phase with
    | .first => { y with phase := .second, justStarted := true }
    | .second => { y with phase := .third, tookZero := x.justStarted }
    | .third => { y with phase := .first, pc := if isDec && x.tookZero then succZero else succPos }
  else y

def step [DecidableEq Reg] (program : Label → Instr Reg Label) (entry : Label)
    (x : State Reg Label) (reports : Reg → Bool → Bool) : State Reg Label :=
  if !x.ready then initial entry else
    let started := switches x reports
    match program x.pc with
    | .halt => { x with pair := fun r => nextPair (x.pair r) (started r) .hold, justStarted := false }
    | .inc addr next => runAddressed x started addr false next next
    | .dec addr succPos succZero => runAddressed x started addr true succPos succZero

structure Output (Reg : Type) where
  setup : Bool
  pair : Reg → PairControl

def frame [DecidableEq Reg] (program : Label → Instr Reg Label) (entry : Label)
    (x : State Reg Label) (reports : Reg → Bool → Bool) : State Reg Label × Output Reg :=
  let y := step program entry x reports
  (y, ⟨!x.ready, y.pair⟩)

theorem frame_init [DecidableEq Reg] (program : Label → Instr Reg Label) (entry : Label)
    (x : State Reg Label) (reports : Reg → Bool → Bool) (h : x.ready = false) :
    frame program entry x reports = (initial entry, ⟨true, fun _ => ⟨false,.inc⟩⟩) := by
  simp [frame, step, h, initial]

theorem step_halt [DecidableEq Reg] (program : Label → Instr Reg Label) (entry : Label)
    (x : State Reg Label) (reports : Reg → Bool → Bool) (h : x.ready = true)
    (hp : program x.pc = .halt) :
    step program entry x reports = { x with
      pair := fun r => if switches x reports r then ⟨!(x.pair r).sender, .hold⟩ else x.pair r
      justStarted := false } := by
  simp [step, h, hp, nextPair]

theorem step_keeps_nonswitch [DecidableEq Reg] (program : Label → Instr Reg Label) (entry : Label)
    (x : State Reg Label) (reports : Reg → Bool → Bool) (r : Reg) (h : x.ready = true)
    (hr : switches x reports r = false) :
    (step program entry x reports).pair r = x.pair r := by
  unfold step
  simp only [h, Bool.not_true, Bool.false_eq_true, if_false]
  have keep (addr : Reg) (isDec : Bool) (p z : Label) :
      (runAddressed x (switches x reports) addr isDec p z).pair r = x.pair r := by
    cases ha : switches x reports addr <;> cases hp : x.phase <;>
      simp [runAddressed, ha, hp, nextPair, hr]
  cases program x.pc with
  | halt => simp [nextPair, hr]
  | inc addr p => exact keep addr false p p
  | dec addr p z => exact keep addr true p z

inductive Dir where
  | left | right
  deriving DecidableEq

def Dir.other : Dir → Dir
  | .left => .right
  | .right => .left

abbrev Stacks := ℕ × ℕ
def readStack : Dir → Stacks → ℕ
  | .left, (l,_) => l
  | .right, (_,r) => r

def writeStack : Dir → ℕ → Stacks → Stacks
  | .left, v, (_,r) => (v,r)
  | .right, v, (l,_) => (l,v)

def restore (dest : Dir) (scratch : ℕ) (st : Stacks) : Stacks :=
  writeStack dest (readStack dest st + scratch) st

/-- Push on the opposite side. Pop into a remainder and scratch quotient.
The pop first clears the stack that the transfer must then restore. -/
def prepare (base digit : ℕ) (dir : Dir) (st : Stacks) : Stacks × ℕ × ℕ :=
  let t := readStack dir st
  let st := writeStack dir.other (base * readStack dir.other st + digit) st
  (writeStack dir 0 st, t % base, t / base)

def move (base digit : ℕ) (dir : Dir) (st : Stacks) : Stacks × ℕ :=
  let (cleared, sym, scratch) := prepare base digit dir st
  (restore dir scratch cleared, sym)

theorem move_stack (base digit : ℕ) (dir : Dir) (st : Stacks) :
    readStack dir (move base digit dir st).1 = readStack dir st / base ∧
    readStack dir.other (move base digit dir st).1 = base * readStack dir.other st + digit ∧
    (move base digit dir st).2 = readStack dir st % base := by
  cases dir <;> simp [move, prepare, restore, Dir.other, readStack, writeStack]

-- Base five, digits x/y/z = 2/3/4. Entry (u,y) is reached from both directions.
example : move 5 2 .right (0,23) = ((2,4),3) := by decide +kernel
example : move 5 3 .right (2,4) = ((13,0),4) := by decide +kernel
example : move 5 4 .left (13,0) = ((2,4),3) := by decide +kernel
example : restore .left 4 (2,0) = (6,0) := by decide +kernel
example : restore .right 2 (0,4) = (0,6) := by decide +kernel

private def checkInstr (pc : Fin 3) : Instr (Fin 2) (Fin 3) :=
  if pc = 0 then .inc 0 2 else if pc = 2 then .dec 1 0 1 else .halt

private def checkState (pc : Fin 3) (zero : Bool) : State (Fin 2) (Fin 3) :=
  { initial pc with phase := .third, tookZero := zero }

private def checkReport (_ : Fin 2) (side : Bool) : Bool := side

-- No fallthrough: INC jumps from 0 to 2. A successful DEC jumps backward.
example : (step checkInstr 0 (checkState 0 false) checkReport).pc = 2 := by decide +kernel
example : (step checkInstr 0 (checkState 2 false) checkReport).pc = 0 := by decide +kernel
example : (step checkInstr 0 (checkState 2 true) checkReport).pc = 1 := by decide +kernel
example : (step checkInstr 0 (checkState 1 true) checkReport).pc = 1 := by decide +kernel

#print axioms frame_init
#print axioms step_halt
#print axioms step_keeps_nonswitch
#print axioms move_stack

end QueueController
