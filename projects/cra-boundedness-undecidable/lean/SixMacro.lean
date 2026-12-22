import SixTrials
import SixTable
import BinaryCRA

namespace SixMacro

open BinaryCRA (OpDFA)
open SixUpdates SixBlocks SixTrials

inductive Symbol where
  | move (j plus : Bool)
  | test (j : Bool)
  | field | slack1 | slack2 | commit | enter | close | seal | scale
  deriving DecidableEq

abbrev Flags := Bool × Bool

def getFlag (f : Flags) (j : Bool) : Bool := if j then f.2 else f.1
def putFlag (f : Flags) (j empty : Bool) : Flags := if j then (f.1, empty) else (empty, f.2)

inductive Port (n : ℕ) where
  | body (q : Fin n) (fresh : Bool)
  | drain
  deriving DecidableEq

inductive Stage where
  | fields | half | pairs
  deriving DecidableEq

inductive Phase (n : ℕ) where
  | ready (port : Port n)
  | block (port : Port n) (change : Change) (stage : Stage) (seen : Bool)
  | closeOnly | scaling | sink
  deriving DecidableEq

structure State (n : ℕ) where
  phase : Phase n
  flags : Flags
  active : Bool
  deriving DecidableEq

def initial (D : OpDFA) (a : Bool := false) : State D.size :=
  ⟨.ready (.body ⟨0, D.hpos⟩ true), (true, true), a⟩

def dead (n : ℕ) : State n × Action := (⟨.sink, (true, true), false⟩, .sink)

def advance (D : OpDFA) (st : State D.size) (s : Symbol) : State D.size × Action :=
  let f := st.flags
  let a := st.active
  match st.phase, s with
  | .ready (.body q _), .move j p =>
    (⟨.block (.body (D.step q (SixTrialSound.op j p)) false) (.body j p) .fields false, f, a⟩,
      .openBody p)
  | .ready (.body q _), .test j =>
    if getFlag f j then (⟨.ready (.body (D.step q (.zero j)) false), f, a⟩, .stay)
    else dead D.size
  | .ready (.body q _), .enter =>
    if D.accept q then (⟨.ready .drain, f, a⟩, .startDrain) else dead D.size
  | .ready (.body _ true), .seal => (⟨.scaling, f, a⟩, .stay)
  | .ready .drain, .move false false => (⟨.block .drain .drain .fields false, f, a⟩, .openDrain)
  | .ready .drain, .test false =>
    if getFlag f false then (⟨.closeOnly, f, a⟩, .stay) else dead D.size
  | .block p c .fields _, .field => (⟨.block p c .fields true, f, a⟩, .field c.j)
  | .block p c .fields seen, .slack1 | .block p c .pairs seen, .slack1 =>
    (⟨.block p c .half seen, f, a⟩, .slack c.j true a)
  | .block p c .half seen, .slack2 => (⟨.block p c .pairs seen, f, a⟩, .slack c.j false a)
  | .block p c .fields seen, .commit | .block p c .pairs seen, .commit =>
    (⟨.ready p, putFlag f c.j (!seen), a || !c.plus⟩, .commit c.j c.plus a)
  | .closeOnly, .close => (initial D a, .endTrial)
  | .scaling, .scale => (st, .scale a)
  | _, _ => dead D.size

def output {n : ℕ} (st : State n) : SixTable.Output :=
  match st.phase with
  | .scaling => .final st.active
  | .sink => .zero
  | _ => .preScale

/-- Record the action for each symbol, not the register values. -/
def play (D : OpDFA) : State D.size → List Symbol → State D.size × List Action
  | st, [] => (st, [])
  | st, s :: ss =>
    let (u, a) := advance D st s
    let (v, as) := play D u ss
    (v, a :: as)

theorem play_append (D : OpDFA) (st : State D.size) (ss ts : List Symbol) :
    play D st (ss ++ ts) =
      let (u, as) := play D st ss
      let (v, bs) := play D u ts
      (v, as ++ bs) := by
  induction ss generalizing st with
  | nil => rfl
  | cons s ss ih => simp [play, ih]

def blockTail (y s : ℕ) : List Symbol :=
  List.replicate y .field ++ repeatActions s [.slack1, .slack2] ++ [.commit]

private theorem repeat_one {α : Type} (a : α) (n : ℕ) :
    repeatActions n [a] = List.replicate n a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change [a] ++ repeatActions n [a] = List.replicate (n + 1) a
    rw [ih, List.replicate_succ]
    rfl

private theorem fields (D : OpDFA) (p : Port D.size) (c : Change) (seen : Bool)
    (f : Flags) (a : Bool) (n : ℕ) :
    play D ⟨.block p c .fields seen, f, a⟩ (List.replicate n .field) =
      (⟨.block p c .fields (seen || decide (0 < n)), f, a⟩, List.replicate n (.field c.j)) := by
  induction n generalizing seen with
  | zero => simp [play]
  | succ n ih => simp [List.replicate_succ, play, advance, ih]

private theorem slack_commit (D : OpDFA) (p : Port D.size) (c : Change) (k : Stage)
    (hk : k ≠ .half) (seen : Bool) (f : Flags) (a : Bool) (n : ℕ) :
    play D ⟨.block p c k seen, f, a⟩ (repeatActions n [.slack1, .slack2] ++ [.commit]) =
      (⟨.ready p, putFlag f c.j (!seen), a || !c.plus⟩,
        repeatActions n [.slack c.j true a, .slack c.j false a] ++ [.commit c.j c.plus a]) := by
  induction n generalizing k with
  | zero => cases k <;> simp_all [repeatActions, play, advance]
  | succ n ih =>
    cases k <;> simp_all [repeatActions, List.replicate_succ, List.flatten_cons, play, advance]

theorem play_tail (D : OpDFA) (p : Port D.size) (c : Change) (f : Flags) (a : Bool) (y s : ℕ) :
    play D ⟨.block p c .fields false, f, a⟩ (blockTail y s) =
      (⟨.ready p, putFlag f c.j (decide (y = 0)), a || !c.plus⟩,
        repeatActions y [.field c.j] ++ repeatActions s [.slack c.j true a, .slack c.j false a] ++
          [.commit c.j c.plus a]) := by
  rw [blockTail, List.append_assoc, play_append, fields]
  dsimp only
  rw [slack_commit _ _ _ _ (by decide)]
  have he : (!decide (0 < y)) = decide (y = 0) := by cases y <;> simp
  simp [he, repeat_one, List.append_assoc]

def bodyWord (b : Body) : List Symbol :=
  match b with
  | .change j p y s => .move j p :: blockTail y s
  | .test j => [.test j]

def drainWord (p : ℕ × ℕ) : List Symbol := .move false false :: blockTail p.1 p.2

def trialWord (t : Trial) : List Symbol := t.body.flatMap bodyWord ++
  [.enter] ++ t.drain.flatMap drainWord ++ [.test false, .close]

theorem play_body_change (D : OpDFA) (q : Fin D.size) (fresh : Bool) (f : Flags)
    (a j p : Bool) (y s : ℕ) :
    play D ⟨.ready (.body q fresh), f, a⟩ (bodyWord (.change j p y s)) =
      (⟨.ready (.body (D.step q (SixTrialSound.op j p)) false), putFlag f j (decide (y = 0)), a || !p⟩,
       (Change.body j p).actions a y s) := by
  simp [bodyWord, play, advance, play_tail, Change.actions, Change.beforeCommit, Change.openAct,
    Change.j, Change.plus, List.append_assoc]

theorem play_drain_change (D : OpDFA) (f : Flags) (a : Bool) (y s : ℕ) :
    play D ⟨.ready .drain, f, a⟩ (drainWord (y, s)) =
      (⟨.ready .drain, putFlag f false (decide (y = 0)), true⟩,
       Change.drain.actions a y s) := by
  simp [drainWord, play, advance, play_tail, Change.actions, Change.beforeCommit, Change.openAct,
    Change.j, Change.plus, List.append_assoc]

end SixMacro

#print axioms SixMacro.play_body_change
#print axioms SixMacro.play_drain_change
