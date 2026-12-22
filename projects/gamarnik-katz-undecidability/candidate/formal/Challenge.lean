import Mathlib.Computability.Reduce
import Mathlib.Computability.RE

/-! Frozen model for empty-start boundedness. No construction is imported. -/
namespace Challenge

/-- A clock scale, a list of (station, service ticks), and a list of
    (arrival phase, route). The class list index is the priority rank. -/
abbrev Network := ℕ × List (ℕ × ℕ) × List (ℕ × List ℕ)

abbrev Job := List ℕ

def Network.period (N : Network) : ℕ := 18 * N.1
def Network.station (N : Network) (c : ℕ) : ℕ := (N.2.1[c]?.getD (0, 0)).1
def Network.service (N : Network) (c : ℕ) : ℕ := (N.2.1[c]?.getD (0, 0)).2
def Network.stations (N : Network) : List ℕ := (N.2.1.map Prod.fst).eraseDups

/-- Full route work per period, with repeated visits counted separately. -/
def Network.work (N : Network) (s : ℕ) : ℕ :=
  (N.2.2.map fun (_, route) =>
    (route.map fun c => if N.station c == s then N.service c else 0).sum).sum

def Network.admissible (N : Network) : Bool :=
  0 < N.1 && N.2.1.all (fun (_, d) => 0 < d) &&
  N.2.2.all (fun (t, route) =>
    t < N.period && !route.isEmpty && route.all (· < N.2.1.length)) &&
  N.stations.all (fun s => 100 * N.work s ≤ 89 * N.period)

inductive EventOrder where
  | arrivalsFirst
  | oldWaitersFirst
  deriving DecidableEq

structure Service where
  station : ℕ
  job : Job
  remaining : ℕ
  deriving DecidableEq

structure State where
  phase : ℕ
  waiting : List Job
  serving : List Service
  deriving DecidableEq

def State.population (x : State) : ℕ := x.waiting.length + x.serving.length

def empty : State := ⟨0, [], []⟩

def admit (N : Network) (s : ℕ) (waiting : List Job) : Option (ℕ × Job) :=
  waiting.foldl (fun best job => match job with
    | [] => best
    | c :: _ =>
      if N.station c = s then
        match best with
        | none => some (c, job)
        | some (d, _) => if c < d then some (c, job) else best
      else best) none

def dispatch (N : Network) (waiting : List Job) (serving : List Service) :
    List Job × List Service :=
  N.stations.foldl (fun (w, a) s =>
    if a.any (fun x => x.station == s) then (w, a)
    else match admit N s w with
    | none => (w, a)
    | some (c, job) => (w.erase job, a ++ [⟨s, job, N.service c⟩])) (waiting, serving)

/-- Process the next tick, with active residuals measured at the preceding tick.
    Routed arrivals use the order of `stations`. External arrivals use the
    order of the stream list. Old waiters precede new arrivals in a class. -/
def step (N : Network) (order : EventOrder) (x : State) : State :=
  let ongoing := (x.serving.filter (fun a => 1 < a.remaining)).map
    (fun a => { a with remaining := a.remaining - 1 })
  let routed := N.stations.filterMap fun s => do
    let a ← x.serving.find? (fun a => a.station == s && a.remaining == 1)
    if a.job.tail.isEmpty then none else some a.job.tail
  let external := (N.2.2.filter (fun (t, _) => t == x.phase)).map Prod.snd
  let (q, busy) := match order with
    | .arrivalsFirst => (x.waiting, ongoing)
    | .oldWaitersFirst => dispatch N x.waiting ongoing
  let (q', busy') := dispatch N (q ++ routed ++ external) busy
  ⟨(x.phase + 1) % N.period, q', busy'⟩

def trajectory (N : Network) (order : EventOrder) (t : ℕ) : State :=
  (step N order)^[t + 1] empty

def bounded (N : Network) (order : EventOrder) : Prop :=
  ∃ B : ℕ, ∀ t : ℕ, (trajectory N order t).population ≤ B

def stableInstance (order : EventOrder) (N : Network) : Prop :=
  N.admissible = true ∧ bounded N order

/-- Recursive enumerability for either convention and a single reduction valid
    for both. The reduction always produces an admissible network. -/
def frozen : Prop :=
  (∀ order, REPred (stableInstance order)) ∧
  ∀ (p : ℕ → Prop), REPred p →
    ∃ f : ℕ → Network, Computable f ∧
      ∀ n, (f n).admissible = true ∧ ∀ order, (p n ↔ bounded (f n) order)

/-- Two classes compete at station 0. One route continues to station 1.
    At station 0 the load is exactly 89/100. -/
def witness : Network := (50, [(0, 800), (0, 1), (1, 1)], [(0, [1, 2]), (0, [0])])

example : witness.admissible = true := by decide
example : 100 * witness.work 0 = 89 * witness.period := by decide
example : (trajectory witness .arrivalsFirst 0).serving = [⟨0, [0], 800⟩] := by decide
example : (trajectory witness .oldWaitersFirst 0).population = 2 := by decide

end Challenge
