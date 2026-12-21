import Mathlib.Computability.RegularExpressions

namespace Counter

inductive Op (ι : Type) where
  | inc (i : ι)
  | dec (i : ι)
  | zero (i : ι)
  deriving DecidableEq

abbrev Cfg (ι : Type) := ι → ℕ
abbrev Frag (ι : Type) := RegularExpression (Op ι)
abbrev atom {ι : Type} := @RegularExpression.char (Op ι)

variable {ι : Type} [DecidableEq ι]

def step : Op ι → Cfg ι → Option (Cfg ι)
  | .inc i, s => some (Function.update s i (s i + 1))
  | .dec i, s => if 0 < s i then some (Function.update s i (s i - 1)) else none
  | .zero i, s => if s i = 0 then some s else none

def run : List (Op ι) → Cfg ι → Option (Cfg ι)
  | [], s => some s
  | a :: w, s => (step a s).bind (run w)

def Runs (p : Frag ι) (s t : Cfg ι) : Prop :=
  ∃ w ∈ p.matches', run w s = some t

theorem run_append (u v : List (Op ι)) (s : Cfg ι) :
    run (u ++ v) s = (run u s).bind (run v) := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih =>
    simp only [List.cons_append, run]
    cases step a s <;> simp [ih]

theorem runs_atom (a : Op ι) (s t : Cfg ι) :
    Runs (atom a) s t ↔ step a s = some t := by
  change (∃ w : List (Op ι), w = [a] ∧ run w s = some t) ↔ _
  simp [run]

theorem runs_dec (i : ι) (s t : Cfg ι) :
    Runs (atom (.dec i)) s t ↔ 0 < s i ∧ t = Function.update s i (s i - 1) := by
  rw [runs_atom, step]
  split <;> simp_all [eq_comm]

theorem runs_zero (i : ι) (s t : Cfg ι) :
    Runs (atom (.zero i)) s t ↔ s i = 0 ∧ t = s := by
  rw [runs_atom, step]
  split <;> simp_all [eq_comm]

theorem runs_one (s t : Cfg ι) : Runs (1 : Frag ι) s t ↔ t = s := by
  simp [Runs, Language.mem_one, run, eq_comm]

theorem runs_add (p q : Frag ι) (s t : Cfg ι) :
    Runs (p + q) s t ↔ Runs p s t ∨ Runs q s t := by
  simp only [Runs, RegularExpression.matches'_add, Language.mem_add]
  constructor
  · rintro ⟨w, h | h, hw⟩
    · exact .inl ⟨w, h, hw⟩
    · exact .inr ⟨w, h, hw⟩
  · rintro (⟨w, h, hw⟩ | ⟨w, h, hw⟩)
    · exact ⟨w, .inl h, hw⟩
    · exact ⟨w, .inr h, hw⟩

theorem runs_mul (p q : Frag ι) (s t : Cfg ι) :
    Runs (p * q) s t ↔ ∃ u, Runs p s u ∧ Runs q u t := by
  simp only [Runs, RegularExpression.matches'_mul, Language.mem_mul]
  constructor
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, h⟩
    rw [run_append] at h
    cases hu : run a s with
    | none => simp [hu] at h
    | some u => exact ⟨u, ⟨a, ha, hu⟩, ⟨b, hb, by simpa [hu] using h⟩⟩
  · rintro ⟨u, ⟨a, ha, hu⟩, b, hb, ht⟩
    exact ⟨a ++ b, ⟨a, ha, b, hb, rfl⟩, by simp [run_append, hu, ht]⟩

theorem runs_pow_succ (p : Frag ι) (n : ℕ) (s t : Cfg ι) :
    Runs (p ^ (n + 1)) s t ↔ ∃ u, Runs (p ^ n) s u ∧ Runs p u t := by
  exact runs_mul (p ^ n) p s t

theorem runs_star (p : Frag ι) (s t : Cfg ι) :
    Runs p.star s t ↔ ∃ n : ℕ, Runs (p ^ n) s t := by
  simp only [Runs, RegularExpression.matches'_star, RegularExpression.matches'_pow,
    Language.mem_kstar, Language.mem_pow]
  constructor
  · rintro ⟨w, ⟨ws, he, hw⟩, hr⟩
    exact ⟨ws.length, w, ⟨ws, he, rfl, hw⟩, hr⟩
  · rintro ⟨_, w, ⟨ws, he, _, hw⟩, hr⟩
    exact ⟨w, ⟨ws, he, hw⟩, hr⟩

theorem runs_inc_pow (i : ι) (n : ℕ) (s t : Cfg ι) :
    Runs (atom (.inc i) ^ n) s t ↔ t = Function.update s i (s i + n) := by
  induction n generalizing t with
  | zero =>
    change Runs (1 : Frag ι) s t ↔ _
    simpa using runs_one s t
  | succ n ih =>
    simp only [runs_pow_succ, ih, runs_atom, step, Option.some.injEq]
    have h : Function.update (Function.update s i (s i + n)) i
        (Function.update s i (s i + n) i + 1) = Function.update s i (s i + (n + 1)) := by
      funext j
      by_cases hj : j = i <;> simp [hj, Function.update, Nat.add_assoc]
    constructor
    · rintro ⟨_, rfl, ht⟩
      exact ht.symm.trans h
    · intro ht
      exact ⟨_, rfl, h.trans ht.symm⟩

def batch (i j : ι) (k : ℕ) : Frag ι := atom (.dec i) * atom (.inc j) ^ k

def moveState (s : Cfg ι) (i j : ι) (k n : ℕ) : Cfg ι :=
  fun x => if x = i then s i - n else if x = j then s j + k * n else s x

theorem moveState_zero (s : Cfg ι) (i j : ι) (k : ℕ) :
    moveState s i j k 0 = s := by
  funext x
  simp only [moveState, Nat.sub_zero, Nat.mul_zero, Nat.add_zero]
  split
  · next h => rw [h]
  · split
    · next h => rw [h]
    · rfl

theorem moveState_succ (s : Cfg ι) {i j : ι} (hij : i ≠ j) (k n : ℕ) :
    moveState (moveState s i j k n) i j k 1 = moveState s i j k (n + 1) := by
  funext x
  by_cases hi : x = i
  · simp [hi, moveState, Nat.sub_sub]
  · by_cases hj : x = j
    · simp [hj, moveState, Ne.symm hij, Nat.mul_succ, Nat.add_assoc]
    · simp [hi, hj, moveState]

theorem runs_batch (s t : Cfg ι) {i j : ι} (hij : i ≠ j) (k : ℕ) :
    Runs (batch i j k) s t ↔ 0 < s i ∧ t = moveState s i j k 1 := by
  simp only [batch, runs_mul, runs_dec, runs_inc_pow]
  have he : Function.update (Function.update s i (s i - 1)) j
      (Function.update s i (s i - 1) j + k) = moveState s i j k 1 := by
    funext x
    by_cases hi : x = i <;> by_cases hj : x = j <;>
      simp_all [Function.update, moveState]
  constructor
  · rintro ⟨_, ⟨hp, rfl⟩, ht⟩
    exact ⟨hp, ht.trans he⟩
  · rintro ⟨hp, ht⟩
    exact ⟨_, ⟨hp, rfl⟩, ht.trans he.symm⟩

theorem runs_batch_pow (s t : Cfg ι) {i j : ι} (hij : i ≠ j) (k n : ℕ) :
    Runs (batch i j k ^ n) s t ↔ n ≤ s i ∧ t = moveState s i j k n := by
  induction n generalizing t with
  | zero => change Runs (1 : Frag ι) s t ↔ _; simp [runs_one, moveState_zero]
  | succ n ih =>
    simp only [runs_pow_succ, ih, runs_batch _ _ hij]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩, hp, ht⟩
      exact ⟨by simp [moveState] at hp; omega, ht.trans (moveState_succ s hij k n)⟩
    · rintro ⟨hp, ht⟩
      exact ⟨_, ⟨by omega, rfl⟩, by simp [moveState]; omega,
        ht.trans (moveState_succ s hij k n).symm⟩

/-- Drain counter `i`. For each unit drained, add `k` units to counter `j`. -/
def transfer (i j : ι) (k : ℕ) : Frag ι := (batch i j k).star * atom (.zero i)

theorem runs_transfer (s t : Cfg ι) {i j : ι} (hij : i ≠ j) (k : ℕ) :
    Runs (transfer i j k) s t ↔ t = moveState s i j k (s i) := by
  simp only [transfer, runs_mul, runs_star, runs_batch_pow _ _ hij, runs_zero]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, hz, rfl⟩
    simp [moveState] at hz
    have he : n = s i := by omega
    rw [he]
  · rintro rfl
    exact ⟨_, ⟨s i, le_rfl, rfl⟩, by simp [moveState], rfl⟩

theorem transfer_control :
    Runs (transfer false true 2) (fun b => if b then 1 else 3) (fun b => if b then 7 else 0) := by
  rw [runs_transfer _ _ (by decide)]
  funext b
  cases b <;> decide

theorem transfer_short_rejected :
    ¬ Runs (transfer false true 2) (fun b => if b then 1 else 3) (fun b => if b then 5 else 1) := by
  rw [runs_transfer _ _ (by decide)]
  intro h
  have hx := congrFun h false
  simp [moveState] at hx

end Counter

#print axioms Counter.runs_transfer
#print axioms Counter.transfer_control
#print axioms Counter.transfer_short_rejected
