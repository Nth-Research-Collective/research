import Counter
import Mathlib.Tactic.Linarith

namespace SixTrialSound

abbrev Store := Bool → ℤ
abbrev State := Store × Counter.Cfg Bool

def start : State := (fun _ => 0, fun _ => 0)

def delta (plus : Bool) : ℤ := if plus then 1 else -1

def op (i plus : Bool) : Counter.Op Bool := if plus then .inc i else .dec i

def bump (p : State) (i : Bool) (d : ℤ) (y : ℕ) : State :=
  (Function.update p.1 i (p.1 i + d), Function.update p.2 i y)

def excess (U : ℤ) (p : State) (i : Bool) : ℤ := (p.2 i : ℤ) - U * p.1 i

/-- The inequalities extracted from the positive group checks. The state keeps
    the logical fields, even if the physical counter-1 register is reused. -/
inductive Fits (U : ℤ) : State → List (Counter.Op Bool) → State → ℕ → Prop
  | nil (p : State) : Fits U p [] p 0
  | change {p q w i plus} {y s t : ℕ} :
      (y : ℤ) ≤ (p.2 i : ℤ) + U * delta plus + s →
      Fits U (bump p i (delta plus) y) w q t →
      Fits U p (op i plus :: w) q (s + t)
  | zero {p q w i t} : p.2 i = 0 → Fits U p w q t →
      Fits U p (.zero i :: w) q t

private theorem bump_excess {U : ℤ} {p : State} {i plus : Bool} {y s : ℕ}
    (hy : (y : ℤ) ≤ (p.2 i : ℤ) + U * delta plus + s) (j : Bool) :
    excess U (bump p i (delta plus) y) j ≤ excess U p j + s := by
  by_cases hij : j = i
  · subst j
    simp only [excess, bump, Function.update_self, mul_add]
    linarith
  · simp only [excess, bump, Function.update_of_ne hij]
    omega

theorem Fits.telescope {U : ℤ} {p q : State} {w : List (Counter.Op Bool)} {s : ℕ}
    (h : Fits U p w q s) (j : Bool) : excess U q j ≤ excess U p j + s := by
  induction h with
  | nil => omega
  | change hy _ ih =>
    have hb := bump_excess hy j
    push_cast
    omega
  | zero _ _ ih => exact ih

private theorem nonneg_of_excess {U B : ℤ} {p : State} {i : Bool}
    (hu : 0 ≤ U) (hb : B < U) (h : excess U p i ≤ B) : 0 ≤ p.1 i := by
  by_contra! hn
  have hm := mul_le_mul_of_nonneg_left (show p.1 i ≤ -1 by omega) hu
  have hx : (0 : ℤ) ≤ (p.2 i : ℤ) := by omega
  simp only [mul_neg_one] at hm
  unfold excess at h
  linarith

def natStore (p : State) : Counter.Cfg Bool := fun i => (p.1 i).toNat

private theorem step_bump {p : State} {i plus : Bool} {y : ℕ}
    (hp : 0 ≤ p.1 i) (hq : 0 ≤ (bump p i (delta plus) y).1 i) :
    Counter.step (op i plus) (natStore p) = some (natStore (bump p i (delta plus) y)) := by
  cases plus
  · have hpi : 0 < natStore p i := by
      simp [bump, delta] at hq
      unfold natStore
      omega
    simp only [op, Bool.false_eq_true, ite_false, Counter.step, ite_eq_left hpi,
      Option.some.injEq]
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self, natStore, bump, delta, Bool.false_eq_true, ite_false]
      omega
    · simp [natStore, bump, Function.update_of_ne hj]
  · simp only [op, ite_true, Counter.step, Option.some.injEq]
    funext j
    by_cases hj : j = i
    · subst j
      simp only [natStore, bump, delta, ite_true, Function.update_self]
      omega
    · simp [natStore, bump, Function.update_of_ne hj]

/-- With zero terminal counters, the remaining slack is too small to
    erase a false zero test. A prefix bound also rules out underflow. -/
theorem Fits.run_of_final_zero {U : ℤ} {p q : State} {w : List (Counter.Op Bool)} {s : ℕ}
    (h : Fits U p w q s) (hu : 0 ≤ U) (hq : ∀ i, q.1 i = 0) (B : ℤ)
    (hBn : 0 ≤ B) (hB : B + s < U) (hp : ∀ i, excess U p i ≤ B) :
    Counter.run w (natStore p) = some (natStore q) := by
  induction h generalizing B with
  | nil => rfl
  | @change p q w i plus y s t hy ht ih =>
    have hm (j) : excess U (bump p i (delta plus) y) j ≤ B + s := by
      have h := bump_excess hy j
      have hj := hp j
      omega
    have hBs : B + s + t < U := by push_cast at hB; omega
    have hstep := step_bump (nonneg_of_excess hu (by omega) (hp i))
      (nonneg_of_excess hu (by omega) (hm i)) (y := y)
    rw [Counter.run, hstep]
    exact ih hq (B + s) (by omega) hBs hm
  | @zero p q w i t hx ht ih =>
    have hb := ht.telescope i
    have hqi : 0 ≤ excess U q i := by simp [excess, hq i]
    have hpi : 0 ≤ p.1 i := nonneg_of_excess hu (by omega) (hp i)
    have haz : p.1 i = 0 := by
      by_contra! hn
      have hm := mul_le_mul_of_nonneg_left (show 1 ≤ p.1 i by omega) hu
      simp only [mul_one] at hm
      simp only [excess, hx, Nat.cast_zero, zero_sub] at hb hqi
      linarith
    simpa [Counter.run, Counter.step, natStore, haz] using ih hq B hBn hB hp

/-- A checked trial starts at zero. Its signed total increment is never
    negative. A zero total increment certifies a legal return to zero. -/
theorem trial_sound {U : ℤ} {q : State} {w : List (Counter.Op Bool)} {s : ℕ}
    (h : Fits U start w q s) (hs : (s : ℤ) < U) :
    0 ≤ q.1 false + q.1 true ∧
    (q.1 false + q.1 true = 0 → Counter.run w (fun _ => 0) = some (fun _ => 0)) := by
  have hu : 0 ≤ U := by omega
  have hq (i) : 0 ≤ q.1 i :=
    nonneg_of_excess hu hs (by simpa [start, excess] using h.telescope i)
  refine ⟨add_nonneg (hq false) (hq true), fun hz => ?_⟩
  have hzero (i : Bool) : q.1 i = 0 := by
    cases i <;> have := hq false <;> have := hq true <;> omega
  have hr := h.run_of_final_zero hu hzero 0 (by omega) (by simpa) (by simp [start, excess])
  have hstart : natStore start = fun _ => 0 := rfl
  have hend : natStore q = fun _ => 0 := funext fun j => by simp [natStore, hzero j]
  rwa [hstart, hend] at hr

end SixTrialSound

#print axioms SixTrialSound.trial_sound
