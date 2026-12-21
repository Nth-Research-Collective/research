import Counter

namespace Counter

theorem runs_dec_pow {ι : Type} [DecidableEq ι] (i : ι) (n : ℕ) (s t : Cfg ι) :
    Runs (atom (.dec i) ^ n) s t ↔ n ≤ s i ∧ t = Function.update s i (s i - n) := by
  induction n generalizing t with
  | zero =>
    change Runs (1 : Frag ι) s t ↔ _
    simp [runs_one]
  | succ n ih =>
    simp only [runs_pow_succ, ih, runs_dec]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩, hp, rfl⟩
      simp only [Function.update_self] at hp
      exact ⟨by omega, by simp [Function.update_idem, Nat.sub_sub]⟩
    · rintro ⟨hn, rfl⟩
      refine ⟨_, ⟨by omega, rfl⟩, ?_, ?_⟩
      · simp only [Function.update_self]
        omega
      · simp [Function.update_idem, Nat.sub_sub]

abbrev Two := Cfg Bool

def pairStore (x y : ℕ) : Two := fun b => if b then y else x

@[simp] theorem pairStore_false (x y : ℕ) : pairStore x y false = x := rfl
@[simp] theorem pairStore_true (x y : ℕ) : pairStore x y true = y := rfl

@[simp] theorem pairStore_update_false (x y z : ℕ) :
    Function.update (pairStore x y) false z = pairStore z y := by
  funext b
  cases b <;> simp

@[simp] theorem pairStore_update_true (x y z : ℕ) :
    Function.update (pairStore x y) true z = pairStore x z := by
  funext b
  cases b <;> simp

def divGroup (p : ℕ) : Frag Bool := atom (.dec false) ^ p * atom (.inc true)

theorem runs_divGroup (p x y : ℕ) (t : Two) :
    Runs (divGroup p) (pairStore x y) t ↔ p ≤ x ∧ t = pairStore (x - p) (y + 1) := by
  simp only [divGroup, runs_mul, runs_dec_pow, pairStore_false, pairStore_update_false,
    runs_atom, step, Option.some.injEq]
  constructor
  · rintro ⟨_, ⟨hp, rfl⟩, ht⟩
    exact ⟨hp, by simpa using ht.symm⟩
  · rintro ⟨hp, rfl⟩
    exact ⟨_, ⟨hp, rfl⟩, by simp⟩

theorem runs_divGroups (p x y k : ℕ) (t : Two) :
    Runs (divGroup p ^ k) (pairStore x y) t ↔ p * k ≤ x ∧ t = pairStore (x - p * k) (y + k) := by
  induction k generalizing t with
  | zero =>
    change Runs (1 : Frag Bool) (pairStore x y) t ↔ _
    simp [runs_one]
  | succ k ih =>
    simp only [runs_pow_succ, ih, Nat.mul_succ]
    constructor
    · rintro ⟨_, ⟨_, rfl⟩, h⟩
      obtain ⟨hk, rfl⟩ := (runs_divGroup ..).mp h
      exact ⟨by omega, by simp [Nat.sub_sub, Nat.add_assoc]⟩
    · rintro ⟨hk, rfl⟩
      refine ⟨pairStore (x - p * k) (y + k), ⟨by omega, rfl⟩, (runs_divGroup ..).mpr ?_⟩
      exact ⟨by omega, by simp [Nat.sub_sub, Nat.add_assoc]⟩

def divPrefix (p r : ℕ) : Frag Bool :=
  (divGroup p).star * atom (.dec false) ^ r * atom (.zero false)

theorem runs_divPrefix (p r x y : ℕ) (hr : r < p) (t : Two) :
    Runs (divPrefix p r) (pairStore x y) t ↔ x % p = r ∧ t = pairStore 0 (y + x / p) := by
  simp only [divPrefix, runs_mul, runs_star, runs_divGroups, runs_dec_pow, runs_zero]
  constructor
  · rintro ⟨_, ⟨_, ⟨k, hk, rfl⟩, hd, rfl⟩, hz, rfl⟩
    simp only [pairStore_false, Function.update_self] at hd hz
    have he : x = p * k + r := by omega
    have hq : x / p = k := by rw [he, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hr, Nat.add_zero]
    exact ⟨by rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hr], by
      simp only [pairStore_false, pairStore_update_false, hz, hq]⟩
  · rintro ⟨hm, rfl⟩
    have he := Nat.mod_add_div x p
    rw [hm] at he
    refine ⟨pairStore ((x - p * (x / p)) - r) (y + x / p),
      ⟨pairStore (x - p * (x / p)) (y + x / p), ⟨x / p, by omega, rfl⟩, ?_, ?_⟩,
      ?_, ?_⟩
    · simp only [pairStore_false]
      omega
    · simp
    · simp only [pairStore_false]
      omega
    · rw [show x - p * (x / p) - r = 0 by omega]

theorem runs_physical_transfer (x y k : ℕ) (t : Two) :
    Runs (transfer true false k) (pairStore x y) t ↔ t = pairStore (x + k * y) 0 := by
  rw [runs_transfer _ _ (by decide : true ≠ false)]
  have h : moveState (pairStore x y) true false k y = pairStore (x + k * y) 0 := by
    funext b
    cases b <;> simp [moveState]
  simp only [pairStore_true, h]

def exactDivision (p : ℕ) : Frag Bool := divPrefix p 0 * transfer true false 1

theorem runs_exactDivision (p x : ℕ) (hp : 0 < p) (t : Two) :
    Runs (exactDivision p) (pairStore x 0) t ↔ x % p = 0 ∧ t = pairStore (x / p) 0 := by
  simp [exactDivision, runs_mul, runs_divPrefix p 0 x 0 hp, runs_physical_transfer]

def remainderBranch (p r : ℕ) : Frag Bool :=
  divPrefix p r * transfer true false p * atom (.inc false) ^ r

theorem runs_remainderBranch (p r x : ℕ) (hr : r < p) (t : Two) :
    Runs (remainderBranch p r) (pairStore x 0) t ↔ x % p = r ∧ t = pairStore x 0 := by
  simp only [remainderBranch, runs_mul, runs_divPrefix p r x 0 hr, Nat.zero_add]
  have he (hm : x % p = r) : p * (x / p) + r = x := by
    simpa [hm, Nat.add_comm] using Nat.mod_add_div x p
  constructor
  · rintro ⟨_, ⟨_, ⟨hm, rfl⟩, h⟩, hg⟩
    rw [(runs_physical_transfer ..).mp h, Nat.zero_add] at hg
    simpa only [runs_inc_pow, pairStore_false, pairStore_update_false, he hm, hm, true_and] using hg
  · rintro ⟨hm, rfl⟩
    refine ⟨pairStore (p * (x / p)) 0, ⟨_, ⟨hm, rfl⟩, ?_⟩, ?_⟩
    · simp [runs_physical_transfer]
    · simp [runs_inc_pow, he hm]

def notDivisible (p : ℕ) : Frag Bool :=
  ((List.range p).filter (fun r => 0 < r)).foldr (fun r q => remainderBranch p r + q) 0

theorem runs_notDivisible (p x : ℕ) (hp : 0 < p) (t : Two) :
    Runs (notDivisible p) (pairStore x 0) t ↔ x % p ≠ 0 ∧ t = pairStore x 0 := by
  have h (R : List ℕ) (hR : ∀ r ∈ R, r < p) :
      Runs (R.foldr (fun r q => remainderBranch p r + q) 0) (pairStore x 0) t ↔
        x % p ∈ R ∧ t = pairStore x 0 := by
    induction R with
    | nil => simp [Runs, RegularExpression.matches'_zero]
    | cons a R ih =>
      simp only [List.foldr_cons, runs_add, runs_remainderBranch p a x (hR a (by simp)),
        ih (fun r hr => hR r (by simp [hr])), List.mem_cons, or_and_right]
  unfold notDivisible
  rw [h _ (by simp +contextual)]
  simp [Nat.mod_lt x hp, Nat.pos_iff_ne_zero]

theorem division_controls : Runs (exactDivision 3) (pairStore 6 0) (pairStore 2 0) ∧
    (¬ ∃ t, Runs (exactDivision 3) (pairStore 7 0) t) ∧
    Runs (notDivisible 3) (pairStore 7 0) (pairStore 7 0) := by
  simp [runs_exactDivision 3 _ (by decide), runs_notDivisible 3 _ (by decide)]

end Counter

#print axioms Counter.runs_exactDivision
#print axioms Counter.runs_notDivisible
#print axioms Counter.division_controls
