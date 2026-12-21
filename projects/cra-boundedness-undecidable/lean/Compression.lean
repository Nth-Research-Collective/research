import FiniteCounters
import Division
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Algebra.BigOperators.Associated

namespace Counter

open scoped BigOperators

abbrev Primes (n : ℕ) := Fin n → ℕ

def encodeStore {n : ℕ} (P : Primes n) (s : Cfg (Fin n)) : ℕ := ∏ i, P i ^ s i

theorem encode_update {n : ℕ} (P : Primes n) (s : Cfg (Fin n)) (i : Fin n) (v : ℕ) :
    encodeStore P (Function.update s i v) = P i ^ v * ∏ j ∈ Finset.univ.erase i, P j ^ s j := by
  unfold encodeStore
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]

theorem encode_inc {n : ℕ} (P : Primes n) (s : Cfg (Fin n)) (i : Fin n) :
    encodeStore P (Function.update s i (s i + 1)) = P i * encodeStore P s := by
  have h := encode_update P s i (s i)
  rw [Function.update_eq_self] at h
  rw [encode_update, h, pow_succ]
  ac_rfl

theorem prime_dvd_encode {n : ℕ} {P : Primes n} (hp : ∀ i, (P i).Prime)
    (hi : Function.Injective P) (s : Cfg (Fin n)) (i : Fin n) :
    P i ∣ encodeStore P s ↔ 0 < s i := by
  constructor
  · intro h
    obtain ⟨j, _, hj⟩ := ((hp i).prime.dvd_finsetProd_iff (fun j => P j ^ s j)).mp h
    have e : i = j := hi ((Nat.prime_dvd_prime_iff_eq (hp i) (hp j)).mp ((hp i).dvd_of_dvd_pow hj))
    subst j
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero, pow_zero] at hj
    exact (hp i).ne_one (Nat.dvd_one.mp hj)
  · intro h
    have e := encode_update P s i (s i)
    rw [Function.update_eq_self] at e
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_pow_self _ (Nat.ne_of_gt h)) _

def multiply (p : ℕ) : Frag Bool := transfer false true p * transfer true false 1

theorem runs_multiply (p x : ℕ) (t : Two) :
    Runs (multiply p) (pairStore x 0) t ↔ t = pairStore (p * x) 0 := by
  have h : moveState (pairStore x 0) false true p x = pairStore 0 (p * x) := by
    funext b
    cases b <;> simp [moveState]
  simp [multiply, runs_mul, runs_transfer _ _ (by decide : false ≠ true), h, runs_physical_transfer]

def opFragment {n : ℕ} (P : Primes n) : Op (Fin n) → Frag Bool
  | .inc i => multiply (P i)
  | .dec i => exactDivision (P i)
  | .zero i => notDivisible (P i)

def packed {n : ℕ} (P : Primes n) (s : Cfg (Fin n)) : Two := pairStore (encodeStore P s) 0

def Sim {ι : Type} [DecidableEq ι] (E : Cfg ι → Two) (p : Frag ι) (q : Frag Bool) : Prop :=
  ∀ s u, Runs q (E s) u ↔ ∃ t, Runs p s t ∧ u = E t

theorem macro_sim {n : ℕ} {P : Primes n} (hp : ∀ i, (P i).Prime) (hi : Function.Injective P)
    (a : Op (Fin n)) : Sim (packed P) (atom a) (opFragment P a) := by
  intro s u
  cases a with
  | inc i => simp [opFragment, packed, runs_multiply, runs_atom, step, encode_inc, eq_comm]
  | dec i =>
    have hmod : encodeStore P s % P i = 0 ↔ 0 < s i :=
      Nat.dvd_iff_mod_eq_zero.symm.trans (prime_dvd_encode hp hi s i)
    rw [opFragment, packed, runs_exactDivision _ _ (hp i).pos]
    simp only [runs_dec, hmod]
    by_cases h : 0 < s i
    · let v := Function.update s i (s i - 1)
      have hu : Function.update v i (v i + 1) = s := by
        have hz : s i - 1 + 1 = s i := by omega
        simp [v, Function.update_idem, hz]
      have he : encodeStore P s = P i * encodeStore P v := by rw [← encode_inc, hu]
      have hdiv := Nat.div_eq_of_eq_mul_right (hp i).pos he
      simp [h, packed, hdiv, v]
    · simp [h]
  | zero i =>
    have hmod : encodeStore P s % P i ≠ 0 ↔ s i = 0 := by
      simp only [Ne, ← Nat.dvd_iff_mod_eq_zero, prime_dvd_encode hp hi]
      omega
    rw [opFragment, packed, runs_notDivisible _ _ (hp i).pos, hmod]
    simp [runs_zero, packed, and_assoc]

variable {ι : Type} [DecidableEq ι] {E : Cfg ι → Two}

theorem sim_one : Sim E 1 1 := by
  intro s u
  simp [runs_one]

theorem Sim.mul {p r : Frag ι} {q v : Frag Bool} (hp : Sim E p q) (hr : Sim E r v) :
    Sim E (p * r) (q * v) := by
  intro s u
  simp only [runs_mul]
  constructor
  · rintro ⟨w, h₁, h₂⟩
    obtain ⟨a, ha, rfl⟩ := (hp s w).mp h₁
    obtain ⟨b, hb, rfl⟩ := (hr a u).mp h₂
    exact ⟨b, ⟨a, ha, hb⟩, rfl⟩
  · rintro ⟨b, ⟨a, ha, hb⟩, rfl⟩
    exact ⟨E a, (hp s _).mpr ⟨a, ha, rfl⟩, (hr a _).mpr ⟨b, hb, rfl⟩⟩

theorem Sim.pow {p : Frag ι} {q : Frag Bool} (h : Sim E p q) (n : ℕ) : Sim E (p ^ n) (q ^ n) := by
  induction n with
  | zero => exact sim_one
  | succ n ih => exact ih.mul h

def substitute (M : Op ι → Frag Bool) : Frag ι → Frag Bool
  | .zero => 0
  | .epsilon => 1
  | .char a => M a
  | .plus p q => substitute M p + substitute M q
  | .comp p q => substitute M p * substitute M q
  | .star p => (substitute M p).star

theorem substitute_sim (M : Op ι → Frag Bool) (hM : ∀ a, Sim E (atom a) (M a)) (p : Frag ι) :
    Sim E p (substitute M p) := by
  induction p with
  | zero => intro s u; simp [substitute, Runs]
  | epsilon => exact sim_one
  | char a => exact hM a
  | plus p q hp hq =>
    intro s u
    change Runs (substitute M p + substitute M q) (E s) u ↔ ∃ t, Runs (p + q) s t ∧ u = E t
    simp only [runs_add, hp s u, hq s u, or_and_right, exists_or]
  | comp p q hp hq => exact hp.mul hq
  | star p hp =>
    intro s u
    change Runs (substitute M p).star (E s) u ↔ ∃ t, Runs p.star s t ∧ u = E t
    have h (k : ℕ) := (hp.pow k) s u
    simp only [runs_star, h]
    constructor
    · rintro ⟨k, t, ht, e⟩
      exact ⟨t, ⟨k, ht⟩, e⟩
    · rintro ⟨t, ⟨k, ht⟩, e⟩
      exact ⟨k, t, ht, e⟩

noncomputable def firstPrimes (n : ℕ) : Primes n := fun i => Nat.nth Nat.Prime i.val

theorem encode_input (n : ℕ) (hn : 0 < n) (e : ℕ) :
    encodeStore (firstPrimes n) (restrict (codeStore e)) = 2 ^ e := by
  unfold encodeStore
  rw [Finset.prod_eq_single (⟨0, hn⟩ : Fin n)]
  · simp [firstPrimes, codeStore, Nat.nth_prime_zero_eq_two]
  · intro i _ hi
    have hz : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [codeStore, hz]
  · simp

theorem two_counter_halting : ∃ p : Frag Bool, ∀ e : Nat.Partrec.Code,
    (∃ t, Runs ((atom (.inc false) ^ (2 ^ Encodable.encode e)) * p) (pairStore 0 0) t) ↔
      (e.eval 0).Dom := by
  obtain ⟨n, hn, p, hp⟩ := finite_halting_fragment
  let P := firstPrimes n
  have hP (i : Fin n) : (P i).Prime := Nat.prime_nth_prime i.val
  have hI : Function.Injective P := fun _ _ h => Fin.ext (Nat.nth_injective Nat.infinite_setOfPred_prime h)
  let q := substitute (opFragment P) p
  have hq : Sim (packed P) p q := substitute_sim _ (macro_sim hP hI) p
  refine ⟨q, fun e => ?_⟩
  let s : Cfg (Fin n) := restrict (codeStore (Encodable.encode e))
  have hzero : packed P s = pairStore (2 ^ Encodable.encode e) 0 := by
    simp only [packed, P, s, encode_input n hn]
  have hload (v : Two) : Runs (atom (.inc false) ^ (2 ^ Encodable.encode e)) (pairStore 0 0) v ↔
      v = packed P s := by
    simp [runs_inc_pow, hzero]
  have he : (∃ u, Runs q (packed P s) u) ↔ ∃ t, Runs p s t := by
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨t, ht, _⟩ := (hq s u).mp hu
      exact ⟨t, ht⟩
    · rintro ⟨t, ht⟩
      exact ⟨packed P t, (hq s _).mpr ⟨t, ht, rfl⟩⟩
  rw [← he.trans (hp e)]
  simp [runs_mul, hload]

theorem substitution_controls :
    let P : Primes 1 := fun _ => 2
    Runs (substitute (opFragment P) (1 : Frag (Fin 1))) (pairStore 2 0) (pairStore 2 0) ∧
    Runs (substitute (opFragment P) (atom (.inc 0)).star) (pairStore 2 0) (pairStore 8 0) ∧
    ¬ Runs (substitute (opFragment P) (atom (.zero 0))) (pairStore 2 0) (pairStore 2 0) := by
  dsimp only
  refine ⟨(runs_one _ _).mpr rfl, ?_, ?_⟩
  · change Runs (multiply 2).star (pairStore 2 0) (pairStore 8 0)
    have h : Runs (multiply 2 ^ (0 + 1)) (pairStore 2 0) (pairStore 4 0) :=
      (runs_pow_succ _ 0 _ _).mpr ⟨_, (runs_one _ _).mpr rfl, (runs_multiply 2 2 _).mpr rfl⟩
    exact (runs_star _ _ _).mpr ⟨2, (runs_pow_succ _ 1 _ _).mpr
      ⟨pairStore 4 0, h, (runs_multiply 2 4 _).mpr rfl⟩⟩
  · change ¬ Runs (notDivisible 2) (pairStore 2 0) (pairStore 2 0)
    simp [runs_notDivisible 2 2 (by decide)]

end Counter

#print axioms Counter.prime_dvd_encode
#print axioms Counter.substitute_sim
#print axioms Counter.two_counter_halting
#print axioms Counter.substitution_controls
