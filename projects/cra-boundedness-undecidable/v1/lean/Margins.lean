import Counter
import Mathlib.Tactic.Ring

namespace Margins

open Counter (Op Cfg step run)

def origin : Cfg Bool := fun _ => 0

def delta : Op Bool → Bool → ℤ
  | .inc i, j => if j = i then 1 else 0
  | .dec i, j => if j = i then -1 else 0
  | .zero _, _ => 0

def guard : Op Bool → Cfg Bool → Prop
  | .zero i, x => x i = 0
  | _, _ => True

theorem step_iff (a : Op Bool) (c d : Cfg Bool) : step a c = some d ↔
    guard a c ∧ ∀ i, (d i : ℤ) = (c i : ℤ) + delta a i := by
  cases a with
  | inc i =>
    simp only [Counter.step, Option.some.injEq, guard, true_and, delta]
    constructor
    · rintro rfl j
      by_cases h : j = i <;> simp [h]
    · intro h
      funext j
      by_cases e : j = i <;> specialize h j <;> simp [e] at h ⊢ <;> omega
  | dec i =>
    constructor
    · intro h
      by_cases p : 0 < c i
      · simp [Counter.step, p] at h
        subst d
        refine ⟨trivial, fun j => ?_⟩
        by_cases e : j = i <;> simp [delta, e]
        omega
      · simp [Counter.step, p] at h
    · rintro ⟨_, h⟩
      have pos : 0 < c i := by have hi := h i; simp [delta] at hi; omega
      simp only [Counter.step, pos, ite_true, Option.some.injEq]
      funext j
      by_cases e : j = i <;> specialize h j <;> simp [delta, e] at h ⊢ <;> omega
  | zero i =>
    by_cases h : c i = 0 <;> simp [Counter.step, guard, delta, h, funext_iff, eq_comm]

structure Block where
  op : Op Bool
  fields : Cfg Bool
  slack : ℕ

abbrev Key := Bool × Bool

def keys : List Key := [(false, false), (false, true), (true, false), (true, true)]

theorem mem_keys (k : Key) : k ∈ keys := by
  obtain ⟨a, b⟩ := k
  cases a <;> cases b <;> decide

def sign (neg : Bool) : ℤ := if neg then -1 else 1

def intercept (x : Cfg Bool) (b : Block) (k : Key) : ℤ :=
  (b.slack : ℤ) + sign k.2 * (x k.1 : ℤ) - sign k.2 * (b.fields k.1 : ℤ)

def slope (a : Op Bool) (k : Key) : ℤ := sign k.2 * delta a k.1

theorem slope_range (a : Op Bool) (k : Key) :
    slope a k = -1 ∨ slope a k = 0 ∨ slope a k = 1 := by
  obtain ⟨i, neg⟩ := k
  cases a <;> cases i <;> cases neg <;> rename_i j <;> cases j <;> decide

def localMargin (U : ℤ) (x : Cfg Bool) (b : Block) (k : Key) : ℤ :=
  intercept x b k + slope b.op k * U

theorem localMargin_eq (U : ℤ) (x : Cfg Bool) (b : Block) (k : Key) :
    localMargin U x b k = (b.slack : ℤ) +
      sign k.2 * ((x k.1 : ℤ) - (b.fields k.1 : ℤ) + U * delta b.op k.1) := by
  unfold localMargin intercept slope
  ring

def slacks : List Block → ℤ
  | [] => 0
  | b :: bs => (b.slack : ℤ) + slacks bs

theorem slacks_nonneg (bs : List Block) : 0 ≤ slacks bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih => exact add_nonneg (Int.natCast_nonneg _) ih

def ready : Cfg Bool → List Block → Prop
  | _, [] => True
  | x, b :: bs => guard b.op x ∧ ready b.fields bs

def locals (U : ℤ) : Cfg Bool → List Block → List ℤ
  | _, [] => []
  | x, b :: bs => keys.map (localMargin U x b) ++ locals U b.fields bs

def value (U : ℤ) (bs : List Block) : ℤ :=
  (locals U origin bs).foldr min (U - 2 * slacks bs)

theorem le_foldMin (K H : ℤ) (xs : List ℤ) :
    K ≤ xs.foldr min H ↔ K ≤ H ∧ ∀ x ∈ xs, K ≤ x := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp only [List.foldr_cons, le_min_iff, ih, List.forall_mem_cons]; tauto

theorem le_value (K U : ℤ) (bs : List Block) : K ≤ value U bs ↔
    K ≤ U - 2 * slacks bs ∧ ∀ x ∈ locals U origin bs, K ≤ x :=
  le_foldMin ..

private def close (U E : ℤ) (x c : Cfg Bool) : Prop :=
  ∀ i, -E ≤ (x i : ℤ) - U * (c i : ℤ) ∧ (x i : ℤ) - U * (c i : ℤ) ≤ E

private theorem nonneg_of_near {U E y z : ℤ} (hE : 0 ≤ E) (hU : E < U) (hy : 0 ≤ y)
    (h : y - U * z ≤ E) : 0 ≤ z := by
  by_contra! hz
  have hh := Int.mul_le_mul_of_nonneg_left (show z ≤ -1 by omega) (show 0 ≤ U by omega)
  rw [mul_neg_one] at hh
  omega

private theorem zero_of_near {U E z : ℤ} (hE : 0 ≤ E) (hU : E < U) (hz : 0 ≤ z)
    (h : -E ≤ -(U * z)) : z = 0 := by
  by_contra hn
  have hh := Int.mul_le_mul_of_nonneg_left (show 1 ≤ z by omega) (show 0 ≤ U by omega)
  rw [mul_one] at hh
  omega

private theorem decodeFrom (bs : List Block) (U E : ℤ) (x c : Cfg Bool)
    (hE : 0 ≤ E) (budget : E + slacks bs < U) (near : close U E x c)
    (shape : ready x bs) (pos : ∀ m ∈ locals U x bs, 0 < m) :
    ∃ d, run (bs.map Block.op) c = some d := by
  induction bs generalizing E x c with
  | nil => exact ⟨c, rfl⟩
  | cons b bs ih =>
    obtain ⟨test, shape'⟩ := shape
    have hb : 0 ≤ (b.slack : ℤ) := Int.natCast_nonneg _
    have hs := slacks_nonneg bs
    change E + ((b.slack : ℤ) + slacks bs) < U at budget
    have guardC : guard b.op c := by
      cases hop : b.op with
      | inc i => trivial
      | dec i => trivial
      | zero i =>
        have hx : x i = 0 := by simpa [hop, guard] using test
        have ht := (near i).1
        rw [hx, Nat.cast_zero, zero_sub] at ht
        simp only [guard]
        exact_mod_cast zero_of_near hE (by omega) (Int.natCast_nonneg _) ht
    have nextNear (i : Bool) :
        -(E + (b.slack : ℤ)) ≤ (b.fields i : ℤ) - U * ((c i : ℤ) + delta b.op i) ∧
        (b.fields i : ℤ) - U * ((c i : ℤ) + delta b.op i) ≤ E + (b.slack : ℤ) := by
      have hp (neg : Bool) := pos (localMargin U x b (i, neg))
        (List.mem_append_left _ (List.mem_map_of_mem (mem_keys (i, neg))))
      have h₁ := hp false
      have h₂ := hp true
      rw [localMargin_eq] at h₁ h₂
      simp [sign] at h₁ h₂
      obtain ⟨lo, hi⟩ := near i
      rw [mul_add]
      omega
    let c' : Cfg Bool := fun i => ((c i : ℤ) + delta b.op i).toNat
    have hc' (i : Bool) : (c' i : ℤ) = (c i : ℤ) + delta b.op i :=
      Int.toNat_of_nonneg (nonneg_of_near (by omega) (by omega)
        (Int.natCast_nonneg _) (nextNear i).2)
    have nextStep := (step_iff b.op c c').mpr ⟨guardC, hc'⟩
    obtain ⟨d, hr⟩ := ih (E + (b.slack : ℤ)) b.fields c' (by omega) (by omega)
      (fun i => by rw [hc']; exact nextNear i) shape'
      (fun m hm => pos m (List.mem_append_right _ hm))
    exact ⟨d, by simp [Counter.run, nextStep, hr]⟩

theorem decode (U : ℤ) (bs : List Block) (shape : ready origin bs) (h : 0 < value U bs) :
    ∃ d, run (bs.map Block.op) origin = some d := by
  obtain ⟨global, loc⟩ := (le_value 1 U bs).mp (by omega)
  have hs := slacks_nonneg bs
  exact decodeFrom bs U 0 origin origin (by rfl) (by omega)
    (by intro i; simp [origin]) shape (fun m hm => by have := loc m hm; omega)

def scaled (U : ℕ) (x : Cfg Bool) : Cfg Bool := fun i => U * x i

private theorem encodeFrom (w : List (Op Bool)) (c d : Cfg Bool)
    (hr : run w c = some d) (U K : ℕ) :
    ∃ bs, bs.map Block.op = w ∧ ready (scaled U c) bs ∧
      slacks bs = (w.length : ℤ) * (K : ℤ) ∧
      ∀ m ∈ locals U (scaled U c) bs, m = (K : ℤ) := by
  induction w generalizing c with
  | nil => exact ⟨[], by simp [ready, slacks, locals]⟩
  | cons a w ih =>
    cases he : step a c with
    | none => simp [Counter.run, he] at hr
    | some c' =>
      have hr' : run w c' = some d := by simpa [Counter.run, he] using hr
      obtain ⟨bs, hbs, shape, hs, hm⟩ := ih c' hr'
      obtain ⟨test, hd⟩ := (step_iff a c c').mp he
      let b : Block := ⟨a, scaled U c', K⟩
      refine ⟨b :: bs, by simp [b, hbs], ⟨?_, shape⟩, ?_, ?_⟩
      · cases a <;> simp_all [guard, b, scaled]
      · simp [slacks, b, hs, add_mul, add_comm]
      · intro m h
        change m ∈ keys.map (localMargin U (scaled U c) b) ++ locals U (scaled U c') bs at h
        rcases List.mem_append.mp h with h | h
        · obtain ⟨k, _, rfl⟩ := List.mem_map.mp h
          rw [localMargin_eq]
          simp only [b, scaled, Nat.cast_mul, hd, mul_add]
          ring
        · exact hm m h

theorem amplify (w : List (Op Bool)) (d : Cfg Bool) (hr : run w origin = some d)
    (K : ℕ) (hK : 0 < K) : ∃ U : ℕ, ∃ bs, 0 < U ∧ bs.map Block.op = w ∧
      ready origin bs ∧ value U bs = (K : ℤ) := by
  let U := (2 * w.length + 1) * K
  have hz : scaled U origin = origin := by funext i; simp [scaled, origin]
  obtain ⟨bs, hbs, shape, hs, hl⟩ := encodeFrom w origin d hr U K
  rw [hz] at shape hl
  have hglobal : (U : ℤ) - 2 * slacks bs = (K : ℤ) := by
    rw [hs]
    push_cast [U]
    ring
  refine ⟨U, bs, Nat.mul_pos (by omega) hK, hbs, shape, le_antisymm ?_ ?_⟩
  · exact (le_value _ _ _).mp le_rfl |>.1.trans_eq hglobal
  · exact (le_value _ _ _).mpr ⟨hglobal.ge, fun m hm => (hl m hm).ge⟩

theorem runs_iff_arbitrary_margin (p : Counter.Frag Bool) :
    (∃ d, Counter.Runs p origin d) ↔ ∀ K : ℕ, ∃ U : ℕ, ∃ bs, 0 < U ∧
      bs.map Block.op ∈ p.matches' ∧ ready origin bs ∧ (K : ℤ) ≤ value U bs := by
  constructor
  · rintro ⟨d, w, hm, hr⟩ K
    obtain ⟨U, bs, hU, hbs, hs, hv⟩ := amplify w d hr (K + 1) (by omega)
    exact ⟨U, bs, hU, hbs ▸ hm, hs, by omega⟩
  · intro h
    obtain ⟨U, bs, _, hm, hs, hv⟩ := h 1
    obtain ⟨d, hr⟩ := decode U bs hs (by omega)
    exact ⟨d, _, hm, hr⟩

theorem empty_value (U : ℤ) : value U [] = U := by simp [value, locals, slacks]

theorem decrement_from_zero (U : ℤ) (b : Block) (h : b.op = .dec false) : value U [b] ≤ 0 := by
  by_contra! hp
  obtain ⟨d, hr⟩ := decode U [b] ⟨by simp [guard, h], trivial⟩ hp
  simp [h, Counter.run, Counter.step, origin] at hr

theorem increment_control :
    value 3 [⟨.inc false, fun i => if i then 0 else 3, 1⟩] = 1 := by decide

theorem false_zero_test_control : ¬ ready origin
    [⟨.inc false, fun i => if i then 0 else 5, 1⟩, ⟨.zero false, origin, 1⟩] := by
  simp [ready, guard]

theorem false_zero_test_no_positive (U : ℤ) (b c : Block)
    (hb : b.op = .inc false) (hc : c.op = .zero false) (shape : ready origin [b, c]) :
    value U [b, c] ≤ 0 := by
  by_contra! hp
  obtain ⟨d, hr⟩ := decode U [b, c] shape hp
  simp [hb, hc, Counter.run, Counter.step, origin] at hr

end Margins

#print axioms Margins.decode
#print axioms Margins.amplify
#print axioms Margins.runs_iff_arbitrary_margin
#print axioms Margins.slope_range
#print axioms Margins.empty_value
#print axioms Margins.decrement_from_zero
#print axioms Margins.increment_control
#print axioms Margins.false_zero_test_control
#print axioms Margins.false_zero_test_no_positive
