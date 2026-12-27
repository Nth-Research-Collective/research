import Mathlib.GroupTheory.Coxeter.Inversion
import Mathlib.Tactic.LinearCombination

/-!
# The exchange condition for Coxeter groups

A Coxeter group acts on `W × ZMod 2`: the second coordinate counts, modulo 2, how often a reflection
occurs in the inversion sequence of a word (Bourbaki, Lie IV.1.4).
-/

open List

namespace PropA

variable {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

lemma end_one_apply {α : Type*} (x : α) : (1 : Function.End α) x = x := rfl

open scoped Classical in
/-- The action of a generator. -/
noncomputable def flip (i : B) : Function.End (W × ZMod 2) := fun p =>
  (cs.simple i * p.1 * cs.simple i, p.2 + if p.1 = cs.simple i then 1 else 0)

open scoped Classical in
lemma flip_pow (i j : B) (n : ℕ) (t : W) (e : ZMod 2) :
    ((flip cs i * flip cs j) ^ n) (t, e) =
      ((cs.simple i * cs.simple j) ^ n * t * ((cs.simple i * cs.simple j) ^ n)⁻¹,
        e + ∑ l ∈ Finset.range (2 * n),
          if t = (cs.simple j * cs.simple i) ^ l * cs.simple j then 1 else 0) := by
  set a := cs.simple i with ha
  set b := cs.simple j with hb
  have ha2 : a * a = 1 := cs.simple_mul_simple_self i
  have hb2 : b * b = 1 := cs.simple_mul_simple_self j
  have hai : a⁻¹ = a := cs.inv_simple i
  have hbi : b⁻¹ = b := cs.inv_simple j
  have hinv : ∀ n : ℕ, ((a * b) ^ n)⁻¹ = (b * a) ^ n := fun n => by
    rw [← inv_pow, mul_inv_rev, hai, hbi]
  have hcomm : ∀ n : ℕ, b * (a * b) ^ n = (b * a) ^ n * b := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, ← mul_assoc, ih, pow_succ]; simp only [mul_assoc]
  induction n with
  | zero => simp [end_one_apply]
  | succ n ih =>
    rw [pow_succ']
    show (flip cs i * flip cs j) (((flip cs i * flip cs j) ^ n) (t, e)) = _
    rw [ih]
    show flip cs i (flip cs j _) = _
    simp only [flip, ← ha, ← hb]
    refine Prod.ext ?_ ?_
    · simp only [pow_succ', mul_inv_rev, hai, hbi, mul_assoc]
    · have e1 : (a * b) ^ n * t * ((a * b) ^ n)⁻¹ = b ↔ t = (b * a) ^ (2 * n) * b := by
        rw [mul_inv_eq_iff_eq_mul, hcomm, ← eq_inv_mul_iff_mul_eq, hinv, ← mul_assoc, ← pow_add,
          two_mul]
      have e2 : b * ((a * b) ^ n * t * ((a * b) ^ n)⁻¹) * b = a ↔
          t = (b * a) ^ (2 * n + 1) * b := by
        rw [← eq_mul_inv_iff_mul_eq, hbi, ← eq_inv_mul_iff_mul_eq, hbi, mul_inv_eq_iff_eq_mul,
          ← eq_inv_mul_iff_mul_eq, hinv]
        have : (b * a) ^ n * (b * (a * b) * (a * b) ^ n) = (b * a) ^ (2 * n + 1) * b := by
          rw [mul_assoc b, ← pow_succ', hcomm, ← mul_assoc, ← pow_add]
          congr 2; ring
        rw [this]
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [e1, e2, add_assoc]

open scoped Classical in
lemma flip_liftable : M.IsLiftable (flip cs) := by
  intro i j
  funext ⟨t, e⟩
  rw [flip_pow]
  have h1 : (cs.simple i * cs.simple j) ^ M i j = 1 := cs.simple_mul_simple_pow i j
  have h2 : (cs.simple j * cs.simple i) ^ M i j = 1 := cs.simple_mul_simple_pow' i j
  have h3 : ∑ l ∈ Finset.range (2 * M i j),
      (if t = (cs.simple j * cs.simple i) ^ l * cs.simple j then (1 : ZMod 2) else 0) = 0 := by
    rw [two_mul, Finset.sum_range_add]
    simp only [pow_add, h2, one_mul]
    exact CharTwo.add_self_eq_zero _
  rw [h1, h3]
  simp [end_one_apply]

/-- The action of `W` on `W × ZMod 2`. -/
noncomputable def flipHom : W →* Function.End (W × ZMod 2) := cs.lift ⟨flip cs, flip_liftable cs⟩

lemma flipHom_simple (i : B) : flipHom cs (cs.simple i) = flip cs i :=
  cs.lift_apply_simple (flip_liftable cs) i

/-- The parity of the number of times that `t` occurs in the inversion sequence of `w`. -/
noncomputable def par (w t : W) : ZMod 2 := (flipHom cs w (t, 0)).2

lemma flipHom_apply (w t : W) (e : ZMod 2) :
    flipHom cs w (t, e) = (w * t * w⁻¹, e + par cs w t) := by
  induction w using cs.simple_induction_left generalizing t e with
  | one => simp [par, end_one_apply]
  | mul_simple_left w i ih =>
    have h : ∀ e, flipHom cs (cs.simple i * w) (t, e) = flip cs i (w * t * w⁻¹, e + par cs w t) := by
      intro e
      rw [map_mul, flipHom_simple]
      show flip cs i (flipHom cs w (t, e)) = _
      rw [ih]
    rw [par, h, h]
    simp only [flip, mul_inv_rev, cs.inv_simple, mul_assoc, zero_add, add_assoc]

lemma par_one (t : W) : par cs 1 t = 0 := by simp [par, end_one_apply]

open scoped Classical in
lemma par_simple (i : B) (t : W) : par cs (cs.simple i) t = if t = cs.simple i then 1 else 0 := by
  rw [par, flipHom_simple]; simp [flip]

lemma par_mul (u v t : W) : par cs (u * v) t = par cs v t + par cs u (v * t * v⁻¹) := by
  have : flipHom cs (u * v) (t, 0) = flipHom cs u (flipHom cs v (t, 0)) := by rw [map_mul]; rfl
  rw [par, this, flipHom_apply cs v, flipHom_apply cs u]
  simp

lemma par_self {t : W} (ht : cs.IsReflection t) : par cs t t = 1 := by
  obtain ⟨u, i, rfl⟩ := ht
  have h0 := par_mul cs u u⁻¹ (u * cs.simple i * u⁻¹)
  rw [mul_inv_cancel, par_one] at h0
  have e : u⁻¹ * (u * cs.simple i * u⁻¹) * u⁻¹⁻¹ = cs.simple i := by group
  rw [e] at h0
  rw [par_mul, e, par_mul, par_simple]
  simp only [cs.inv_simple, cs.simple_mul_simple_self, one_mul, ite_true]
  linear_combination -h0

/-- If `t` has odd parity, then it is obtained by deletion of a letter. -/
lemma exists_erase_of_par (ω : List B) (t : W) (h : par cs (cs.wordProd ω) t ≠ 0) :
    ∃ j < ω.length, cs.wordProd ω * t = cs.wordProd (ω.eraseIdx j) := by
  classical
  induction ω with
  | nil => simp [par_one] at h
  | cons i ω ih =>
    rw [cs.wordProd_cons, par_mul] at h
    by_cases h0 : par cs (cs.wordProd ω) t = 0
    · rw [h0, zero_add, par_simple] at h
      have h1 : cs.wordProd ω * t * (cs.wordProd ω)⁻¹ = cs.simple i := by
        by_contra hne; simp [hne] at h
      refine ⟨0, by simp, ?_⟩
      rw [cs.wordProd_cons, mul_assoc, mul_inv_eq_iff_eq_mul.1 h1, cs.simple_mul_simple_cancel_left]
      simp
    · obtain ⟨j, hj, e⟩ := ih h0
      exact ⟨j + 1, by simpa using hj, by
        rw [cs.wordProd_cons, mul_assoc, e, eraseIdx_cons_succ, cs.wordProd_cons]⟩

lemma length_mul_lt_of_par {w t : W} (h : par cs w t ≠ 0) : cs.length (w * t) < cs.length w := by
  obtain ⟨ω, hω, rfl⟩ := cs.exists_isReduced w
  obtain ⟨j, hj, e⟩ := exists_erase_of_par cs ω t h
  rw [e, hω.eq]
  refine (cs.length_wordProd_le _).trans_lt ?_
  rw [length_eraseIdx_of_lt hj]; omega

lemma par_ne_zero_iff {w t : W} (ht : cs.IsReflection t) :
    par cs w t ≠ 0 ↔ cs.length (w * t) < cs.length w := by
  refine ⟨length_mul_lt_of_par cs, fun h h0 => ?_⟩
  have h1 : par cs (w * t) t ≠ 0 := by
    rw [par_mul, par_self cs ht, mul_inv_cancel_right, h0]; decide
  have := length_mul_lt_of_par cs h1
  rw [mul_assoc, ht.mul_self, mul_one] at this
  omega

/-- The strong exchange condition. -/
theorem exchange (ω : List B) {t : W} (ht : cs.IsReflection t)
    (h : cs.length (cs.wordProd ω * t) < cs.length (cs.wordProd ω)) :
    ∃ j < ω.length, cs.wordProd ω * t = cs.wordProd (ω.eraseIdx j) :=
  exists_erase_of_par cs ω t ((par_ne_zero_iff cs ht).2 h)

/-- The strong exchange condition on the left. -/
theorem exchange_left (ω : List B) {t : W} (ht : cs.IsReflection t)
    (h : cs.length (t * cs.wordProd ω) < cs.length (cs.wordProd ω)) :
    ∃ j < ω.length, t * cs.wordProd ω = cs.wordProd (ω.eraseIdx j) := by
  have ht' : cs.IsReflection ((cs.wordProd ω)⁻¹ * t * cs.wordProd ω) := by
    simpa using ht.conj (cs.wordProd ω)⁻¹
  have e : t * cs.wordProd ω = cs.wordProd ω * ((cs.wordProd ω)⁻¹ * t * cs.wordProd ω) := by group
  rw [e] at h ⊢
  exact exchange cs ω ht' h

end PropA
