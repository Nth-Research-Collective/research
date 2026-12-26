import Orthant.UniA
import Mathlib.Algebra.BigOperators.Intervals

/-! # Proposition 6.1 (b): an infinite `0`-run from an infinite run of the Turing machine -/

namespace Orthant
open Set

/-- The code of a tape half: the digits, then the end marker `s`. -/
noncomputable def cd (s : ℕ) : List ℕ → ℝ
  | [] => cel s s (1 / 2)
  | a :: L => cel s a (cd s L)

/-- The configuration in which the head reads the first symbol of the stack `x`, plus `c`. -/
def cfX (x : Bool) (p c : ℕ) (Lt : Bool → List ℕ) : ℕ × (ℤ → ℕ) :=
  (p, tape ((Lt x).headD 0 + c) (fun n => (if x then (Lt true).tail else Lt true).getD n 0)
    (fun n => (if x then Lt false else (Lt false).tail).getD n 0))

def TM.Imm (T : TM) (c : ℕ × (ℤ → ℕ)) : Prop := ∃ r : ℕ → ℕ × (ℤ → ℕ), r 0 = c ∧ ∀ n, T.Step (r n) (r (n + 1))

theorem TM.Imm.next {T : TM} {c : ℕ × (ℤ → ℕ)} (h : T.Imm c) : ∃ c', T.Step c c' ∧ T.Imm c' := by
  obtain ⟨r, rfl, h2⟩ := h
  exact ⟨r 1, h2 0, fun n => r (n + 1), rfl, fun n => h2 (n + 1)⟩

/-- The point in the four registers. -/
structure At (T : TM) (v : URg → ℝ) (Lt : Bool → List ℕ) (l : List Bool) (o : ℕ) : Prop where
  X : ∀ x, v (.X x) = cd T.sy (Lt x)
  dg : ∀ x, ∀ a ∈ Lt x, a < T.sy
  W : ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 ∧ v .W = wd l y
  I : ∃ f : ℝ, 1 / 4 ≤ f ∧ f ≤ 3 / 4 ∧ v .I = (o + f) * io T.sy T.st
  len : l.length ≤ T.tab.length

/-- What holds at each term of the run. `Lt true`, `Lt false` are the symbols in `U`, `V`, and `l` is the word in `W`. -/
inductive Ph (T : TM) : USt → (URg → ℝ) → (Bool → List ℕ) → List Bool → Prop
  | E {v Lt} (x : Bool) (p c : ℕ) (h : At T v Lt T.tab (kp T.sy T.st * (T.sy * p + c))) (hp : p < T.st)
      (hc : (Lt x).headD 0 + c < T.sy) (h0 : Lt x = [] → c = 0) (hi : T.Imm (cfX x p c Lt)) : Ph T (.E x) v Lt T.tab
  | A {v Lt l} (p a o : ℕ) (h : At T v Lt l o) (hp : p < T.st) (ha : a < T.sy)
      (ho : o ≤ kp T.sy T.st * (T.sy * p + a)) (hl : o < l.length)
      (hd : ∃ l', l.drop o = enc T.sy T.st (T.ent (p * T.sy + a)) ++ l')
      (hi : T.Imm (p, tape a (fun n => (Lt true).getD n 0) (fun n => (Lt false).getD n 0))) : Ph T .A v Lt l
  | C {v Lt} (t : Bool) (c n p : ℕ) (L : List ℕ) (ρ : Bool) (l' : List Bool)
      (h : At T v Lt (List.replicate n true ++ false :: (List.replicate p true ++ false :: ρ :: l')) 0) (hp : p < T.st)
      (hL : Lt t = c :: L) (hc : c + n < T.sy) (hi : T.Imm (cfX (!ρ) p 0 (Function.update Lt t ((c + n) :: L)))) :
      Ph T (.C t) v Lt (List.replicate n true ++ false :: (List.replicate p true ++ false :: ρ :: l'))
  | D {v Lt} (m n : ℕ) (ρ : Bool) (l' : List Bool)
      (h : At T v Lt (List.replicate n true ++ false :: ρ :: l') (kp T.sy T.st * (T.sy * m))) (hp : m + n < T.st)
      (hi : T.Imm (cfX (!ρ) (m + n) 0 Lt)) : Ph T .D v Lt (List.replicate n true ++ false :: ρ :: l')
  | F {v Lt} (p : ℕ) (ρ : Bool) (l' : List Bool) (h : At T v Lt (ρ :: l') (kp T.sy T.st * (T.sy * p))) (hp : p < T.st)
      (hi : T.Imm (cfX (!ρ) p 0 Lt)) : Ph T .F v Lt (ρ :: l')

theorem cd01 {s : ℕ} (hs : 2 ≤ s) : ∀ L : List ℕ, (∀ a ∈ L, a < s) → 0 ≤ cd s L ∧ cd s L ≤ 1 := by
  have h1 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have b0 : (0 : ℝ) < 1 / bs s := by unfold bs; positivity
  have bb : (1 / bs s : ℝ) * (s + 1) = 1 := by unfold bs; field_simp
  have key : ∀ (a : ℕ) (x : ℝ), a ≤ s → 0 ≤ x → x ≤ 1 → 0 ≤ cel s a x ∧ cel s a x ≤ 1 := fun a x ha x0 x1 => by
    have ha' : (a : ℝ) ≤ s := by exact_mod_cast ha
    refine ⟨by unfold cel; positivity, ?_⟩
    calc cel s a x ≤ (s + 1) * (1 / bs s) := mul_le_mul_of_nonneg_right (by linarith) b0.le
      _ = 1 := by linarith
  intro L
  induction L with
  | nil => intro _; exact key s _ le_rfl (by norm_num) (by norm_num)
  | cons a L ih =>
    intro h
    have := ih fun a' h' => h a' (List.mem_cons_of_mem _ h')
    exact key a _ (h a List.mem_cons_self).le this.1 this.2

/-- The configuration after one step of the Turing machine, read from the new stacks. -/
theorem step_cfX {T : TM} {p a p' a' : ℕ} {μ : Fin 3} {Lt : Bool → List ℕ} (h : T.ent (p * T.sy + a) = some (p', a', μ)) :
    T.Step (p, tape a (fun n => (Lt true).getD n 0) (fun n => (Lt false).getD n 0))
      (cfX (!decide (μ = 2)) p' 0 (Function.update Lt (decide (μ ≠ 0)) (a' :: Lt (decide (μ ≠ 0))))) := by
  refine ⟨p', a', μ, by simpa [tape] using h, rfl, fun j => ?_⟩
  have hg : ∀ L : List ℕ, L.headD 0 = L.getD 0 0 := fun L => by cases L <;> simp
  have tl : ∀ (L : List ℕ) (n : ℕ), L.tail.getD n 0 = L.getD (n + 1) 0 := fun L n => by cases L <;> simp
  have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by omega
  rcases hμ with rfl | rfl | rfl
  · simp only [ne_eq, not_true_eq_false, decide_false, Bool.not_false, Fin.isValue, show (0 : Fin 3) ≠ 2 by decide,
      cfX, if_true, tape, Function.update_apply, Fin.val_zero, Nat.cast_zero, Bool.true_eq_false, if_false, hg, tl]
    rcases lt_trichotomy j 0 with h | rfl | h
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · simp
    · rw [if_neg (by omega), if_neg (by omega)]
      by_cases h1 : j = 1
      · subst h1; simp
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), show (j - 1).toNat = (j + (0 - 1) - 1).toNat + 1 by omega]
        simp
  · simp only [ne_eq, decide_true, Fin.isValue, show ¬ (1 : Fin 3) = 0 by decide, not_false_eq_true,
      show (1 : Fin 3) ≠ 2 by decide, decide_false, Bool.not_false,
      cfX, if_true, tape, Function.update_apply, Fin.val_one, Nat.cast_one, Bool.false_eq_true, if_false, List.tail_cons]
    rcases lt_trichotomy j 0 with h | rfl | h
    · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      congr 1; omega
    · simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1; omega
  · simp only [ne_eq, decide_true, Bool.not_true, Fin.isValue, show ¬ (2 : Fin 3) = 0 by decide, not_false_eq_true,
      cfX, Bool.false_eq_true, if_false, tape, Function.update_apply, Fin.val_two, Nat.cast_ofNat, if_true, hg, tl]
    rcases lt_trichotomy j 0 with h | rfl | h
    · rw [if_neg (by omega), if_pos h]
      by_cases h1 : j = -1
      · subst h1; simp
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
          show (-j - 1).toNat = (-(j + (2 - 1)) - 1).toNat + 1 by omega]
        simp
    · simp
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      congr 1; omega

end Orthant
