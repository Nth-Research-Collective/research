import Orthant.UniStep

/-! # The phases of one cycle of the universal machine -/

namespace Orthant
open Set
variable {s q : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q) {w : List Bool} {N : ℕ} {β : ℕ → UBr} {u : ℕ → URg → ℝ}

theorem wd1 {d : ℝ} (hd : 0 ≤ d) (l : List Bool) {y : ℝ} (y1 : y ≤ 1 + d) : wd l y ≤ 1 + d := by
  induction l with
  | nil => exact y1
  | cons t l ih => simp only [wd]; linarith [(bt01 t).2]

/-- The first bit is read correctly, and a pop removes it. -/
theorem rd {t t' : Bool} {l : List Bool} {y d W : ℝ} (hd : 0 ≤ d) (d1 : d ≤ 1 / 100) (y0 : 0 ≤ y) (y1 : y ≤ 1 + d)
    (hW : W = wd (t :: l) y) (h1 : bt t' / 2 + 1 / 8 - d ≤ W) (h2 : W ≤ bt t' / 2 + 3 / 8 + d) :
    t' = t ∧ pop t' W = wd l y := by
  subst hW
  have e := bit_eq d1 (wd0 l y0) (wd1 hd l y1) h1 h2
  exact ⟨e.symm, e ▸ pop_eq (wd0 l y0)⟩

namespace Rn
variable (R : Rn s q w N β u) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1 + io s q / 100)
include hs hq R

theorem dd : (0 : ℝ) ≤ io s q / 100 ∧ (io s q : ℝ) / 100 ≤ 1 / 100 := by
  obtain ⟨i0, i1, -⟩ := sz hs hq R; constructor <;> linarith

include y0 y1

/-- State `A`: `o` bits are removed. -/
theorem phaseA {f : ℝ} (f0 : 1 / 4 ≤ f) (_ : f ≤ 3 / 4 + 1 / 200) (o : ℕ) : ∀ (k : ℕ) (l : List Bool), (β k).src = .A →
    u k .I = (o + f) * io s q → u k .W = wd l y → o ≤ l.length → k + o < N →
    (β (k + o)).src = .A ∧ u (k + o) .I = f * io s q ∧ u (k + o) .W = wd (l.drop o) y ∧
      ∀ x, u (k + o) (.X x) = u k (.X x) := by
  obtain ⟨i0, i1, -⟩ := sz hs hq R
  obtain ⟨d0, d1⟩ := dd hs hq R
  induction o with
  | zero => intro k l h1 h2 h3 _ _; refine ⟨h1, by simpa using h2, by simpa using h3, fun _ => rfl⟩
  | succ o ih =>
    intro k l h1 h2 h3 h4 h5
    cases l with
    | nil => simp at h4
    | cons t l =>
      obtain ⟨t', a1, a2, a3, a4⟩ := R.stepA hs hq (k := k) (by omega) h1
      obtain ⟨-, e2⟩ := rd d0 d1 y0 y1 h3 a1 a2
      push_cast at h2
      rcases a4 with ⟨-, b2, b3, b4⟩ | ⟨b1, -⟩
      · obtain ⟨c1, c2, c3, c4⟩ := ih (k + 1) l b2 (by rw [b3, h2]; ring) (a3.trans e2)
          (by simpa using h4) (by omega)
        rw [show k + (o + 1) = k + 1 + o by ring]
        exact ⟨c1, c2, c3, fun x => (c4 x).trans (b4 x)⟩
      · exfalso; rw [h2] at b1
        have : (0 : ℝ) ≤ o * io s q := by positivity
        nlinarith

/-- State `C_x`: the digit is counted up. -/
theorem phaseC {x : Bool} (a : ℕ) : ∀ (k : ℕ) (l : List Bool), (β k).src = .C x →
    u k .W = wd (List.replicate a true ++ false :: l) y → k + a + 1 < N →
    (β (k + a + 1)).src = .D ∧ u (k + a + 1) .I = (1 / 4 + u k .I / 2) * io s q ∧ u (k + a + 1) .W = wd l y ∧
      u (k + a + 1) (.X x) = u k (.X x) + a * (1 / bs s) ∧ u (k + a + 1) (.X !x) = u k (.X !x) := by
  obtain ⟨d0, d1⟩ := dd hs hq R
  have ne : (x = !x) = False := by cases x <;> simp
  induction a with
  | zero =>
    intro k l h1 h2 h3
    obtain ⟨t', a1, a2, a3, a4⟩ := R.stepC hs hq (k := k) (by omega) h1
    obtain ⟨e1, e2⟩ := rd d0 d1 y0 y1 (by simpa using h2) a1 a2
    rcases a4 with ⟨b1, -⟩ | ⟨-, b2, b3, b4⟩
    · rw [b1] at e1; cases e1
    · exact ⟨b2, b3, a3.trans e2, by rw [Nat.add_zero, b4]; simp, b4 _⟩
  | succ a ih =>
    intro k l h1 h2 h3
    obtain ⟨t', a1, a2, a3, a4⟩ := R.stepC hs hq (k := k) (by omega) h1
    obtain ⟨e1, e2⟩ := rd (l := List.replicate a true ++ false :: l) d0 d1 y0 y1
      (by simpa [List.replicate_succ] using h2) a1 a2
    rcases a4 with ⟨-, -, b2, b3, b4⟩ | ⟨b1, -⟩
    · obtain ⟨c1, c2, c3, c4, c5⟩ := ih (k + 1) l b2 (a3.trans e2) (by omega)
      rw [show k + (a + 1) + 1 = k + 1 + a + 1 by ring]
      refine ⟨c1, by rw [c2, b3], c3, ?_, ?_⟩
      · rw [c4, b4, if_pos rfl]; push_cast; ring
      · rw [c5, b4]; simp only [ne, if_false]
    · rw [b1] at e1; cases e1

/-- State `C_x` with too many bits `1` in front: the run ends. This is how a halting entry works. -/
theorem phaseH {x : Bool} (n : ℕ) : ∀ (k m : ℕ) (l : List Bool), m + n = s → 0 < n → (β k).src = .C x →
    u k .W = wd (List.replicate n true ++ l) y → (m + 1 / 4) * (1 / bs s) ≤ u k (.X x) → N ≤ k + n := by
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := sz hs hq R
  obtain ⟨d0, d1⟩ := dd hs hq R
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro k m l h0 _ h1 h2 h3
    by_contra hN
    obtain ⟨t', a1, a2, a3, a4⟩ := R.stepC hs hq (k := k) (by omega) h1
    obtain ⟨e1, e2⟩ := rd (l := List.replicate n true ++ l) d0 d1 y0 y1
      (by simpa [List.replicate_succ] using h2) a1 a2
    rcases a4 with ⟨-, c1, c2, c3, c4⟩ | ⟨c1, -⟩
    · have h0' : (m : ℝ) + (n + 1) = s := by exact_mod_cast h0
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [← h0'] at c1; push_cast at c1
        nlinarith
      · exact absurd (ih (k + 1) (m + 1) l (by omega) hn c2 (a3.trans e2)
          (by rw [c4, if_pos rfl]; push_cast; linarith)) (by omega)
    · rw [c1] at e1; cases e1

/-- State `D`: the state of the Turing machine is counted up. -/
theorem phaseD (n : ℕ) : ∀ (k : ℕ) (l : List Bool), (β k).src = .D →
    u k .W = wd (List.replicate n true ++ false :: l) y → k + n + 1 < N →
    (β (k + n + 1)).src = .F ∧ u (k + n + 1) .I = u k .I + n * (kp s q * s * io s q) ∧ u (k + n + 1) .W = wd l y ∧
      ∀ x, u (k + n + 1) (.X x) = u k (.X x) := by
  obtain ⟨d0, d1⟩ := dd hs hq R
  induction n with
  | zero =>
    intro k l h1 h2 h3
    obtain ⟨t', a1, a2, a3, a4, a5⟩ := R.stepD hs hq (k := k) (by omega) h1
    obtain ⟨e1, e2⟩ := rd d0 d1 y0 y1 (by simpa using h2) a1 a2
    rcases a5 with ⟨b1, -⟩ | ⟨-, b2, b3⟩
    · rw [b1] at e1; cases e1
    · exact ⟨b2, by rw [Nat.add_zero, b3]; simp, a3.trans e2, a4⟩
  | succ n ih =>
    intro k l h1 h2 h3
    obtain ⟨t', a1, a2, a3, a4, a5⟩ := R.stepD hs hq (k := k) (by omega) h1
    obtain ⟨e1, e2⟩ := rd (l := List.replicate n true ++ false :: l) d0 d1 y0 y1
      (by simpa [List.replicate_succ] using h2) a1 a2
    rcases a5 with ⟨-, -, b2, b3⟩ | ⟨b1, -⟩
    · obtain ⟨c1, c2, c3, c4⟩ := ih (k + 1) l b2 (a3.trans e2) (by omega)
      rw [show k + (n + 1) + 1 = k + 1 + n + 1 by ring]
      refine ⟨c1, by rw [c2, b3]; push_cast; ring, c3, fun x => (c4 x).trans (a4 x)⟩
    · rw [b1] at e1; cases e1

omit y0 y1
variable (s q) in
/-- The wide cell of the digit `a`. -/
def _root_.Orthant.Wide (a : ℕ) (y : ℝ) : Prop :=
  (a + 1 / 4) * (1 / bs s) - io s q / 100 ≤ y ∧ y ≤ (a + 3 / 4) * (1 / bs s) + io s q / 100

/-- State `E_x`: the first digit of `X` is counted down and removed. -/
theorem phaseE' {x : Bool} (n : ℕ) : ∀ k : ℕ, n + 1 ≤ s → (β k).src = .E x →
    u k (.X x) ≤ (n + 3 / 4) * (1 / bs s) + io s q / 100 → k + n + 1 < N →
    ∃ a ≤ n, Wide s q a (u k (.X x)) ∧ (β (k + a + 1)).src = .A ∧ u (k + a + 1) .I = u k .I + a * (kp s q * io s q) ∧
      u (k + a + 1) .W = u k .W ∧ u (k + a + 1) (.X !x) = u k (.X !x) ∧
      u (k + a + 1) (.X x) = max 0 (2 * bs s * u k (.X x) - 2 * a - 1 / 2) := by
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := sz hs hq R
  have bb : (bs s : ℝ) * (1 / bs s) = 1 := by unfold bs; field_simp
  induction n with
  | zero =>
    intro k h0 h1 h2 h3
    obtain ⟨a1, a2, a3⟩ := R.stepE hs hq (k := k) (by omega) h1
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    simp only [Nat.cast_zero] at h2
    rcases a3 with ⟨c1, -⟩ | ⟨c1, c2, ⟨c3, c4, c5⟩ | ⟨c3, -⟩⟩
    · exfalso; linarith
    · refine ⟨0, le_rfl, ⟨by simpa using c3, by simpa using c4⟩, c1, by rw [Nat.add_zero, c2]; simp, a1, a2, ?_⟩
      rw [Nat.add_zero, c5]; simp
    · exfalso; nlinarith
  | succ n ih =>
    intro k h0 h1 h2 h3
    obtain ⟨a1, a2, a3⟩ := R.stepE hs hq (k := k) (by omega) h1
    have h0' : (n : ℝ) + 1 + 1 ≤ s := by exact_mod_cast h0
    push_cast at h2
    rcases a3 with ⟨-, -, c1, c2, c3⟩ | ⟨c1, c2, ⟨c3, c4, c5⟩ | ⟨c3, -⟩⟩
    · obtain ⟨a, ha, w1, e1, e2, e3, e4, e5⟩ := ih (k + 1) (by omega) c1 (by rw [c3]; linarith) (by omega)
      rw [show k + 1 + a + 1 = k + (a + 1) + 1 by ring] at e1 e2 e3 e4 e5
      refine ⟨a + 1, by omega, ⟨?_, ?_⟩, e1, ?_, e3.trans a1, e4.trans a2, ?_⟩
      · have := w1.1; rw [c3] at this; push_cast; linarith
      · have := w1.2; rw [c3] at this; push_cast; linarith
      · rw [e2, c2]; push_cast; ring
      · rw [e5, c3]; congr 1; push_cast; linear_combination (-2) * bb
    · refine ⟨0, by omega, ⟨by simpa using c3, by simpa using c4⟩, c1, by rw [Nat.add_zero, c2]; simp, a1, a2, ?_⟩
      rw [Nat.add_zero, c5]; simp
    · exfalso; nlinarith

theorem phaseE {x : Bool} {k : ℕ} (h1 : (β k).src = .E x) (h3 : k + s + 1 < N) :
    ∃ a < s, u (k + a + 1) .W = u k .W ∧ (β (k + a + 1)).src = .A ∧ u (k + a + 1) (.X !x) = u k (.X !x) ∧
      u (k + a + 1) .I = u k .I + a * (kp s q * io s q) ∧
      ((Wide s q a (u k (.X x)) ∧ u (k + a + 1) (.X x) = max 0 (2 * bs s * u k (.X x) - 2 * a - 1 / 2)) ∨
       (a = 0 ∧ Wide s q s (u k (.X x)) ∧ Wide s q s (u (k + a + 1) (.X x)))) := by
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := sz hs hq R
  by_cases h2 : u k (.X x) ≤ ((s - 1 : ℕ) + 3 / 4) * (1 / bs s) + io s q / 100
  · obtain ⟨a, ha, w1, e1, e2, e3, e4, e5⟩ := R.phaseE' hs hq (s - 1) k (by omega) h1 h2 (by omega)
    exact ⟨a, by omega, e3, e1, e4, e2, Or.inl ⟨w1, e5⟩⟩
  · rw [Nat.cast_sub (by omega)] at h2; push_cast at h2
    obtain ⟨a1, a2, a3⟩ := R.stepE hs hq (k := k) (by omega) h1
    have hs' : (2 : ℝ) ≤ s := by exact_mod_cast hs
    rcases a3 with ⟨-, c1, -⟩ | ⟨c1, c2, ⟨-, c3, -⟩ | ⟨c3, c4, c5⟩⟩
    · exact absurd c1 h2
    · exfalso; refine h2 (c3.trans ?_); nlinarith
    · refine ⟨0, by omega, a1, c1, a2, by rw [Nat.add_zero, c2]; simp, Or.inr ⟨rfl, ⟨c3, c4⟩, ?_, ?_⟩⟩ <;>
        rw [Nat.add_zero, c5] <;> linarith

end Rn
end Orthant
