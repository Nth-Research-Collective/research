import Orthant.UniPhase

/-! # Proposition 6.1 (a): if the Turing machine is mortal, `δ`-runs are short -/

namespace Orthant
open Set

/-- The entry of the table for one instruction. A halting entry is `1^{s+1} 0 ⋯ 0`. -/
def enc (s q : ℕ) : Option (ℕ × ℕ × Fin 3) → List Bool
  | none => List.replicate (s + 1) true ++ List.replicate (q + 1) false
  | some (q', a', μ) => decide (μ ≠ 0) :: (List.replicate a' true ++ false :: (List.replicate q' true ++
      false :: decide (μ = 2) :: List.replicate (s + q - 2 - a' - q') false))

/-- The table of `T` as a word of bits. -/
def TM.tab (T : TM) : List Bool := (List.range (T.st * T.sy)).flatMap fun i => enc T.sy T.st (T.ent i)

theorem enc_len {T : TM} (ok : T.Ok) (i : ℕ) : (enc T.sy T.st (T.ent i)).length = kp T.sy T.st := by
  have := ok.st2; have := ok.sy2
  unfold kp
  cases h : T.ent i with
  | none => simp [enc]; omega
  | some e =>
    obtain ⟨q', a', μ⟩ := e
    have := ok.ent_lt _ _ _ _ h
    simp [enc]; omega

theorem flat_drop {α β : Type} (g : α → List β) {c : ℕ} : ∀ (L : List α) (_ : ∀ x ∈ L, (g x).length = c) (j : ℕ) (hj : j < L.length),
    ∃ l, (L.flatMap g).drop (c * j) = g L[j] ++ l
  | [], _, j, hj => by simp at hj
  | x :: L, h, 0, _ => ⟨L.flatMap g, by simp⟩
  | x :: L, h, j + 1, hj => by
    obtain ⟨l, hl⟩ := flat_drop g L (fun y hy => h y (List.mem_cons_of_mem _ hy)) j (by simpa using hj)
    refine ⟨l, ?_⟩
    have hx := h x List.mem_cons_self
    rw [List.flatMap_cons, List.drop_append, List.drop_eq_nil_of_le (by rw [hx]; nlinarith), hx,
      show c * (j + 1) - c = c * j by rw [Nat.mul_succ]; omega]
    simpa using hl

theorem tab_drop {T : TM} (ok : T.Ok) {j : ℕ} (hj : j < T.st * T.sy) :
    ∃ l, T.tab.drop (kp T.sy T.st * j) = enc T.sy T.st (T.ent j) ++ l := by
  obtain ⟨l, hl⟩ := flat_drop (fun i => enc T.sy T.st (T.ent i)) (List.range (T.st * T.sy))
    (fun x _ => enc_len ok x) j (by simpa using hj)
  exact ⟨l, by unfold TM.tab; simpa using hl⟩

theorem tab_len {T : TM} (ok : T.Ok) : T.tab.length = kp T.sy T.st * (T.st * T.sy) := by
  unfold TM.tab
  rw [List.length_flatMap, List.map_congr_left (g := fun _ => kp T.sy T.st) (fun i _ => enc_len ok i)]
  simp [mul_comm]

section str
variable (s q : ℕ)
open Classical in
/-- The first digit of a stack, read with tolerance. -/
noncomputable def dig (y : ℝ) : ℕ := if h : ∃ a < s, Wide s q a y then h.choose else 0
open Classical in
/-- The stack without its first digit. -/
noncomputable def rst (y : ℝ) : ℝ := if ∃ a < s, Wide s q a y then max 0 (2 * bs s * y - 2 * dig s q y - 1 / 2) else y
/-- `str(y)`. -/
noncomputable def str (y : ℝ) (n : ℕ) : ℕ := dig s q ((rst s q)^[n] y)

variable {s q} (hs : 2 ≤ s) (hq : 2 ≤ q)
include hs hq

theorem Wide.uniq {a a' : ℕ} {y : ℝ} (h : Wide s q a y) (h' : Wide s q a' y) : a = a' := by
  obtain ⟨-, -, i0, b0, -, -, ib, -, -⟩ := sizes hs hq
  have key : ∀ {a a' : ℕ}, Wide s q a y → Wide s q a' y → ¬ a < a' := fun {a a'} h h' hl => by
    have : (a : ℝ) + 1 ≤ a' := by exact_mod_cast hl
    have := h.2; have := h'.1
    have : ((a : ℝ) + 1) * (1 / bs s) ≤ a' * (1 / bs s) := mul_le_mul_of_nonneg_right ‹_› b0.le
    linarith
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

omit hq in
theorem dig_lt (y : ℝ) : dig s q y < s := by
  unfold dig; split_ifs with h
  · exact h.choose_spec.1
  · omega
omit hq in
theorem str_lt (y : ℝ) (n : ℕ) : str s q y n < s := dig_lt hs _

theorem dig_wide {a : ℕ} (ha : a < s) {y : ℝ} (h : Wide s q a y) :
    dig s q y = a ∧ rst s q y = max 0 (2 * bs s * y - 2 * a - 1 / 2) := by
  have e : ∃ a < s, Wide s q a y := ⟨a, ha, h⟩
  have : dig s q y = a := by unfold dig; rw [dif_pos e]; exact Wide.uniq hs hq e.choose_spec.2 h
  exact ⟨this, by unfold rst; rw [if_pos e, this]⟩

theorem dig_end {y : ℝ} (h : Wide s q s y) : dig s q y = 0 ∧ rst s q y = y := by
  have e : ¬ ∃ a < s, Wide s q a y := fun ⟨a, ha, h'⟩ => ha.ne (Wide.uniq hs hq h' h)
  exact ⟨by unfold dig; rw [dif_neg e], by unfold rst; rw [if_neg e]⟩

theorem str_end {y : ℝ} (h : Wide s q s y) (n : ℕ) : str s q y n = 0 := by
  have : (rst s q)^[n] y = y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply', ih, (dig_end hs hq h).2]
  unfold str; rw [this]; exact (dig_end hs hq h).1

/-- `⟨a; x⟩`. -/
noncomputable def cel (s a : ℕ) (x : ℝ) : ℝ := (a + 1 / 4 + x / 2) * (1 / bs s)

theorem cel_wide {a : ℕ} {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 + io s q / 100) : Wide s q a (cel s a x) := by
  obtain ⟨h1, -, i0, b0, -, -, ib, -, -⟩ := sizes hs hq
  have b1 : (1 / bs s : ℝ) ≤ 1 := by unfold bs; rw [div_le_one (by linarith)]; linarith
  have : x / 2 * (1 / bs s) ≤ (1 / 2 + io s q / 200) * (1 / bs s) := mul_le_mul_of_nonneg_right (by linarith) b0.le
  have : 0 ≤ x / 2 * (1 / bs s) := by positivity
  have : io s q / 200 * (1 / bs s) ≤ (io s q / 200 : ℝ) := mul_le_of_le_one_right (by linarith) b1
  constructor <;> unfold cel <;> linarith

theorem cel_dig {a : ℕ} (ha : a < s) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1 + io s q / 100) :
    dig s q (cel s a x) = a ∧ rst s q (cel s a x) = x := by
  obtain ⟨e1, e2⟩ := dig_wide hs hq ha (cel_wide hs hq (a := a) x0 x1)
  refine ⟨e1, e2.trans ?_⟩
  have bb : (bs s : ℝ) * (1 / bs s) = 1 := by unfold bs; field_simp
  rw [show 2 * bs s * cel s a x - 2 * a - 1 / 2 = x by unfold cel; linear_combination (2 * a + 1 / 2 + x) * bb,
    max_eq_right x0]
end str

/-- The tape with symbol `a` on cell `0`, `l` on the left and `r` on the right, nearest cell first. -/
def tape (a : ℕ) (l r : ℕ → ℕ) (k : ℤ) : ℕ := if k = 0 then a else if k < 0 then l (-k - 1).toNat else r (k - 1).toNat

/-- The configuration coded at an entry to `E_x`: the head reads the first symbol of the stack `x`. -/
noncomputable def cfgE (s q : ℕ) (x : Bool) (p : ℕ) (v : URg → ℝ) : ℕ × (ℤ → ℕ) :=
  (p, if x then tape (str s q (v (.X true)) 0) (fun n => str s q (v (.X true)) (n + 1)) (str s q (v (.X false)))
      else tape (str s q (v (.X false)) 0) (str s q (v (.X true))) (fun n => str s q (v (.X false)) (n + 1)))

/-- Entry to `E_x` with the position `κ s p`, `p` the new state of the Turing machine. -/
structure Ent (T : TM) (β : ℕ → UBr) (u : ℕ → URg → ℝ) (k : ℕ) (x : Bool) (p : ℕ) : Prop where
  src : (β k).src = .E x
  lt : p < T.st
  I : ∃ f : ℝ, 1 / 4 ≤ f ∧ f ≤ 3 / 4 + 1 / 200 ∧ u k .I = (kp T.sy T.st * T.sy * p + f) * io T.sy T.st
  W : ∃ y : ℝ, 0 ≤ y ∧ y ≤ 1 + io T.sy T.st / 100 ∧ u k .W = wd T.tab y

variable {T : TM} (ok : T.Ok) {N : ℕ} {β : ℕ → UBr} {u : ℕ → URg → ℝ} (R : Rn T.sy T.st T.tab N β u)
include ok R

/-- The number of terms of one cycle. -/
def TM.cyc (T : TM) : ℕ := kp T.sy T.st * (T.st * T.sy) + 2 * T.sy + T.st + 10

theorem cycle {k : ℕ} {x : Bool} {p : ℕ} (E : Ent T β u k x p) (hk : k + T.cyc < N) :
    ∃ k' ≤ k + T.cyc, ∃ x' p', Ent T β u k' x' p' ∧ T.Step (cfgE T.sy T.st x p (u k)) (cfgE T.sy T.st x' p' (u k')) := by
  have hs := ok.sy2; have hq := ok.st2
  obtain ⟨h1, hp, ⟨f, f0, f1, hI⟩, y, y0, y1, hW⟩ := E
  unfold TM.cyc at hk ⊢
  -- the digit is counted down
  obtain ⟨a, ha, eW, eA, eY, eI, eX⟩ := R.phaseE hs hq h1 (by omega)
  have hj : p * T.sy + a < T.st * T.sy := by nlinarith
  obtain ⟨l, hl⟩ := tab_drop ok hj
  have ho : kp T.sy T.st * (p * T.sy + a) ≤ kp T.sy T.st * (T.st * T.sy) := Nat.mul_le_mul_left _ hj.le
  obtain ⟨o, hoo⟩ : ∃ o, o = kp T.sy T.st * (p * T.sy + a) := ⟨_, rfl⟩
  rw [← hoo] at hl ho
  -- the table is read up to the entry
  obtain ⟨A1, A2, A3, A4⟩ := R.phaseA hs hq y0 y1 f0 f1 o (k + a + 1) T.tab eA
    (by rw [eI, hI, hoo]; push_cast; ring) (eW.trans hW) (by rw [tab_len ok]; exact ho) (by omega)
  rw [hl] at A3
  obtain ⟨k1, hk1⟩ : ∃ k1, k1 = k + a + 1 + o := ⟨_, rfl⟩
  rw [← hk1] at A1 A2 A3 A4
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := Rn.sz hs hq R
  obtain ⟨d0, d1⟩ := Rn.dd hs hq R
  -- digits of the two stacks after the read
  have X0 : ∀ z, 0 ≤ u k1 (.X z) ∧ u k1 (.X z) ≤ 1 + io T.sy T.st / 100 := fun z =>
    ⟨R.nn _ _, Rn.le1 hs hq R (by omega) _⟩
  have Sx : str T.sy T.st (u k (.X x)) 0 = a ∧ ∀ n, str T.sy T.st (u k (.X x)) (n + 1) = str T.sy T.st (u k1 (.X x)) n := by
    rw [A4]
    rcases eX with ⟨e1, e2⟩ | ⟨rfl, e1, e2⟩
    · obtain ⟨e3, e4⟩ := dig_wide hs hq ha e1
      refine ⟨e3, fun n => ?_⟩
      unfold str; rw [Function.iterate_succ_apply, e4, e2]
    · exact ⟨str_end hs hq e1 _, fun n => by rw [str_end hs hq e1, str_end hs hq e2]⟩
  have Sy : u k1 (.X !x) = u k (.X !x) := (A4 _).trans eY
  have cf : cfgE T.sy T.st x p (u k) = (p, tape a (str T.sy T.st (u k1 (.X true))) (str T.sy T.st (u k1 (.X false)))) := by
    unfold cfgE
    cases x
    · simp only [Bool.not_false] at Sy
      simp only [Bool.false_eq_true, if_false, Sx.1, Sx.2, Sy]
    · simp only [Bool.not_true] at Sy
      simp only [if_true, Sx.1, Sx.2, Sy]
  -- the entry
  cases hent : T.ent (p * T.sy + a) with
  | none =>
    exfalso
    rw [hent] at A3
    simp only [enc, List.replicate_succ (n := T.sy), List.cons_append, List.append_assoc] at A3
    obtain ⟨t, a1, a2, a3, a4⟩ := R.stepA hs hq (k := k1) (by omega) A1
    obtain ⟨e1, e2⟩ := rd d0 d1 y0 y1 A3 a1 a2
    subst e1
    rcases a4 with ⟨b1, -⟩ | ⟨-, b2, -, b4⟩
    · rw [A2] at b1; nlinarith
    · have := R.phaseH hs hq y0 y1 T.sy (k1 + 1) 0 _ (by omega) (by omega) b2 (a3.trans e2)
        (by rw [b4, if_pos rfl]; have := (X0 true).1; push_cast
            refine le_of_le_of_eq (mul_le_mul_of_nonneg_right ?_ b0.le) (div_eq_mul_one_div _ _).symm; linarith)
      omega
  | some e =>
    obtain ⟨p', a', μ⟩ := e
    obtain ⟨hp', ha'⟩ := ok.ent_lt _ _ _ _ hent
    rw [hent] at A3
    simp only [enc, List.cons_append, List.append_assoc] at A3
    -- the bit `w`
    obtain ⟨t, a1, a2, a3, a4⟩ := R.stepA hs hq (k := k1) (by omega) A1
    obtain ⟨e1, e2⟩ := rd d0 d1 y0 y1 A3 a1 a2
    rcases a4 with ⟨b1, -⟩ | ⟨-, b2, b3, b4⟩
    · exfalso; rw [A2] at b1; nlinarith
    -- the digit `a'`
    obtain ⟨C1, C2, C3, C4, C5⟩ := R.phaseC hs hq y0 y1 a' (k1 + 1) _ b2 (a3.trans e2) (by omega)
    -- the state `p'`
    obtain ⟨D1, D2, D3, D4⟩ := R.phaseD hs hq y0 y1 p' _ _ C1 C3 (by omega)
    obtain ⟨k2, hk2⟩ : ∃ k2, k2 = k1 + 1 + a' + 1 + p' + 1 := ⟨_, rfl⟩
    rw [← hk2] at D1 D2 D3 D4
    -- the bit `ρ`
    obtain ⟨t', g1, g2, g3, g4, g5, g6⟩ := R.stepF hs hq (k := k2) (by omega) D1
    obtain ⟨g7, -⟩ := rd d0 d1 y0 y1 D3 g1 g2
    have V1 : u (k2 + 1) (.X t) = cel T.sy a' (u k1 (.X t)) := by
      rw [g4, D4, C4, b4, if_pos rfl]; unfold cel; ring
    have V2 : u (k2 + 1) (.X !t) = u k1 (.X !t) := by
      rw [g4, D4, C5, b4, if_neg (by cases t <;> simp)]
    refine ⟨k2 + 1, by omega, !t', p', ⟨g5, hp', ⟨1 / 4 + u (k1 + 1) .I / 2, ?_, ?_, ?_⟩, u k2 .W, R.nn _ _, 
      Rn.le1 hs hq R (by omega) _, g3⟩, ?_⟩
    · linarith [R.nn (k1 + 1) .I]
    · linarith [Rn.le1 hs hq R (show k1 + 1 < N by omega) .I]
    · rw [g6, D2, C2]; ring
    · rw [cf]
      refine ⟨p', a', μ, by simpa [tape] using hent, rfl, fun j => ?_⟩
      have U1 := cel_dig hs hq ha' (X0 t).1 (X0 t).2
      have Z0 : str T.sy T.st (u (k2 + 1) (.X t)) 0 = a' := by rw [V1]; exact U1.1
      have Z1 : ∀ n, str T.sy T.st (u (k2 + 1) (.X t)) (n + 1) = str T.sy T.st (u k1 (.X t)) n := fun n => by
        unfold str; rw [Function.iterate_succ_apply, V1, U1.2]
      have ix : ∀ (S : ℕ → ℕ) {m n : ℕ}, m = n → S m = S n := fun S m n h => by rw [h]
      subst e1 g7
      have hμ : μ = 0 ∨ μ = 1 ∨ μ = 2 := by omega
      rcases hμ with rfl | rfl | rfl
      · -- move to the left: push on `V`, read from `U`
        simp only [ne_eq, not_true_eq_false, decide_false, Bool.not_false, Fin.isValue,
          show (0 : Fin 3) ≠ 2 by decide] at Z0 Z1 V2 ⊢
        simp only [cfgE, if_true, tape, Function.update_apply, V2, Fin.val_zero, Nat.cast_zero]
        rcases lt_trichotomy j 0 with h | rfl | h
        · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact ix _ (by omega)
        · simp
        · rw [if_neg (by omega), if_neg (by omega)]
          by_cases h1 : j = 1
          · subst h1; simpa using Z0
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega),
              show (j - 1).toNat = (j + (0 - 1) - 1).toNat + 1 by omega, Z1]
      · -- no move: push on `U`, read from `U`
        simp only [ne_eq, decide_true, Bool.not_true, Fin.isValue, show ¬ (1 : Fin 3) = 0 by decide, not_false_eq_true,
          show (1 : Fin 3) ≠ 2 by decide, decide_false, Bool.not_false] at Z0 Z1 V2 ⊢
        simp only [cfgE, if_true, tape, Function.update_apply, V2, Fin.val_one, Nat.cast_one, Z0, Z1]
        rcases lt_trichotomy j 0 with h | rfl | h
        · rw [if_neg (by omega), if_pos h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
          exact ix _ (by omega)
        · simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact ix _ (by omega)
      · -- move to the right: push on `U`, read from `V`
        simp only [ne_eq, decide_true, Bool.not_true, Fin.isValue, show ¬ (2 : Fin 3) = 0 by decide, not_false_eq_true]
          at Z0 Z1 V2 ⊢
        simp only [cfgE, Bool.false_eq_true, if_false, tape, Function.update_apply, V2, Fin.val_two, Nat.cast_ofNat]
        rcases lt_trichotomy j 0 with h | rfl | h
        · rw [if_neg (by omega), if_pos h]
          by_cases h1 : j = -1
          · subst h1; simpa using Z0
          · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
              show (-j - 1).toNat = (-(j + (2 - 1)) - 1).toNat + 1 by omega, Z1]
        · simp
        · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact ix _ (by omega)

theorem cfgE_isCfg {x : Bool} {p : ℕ} (hp : p < T.st) (v : URg → ℝ) : T.IsCfg (cfgE T.sy T.st x p v) := by
  have hs := ok.sy2
  refine ⟨hp, fun k => ?_⟩
  unfold cfgE tape
  cases x <;> simp only [Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> exact str_lt hs _ _

/-- A long `δ`-run gives a run of the Turing machine. -/
theorem runs_of_ent (n : ℕ) : ∀ {k : ℕ} {x : Bool} {p : ℕ}, Ent T β u k x p → k + n * T.cyc < N →
    T.Runs n (cfgE T.sy T.st x p (u k)) := by
  induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro k x p E h
    rw [Nat.succ_mul] at h
    obtain ⟨k', h1, x', p', E', S⟩ := cycle ok R E (by omega)
    exact ⟨_, S, ih E' (by omega)⟩

end Orthant
