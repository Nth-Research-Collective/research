import Orthant.UniC

/-! # Proposition 6.1 (b): the other phases, and the infinite run -/

namespace Orthant
open Set
variable {T : TM} (ok : T.Ok) {v : URg → ℝ} {Lt : Bool → List ℕ}
include ok

theorem nxA {l : List Bool} {p a o : ℕ} (h : At T v Lt l o) (hp : p < T.st) (ha : a < T.sy)
    (ho : o ≤ kp T.sy T.st * (T.sy * p + a)) (hl : o < l.length)
    (hd : ∃ l', l.drop o = enc T.sy T.st (T.ent (p * T.sy + a)) ++ l')
    (hi : T.Imm (p, tape a (fun n => (Lt true).getD n 0) (fun n => (Lt false).getD n 0))) :
    ∃ β Lt' l', β.src = .A ∧ Nx T v Lt l β Lt' l' := by
  have hs := ok.sy2; have hq := ok.st2
  obtain ⟨h1, h2, i0, b0, h5, h6, ib, h8, h9⟩ := sizes hs hq
  have B0 : (0 : ℝ) < bs T.sy := by unfold bs; positivity
  have PL := pos_lt ok hp ha
  have M := h.mem01 ok (o := o) (by omega)
  obtain ⟨y, y0, y1, hw⟩ := h.W
  obtain ⟨f, f0, f1, hI⟩ := h.I
  cases o with
  | succ o =>
    cases l with
    | nil => simp at hl
    | cons t l =>
      refine ⟨.A1 t, Lt, l, rfl, fun i => ?_, Ph.A p a o ⟨fun y => ?_, h.dg, ⟨y, y0, y1, ?_⟩, ⟨f, f0, f1, ?_⟩, ?_⟩ hp ha (by omega)
        (by simpa using hl) (by simpa using hd) hi, fun y => ?_, fun y => Nat.le_succ _, ?_⟩
      · cases i with
        | X y => exact M _
        | I =>
          simp only [box]; rw [hI]
          have : (o : ℝ) + 1 + kp T.sy T.st ≤ kp T.sy T.st * (T.st * T.sy) := by
            exact_mod_cast (by omega : o + 1 + kp T.sy T.st ≤ kp T.sy T.st * (T.st * T.sy))
          have o0 : (0 : ℝ) ≤ o := Nat.cast_nonneg o
          exact ⟨mul_le_mul_of_nonneg_right (by push_cast; linarith) i0.le,
            mul_le_mul_of_nonneg_right (by push_cast; linarith) i0.le⟩
        | W => simp only [box]; rw [hw]; exact bit_cell t l y0 y1
      · simp [TM.app, upd, h.X]
      · simp only [TM.app, upd]; rw [hw]; simp only [wd]; ring
      · simp only [TM.app, upd]; rw [hI]; push_cast; ring
      · have := h.len; simp only [List.length_cons] at this; omega
      · simp [upd]
      · simp only [upd]; rw [List.length_cons, pow_succ (4 : ℝ), mul_comm]
  | zero =>
    obtain ⟨l', hl'⟩ := hd
    rw [List.drop_zero] at hl'
    obtain ⟨c', S, hi'⟩ := hi.next
    obtain ⟨p', a', μ, hent, -⟩ := id S
    have hent : T.ent (p * T.sy + a) = some (p', a', μ) := by simpa [tape] using hent
    obtain ⟨hp', ha'⟩ := ok.ent_lt _ _ _ _ hent
    have := S.det (step_cfX hent)
    subst this
    rw [hent] at hl'
    simp only [enc, List.cons_append, List.append_assoc] at hl'
    obtain ⟨t, ht⟩ : ∃ t, t = decide (μ ≠ 0) := ⟨_, rfl⟩
    rw [← ht] at hl' hi'
    subst hl'
    have ct := cd01 hs (Lt t) (h.dg t)
    refine ⟨.A0 t, Function.update Lt t (0 :: Lt t), _, rfl, fun i => ?_,
      Ph.C t 0 a' p' (Lt t) (decide (μ = 2)) (List.replicate (T.sy + T.st - 2 - a' - p') false ++ l') ⟨fun y => ?_, fun y => ?_, ⟨y, y0, y1, ?_⟩, ⟨f, f0, f1, ?_⟩, ?_⟩ hp' (by simp) (by omega)
        (by rw [Function.update_idem, zero_add]; exact hi'), fun y => ?_, fun y => ?_, ?_⟩
    · cases i with
      | X y => exact M _
      | I =>
        simp only [box]; rw [hI, Nat.cast_zero, zero_add]
        exact ⟨mul_le_mul_of_nonneg_right f0 i0.le, mul_le_mul_of_nonneg_right f1 i0.le⟩
      | W => simp only [box]; rw [hw]; exact bit_cell t _ y0 y1
    · simp only [TM.app, upd]; split_ifs with hy
      · subst hy; rw [h.X, Function.update_self]; simp only [cd, cel]; push_cast; field_simp; ring
      · rw [h.X, Function.update_of_ne (Ne.symm hy)]; ring
    · by_cases hy : y = t
      · subst hy; rw [Function.update_self]; intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · omega
        · exact h.dg y b hb
      · rw [Function.update_of_ne hy]; exact h.dg y
    · simp only [TM.app, upd]; rw [hw]; simp only [wd]; ring
    · simp only [TM.app, upd]; rw [hI]; ring
    · have := h.len; simp only [List.length_cons] at this ⊢; omega
    · simp only [upd]; split_ifs with hy
      · subst hy; rw [Function.update_self, List.length_cons, pow_succ, mul_comm, mul_assoc, mul_one_div_cancel (by positivity), mul_one]
      · rw [Function.update_of_ne (Ne.symm hy), one_mul]
    · by_cases hy : y = t
      · subst hy; rw [Function.update_self, List.length_cons]
      · rw [Function.update_of_ne hy]; omega
    · simp only [upd]; rw [List.length_cons, pow_succ (4 : ℝ), mul_comm]

theorem nxC {t : Bool} {c n p : ℕ} {L : List ℕ} {ρ : Bool} {l' : List Bool}
    (h : At T v Lt (List.replicate n true ++ false :: (List.replicate p true ++ false :: ρ :: l')) 0) (hp : p < T.st)
    (hL : Lt t = c :: L) (hc : c + n < T.sy) (hi : T.Imm (cfX (!ρ) p 0 (Function.update Lt t ((c + n) :: L)))) :
    ∃ β Lt' l'', β.src = .C t ∧ Nx T v Lt (List.replicate n true ++ false :: (List.replicate p true ++ false :: ρ :: l')) β Lt' l'' := by
  have hs := ok.sy2; have hq := ok.st2
  obtain ⟨h1, h2, i0, b0, h5, h6, ib, h8, h9⟩ := sizes hs hq
  have B0 : (0 : ℝ) < bs T.sy := by unfold bs; positivity
  have M := h.mem01 ok (by have := (pos_lt ok (p := 0) (a := 0) (by omega) (by omega)).1; omega)
  obtain ⟨y, y0, y1, hw⟩ := h.W
  cases n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hw h ⊢
    refine ⟨.C0 t, Lt, _, rfl, fun i => ?_, Ph.D 0 p ρ l' ⟨fun y => ?_, h.dg, ⟨y, y0, y1, ?_⟩, ⟨1 / 4 + v .I / 2, ?_, ?_, ?_⟩, ?_⟩
      (by omega) ?_, fun y => ?_, fun y => Nat.le_succ _, ?_⟩
    · cases i with
      | X y => exact M _
      | I => exact M _
      | W => simp only [box]; rw [hw]; have := bit_cell false (List.replicate p true ++ false :: ρ :: l') y0 y1; simpa [bt] using this
    · simp [TM.app, upd, h.X]
    · simp only [TM.app, upd]; rw [hw]; simp [wd, bt]; ring
    · linarith [(M .I).1]
    · linarith [(M .I).2]
    · simp only [TM.app, upd]; push_cast; ring
    · have := h.len; simp only [List.length_cons] at this; omega
    · rw [Nat.add_zero, ← hL, Function.update_eq_self] at hi; rwa [Nat.zero_add]
    · simp [upd]
    · simp only [upd]; rw [List.length_cons, pow_succ (4 : ℝ), mul_comm]
  | succ n =>
    simp only [List.replicate_succ, List.cons_append] at hw h ⊢
    have e := h.X t
    have dg := h.dg t
    rw [hL] at e dg
    have cL := cd01 hs L fun a' h' => dg a' (List.mem_cons_of_mem _ h')
    refine ⟨.C1 t, Function.update Lt t ((c + 1) :: L), _, rfl, fun i => ?_,
      Ph.C t (c + 1) n p L ρ l' ⟨fun y => ?_, fun y => ?_, ⟨y, y0, y1, ?_⟩, ?_, ?_⟩ hp (by simp) (by omega)
        (by rw [Function.update_idem, show c + 1 + n = c + (n + 1) by ring]; exact hi), fun y => ?_, fun y => ?_, ?_⟩
    · cases i with
      | X y =>
        simp only [box]; split_ifs with hy
        · subst hy; rw [e]; have := cel_cell ok c cL.1 cL.2
          have hc' : (c : ℝ) + 2 ≤ T.sy := by exact_mod_cast (by omega : c + 2 ≤ T.sy)
          refine ⟨le_trans (div_le_div_of_nonneg_right ?_ B0.le) this.1, this.2.trans (div_le_div_of_nonneg_right ?_ B0.le)⟩ <;>
            linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
        · exact M _
      | I => exact M _
      | W => simp only [box]; rw [hw]; have := bit_cell true (List.replicate n true ++ false :: (List.replicate p true ++ false :: ρ :: l')) y0 y1
             simp only [bt, if_true] at this; constructor <;> linarith
    · simp only [TM.app, upd]; split_ifs with hy
      · subst hy; rw [e, Function.update_self]; simp only [cd, cel]; push_cast; ring
      · rw [h.X, Function.update_of_ne (Ne.symm hy)]; ring
    · by_cases hy : y = t
      · subst hy; rw [Function.update_self]; intro b hb
        rcases List.mem_cons.1 hb with rfl | hb
        · omega
        · exact dg b (List.mem_cons_of_mem _ hb)
      · rw [Function.update_of_ne hy]; exact h.dg y
    · simp only [TM.app, upd]; rw [hw]; simp [wd, bt]; ring
    · obtain ⟨f, f0, f1, hI⟩ := h.I; exact ⟨f, f0, f1, by simp [TM.app, upd, hI]⟩
    · have := h.len; simp only [List.length_cons] at this ⊢; omega
    · simp only [upd]; split_ifs with hy
      · subst hy; rw [Function.update_self, hL, List.length_cons, List.length_cons, one_mul]
      · rw [Function.update_of_ne (Ne.symm hy), one_mul]
    · by_cases hy : y = t
      · subst hy; rw [Function.update_self, hL, List.length_cons]; simp
      · rw [Function.update_of_ne hy]; omega
    · simp only [upd]; rw [List.length_cons, pow_succ (4 : ℝ), mul_comm]

theorem nxD {m n : ℕ} {ρ : Bool} {l' : List Bool}
    (h : At T v Lt (List.replicate n true ++ false :: ρ :: l') (kp T.sy T.st * (T.sy * m))) (hp : m + n < T.st)
    (hi : T.Imm (cfX (!ρ) (m + n) 0 Lt)) :
    ∃ β Lt' l'', β.src = .D ∧ Nx T v Lt (List.replicate n true ++ false :: ρ :: l') β Lt' l'' := by
  have hs := ok.sy2; have hq := ok.st2
  obtain ⟨h1, h2, i0, b0, h5, h6, ib, h8, h9⟩ := sizes hs hq
  have M := h.mem01 ok (by have := (pos_lt ok (p := m) (a := 0) (by omega) (by omega)).1; simpa using this)
  obtain ⟨y, y0, y1, hw⟩ := h.W
  obtain ⟨f, f0, f1, hI⟩ := h.I
  cases n with
  | zero =>
    simp only [List.replicate_zero, List.nil_append] at hw h ⊢
    refine ⟨.D0, Lt, _, rfl, fun i => ?_, Ph.F m ρ l' ⟨fun y => ?_, h.dg, ⟨y, y0, y1, ?_⟩, ⟨f, f0, f1, ?_⟩, ?_⟩
      (by omega) hi, fun y => ?_, fun y => Nat.le_succ _, ?_⟩
    · cases i with
      | X y => exact M _
      | I => exact M _
      | W => simp only [box]; rw [hw]; have := bit_cell false (ρ :: l') y0 y1; simpa [bt] using this
    · simp [TM.app, upd, h.X]
    · simp only [TM.app, upd]; rw [hw]; simp [wd, bt]; ring
    · simp only [TM.app, upd]; rw [hI]; ring
    · have := h.len; simp only [List.length_cons] at this ⊢; omega
    · simp [upd]
    · simp only [upd]; rw [List.length_cons (as := ρ :: l'), pow_succ (4 : ℝ), mul_comm]
  | succ n =>
    simp only [List.replicate_succ, List.cons_append] at hw h ⊢
    refine ⟨.D1, Lt, _, rfl, fun i => ?_, Ph.D (m + 1) n ρ l' ⟨fun y => ?_, h.dg, ⟨y, y0, y1, ?_⟩, ⟨f, f0, f1, ?_⟩, ?_⟩
      (by omega) (by rw [show m + 1 + n = m + (n + 1) by ring]; exact hi), fun y => ?_, fun y => Nat.le_succ _, ?_⟩
    · cases i with
      | X y => exact M _
      | I =>
        simp only [box]; rw [hI]
        have hm : (m : ℝ) ≤ T.st - 2 := by
          have : (m : ℝ) + 2 ≤ T.st := by exact_mod_cast (by omega : m + 2 ≤ T.st)
          linarith
        have := mul_le_mul_of_nonneg_left hm (by positivity : (0 : ℝ) ≤ kp T.sy T.st * T.sy)
        exact ⟨mul_le_mul_of_nonneg_right (by push_cast; linarith [(by positivity : (0 : ℝ) ≤ kp T.sy T.st * (T.sy * m))]) i0.le,
          mul_le_mul_of_nonneg_right (by push_cast; linarith) i0.le⟩
      | W => simp only [box]; rw [hw]; have := bit_cell true (List.replicate n true ++ false :: ρ :: l') y0 y1
             simp only [bt, if_true] at this; constructor <;> linarith
    · simp [TM.app, upd, h.X]
    · simp only [TM.app, upd]; rw [hw]; simp [wd, bt]; ring
    · simp only [TM.app, upd]; rw [hI]; push_cast; ring
    · have := h.len; simp only [List.length_cons] at this ⊢; omega
    · simp [upd]
    · simp only [upd]; rw [List.length_cons, pow_succ (4 : ℝ), mul_comm]

theorem nxF {p : ℕ} {ρ : Bool} {l' : List Bool} (h : At T v Lt (ρ :: l') (kp T.sy T.st * (T.sy * p))) (hp : p < T.st)
    (hi : T.Imm (cfX (!ρ) p 0 Lt)) : ∃ β Lt' l'', β.src = .F ∧ Nx T v Lt (ρ :: l') β Lt' l'' := by
  have hs := ok.sy2; have hq := ok.st2
  have M := h.mem01 ok (by have := (pos_lt ok hp (a := 0) (by omega)).1; simpa using this)
  obtain ⟨y, y0, y1, hw⟩ := h.W
  obtain ⟨f, f0, f1, hI⟩ := h.I
  refine ⟨.F ρ, Lt, T.tab, rfl, fun i => ?_, Ph.E (!ρ) p 0 ⟨fun y => ?_, h.dg, ⟨v .W, (M _).1, (M _).2, ?_⟩, ⟨f, f0, f1, ?_⟩, le_rfl⟩
      hp ?_ (fun _ => rfl) hi, fun y => ?_, fun y => Nat.le_succ _, ?_⟩
  · cases i with
    | X y => exact M _
    | I => exact M _
    | W => simp only [box]; rw [hw]; exact bit_cell ρ l' y0 y1
  · simp [TM.app, upd, h.X]
  · simp only [TM.app, upd]; rw [← wd_eq]
  · simp only [TM.app, upd]; rw [hI]; push_cast; ring
  · have := h.dg (!ρ)
    cases hx : Lt (!ρ) with
    | nil => simp; omega
    | cons a L => rw [hx] at this; simpa using this a List.mem_cons_self
  · simp [upd]
  · simp only [upd]; rw [← mul_pow]; norm_num; exact one_le_pow₀ (by norm_num)

theorem nx {σ : USt} {l : List Bool} (h : Ph T σ v Lt l) : ∃ β Lt' l', β.src = σ ∧ Nx T v Lt l β Lt' l' := by
  cases h with
  | E x p c h hp hc h0 hi => exact nxE ok h hp hc h0 hi
  | A p a o h hp ha ho hl hd hi => exact nxA ok h hp ha ho hl hd hi
  | C t c n p L ρ l' h hp hL hc hi => exact nxC ok h hp hL hc hi
  | D m n ρ l' h hp hi => exact nxD ok h hp hi
  | F p ρ l' h hp hi => exact nxF ok h hp hi

omit ok in
theorem Ph.len {σ : USt} {l : List Bool} (h : Ph T σ v Lt l) : l.length ≤ T.tab.length := by
  cases h with
  | E x p c h => exact h.len
  | A p a o h => exact h.len
  | C t c n p L ρ l' h => exact h.len
  | D m n ρ l' h => exact h.len
  | F p ρ l' h => exact h.len

/-- An infinite `0`-run with controlled slopes. -/
structure Inf (T : TM) (β : ℕ → UBr) (u : ℕ → URg → ℝ) (C : ℝ) : Prop where
  C1 : 1 ≤ C
  rat : ∀ i, ∃ r : ℚ, (r : ℝ) = u 0 i
  nn : ∀ k i, 0 ≤ u k i
  bx : ∀ k i, (box T.sy T.st (β k) i).1 ≤ u k i ∧ u k i ≤ (box T.sy T.st (β k) i).2
  st : ∀ k, (β (k + 1)).src = (β k).tgt
  up : ∀ k i, u (k + 1) i = (upd T.sy T.st T.tab (β k) i).1 * u k i + (upd T.sy T.st T.tab (β k) i).2
  /-- The weight `W n i` bounds the growth of an error in register `i` from term `n` on. -/
  wt : ∃ W : ℕ → URg → ℝ, (∀ n i, 1 ≤ W n i) ∧ (∀ n i, (upd T.sy T.st T.tab (β n) i).1 * W (n + 1) i ≤ W n i) ∧
    ∀ n i, W n i ≤ C * (2 * bs T.sy) ^ n

theorem inf_of_ph {σ : USt} {l : List Bool} (h : Ph T σ v Lt l) (hr : ∀ i, ∃ r : ℚ, (r : ℝ) = v i) :
    ∃ β u C, Inf T β u C ∧ u 0 = v := by
  let P := {x : USt × (URg → ℝ) × (Bool → List ℕ) × List Bool // Ph T x.1 x.2.1 x.2.2.1 x.2.2.2}
  have ex : ∀ x : P, ∃ β, ∃ y : P, β.src = x.1.1 ∧ y.1.1 = β.tgt ∧ y.1.2.1 = T.app β x.1.2.1 ∧
      Nx T x.1.2.1 x.1.2.2.1 x.1.2.2.2 β y.1.2.2.1 y.1.2.2.2 := fun ⟨x, hx⟩ => by
    obtain ⟨β, Lt', l', h1, h2⟩ := nx ok hx
    exact ⟨β, ⟨(β.tgt, T.app β x.2.1, Lt', l'), h2.ph⟩, h1, rfl, rfl, h2⟩
  choose B f hB hf1 hf2 hf3 using ex
  let X : ℕ → P := fun n => f^[n] ⟨(σ, v, Lt, l), h⟩
  have X1 : ∀ n, X (n + 1) = f (X n) := fun n => Function.iterate_succ_apply' f n _
  have b1 : (1 : ℝ) ≤ 2 * bs T.sy := by
    have : (0 : ℝ) ≤ T.sy := Nat.cast_nonneg _
    unfold bs; linarith
  have N := fun n => hf3 (X n)
  have pX : ∀ x, ∀ n, ((X n).1.2.2.1 x).length ≤ (Lt x).length + n := fun x n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => rw [X1]; have := (N n).sL x; omega
  refine ⟨fun n => B (X n), fun n => (X n).1.2.1, (2 * bs T.sy) ^ (Lt true).length * (2 * bs T.sy) ^ (Lt false).length * 4 ^ T.tab.length,
    ⟨?_, hr, fun k i => ((X k).2.mem01 ok i).1, fun k i => (N k).bx i, fun k => ?_, fun k i => ?_, ?_⟩, rfl⟩
  · exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ b1) (one_le_pow₀ b1)) (one_le_pow₀ (by norm_num))
  · rw [hB, X1, hf1]
  · rw [X1, hf2]; rfl
  · have a1 := one_le_pow₀ (n := (Lt true).length) b1
    have a2 := one_le_pow₀ (n := (Lt false).length) b1
    have a3 := one_le_pow₀ (n := T.tab.length) (by norm_num : (1 : ℝ) ≤ 4)
    refine ⟨fun n i => match i with
      | .X x => (2 * bs T.sy) ^ ((X n).1.2.2.1 x).length
      | .W => 4 ^ ((X n).1.2.2.2).length
      | .I => 1, fun n i => ?_, fun n i => ?_, fun n i => ?_⟩
    · cases i with
      | X x => exact one_le_pow₀ b1
      | W => exact one_le_pow₀ (by norm_num)
      | I => exact le_rfl
    · cases i with
      | X x => simp only [X1]; exact (N n).sX x
      | W => simp only [X1]; exact (N n).sW
      | I =>
        obtain ⟨h1, h2, i0, b0, h5, h6, ib, h8, h9⟩ := sizes ok.sy2 ok.st2
        have : (io T.sy T.st : ℝ) ≤ 1 := ib.trans (by unfold bs; rw [div_le_one (by linarith)]; linarith)
        cases B (X n) <;> simp only [upd] <;> linarith
    · have a4 := one_le_pow₀ (n := n) b1
      cases i with
      | X x =>
        refine (pow_le_pow_right₀ b1 (pX x n)).trans ?_
        rw [pow_add]
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        cases x
        · exact (le_mul_of_one_le_left (by linarith) a1).trans (le_mul_of_one_le_right (by positivity) a3)
        · exact (le_mul_of_one_le_right (by linarith) a2).trans (le_mul_of_one_le_right (by positivity) a3)
      | W =>
        refine (pow_le_pow_right₀ (by norm_num) (X n).2.len).trans ?_
        exact (le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le a1 a2)).trans (le_mul_of_one_le_right (by positivity) a4)
      | I => exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le a1 a2) a3) a4

omit ok in
theorem cd_rat (s : ℕ) (L : List ℕ) : ∃ r : ℚ, (r : ℝ) = cd s L := by
  induction L with
  | nil => exact ⟨(s + 1 / 4 + 1 / 2 / 2) * (1 / (s + 1)), by simp only [cd, cel, bs]; push_cast; ring⟩
  | cons a L ih => obtain ⟨r, hr⟩ := ih; exact ⟨(a + 1 / 4 + r / 2) * (1 / (s + 1)), by simp only [cd, cel, bs]; rw [← hr]; push_cast; ring⟩

omit ok in
theorem wd_rat (l : List Bool) : ∃ r : ℚ, (r : ℝ) = wd l (1 / 2) := by
  induction l with
  | nil => exact ⟨1 / 2, by simp [wd]⟩
  | cons t l ih =>
    obtain ⟨r, hr⟩ := ih
    exact ⟨((if t then 1 else 0) + 1 / 4 + r / 2) / 2, by simp only [wd, bt]; rw [← hr]; cases t <;> simp⟩

/-- Proposition 6.1 (b). -/
theorem uni_b (he : T.Escapes) : ∃ β u C, Inf T β u C := by
  obtain ⟨c, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := he
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ k : ℤ, (c 0).2 k ≠ 0 → k.natAbs < m := by
    obtain ⟨m, hm⟩ := (h4.image Int.natAbs).bddAbove
    exact ⟨m + 1, fun k hk => Nat.lt_succ_of_le (hm ⟨k, hk, rfl⟩)⟩
  let Lt : Bool → List ℕ := fun x => (List.range m).map fun n : ℕ => (c 0).2 (if x then -(n : ℤ) - 1 else n + 1)
  have gL : ∀ x n, (Lt x).getD n 0 = (c 0).2 (if x then -(n : ℤ) - 1 else n + 1) := fun x n => by
    simp only [Lt, List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hn : n < m
    · rw [List.getElem?_range hn]; rfl
    · rw [List.getElem?_eq_none (by simpa using hn)]
      by_contra hne
      have := hm _ (Ne.symm hne)
      cases x <;> simp at this <;> omega
  have dg : ∀ x, ∀ a ∈ Lt x, a < T.sy := fun x a ha => by
    obtain ⟨n, -, rfl⟩ := List.mem_map.1 ha; exact h2 _
  let v : URg → ℝ := fun | .X x => cd T.sy (Lt x) | .W => wd T.tab (1 / 2)
                         | .I => ((kp T.sy T.st * (T.sy * (c 0).1 + (c 0).2 0) : ℕ) + 1 / 2) * io T.sy T.st
  have P : Ph T .A v Lt T.tab := by
    have := (pos_lt ok h1 (h2 0)).1
    refine Ph.A (c 0).1 ((c 0).2 0) _ ⟨fun _ => rfl, dg, ⟨1 / 2, by norm_num, by norm_num, rfl⟩,
      ⟨1 / 2, by norm_num, by norm_num, rfl⟩, le_rfl⟩ h1 (h2 0) le_rfl (by rw [tab_len ok]; omega) ?_ ?_
    · rw [mul_comm T.sy]; have := h2 0; exact tab_drop ok (by nlinarith)
    · refine ⟨c, Prod.ext rfl (funext fun k => ?_), h3⟩
      simp only [tape, gL, if_true, Bool.false_eq_true, if_false]
      split_ifs with k1 k2
      · rw [k1]
      · exact congrArg _ (by omega)
      · exact congrArg _ (by omega)
  obtain ⟨β, u, C, h5, -⟩ := inf_of_ph ok P fun i => by
    cases i with
    | X x => exact cd_rat _ _
    | W => exact wd_rat _
    | I => exact ⟨((kp T.sy T.st * (T.sy * (c 0).1 + (c 0).2 0) : ℕ) + 1 / 2) * (1 / (kp T.sy T.st * (T.st * T.sy))), by
        simp only [v, io]; push_cast; ring⟩
  exact ⟨β, u, C, h5⟩

end Orthant
