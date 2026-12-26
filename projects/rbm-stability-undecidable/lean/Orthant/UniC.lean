import Orthant.UniB

/-! # Proposition 6.1 (b): the invariant is kept by a branch -/

namespace Orthant
open Set

/-- The update of the branch `β`. -/
noncomputable def TM.app (T : TM) (β : UBr) (v : URg → ℝ) (i : URg) : ℝ :=
  (upd T.sy T.st T.tab β i).1 * v i + (upd T.sy T.st T.tab β i).2

/-- One step of the run, with the change of the two potentials. -/
structure Nx (T : TM) (v : URg → ℝ) (Lt : Bool → List ℕ) (l : List Bool) (β : UBr) (Lt' : Bool → List ℕ) (l' : List Bool) : Prop where
  bx : ∀ i, (box T.sy T.st β i).1 ≤ v i ∧ v i ≤ (box T.sy T.st β i).2
  ph : Ph T β.tgt (T.app β v) Lt' l'
  sX : ∀ x, (upd T.sy T.st T.tab β (.X x)).1 * (2 * bs T.sy : ℝ) ^ (Lt' x).length ≤ (2 * bs T.sy) ^ (Lt x).length
  sL : ∀ x, (Lt' x).length ≤ (Lt x).length + 1
  sW : (upd T.sy T.st T.tab β .W).1 * (4 : ℝ) ^ l'.length ≤ 4 ^ l.length

variable {T : TM} (ok : T.Ok) {v : URg → ℝ} {Lt : Bool → List ℕ} {l : List Bool}

theorem wd01 (l : List Bool) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) : 0 ≤ wd l y ∧ wd l y ≤ 1 :=
  ⟨wd0 l y0, by simpa using wd1 (d := 0) le_rfl l (by simpa using y1)⟩

theorem bit_cell (t : Bool) (l : List Bool) {y : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) :
    (bt t / 2 + 1 / 8 : ℝ) ≤ wd (t :: l) y ∧ wd (t :: l) y ≤ bt t / 2 + 3 / 8 := by
  have := wd01 l y0 y1; simp only [wd]; constructor <;> linarith

include ok
theorem At.mem01 {o : ℕ} (h : At T v Lt l o) (ho : o + 1 ≤ kp T.sy T.st * (T.st * T.sy)) (i : URg) : 0 ≤ v i ∧ v i ≤ 1 := by
  obtain ⟨-, -, i0, -, e, -⟩ := sizes ok.sy2 ok.st2
  cases i with
  | X x => rw [h.X]; exact cd01 ok.sy2 _ (h.dg x)
  | W => obtain ⟨y, y0, y1, e⟩ := h.W; rw [e]; exact wd01 l y0 y1
  | I =>
    obtain ⟨f, f0, f1, e'⟩ := h.I
    have : (o : ℝ) + 1 ≤ kp T.sy T.st * (T.st * T.sy) := by exact_mod_cast ho
    rw [e']
    refine ⟨by positivity, ?_⟩
    calc (o + f) * io T.sy T.st ≤ (kp T.sy T.st * (T.st * T.sy)) * io T.sy T.st :=
          mul_le_mul_of_nonneg_right (by linarith) i0.le
      _ = 1 := by linarith

theorem pos_lt {p a : ℕ} (hp : p < T.st) (ha : a < T.sy) : kp T.sy T.st * (T.sy * p + a) + 1 ≤ kp T.sy T.st * (T.st * T.sy) ∧
    kp T.sy T.st * (T.sy * p + a) + kp T.sy T.st ≤ kp T.sy T.st * (T.st * T.sy) := by
  have k1 : 1 ≤ kp T.sy T.st := by unfold kp; omega
  have : T.sy * p + a + 1 ≤ T.st * T.sy := by nlinarith
  have := Nat.mul_le_mul_left (kp T.sy T.st) this
  rw [Nat.mul_succ] at this
  omega

theorem Ph.mem01 {σ : USt} (h : Ph T σ v Lt l) (i : URg) : 0 ≤ v i ∧ v i ≤ 1 := by
  have h2 := ok.sy2; have h3 := ok.st2
  have := pos_lt ok (p := 0) (a := 0) (by omega) (by omega)
  cases h with
  | E x p c h hp hc h0 hi => exact h.mem01 ok (pos_lt ok hp (by omega)).1 i
  | A p a o h hp ha ho hl hd hi => exact h.mem01 ok (by have := (pos_lt ok hp ha).1; omega) i
  | C t c n p L ρ l' h hp hL hc hi => exact h.mem01 ok (by omega) i
  | D m n ρ l' h hp hi => exact h.mem01 ok (by have := (pos_lt ok (p := m) (a := 0) (by omega) (by omega)).1; simpa using this) i
  | F p ρ l' h hp hi => exact h.mem01 ok (by have := (pos_lt ok hp (a := 0) (by omega)).1; simpa using this) i

theorem cel_cell (a : ℕ) {x : ℝ} (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    (a + 1 / 4) / bs T.sy ≤ cel T.sy a x ∧ cel T.sy a x ≤ (a + 3 / 4) / bs T.sy := by
  have b0 : (0 : ℝ) < bs T.sy := by unfold bs; positivity
  unfold cel; rw [mul_one_div]
  exact ⟨div_le_div_of_nonneg_right (by linarith) b0.le, div_le_div_of_nonneg_right (by linarith) b0.le⟩

/-- State `E_x`. -/
theorem nxE {x : Bool} {p c : ℕ} (h : At T v Lt T.tab (kp T.sy T.st * (T.sy * p + c))) (hp : p < T.st)
    (hc : (Lt x).headD 0 + c < T.sy) (h0 : Lt x = [] → c = 0) (hi : T.Imm (cfX x p c Lt)) :
    ∃ β Lt' l', β.src = .E x ∧ Nx T v Lt T.tab β Lt' l' := by
  have hs := ok.sy2; have hq := ok.st2
  obtain ⟨h1, h2, i0, b0, h5, h6, ib, h8, h9⟩ := sizes hs hq
  have B0 : (0 : ℝ) < bs T.sy := by unfold bs; positivity
  have M := h.mem01 ok (pos_lt ok hp (show c < T.sy by omega)).1
  have ne : (x = !x) = False := by cases x <;> simp
  have hw := h.W; have hI := h.I
  -- the next state is `A` in the first two cases
  have toA : ∀ (Lt' : Bool → List ℕ) (v' : URg → ℝ), (∀ y, v' (.X y) = cd T.sy (Lt' y)) → (∀ y, ∀ a ∈ Lt' y, a < T.sy) →
      v' .W = v .W → v' .I = v .I →
      cfX x p c Lt = (p, tape c (fun n => (Lt' true).getD n 0) (fun n => (Lt' false).getD n 0)) → Ph T .A v' Lt' T.tab :=
    fun Lt' v' k1 k2 k3 k4 k5 => by
      have hc' : c < T.sy := by omega
      refine Ph.A p c _ ⟨k1, k2, by rw [k3]; exact hw, by rw [k4]; exact hI, le_rfl⟩ hp hc' le_rfl ?_ ?_ (k5 ▸ hi)
      · rw [tab_len ok]; have := (pos_lt ok hp hc').1; omega
      · rw [mul_comm T.sy p]; exact tab_drop ok (by nlinarith)
  have cong : ∀ {c1 c2 : ℕ} {l1 l2 r1 r2 : ℕ → ℕ}, c1 = c2 → l1 = l2 → r1 = r2 → (p, tape c1 l1 r1) = (p, tape c2 l2 r2) :=
    fun h1 h2 h3 => by rw [h1, h2, h3]
  cases hx : Lt x with
  | nil =>
    obtain rfl := h0 hx
    have e := h.X x
    rw [hx] at e
    refine ⟨.Em x, Lt, T.tab, rfl, fun i => ?_, toA _ _ (fun y => ?_) h.dg ?_ ?_ ?_, fun y => ?_, fun y => Nat.le_succ _, ?_⟩
    · cases i with
      | X y =>
        simp only [box]; split_ifs with hy
        · subst hy; rw [e]; exact cel_cell ok _ (by norm_num) (by norm_num)
        · exact M _
      | I => exact M _
      | W => exact M _
    · simp only [TM.app, upd]; split_ifs with hy
      · subst hy; rw [hx, e]; simp only [cd, cel]; field_simp; ring
      · rw [h.X]; ring
    · simp [TM.app, upd]
    · simp [TM.app, upd]
    · cases x <;> refine cong ?_ ?_ ?_ <;> simp [hx]
    · simp only [upd]; split_ifs
      · exact (mul_le_mul_of_nonneg_right (by norm_num) (by positivity)).trans (one_mul _).le
      · rw [one_mul]
    · simp [upd]
  | cons a L =>
    have e := h.X x
    rw [hx] at e hc
    simp only [List.headD_cons] at hc
    have dg := h.dg x
    rw [hx] at dg
    have cL := cd01 hs L fun a' h' => dg a' (List.mem_cons_of_mem _ h')
    cases a with
    | zero =>
      refine ⟨.E0 x, Function.update Lt x L, T.tab, rfl, fun i => ?_, toA _ _ (fun y => ?_) (fun y => ?_) ?_ ?_ ?_, fun y => ?_, fun y => ?_, ?_⟩
      · cases i with
        | X y =>
          simp only [box]; split_ifs with hy
          · subst hy; rw [e]; have := cel_cell ok 0 cL.1 cL.2; simpa [cd] using this
          · exact M _
        | I => exact M _
        | W => exact M _
      · simp only [TM.app, upd]; split_ifs with hy
        · subst hy; rw [e, Function.update_self]; simp only [cd, cel]; push_cast; field_simp; ring
        · rw [h.X, Function.update_of_ne (Ne.symm hy)]; ring
      · by_cases hy : y = x
        · subst hy; rw [Function.update_self]; exact fun a' h' => dg a' (List.mem_cons_of_mem _ h')
        · rw [Function.update_of_ne hy]; exact h.dg y
      · simp [TM.app, upd]
      · simp [TM.app, upd]
      · cases x <;> refine cong ?_ ?_ ?_ <;> simp [hx]
      · simp only [upd]; split_ifs with hy
        · subst hy; rw [Function.update_self, hx, List.length_cons, pow_succ, mul_comm]
        · rw [Function.update_of_ne (Ne.symm hy), one_mul]
      · by_cases hy : y = x
        · subst hy; rw [Function.update_self, hx, List.length_cons]; omega
        · rw [Function.update_of_ne hy]; omega
      · simp [upd]
    | succ a =>
      have ha : (a : ℝ) + 1 + 1 ≤ T.sy := by have : a + 1 + 1 ≤ T.sy := by omega
                                             exact_mod_cast this
      refine ⟨.E1 x, Function.update Lt x (a :: L), T.tab, rfl, fun i => ?_, Ph.E x p (c + 1) ⟨fun y => ?_, fun y => ?_, ?_, ?_, le_rfl⟩ hp ?_ ?_ ?_, fun y => ?_, fun y => ?_, ?_⟩
      · cases i with
        | X y =>
          simp only [box]; split_ifs with hy
          · subst hy; rw [e]; have := cel_cell ok (a + 1) cL.1 cL.2
            refine ⟨le_trans (div_le_div_of_nonneg_right ?_ B0.le) this.1, this.2.trans (div_le_div_of_nonneg_right ?_ B0.le)⟩ <;>
              push_cast <;> linarith [(Nat.cast_nonneg a : (0 : ℝ) ≤ a)]
          · exact M _
        | I =>
          simp only [box]
          obtain ⟨f, f0, f1, e'⟩ := hI
          rw [e']
          have hj : T.sy * p + c + 2 ≤ T.st * T.sy := by nlinarith
          have hj' : (T.sy : ℝ) * p + c + 2 ≤ T.st * T.sy := by exact_mod_cast hj
          have := mul_le_mul_of_nonneg_left hj' (Nat.cast_nonneg (kp T.sy T.st))
          constructor
          · exact mul_le_mul_of_nonneg_right (by push_cast; nlinarith [(Nat.cast_nonneg p : (0 : ℝ) ≤ p), (Nat.cast_nonneg c : (0 : ℝ) ≤ c), (by positivity : (0 : ℝ) ≤ kp T.sy T.st * (T.sy * p + c))]) i0.le
          · exact mul_le_mul_of_nonneg_right (by push_cast; linarith) i0.le
        | W => exact M _
      · simp only [TM.app, upd]; split_ifs with hy
        · subst hy; rw [e, Function.update_self]; simp only [cd, cel]; push_cast; ring
        · rw [h.X, Function.update_of_ne (Ne.symm hy)]; ring
      · by_cases hy : y = x
        · subst hy; rw [Function.update_self]; intro a' h'
          rcases List.mem_cons.1 h' with rfl | h'
          · omega
          · exact dg a' (List.mem_cons_of_mem _ h')
        · rw [Function.update_of_ne hy]; exact h.dg y
      · obtain ⟨y, y0, y1, e'⟩ := hw
        exact ⟨y, y0, y1, by simp [TM.app, upd, e']⟩
      · obtain ⟨f, f0, f1, e'⟩ := hI
        exact ⟨f, f0, f1, by simp only [TM.app, upd]; rw [e']; push_cast; ring⟩
      · rw [Function.update_self, List.headD_cons]; omega
      · rw [Function.update_self]; simp
      · have : cfX x p c Lt = cfX x p (c + 1) (Function.update Lt x (a :: L)) := by
          cases x <;> refine cong ?_ ?_ ?_ <;> simp [hx] <;> omega
        exact this ▸ hi
      · simp only [upd]; split_ifs with hy
        · subst hy; rw [Function.update_self, hx, List.length_cons, List.length_cons, one_mul]
        · rw [Function.update_of_ne (Ne.symm hy), one_mul]
      · by_cases hy : y = x
        · subst hy; rw [Function.update_self, hx, List.length_cons]; simp
        · rw [Function.update_of_ne hy]; omega
      · simp [upd]

end Orthant
