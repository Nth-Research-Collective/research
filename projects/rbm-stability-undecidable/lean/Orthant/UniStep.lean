import Orthant.Uni

/-! # One step of a `δ`-run of the universal machine, `δ = ι/100` -/

namespace Orthant
open Set

/-- A `δ`-run with `N` terms and `δ = ι/100`. -/
structure Rn (s q : ℕ) (w : List Bool) (N : ℕ) (β : ℕ → UBr) (u : ℕ → URg → ℝ) : Prop where
  nn : ∀ k i, 0 ≤ u k i
  bx : ∀ k < N, ∀ i, (box s q (β k) i).1 - io s q / 100 ≤ u k i ∧ u k i ≤ (box s q (β k) i).2 + io s q / 100
  st : ∀ k, k + 1 < N → (β (k + 1)).src = (β k).tgt
  up : ∀ k, k + 1 < N → ∀ i, u (k + 1) i = max 0 ((upd s q w (β k) i).1 * u k i + (upd s q w (β k) i).2)

variable {s q : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q) {w : List Bool} {N k : ℕ} {β : ℕ → UBr} {u : ℕ → URg → ℝ}

theorem bt01 (t : Bool) : (0 : ℝ) ≤ bt t ∧ (bt t : ℝ) ≤ 1 := by cases t <;> simp [bt]

/-- A bit in front is read correctly. -/
theorem bit_eq {t t' : Bool} {x d : ℝ} (d0 : d ≤ 1 / 100) (x0 : 0 ≤ x) (x1 : x ≤ 1 + d)
    (h1 : bt t' / 2 + 1 / 8 - d ≤ (bt t + 1 / 4 + x / 2) / 2) (h2 : (bt t + 1 / 4 + x / 2) / 2 ≤ bt t' / 2 + 3 / 8 + d) :
    t = t' := by
  cases t <;> cases t' <;> simp only [bt, if_true, if_false, Bool.false_eq_true] at h1 h2 ⊢ <;> linarith

namespace Rn
variable (R : Rn s q w N β u)
include hs hq R

/-- The sizes of `ι` and `1/𝖻` that the estimates use, with `i = ι` and `b = 1/𝖻`. -/
theorem sz : (0 : ℝ) < io s q ∧ (io s q : ℝ) ≤ 1 / 24 ∧ (0 : ℝ) < 1 / bs s ∧ (1 / bs s : ℝ) ≤ 1 / 3 ∧
    (io s q : ℝ) ≤ 1 / bs s ∧ (1 / bs s : ℝ) * (s + 1) = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := sizes hs hq
  refine ⟨h3, ?_, h4, ?_, h7, h6⟩
  · have : (24 : ℝ) ≤ kp s q * (q * s) := by nlinarith
    have := mul_le_mul_of_nonneg_left this h3.le; linarith
  · unfold bs; exact one_div_le_one_div_of_le (by norm_num) (by linarith)

theorem le1 (hk : k < N) (r : URg) : u k r ≤ 1 + io s q / 100 := by
  have := (R.bx k hk r).2
  have := (uni_fits hs hq w (le_refl (2 : ℝ))).hi1 (β k) r
  change (box s q (β k) r).2 ≤ 1 at this
  linarith

/-- The result of a pop. -/
noncomputable def _root_.Orthant.pop (t : Bool) (W : ℝ) : ℝ := max 0 (4 * W + (-(2 * bt t) - 1 / 2))

omit R hs hq in
theorem _root_.Orthant.pop_eq {t : Bool} {x : ℝ} (x0 : 0 ≤ x) : pop t ((bt t + 1 / 4 + x / 2) / 2) = x := by
  unfold pop; rw [show 4 * ((bt t + 1 / 4 + x / 2) / 2) + (-(2 * bt t) - 1 / 2) = x by ring, max_eq_right x0]

theorem stepA (hk : k + 1 < N) (h : (β k).src = .A) : ∃ t : Bool,
    bt t / 2 + 1 / 8 - io s q / 100 ≤ u k .W ∧ u k .W ≤ bt t / 2 + 3 / 8 + io s q / 100 ∧
    u (k + 1) .W = pop t (u k .W) ∧
    ((5 / 4 * io s q - io s q / 100 ≤ u k .I ∧ (β (k + 1)).src = .A ∧ u (k + 1) .I = u k .I - io s q ∧
      ∀ y, u (k + 1) (.X y) = u k (.X y)) ∨
     (u k .I ≤ 3 / 4 * io s q + io s q / 100 ∧ (β (k + 1)).src = .C t ∧ u (k + 1) .I = u k .I ∧
      ∀ y, u (k + 1) (.X y) = if t = y then (1 / 4 + u k (.X y) / 2) / bs s else u k (.X y))) := by
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := sz hs hq R
  have B := R.bx k (by omega); have S := R.st k hk; have U := R.up k hk
  have nn := R.nn k
  cases hb : β k with
  | A1 t =>
    rw [hb] at B S; simp only [hb] at U
    refine ⟨t, (B .W).1, (B .W).2, U .W, Or.inl ⟨(B .I).1, S, ?_, fun y => ?_⟩⟩
    · have := (B .I).1; have e := U .I
      simp only [box, upd] at this e
      rw [e, max_eq_right (by linarith)]; ring
    · have e := U (.X y); simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
  | A0 t =>
    rw [hb] at B S; simp only [hb] at U
    refine ⟨t, (B .W).1, (B .W).2, U .W, Or.inr ⟨(B .I).2, S, ?_, fun y => ?_⟩⟩
    · have e := U .I; simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
    · have e := U (.X y); simp only [upd] at e
      have b2 : (0 : ℝ) < bs s := by unfold bs; positivity
      split_ifs at e ⊢
      · rw [e]
        have : 1 / (2 * bs s) * u k (.X y) + 1 / (4 * bs s) = (1 / 4 + u k (.X y) / 2) / bs s := by field_simp; ring
        simp only [this]; exact max_eq_right (div_nonneg (by linarith [nn (.X y)]) b2.le)
      · rw [e]; simp only [one_mul, add_zero]; exact max_eq_right (nn _)
  | _ => rw [hb] at h; simp [UBr.src] at h

theorem stepC {x : Bool} (hk : k + 1 < N) (h : (β k).src = .C x) : ∃ t : Bool,
    bt t / 2 + 1 / 8 - io s q / 100 ≤ u k .W ∧ u k .W ≤ bt t / 2 + 3 / 8 + io s q / 100 ∧
    u (k + 1) .W = pop t (u k .W) ∧
    ((t = true ∧ u k (.X x) ≤ (s - 2 + 3 / 4) * (1 / bs s) + io s q / 100 ∧ (β (k + 1)).src = .C x ∧
      u (k + 1) .I = u k .I ∧ ∀ y, u (k + 1) (.X y) = if x = y then u k (.X y) + 1 / bs s else u k (.X y)) ∨
     (t = false ∧ (β (k + 1)).src = .D ∧ u (k + 1) .I = (1 / 4 + u k .I / 2) * io s q ∧
      ∀ y, u (k + 1) (.X y) = u k (.X y))) := by
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := sz hs hq R
  have B := R.bx k (by omega); have S := R.st k hk; have U := R.up k hk
  have nn := R.nn k
  cases hb : β k with
  | C1 x' =>
    rw [hb] at B S h; simp only [hb] at U
    obtain rfl : x' = x := by simpa [UBr.src] using h
    have bW := B .W; have e := U .W
    simp only [box, upd] at bW e
    refine ⟨true, ?_, ?_, ?_, Or.inl ⟨rfl, ?_, S, ?_, fun y => ?_⟩⟩
    · simp only [bt, if_true]; linarith
    · simp only [bt, if_true]; linarith
    · rw [e]; unfold pop; congr 1; simp only [bt, if_true]; ring
    · have := (B (.X x')).2; simp only [box, if_true] at this; rw [mul_one_div]; exact this
    · have e := U .I; simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
    · have e := U (.X y); simp only [upd] at e
      split_ifs at e ⊢ <;> rw [e]
      · simp only [one_mul]; exact max_eq_right (by linarith [nn (.X y)])
      · simp only [one_mul, add_zero]; exact max_eq_right (nn _)
  | C0 x' =>
    rw [hb] at B S; simp only [hb] at U
    have bW := B .W; have e := U .W
    simp only [box, upd] at bW e
    refine ⟨false, ?_, ?_, ?_, Or.inr ⟨rfl, S, ?_, fun y => ?_⟩⟩
    · simp only [bt, Bool.false_eq_true, if_false]; linarith
    · simp only [bt, Bool.false_eq_true, if_false]; linarith
    · rw [e]; unfold pop; congr 1; simp only [bt, Bool.false_eq_true, if_false]; ring
    · have e := U .I; simp only [upd] at e
      rw [e, max_eq_right (by have := nn .I; positivity)]; ring
    · have e := U (.X y); simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
  | _ => rw [hb] at h; simp [UBr.src] at h

theorem stepD (hk : k + 1 < N) (h : (β k).src = .D) : ∃ t : Bool,
    bt t / 2 + 1 / 8 - io s q / 100 ≤ u k .W ∧ u k .W ≤ bt t / 2 + 3 / 8 + io s q / 100 ∧
    u (k + 1) .W = pop t (u k .W) ∧ (∀ y, u (k + 1) (.X y) = u k (.X y)) ∧
    ((t = true ∧ u k .I ≤ (kp s q * (s * (q - 2)) + 3 / 4) * io s q + io s q / 100 ∧ (β (k + 1)).src = .D ∧
      u (k + 1) .I = u k .I + kp s q * s * io s q) ∨
     (t = false ∧ (β (k + 1)).src = .F ∧ u (k + 1) .I = u k .I)) := by
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := sz hs hq R
  have B := R.bx k (by omega); have S := R.st k hk; have U := R.up k hk
  have nn := R.nn k
  cases hb : β k with
  | D1 =>
    rw [hb] at B S; simp only [hb] at U
    have bW := B .W; have e := U .W
    simp only [box, upd] at bW e
    refine ⟨true, ?_, ?_, ?_, fun y => ?_, Or.inl ⟨rfl, (B .I).2, S, ?_⟩⟩
    · simp only [bt, if_true]; linarith
    · simp only [bt, if_true]; linarith
    · rw [e]; unfold pop; congr 1; simp only [bt, if_true]; ring
    · have e := U (.X y); simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
    · have e := U .I; simp only [upd] at e
      rw [e, one_mul, max_eq_right (by have := nn .I; positivity)]
  | D0 =>
    rw [hb] at B S; simp only [hb] at U
    have bW := B .W; have e := U .W
    simp only [box, upd] at bW e
    refine ⟨false, ?_, ?_, ?_, fun y => ?_, Or.inr ⟨rfl, S, ?_⟩⟩
    · simp only [bt, Bool.false_eq_true, if_false]; linarith
    · simp only [bt, Bool.false_eq_true, if_false]; linarith
    · rw [e]; unfold pop; congr 1; simp only [bt, Bool.false_eq_true, if_false]; ring
    · have e := U (.X y); simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
    · have e := U .I; simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
  | _ => rw [hb] at h; simp [UBr.src] at h

omit R hs hq in
theorem _root_.Orthant.wd0 (w : List Bool) {x : ℝ} (x0 : 0 ≤ x) : 0 ≤ wd w x := by
  induction w with
  | nil => exact x0
  | cons t l ih => simp only [wd]; have := (bt01 t).1; positivity

theorem stepF (hk : k + 1 < N) (h : (β k).src = .F) : ∃ t : Bool,
    bt t / 2 + 1 / 8 - io s q / 100 ≤ u k .W ∧ u k .W ≤ bt t / 2 + 3 / 8 + io s q / 100 ∧
    u (k + 1) .W = wd w (u k .W) ∧ (∀ y, u (k + 1) (.X y) = u k (.X y)) ∧ (β (k + 1)).src = .E (!t) ∧
    u (k + 1) .I = u k .I := by
  have B := R.bx k (by omega); have S := R.st k hk; have U := R.up k hk
  have nn := R.nn k
  cases hb : β k with
  | F t =>
    rw [hb] at B S; simp only [hb] at U
    refine ⟨t, (B .W).1, (B .W).2, ?_, fun y => ?_, S, ?_⟩
    · have e := U .W; simp only [upd] at e
      rw [e, ← wd_eq, max_eq_right (wd0 _ (nn _))]
    · have e := U (.X y); simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
    · have e := U .I; simp only [upd] at e; rw [e, one_mul, add_zero, max_eq_right (nn _)]
  | _ => rw [hb] at h; simp [UBr.src] at h

theorem stepE {x : Bool} (hk : k + 1 < N) (h : (β k).src = .E x) :
    u (k + 1) .W = u k .W ∧ u (k + 1) (.X !x) = u k (.X !x) ∧
    ((5 / 4 * (1 / bs s) - io s q / 100 ≤ u k (.X x) ∧ u k (.X x) ≤ (s - 1 + 3 / 4) * (1 / bs s) + io s q / 100 ∧
      (β (k + 1)).src = .E x ∧ u (k + 1) .I = u k .I + kp s q * io s q ∧ u (k + 1) (.X x) = u k (.X x) - 1 / bs s) ∨
     ((β (k + 1)).src = .A ∧ u (k + 1) .I = u k .I ∧
      ((1 / 4 * (1 / bs s) - io s q / 100 ≤ u k (.X x) ∧ u k (.X x) ≤ 3 / 4 * (1 / bs s) + io s q / 100 ∧
        u (k + 1) (.X x) = max 0 (2 * bs s * u k (.X x) - 1 / 2)) ∨
       ((s + 1 / 4) * (1 / bs s) - io s q / 100 ≤ u k (.X x) ∧ u k (.X x) ≤ (s + 3 / 4) * (1 / bs s) + io s q / 100 ∧
        u (k + 1) (.X x) = u k (.X x) / 2 + (s + 1 / 2) / 2 * (1 / bs s))))) := by
  obtain ⟨i0, i1, b0, b1, ib, -⟩ := sz hs hq R
  have B := R.bx k (by omega); have S := R.st k hk; have U := R.up k hk
  have nn := R.nn k
  have ne : (x = !x) = False := by cases x <;> simp
  have b2 : (0 : ℝ) < bs s := by unfold bs; positivity
  generalize hbb : 1 / (bs s : ℝ) = b at *
  have dv : ∀ y : ℝ, y / bs s = y * b := fun y => by rw [← hbb]; ring
  cases hb : β k with
  | E1 x' =>
    rw [hb] at B S h; simp only [hb] at U
    obtain rfl : x' = x := by simpa [UBr.src] using h
    have bX := B (.X x'); have eW := U .W; have eI := U .I; have eX := U (.X x'); have eY := U (.X !x')
    simp only [box, upd, if_true, ne, if_false, one_mul, add_zero, dv] at bX eW eI eX eY
    refine ⟨by rw [eW, max_eq_right (nn _)], by rw [eY, max_eq_right (nn _)], Or.inl ⟨bX.1, bX.2, S, ?_, ?_⟩⟩
    · rw [eI, max_eq_right (by have := nn .I; positivity)]
    · rw [eX, max_eq_right (by linarith)]; ring
  | E0 x' =>
    rw [hb] at B S h; simp only [hb] at U
    obtain rfl : x' = x := by simpa [UBr.src] using h
    have bX := B (.X x'); have eW := U .W; have eI := U .I; have eX := U (.X x'); have eY := U (.X !x')
    simp only [box, upd, if_true, ne, if_false, one_mul, add_zero, dv] at bX eW eI eX eY
    exact ⟨by rw [eW, max_eq_right (nn _)], by rw [eY, max_eq_right (nn _)], Or.inr ⟨S,
      by rw [eI, max_eq_right (nn _)], Or.inl ⟨by linarith [bX.1], by linarith [bX.2], by rw [eX]; congr 1⟩⟩⟩
  | Em x' =>
    rw [hb] at B S h; simp only [hb] at U
    obtain rfl : x' = x := by simpa [UBr.src] using h
    have bX := B (.X x'); have eW := U .W; have eI := U .I; have eX := U (.X x'); have eY := U (.X !x')
    simp only [box, upd, if_true, ne, if_false, one_mul, add_zero, dv] at bX eW eI eX eY
    refine ⟨by rw [eW, max_eq_right (nn _)], by rw [eY, max_eq_right (nn _)], Or.inr ⟨S,
      by rw [eI, max_eq_right (nn _)], Or.inr ⟨bX.1, bX.2, ?_⟩⟩⟩
    rw [eX, max_eq_right (by have := nn (.X x'); positivity), ← hbb]; field_simp
  | _ => rw [hb] at h; simp [UBr.src] at h

end Rn
end Orthant
