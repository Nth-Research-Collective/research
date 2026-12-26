import Mathlib

/-!
# Two-jets with polynomial bounds

`JB F S a b c` bounds the value and the first two derivatives of `F` at `S`.
`PB r F` says that `F` is `C²` and that its two-jet is at most `C r^K` everywhere, for a weight `r ≥ 1`.
-/

noncomputable section

namespace NoiseWindows

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℝ A]

/-- Bounds for the two-jet of `F` at `S`. -/
structure JB (F : D → V) (S : D) (a b c : ℝ) : Prop where
  h0 : ‖F S‖ ≤ a
  h1 : ‖fderiv ℝ F S‖ ≤ b
  h2 : ‖fderiv ℝ (fderiv ℝ F) S‖ ≤ c

lemma norm_i1 (F : D → V) (S : D) : ‖iteratedFDeriv ℝ 1 F S‖ = ‖fderiv ℝ F S‖ :=
  norm_iteratedFDeriv_one F

lemma norm_i2 (F : D → V) (S : D) :
    ‖iteratedFDeriv ℝ 2 F S‖ = ‖fderiv ℝ (fderiv ℝ F) S‖ := by
  rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]

lemma JB.mono {F : D → V} {S : D} {a b c a' b' c' : ℝ} (h : JB F S a b c) (ha : a ≤ a')
    (hb : b ≤ b') (hc : c ≤ c') : JB F S a' b' c' :=
  ⟨h.h0.trans ha, h.h1.trans hb, h.h2.trans hc⟩

lemma JB.mul {F G : D → A} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) {S : D}
    {a b c a' b' c' : ℝ} (h : JB F S a b c) (h' : JB G S a' b' c') :
    JB (fun S => F S * G S) S (a * a') (a * b' + b * a') (a * c' + 2 * (b * b') + c * a') := by
  have ha := (norm_nonneg _).trans h.h0
  have hb := (norm_nonneg _).trans h.h1
  have hc : 0 ≤ c := le_trans (norm_nonneg (fderiv ℝ (fderiv ℝ F) S)) h.h2
  have ha' := (norm_nonneg _).trans h'.h0
  have hb' := (norm_nonneg _).trans h'.h1
  refine ⟨(norm_mul_le _ _).trans (mul_le_mul h.h0 h'.h0 (norm_nonneg _) ha), ?_, ?_⟩
  · have := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hF hG S (n := 1) (by norm_num)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, norm_i1, norm_iteratedFDeriv_zero,
      Nat.sub_self, Nat.sub_zero] at this
    refine this.trans ?_
    have e1 := mul_le_mul h.h0 h'.h1 (norm_nonneg _) ha
    have e2 := mul_le_mul h.h1 h'.h0 (norm_nonneg _) hb
    simp; linarith
  · have := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hF hG S (n := 2) (by norm_num)
    rw [← norm_i2]
    refine this.trans ?_
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, norm_i1, norm_i2,
      norm_iteratedFDeriv_zero, Nat.sub_self, Nat.sub_zero, Nat.reduceSub]
    have e1 := mul_le_mul h.h0 h'.h2 (norm_nonneg (fderiv ℝ (fderiv ℝ G) S)) ha
    have e2 := mul_le_mul h.h1 h'.h1 (norm_nonneg _) hb
    have e3 := mul_le_mul h.h2 h'.h0 (norm_nonneg _) hc
    norm_num [Nat.choose]; linarith

lemma JB.add {F G : D → V} (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 2 G) {S : D}
    {a b c a' b' c' : ℝ} (h : JB F S a b c) (h' : JB G S a' b' c') :
    JB (fun S => F S + G S) S (a + a') (b + b') (c + c') := by
  have dF := hF.differentiable (by norm_num)
  have dG := hG.differentiable (by norm_num)
  have dF' := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have dG' := (hG.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : fderiv ℝ (fun S => F S + G S) = fun S => fderiv ℝ F S + fderiv ℝ G S := by
    funext S; exact fderiv_fun_add (dF S) (dG S)
  refine ⟨norm_add_le_of_le h.h0 h'.h0, ?_, ?_⟩
  · rw [e]; exact norm_add_le_of_le h.h1 h'.h1
  · rw [e, fderiv_fun_add (dF' S) (dG' S)]; exact (norm_add_le (fderiv ℝ (fderiv ℝ F) S) (fderiv ℝ (fderiv ℝ G) S)).trans
      (add_le_add h.h2 h'.h2)

/-- Composition with a real function of one variable. -/
lemma JB.comp {F : D → ℝ} (hF : ContDiff ℝ 2 F) {g g1 g2 : ℝ → ℝ}
    (hg : ∀ S, HasDerivAt g (g1 (F S)) (F S)) (hg1 : ∀ S, HasDerivAt g1 (g2 (F S)) (F S)) (S : D)
    {b c : ℝ} (h1 : ‖fderiv ℝ F S‖ ≤ b) (h2 : ‖fderiv ℝ (fderiv ℝ F) S‖ ≤ c) :
    JB (fun S => g (F S)) S |g (F S)| (|g1 (F S)| * b) (|g1 (F S)| * c + |g2 (F S)| * b ^ 2) := by
  have dF := hF.differentiable (by norm_num)
  have dF' := (hF.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have e : fderiv ℝ (fun S => g (F S)) = fun S => g1 (F S) • fderiv ℝ F S := by
    funext S; exact ((hg S).comp_hasFDerivAt S (dF S).hasFDerivAt).fderiv
  have hb := (norm_nonneg _).trans h1
  refine ⟨le_of_eq (Real.norm_eq_abs _), ?_, ?_⟩
  · rw [e]; simp only [norm_smul, Real.norm_eq_abs]; gcongr
  · have hc : HasFDerivAt (fun S => g1 (F S)) (g2 (F S) • fderiv ℝ F S) S :=
      (hg1 S).comp_hasFDerivAt S (dF S).hasFDerivAt
    rw [e, (hc.fun_smul (dF' S).hasFDerivAt).fderiv]
    refine (norm_add_le (g1 (F S) • fderiv ℝ (fderiv ℝ F) S)
      ((g2 (F S) • fderiv ℝ F S).smulRight (fderiv ℝ F S))).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs]; gcongr
    · refine (ContinuousLinearMap.norm_smulRight_apply _ _).le.trans ?_
      rw [norm_smul, Real.norm_eq_abs, mul_assoc, ← sq]; gcongr

/-- Composition with a fixed continuous linear map. -/
lemma JB.clm {F : D → V} (hF : ContDiff ℝ 2 F) {V' : Type*} [NormedAddCommGroup V']
    [NormedSpace ℝ V'] (L : V →L[ℝ] V') {S : D} {a b c : ℝ} (h : JB F S a b c) :
    JB (fun S => L (F S)) S (‖L‖ * a) (‖L‖ * b) (‖L‖ * c) := by
  refine ⟨L.le_opNorm_of_le h.h0, ?_, ?_⟩
  · have := L.norm_iteratedFDeriv_comp_left (x := S) (n := 1) hF.contDiffAt (by norm_num)
    rw [norm_i1, norm_i1] at this
    exact this.trans (by gcongr; exact h.h1)
  · have := L.norm_iteratedFDeriv_comp_left (x := S) (n := 2) hF.contDiffAt (by norm_num)
    rw [norm_i2, norm_i2] at this
    exact this.trans (by gcongr; exact h.h2)

/-! ### Polynomially bounded two-jets -/

/-- `F` is `C²` with two-jet at most `C r^K`. -/
def PB (r : D → ℝ) (F : D → V) : Prop :=
  ContDiff ℝ 2 F ∧ ∃ (C : ℝ) (K : ℕ), 0 ≤ C ∧
    ∀ S, JB F S (C * r S ^ K) (C * r S ^ K) (C * r S ^ K)

section PB

variable {r : D → ℝ} (hr : ∀ S, 1 ≤ r S)
include hr

lemma bump {C C' : ℝ} {K K' : ℕ} (hC : 0 ≤ C) (h : C ≤ C') (hK : K ≤ K') (S : D) :
    C * r S ^ K ≤ C' * r S ^ K' := by
  have := hr S
  have h1 : r S ^ K ≤ r S ^ K' := pow_le_pow_right₀ this hK
  have h2 : 0 ≤ r S ^ K := by positivity
  calc C * r S ^ K ≤ C' * r S ^ K := by gcongr
    _ ≤ _ := by have : 0 ≤ C' := hC.trans h
                gcongr

omit hr in
lemma PB.const (c : V) : PB r (fun _ : D => c) :=
  ⟨contDiff_const, ‖c‖, 0, norm_nonneg _, fun S => ⟨by simp, by simp, by
    have h : fderiv ℝ (fun _ : D => c) = fun _ => 0 := by funext S; simp
    have h2 : fderiv ℝ (fderiv ℝ (fun _ : D => c)) S = 0 := by rw [h]; exact fderiv_const_apply _
    rw [h2]; exact (norm_zero (E := D →L[ℝ] D →L[ℝ] V)).le.trans (by positivity)⟩⟩

lemma PB.add {F G : D → V} (hF : PB r F) (hG : PB r G) : PB r (fun S => F S + G S) := by
  obtain ⟨dF, C, K, hC, h⟩ := hF
  obtain ⟨dG, C', K', hC', h'⟩ := hG
  refine ⟨dF.add dG, C + C', K + K', by positivity, fun S => ?_⟩
  have e1 := bump hr hC le_rfl (Nat.le_add_right K K') S
  have e2 := bump hr hC' le_rfl (Nat.le_add_left K' K) S
  exact ((h S).add dF dG (h' S)).mono (by rw [add_mul]; exact add_le_add e1 e2)
    (by rw [add_mul]; exact add_le_add e1 e2) (by rw [add_mul]; exact add_le_add e1 e2)

lemma PB.mul {F G : D → A} (hF : PB r F) (hG : PB r G) : PB r (fun S => F S * G S) := by
  obtain ⟨dF, C, K, hC, h⟩ := hF
  obtain ⟨dG, C', K', hC', h'⟩ := hG
  refine ⟨dF.mul dG, 4 * (C * C'), K + K', by positivity, fun S => ?_⟩
  have h1 : 0 ≤ (C * r S ^ K) * (C' * r S ^ K') := by have := hr S; positivity
  exact ((h S).mul dF dG (h' S)).mono (by rw [pow_add]; nlinarith) (by rw [pow_add]; nlinarith)
    (by rw [pow_add]; nlinarith)

lemma PB.pow {F : D → A} (hF : PB r F) (n : ℕ) : PB r (fun S => F S ^ n) := by
  induction n with
  | zero => simpa using PB.const (r := r) (1 : A)
  | succ n ih => simpa only [pow_succ] using ih.mul hr hF

lemma PB.sum {J : Type*} (T : Finset J) {F : J → D → V} (hF : ∀ j, PB r (F j)) :
    PB r (fun S => ∑ j ∈ T, F j S) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using PB.const (r := r) (0 : V)
  | insert j T hj ih => simpa only [Finset.sum_insert hj] using (hF j).add hr ih

lemma PB.prod {J : Type*} (T : Finset J) {F : J → D → A} (hF : ∀ j, PB r (F j)) :
    PB r (fun S => ∏ j ∈ T, F j S) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using PB.const (r := r) (1 : A)
  | insert j T hj ih => simpa only [Finset.prod_insert hj] using (hF j).mul hr ih

lemma PB.clm {F : D → V} (hF : PB r F) {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (L : V →L[ℝ] V') : PB r (fun S => L (F S)) := by
  obtain ⟨dF, C, K, hC, h⟩ := hF
  exact ⟨L.contDiff.comp dF, ‖L‖ * C, K, by positivity, fun S =>
    ((h S).clm dF L).mono (by rw [mul_assoc]) (by rw [mul_assoc]) (by rw [mul_assoc])⟩

/-- A continuous linear function of polynomial growth is polynomially bounded. -/
lemma PB.of_clm (L : D →L[ℝ] V) {C : ℝ} {K : ℕ} (hC : 0 ≤ C) (h : ∀ S, ‖L S‖ ≤ C * r S ^ K) :
    PB r (fun S => L S) := by
  refine ⟨L.contDiff, C + ‖L‖, K, by positivity, fun S => ?_⟩
  have h1 : (1 : ℝ) ≤ r S ^ K := one_le_pow₀ (hr S)
  have e : fderiv ℝ (fun S => L S) = fun _ => L := by funext S; exact L.fderiv
  refine ⟨(h S).trans ?_, ?_, ?_⟩
  · gcongr; linarith [norm_nonneg L]
  · rw [e]; nlinarith [norm_nonneg L]
  · have h2 : fderiv ℝ (fderiv ℝ (fun S => L S)) S = 0 := by rw [e]; exact fderiv_const_apply _
    have := hr S
    rw [h2]; exact (norm_zero (E := D →L[ℝ] D →L[ℝ] V)).le.trans (by positivity)

/-- Inverse of a function `≥ 1`. -/
lemma PB.inv {F : D → ℝ} (hF : PB r F) (h1 : ∀ S, 1 ≤ F S) : PB r (fun S => (F S)⁻¹) := by
  obtain ⟨dF, C, K, hC, h⟩ := hF
  refine ⟨dF.inv fun S => by linarith [h1 S], 1 + C + 2 * C ^ 2, 2 * K, by positivity, fun S => ?_⟩
  have hj := JB.comp dF (g := fun t => t⁻¹) (g1 := fun t => -(t ^ 2)⁻¹) (g2 := fun t => 2 * (t ^ 3)⁻¹)
    (fun S => by simpa using hasDerivAt_inv (x := F S) (by linarith [h1 S]))
    (fun S => by
      have h0 : F S ≠ 0 := by linarith [h1 S]
      have := ((hasDerivAt_pow 2 (F S)).inv (pow_ne_zero 2 h0)).neg
      refine HasDerivAt.congr_deriv (show HasDerivAt (fun t : ℝ => -(t ^ 2)⁻¹) _ (F S) from this) ?_
      simp; field_simp) S (h S).h1 (h S).h2
  have hF1 := h1 S
  have i1 : (F S)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hF1
  have i2 : ((F S) ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hF1)
  have i3 : ((F S) ^ 3)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hF1)
  have p0 : 0 < F S := by linarith
  have hr1 : (1 : ℝ) ≤ r S ^ K := one_le_pow₀ (hr S)
  have e2 : r S ^ (2 * K) = r S ^ K * r S ^ K := by rw [two_mul, pow_add]
  rw [e2]
  set ρ := r S ^ K
  have hρ : ρ ≤ ρ * ρ := by nlinarith
  have a1 : |(F S)⁻¹| ≤ 1 := by rw [abs_of_pos (by positivity)]; exact i1
  have a2 : |-((F S) ^ 2)⁻¹| ≤ 1 := by rw [abs_neg, abs_of_pos (by positivity)]; exact i2
  have a3 : |2 * ((F S) ^ 3)⁻¹| ≤ 2 := by rw [abs_of_pos (by positivity)]; linarith
  have b0 : 0 ≤ C * ρ := by positivity
  have b1 : C * ρ ≤ C * (ρ * ρ) := by gcongr
  have b2 : 0 ≤ C ^ 2 * (ρ * ρ) := by positivity
  have b3 : 1 ≤ ρ * ρ := by nlinarith
  refine hj.mono ?_ ?_ ?_
  · nlinarith
  · calc |-((F S) ^ 2)⁻¹| * (C * ρ) ≤ 1 * (C * ρ) := by gcongr
      _ ≤ _ := by nlinarith
  · calc |-((F S) ^ 2)⁻¹| * (C * ρ) + |2 * ((F S) ^ 3)⁻¹| * (C * ρ) ^ 2
        ≤ 1 * (C * ρ) + 2 * (C * ρ) ^ 2 := by gcongr
      _ = C * ρ + 2 * (C ^ 2 * (ρ * ρ)) := by ring
      _ ≤ _ := by nlinarith

/-- `1/(1+100 Q²)` is polynomially bounded when the derivatives of `Q` are at most
`C r^K (1+|Q|)`. -/
lemma PB.test {Q : D → ℝ} (dQ : ContDiff ℝ 2 Q) {C : ℝ} {K : ℕ} (hC : 0 ≤ C)
    (h1 : ∀ S, ‖fderiv ℝ Q S‖ ≤ C * r S ^ K * (1 + |Q S|))
    (h2 : ∀ S, ‖fderiv ℝ (fderiv ℝ Q) S‖ ≤ C * r S ^ K * (1 + |Q S|)) :
    PB r (fun S => (1 + 100 * Q S ^ 2)⁻¹) := by
  have hpos : ∀ t : ℝ, 0 < 1 + 100 * t ^ 2 := fun t => by positivity
  refine ⟨(contDiff_const.add (contDiff_const.mul (dQ.pow 2))).inv fun S => (hpos _).ne',
    1 + 400 * C + 120000 * C ^ 2, 2 * K, by positivity, fun S => ?_⟩
  have hj := JB.comp dQ (g := fun t => (1 + 100 * t ^ 2)⁻¹)
    (g1 := fun t => -(200 * t) / (1 + 100 * t ^ 2) ^ 2)
    (g2 := fun t => (60000 * t ^ 2 - 200) / (1 + 100 * t ^ 2) ^ 3)
    (fun S => by
      have := (((hasDerivAt_pow 2 (Q S)).const_mul 100).const_add 1).inv (hpos (Q S)).ne'
      refine HasDerivAt.congr_deriv
        (show HasDerivAt (fun t : ℝ => (1 + 100 * t ^ 2)⁻¹) _ (Q S) from this) ?_
      norm_num; ring_nf)
    (fun S => by
      have h0 := (hpos (Q S)).ne'
      have := (((hasDerivAt_id (Q S)).const_mul 200).neg).div
        ((((hasDerivAt_pow 2 (Q S)).const_mul 100).const_add 1).pow 2) (pow_ne_zero 2 h0)
      refine HasDerivAt.congr_deriv (show HasDerivAt
        (fun t : ℝ => -(200 * t) / (1 + 100 * t ^ 2) ^ 2) _ (Q S) from this) ?_
      simp [id]; field_simp; ring) S (h1 S) (h2 S)
  set t := Q S
  have hr1 : (1 : ℝ) ≤ r S ^ K := one_le_pow₀ (hr S)
  have e2 : r S ^ (2 * K) = r S ^ K * r S ^ K := by rw [two_mul, pow_add]
  rw [e2]
  set ρ := r S ^ K
  have ht2 : |t| ^ 2 = t ^ 2 := sq_abs t
  have ht0 := abs_nonneg t
  have hp := hpos t
  have q1 : |-(200 * t) / (1 + 100 * t ^ 2) ^ 2| * (1 + |t|) ≤ 400 := by
    rw [abs_div, abs_neg, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 200),
      abs_of_pos (pow_pos hp 2), div_mul_eq_mul_div, div_le_iff₀ (pow_pos hp 2), ← ht2]
    nlinarith [sq_nonneg (|t| - 1), pow_nonneg ht0 4]
  have q2 : |(60000 * t ^ 2 - 200) / (1 + 100 * t ^ 2) ^ 3| * (1 + |t|) ^ 2 ≤ 120000 := by
    have hn : |60000 * t ^ 2 - 200| ≤ 60000 * (1 + 100 * t ^ 2) := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg t]
    rw [abs_div, abs_of_pos (pow_pos hp 3), div_mul_eq_mul_div, div_le_iff₀ (pow_pos hp 3)]
    calc |60000 * t ^ 2 - 200| * (1 + |t|) ^ 2
        ≤ 60000 * (1 + 100 * t ^ 2) * (2 * (1 + 100 * t ^ 2)) := by
          gcongr; nlinarith [sq_nonneg (|t| - 1)]
      _ = 120000 * ((1 + 100 * t ^ 2) ^ 2 * 1) := by ring
      _ ≤ 120000 * ((1 + 100 * t ^ 2) ^ 2 * (1 + 100 * t ^ 2)) := by
          gcongr; nlinarith [sq_nonneg t]
      _ = _ := by ring
  have b0 : 0 ≤ C * ρ := by positivity
  have hρ : ρ ≤ ρ * ρ := by nlinarith
  have b1 : C * ρ ≤ C * (ρ * ρ) := by gcongr
  have b2 : 0 ≤ C ^ 2 * (ρ * ρ) := by positivity
  have b3 : 1 ≤ ρ * ρ := by nlinarith
  refine hj.mono ?_ ?_ ?_
  · have : |(1 + 100 * t ^ 2)⁻¹| ≤ 1 := by
      rw [abs_of_pos (by positivity)]; exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg t])
    nlinarith
  · calc _ = C * ρ * (|-(200 * t) / (1 + 100 * t ^ 2) ^ 2| * (1 + |t|)) := by ring
      _ ≤ C * ρ * 400 := by gcongr
      _ ≤ _ := by nlinarith
  · have hq1' : |-(200 * t) / (1 + 100 * t ^ 2) ^ 2| * (C * ρ * (1 + |t|)) ≤ C * ρ * 400 := by
      calc _ = C * ρ * (|-(200 * t) / (1 + 100 * t ^ 2) ^ 2| * (1 + |t|)) := by ring
        _ ≤ _ := by gcongr
    have hq2' : |(60000 * t ^ 2 - 200) / (1 + 100 * t ^ 2) ^ 3| * (C * ρ * (1 + |t|)) ^ 2
        ≤ (C * ρ) ^ 2 * 120000 := by
      calc _ = (C * ρ) ^ 2 * (|(60000 * t ^ 2 - 200) / (1 + 100 * t ^ 2) ^ 3| * (1 + |t|) ^ 2) := by
            ring
        _ ≤ _ := by gcongr
    refine (add_le_add hq1' hq2').trans ?_
    have : (C * ρ) ^ 2 = C ^ 2 * (ρ * ρ) := by ring
    rw [this]; nlinarith

end PB

end NoiseWindows
