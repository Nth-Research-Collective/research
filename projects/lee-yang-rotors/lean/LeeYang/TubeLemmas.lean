import LeeYang.Ball

/-! The tube `Ω` and the factors of the Boltzmann weight. -/

open MvPolynomial Finset

set_option linter.unusedSimpArgs false

namespace LeeYang

variable {m : ℕ}

theorem mem_Omega_iff (h : Fin (m + 2) → ℂ) :
    h ∈ Omega m ↔ 0 < (h 0).re ∧ ∑ i : Fin (m + 1), (h i.succ).im ^ 2 < (h 0).re ^ 2 := by
  show Real.sqrt _ < _ ↔ _
  constructor
  · intro h1
    have h2 := (Real.sqrt_nonneg _).trans_lt h1
    exact ⟨h2, (Real.sqrt_lt' h2).1 h1⟩
  · rintro ⟨h1, h2⟩; exact (Real.sqrt_lt' h1).2 h2

/-- Cauchy–Schwarz in the form used for the cone. -/
theorem cs_cone {ι : Type*} [Fintype ι] {a b : ℝ} {u v : ι → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : ∑ i, u i ^ 2 ≤ a ^ 2) (hv : ∑ i, v i ^ 2 ≤ b ^ 2) : |∑ i, u i * v i| ≤ a * b := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg ha hb)
  calc (∑ i, u i * v i) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, v i ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ a ^ 2 * b ^ 2 := mul_le_mul hu hv (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring

theorem cs_cone_lt {ι : Type*} [Fintype ι] {a b : ℝ} {u v : ι → ℝ} (ha : 0 < a) (hb : 0 < b)
    (hu : ∑ i, u i ^ 2 < a ^ 2) (hv : ∑ i, v i ^ 2 ≤ b ^ 2) : |∑ i, u i * v i| < a * b := by
  apply abs_lt_of_sq_lt_sq _ (mul_pos ha hb).le
  calc (∑ i, u i * v i) ^ 2 ≤ (∑ i, u i ^ 2) * ∑ i, v i ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ i, u i ^ 2) * b ^ 2 := mul_le_mul_of_nonneg_left hv (sum_nonneg fun _ _ => sq_nonneg _)
    _ < a ^ 2 * b ^ 2 := mul_lt_mul_of_pos_right hu (by positivity)
    _ = _ := by ring

theorem Omega_add {h h' : Fin (m + 2) → ℂ} (h1 : h ∈ Omega m) (h2 : h' ∈ Omega m) :
    h + h' ∈ Omega m := by
  rw [mem_Omega_iff] at *
  refine ⟨by simpa using add_pos h1.1 h2.1, ?_⟩
  have hc := abs_lt.1 (cs_cone_lt h1.1 h2.1 h1.2 h2.2.le)
  simp only [Pi.add_apply, Complex.add_im, Complex.add_re, add_sq, sum_add_distrib]
  have : ∑ i : Fin (m + 1), 2 * (h i.succ).im * (h' i.succ).im =
      2 * ∑ i : Fin (m + 1), (h i.succ).im * (h' i.succ).im := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [this]; linarith [h1.2, h2.2, hc.2]

theorem Omega_smul {h : Fin (m + 2) → ℂ} (h1 : h ∈ Omega m) {c : ℝ} (hc : 0 < c) :
    (c : ℂ) • h ∈ Omega m := by
  rw [mem_Omega_iff] at *
  simp only [Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Complex.im_ofReal_mul, mul_pow,
    ← mul_sum]
  exact ⟨mul_pos hc h1.1, mul_lt_mul_of_pos_left h1.2 (by positivity)⟩

/-- Lemma 2.1(b): `Re ((1, iv)·h) > 0` for `h ∈ Ω` and `|v| ≤ 1`. -/
theorem Omega_pair {h : Fin (m + 2) → ℂ} (h1 : h ∈ Omega m) (v : Fin (m + 1) → ℝ)
    (hv : ∑ i, v i ^ 2 ≤ 1) :
    0 < (h 0 + ∑ i : Fin (m + 1), Complex.I * v i * h i.succ).re := by
  rw [mem_Omega_iff] at h1
  have hc := abs_lt.1 (cs_cone_lt h1.1 one_pos h1.2 (by simpa using hv))
  have : (∑ i : Fin (m + 1), Complex.I * v i * h i.succ).re =
      -∑ i : Fin (m + 1), (h i.succ).im * v i := by
    rw [Complex.re_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by simp; ring
  rw [Complex.add_re, this]; linarith [hc.2]

/-- Lemma 2.1(c): `h·h ∉ (-∞, 0]` for `h ∈ Ω`. -/
theorem Omega_sq {h : Fin (m + 2) → ℂ} (h1 : h ∈ Omega m) :
    ∑ j, h j ^ 2 ∈ Complex.slitPlane := by
  rw [mem_Omega_iff] at h1
  obtain ⟨ha, hv⟩ := h1
  rw [Complex.mem_slitPlane_iff]
  by_contra hcon
  push Not at hcon
  obtain ⟨hre, him⟩ := hcon
  rw [Fin.sum_univ_succ] at hre him
  set a := (h 0).re
  set b := (h 0).im
  have e1 : (h 0 ^ 2 + ∑ i : Fin (m + 1), h i.succ ^ 2).re = a ^ 2 - b ^ 2 +
      (∑ i : Fin (m + 1), (h i.succ).re ^ 2 - ∑ i : Fin (m + 1), (h i.succ).im ^ 2) := by
    rw [Complex.add_re, Complex.re_sum, ← sum_sub_distrib]
    congr 1
    · simp [sq, a, b]
    · exact sum_congr rfl fun i _ => by simp [sq]
  have e2 : (h 0 ^ 2 + ∑ i : Fin (m + 1), h i.succ ^ 2).im = 2 * (a * b +
      ∑ i : Fin (m + 1), (h i.succ).re * (h i.succ).im) := by
    rw [Complex.add_im, Complex.im_sum, mul_add, mul_sum]
    congr 1
    · simp [sq, a, b]; ring
    · exact sum_congr rfl fun i _ => by simp [sq]; ring
  rw [e1] at hre; rw [e2] at him
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin (m + 1))) (fun i => (h i.succ).re)
    (fun i => (h i.succ).im)
  set u := ∑ i : Fin (m + 1), (h i.succ).re ^ 2 with hu
  set w := ∑ i : Fin (m + 1), (h i.succ).im ^ 2 with hw
  have hu0 : 0 ≤ u := sum_nonneg fun _ _ => sq_nonneg _
  have hw0 : 0 ≤ w := sum_nonneg fun _ _ => sq_nonneg _
  have e3 : ∑ i : Fin (m + 1), (h i.succ).re * (h i.succ).im = -(a * b) := by linarith
  rw [e3] at hcs
  -- `a² b² ≤ u w`, `a² - b² + u - w ≤ 0`, `w < a²`
  have ha2 : 0 < a ^ 2 := by positivity
  nlinarith [mul_nonneg hu0 (sub_nonneg.2 hv.le), mul_le_mul_of_nonneg_left hre ha2.le,
    mul_pos ha2 (sub_pos.2 hv)]

/-! ### Points of the Lie ball in homogeneous coordinates -/

theorem ball_X0 {q : Fin (m + 1) → ℂ} (hq : Ball q) : Xq q none ≠ 0 := by
  rw [Xq_none]
  intro h
  have h1 : ∑ i, q i ^ 2 = -1 := by linear_combination h
  have := hq.1
  rw [h1] at this; simp at this

/-- The point `s(q) = X(q) / X₀(q)` of the complex sphere. -/
noncomputable def sq (q : Fin (m + 1) → ℂ) : Fin (m + 2) → ℂ :=
  fun j => Xq q (some j) / Xq q none

theorem sq_sum {q : Fin (m + 1) → ℂ} (h : Xq q none ≠ 0) : ∑ j, sq q j ^ 2 = 1 := by
  simp only [sq, div_pow, ← sum_div]
  rw [div_eq_one_iff_eq (pow_ne_zero 2 h), Fin.sum_univ_succ]
  simp only [Xq_none, Xq_zero, Xq_succ, mul_pow, ← mul_sum]; ring

/-- Lemma 2.3(a), first half: the Lie ball is mapped into the tube. -/
theorem sq_mem_Omega {q : Fin (m + 1) → ℂ} (hq : Ball q) : sq q ∈ Omega m := by
  have h0 := ball_X0 hq
  have hs := sq_sum h0
  set s := sq q with hsdef
  have hpos : 0 < ‖Xq q none‖ ^ 2 := by positivity
  set Q := ∑ i, q i ^ 2 with hQ
  obtain ⟨n1, n2⟩ := normSq_add_sub (1 : ℂ) Q
  -- first inequality
  have h1 : 0 < (s 0).re := by
    have e : s 0 = (Xq q (some 0) * star (Xq q none)) / ((‖Xq q none‖ ^ 2 : ℝ) : ℂ) := by
      rw [hsdef, sq, div_eq_div_iff h0 (Complex.ofReal_ne_zero.2 hpos.ne'),
        ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, Complex.star_def]; ring
    rw [e, Complex.div_ofReal_re]
    refine div_pos ?_ hpos
    rw [Xq_zero, Xq_none]
    have e2 : ((1 - ∑ i, q i ^ 2) * star (1 + ∑ i, q i ^ 2)).re = 1 - ‖Q‖ ^ 2 := by
      rw [← hQ, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
    rw [e2]
    have := hq.1
    nlinarith [norm_nonneg Q]
  -- second inequality
  have h2 : ∑ i : Fin (m + 1), ‖s i.succ‖ ^ 2 < 1 + ‖s 0‖ ^ 2 := by
    simp only [hsdef, sq, norm_div, div_pow, ← sum_div]
    rw [div_lt_iff₀ hpos, add_mul, div_mul_cancel₀ _ hpos.ne']
    simp only [Xq_none, Xq_zero, Xq_succ, norm_mul, mul_pow, ← mul_sum]
    rw [one_mul, ← hQ, n1, n2]
    have := hq.2
    simp only [norm_one, Complex.norm_ofNat]
    linarith
  rw [Fin.sum_univ_succ] at hs
  have hre := congrArg Complex.re hs
  rw [Complex.add_re, Complex.re_sum, Complex.one_re] at hre
  have e3 : ∀ z : ℂ, (z ^ 2).re = ‖z‖ ^ 2 - 2 * z.im ^ 2 := by
    intro z; rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [_root_.sq]; ring
  have e4 : ‖s 0‖ ^ 2 = (s 0).re ^ 2 + (s 0).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [e3, sum_sub_distrib, ← mul_sum] at hre
  rw [mem_Omega_iff]
  exact ⟨h1, by rw [e4] at h2 hre; linarith⟩

/-- An orthogonal matrix acting on the transverse components. -/
def actT (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s : Fin (m + 2) → ℂ) : Fin (m + 2) → ℂ :=
  Fin.cons (s 0) fun i => ∑ j, (R i j : ℂ) * s j.succ

theorem actT_zero (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s : Fin (m + 2) → ℂ) :
    actT R s 0 = s 0 := rfl
theorem actT_succ (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s : Fin (m + 2) → ℂ)
    (i : Fin (m + 1)) : actT R s i.succ = ∑ j, (R i j : ℂ) * s j.succ := rfl

theorem orth_sum {K : Type*} [CommRing K] {n : ℕ} {R : Matrix (Fin n) (Fin n) K}
    (hR : R.transpose * R = 1) (x : Fin n → K) : ∑ i, (∑ j, R i j * x j) ^ 2 = ∑ i, x i ^ 2 := by
  have h : (R.mulVec x) ⬝ᵥ (R.mulVec x) = x ⬝ᵥ x := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hR, Matrix.vecMul_one]
  simpa [dotProduct, Matrix.mulVec, _root_.sq] using h

theorem actT_Omega {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hR : R.transpose * R = 1)
    {s : Fin (m + 2) → ℂ} (hs : s ∈ Omega m) : actT R s ∈ Omega m := by
  rw [mem_Omega_iff] at *
  refine ⟨hs.1, ?_⟩
  have h := orth_sum hR fun j => (s j.succ).im
  have : ∀ i, (actT R s i.succ).im = ∑ j, R i j * (s j.succ).im := by
    intro i; rw [actT_succ, Complex.im_sum]; exact sum_congr rfl fun j _ => by simp
  simp only [this, h]; exact hs.2

theorem actT_sq {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hR : R.transpose * R = 1)
    (s : Fin (m + 2) → ℂ) : ∑ j, actT R s j ^ 2 = ∑ j, s j ^ 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun j => s j ^ 2)]
  congr 1
  have h2 : (R.map (algebraMap ℝ ℂ)).transpose * R.map (algebraMap ℝ ℂ) = 1 := by
    have h3 := congrArg (fun M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ => M.map (algebraMap ℝ ℂ)) hR
    simp only [Matrix.map_mul] at h3
    refine Eq.trans ?_ (h3.trans (by simp))
    rfl
  have := orth_sum h2 fun j => s j.succ
  simpa [actT_succ] using this

/-- Lemma 2.2(a): `1 + ε s·Rs' ≠ 0` for `s, s'` in the tube of the complex sphere. -/
theorem factor_pair {R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hR : R.transpose * R = 1)
    {s s' : Fin (m + 2) → ℂ} (hs : s ∈ Omega m) (hs' : s' ∈ Omega m) (h1 : ∑ j, s j ^ 2 = 1)
    (h1' : ∑ j, s' j ^ 2 = 1) {ε : ℝ} (h0 : 0 ≤ ε) (hε : ε ≤ 1) :
    1 + (ε : ℂ) * ∑ j, s j * actT R s' j ≠ 0 := by
  intro hz
  have h := Omega_sq (Omega_add hs (actT_Omega hR hs'))
  have e : ∑ j, (s + actT R s') j ^ 2 = 2 * (1 + ∑ j, s j * actT R s' j) := by
    simp only [Pi.add_apply, add_sq, sum_add_distrib, h1, actT_sq hR, h1']
    rw [show ∑ j, 2 * s j * actT R s' j = 2 * ∑ j, s j * actT R s' j by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring]
    ring
  rw [e] at h
  have hε0 : (ε : ℝ) ≠ 0 := by rintro rfl; simp at hz
  have e2 : 2 * (1 + ∑ j, s j * actT R s' j) = ((2 * (1 - 1 / ε) : ℝ) : ℂ) := by
    have : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hε0
    push_cast; field_simp; linear_combination hz
  rw [e2, Complex.ofReal_mem_slitPlane] at h
  have h3 : 0 < ε := lt_of_le_of_ne h0 hε0.symm
  have : 1 ≤ 1 / ε := by rw [le_div_iff₀ h3]; linarith
  linarith

/-- Lemma 2.2(b): `1 + ζ g·s ≠ 0`. -/
theorem factor_field {w ζ : ℂ} (hw : 0 < w.re) (hζ : 0 < ζ.re) : 1 + ζ * w ≠ 0 := by
  intro h
  have h1 : ζ * w = -1 := by linear_combination h
  have hne : w ≠ 0 := by rintro rfl; simp at hw
  have h2 : ζ = -w⁻¹ := by field_simp; linear_combination h1
  have h3 : ζ.re = -(w.re / Complex.normSq w) := by rw [h2, Complex.neg_re, Complex.inv_re]
  have : 0 < w.re / Complex.normSq w := div_pos hw (Complex.normSq_pos.2 hne)
  linarith

end LeeYang
