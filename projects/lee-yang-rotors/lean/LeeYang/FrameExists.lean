import LeeYang.ChartBox
import LeeYang.FlatVertex
import LeeYang.FlatNull

/-! Every boundary point of the Lie ball with `X₀ ≠ 0` is the image of a null vector `i c (1, n)`
in a Cayley chart. -/

open MvPolynomial Finset

namespace LeeYang

variable {m : ℕ}

/-- A frame with prescribed vector `u` of length `r`, `r² = 1 + a²`. -/
theorem exists_frame (a : ℝ) (u : Fin (m + 1) → ℝ) (hu : ∑ i, u i ^ 2 = 1 + a ^ 2) :
    ∃ F : Frame m, F.a = a ∧ ∀ i, F.r * F.β 0 i = u i := by
  set r := Real.sqrt (1 + a ^ 2) with hr
  have hr2 : r ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  have hrpos : 0 < r := Real.sqrt_pos.2 (by positivity)
  let e : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 fun i => u i / r
  have he : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp only [e, Real.norm_eq_abs, sq_abs, div_pow, ← sum_div]
    rw [hu, ← hr2, div_self (by positivity)]
  have horth : Orthonormal ℝ (({0} : Set (Fin (m + 1))).restrict
      (fun _ : Fin (m + 1) => e)) := by
    refine ⟨fun _ => he, fun i j hij => ?_⟩
    exact absurd (Subsingleton.elim i j) hij
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  have hb0 : b 0 = e := hb 0 rfl
  have hrow : ∀ k l, ∑ i, b k i * b l i = if k = l then (1 : ℝ) else 0 := by
    intro k l
    have := orthonormal_iff_ite.1 b.orthonormal l k
    rw [PiLp.inner_apply] at this
    simp only [RCLike.inner_apply, conj_trivial] at this
    rw [this]; simp [eq_comm]
  have hcol : ∀ i j, ∑ k, b k i * b k j = if i = j then (1 : ℝ) else 0 := by
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun k i => b k i
    have h1 : M * M.transpose = 1 := by
      ext k l
      simp only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply, hrow,
        Matrix.one_apply]
    have h2 : M.transpose * M = 1 := mul_eq_one_comm.1 h1
    intro i j
    have := congrFun (congrFun h2 i) j
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, M, Matrix.of_apply,
      Matrix.one_apply] using this
  refine ⟨⟨a, r, hr2, hrpos, fun k i => b k i, hrow, hcol⟩, rfl, fun i => ?_⟩
  show r * b 0 i = u i
  rw [hb0]; simp only [e]; field_simp

/-- Expansion of a vector in the rows of the frame. -/
theorem Frame.expand (F : Frame m) (w : Fin (m + 1) → ℝ) (i : Fin (m + 1)) :
    ∑ k, (∑ l, w l * F.β k l) * F.β k i = w i := by
  calc ∑ k, (∑ l, w l * F.β k l) * F.β k i = ∑ l, w l * ∑ k, F.β k l * F.β k i := by
        simp only [sum_mul, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun l _ => sum_congr rfl fun k _ => by ring
    _ = w i := by simp [F.col]

theorem Frame.normSq (F : Frame m) (w : Fin (m + 1) → ℝ) :
    ∑ k, (∑ l, w l * F.β k l) ^ 2 = ∑ l, w l ^ 2 := by
  calc ∑ k, (∑ l, w l * F.β k l) ^ 2 = ∑ k, ∑ i, w i * ((∑ l, w l * F.β k l) * F.β k i) := by
        refine sum_congr rfl fun k _ => ?_
        rw [sq]; nth_rewrite 2 [← one_mul (∑ l, w l * F.β k l)]
        rw [one_mul, mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ = ∑ i, w i * ∑ k, (∑ l, w l * F.β k l) * F.β k i := by
        rw [sum_comm]; exact sum_congr rfl fun i _ => by rw [mul_sum]
    _ = _ := by
        refine sum_congr rfl fun i _ => ?_
        rw [F.expand]; ring

/-- Normal form of boundary points of the sphere. -/
theorem exists_chart (s : Option (Fin (m + 2)) → ℂ) (hs1 : s none = 1)
    (hcone : s (some 0) ^ 2 + ∑ i : Fin (m + 1), s (some i.succ) ^ 2 = 1)
    (hl : 0 ≤ (s (some 0)).re)
    (hw : ∑ i : Fin (m + 1), (s (some i.succ)).im ^ 2 = (s (some 0)).re ^ 2) :
    ∃ (F : Frame m) (c : ℝ) (n : Fin m → ℝ), 0 ≤ c ∧ (0 < c → ∑ j, n j ^ 2 = 1) ∧
      F.chart (((c : ℂ) * Complex.I) • nu n) = s := by
  set l := (s (some 0)).re with hldef
  set b := (s (some 0)).im with hbdef
  set u : Fin (m + 1) → ℝ := fun i => (s (some i.succ)).re with hu
  set w : Fin (m + 1) → ℝ := fun i => (s (some i.succ)).im with hwdef
  have hre : l ^ 2 - b ^ 2 + (∑ i, u i ^ 2 - ∑ i, w i ^ 2) = 1 := by
    have := congrArg Complex.re hcone
    rw [Complex.add_re, Complex.re_sum] at this
    simp only [sq, Complex.mul_re, sum_sub_distrib, Complex.one_re] at this
    simp only [sq]; exact this
  have him : l * b + ∑ i, w i * u i = 0 := by
    have := congrArg Complex.im hcone
    rw [Complex.add_im, Complex.im_sum] at this
    simp only [sq, Complex.mul_im, Complex.one_im] at this
    have h2 : ∑ i : Fin (m + 1), ((s (some i.succ)).re * (s (some i.succ)).im +
        (s (some i.succ)).im * (s (some i.succ)).re) = 2 * ∑ i, w i * u i := by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by simp only [hu, hwdef]; ring
    rw [h2] at this
    have h3 : (s (some 0)).re * (s (some 0)).im + (s (some 0)).im * (s (some 0)).re = 2 * (l * b) := by
      simp only [hldef, hbdef]; ring
    rw [h3] at this; linarith
  obtain ⟨F, hFa, hFu⟩ := exists_frame (-b) u (by rw [hw] at hre; nlinarith)
  set W : Fin (m + 1) → ℝ := fun k => ∑ i, w i * F.β k i with hW
  have hr0 : F.r ≠ 0 := F.r_pos.ne'
  have hr2 : F.r ^ 2 = 1 + b ^ 2 := by rw [F.hr, hFa]; ring
  have hW0 : W 0 = -(l * b) / F.r := by
    rw [eq_div_iff hr0, hW, sum_mul]
    have : ∀ i, w i * F.β 0 i * F.r = w i * u i := fun i => by rw [← hFu i]; ring
    simp only [this]; linarith
  have hWs : ∑ j : Fin m, W j.succ ^ 2 = (l / F.r) ^ 2 := by
    have := F.normSq w
    rw [Fin.sum_univ_succ, hw] at this
    have h2 : W 0 ^ 2 = l ^ 2 * b ^ 2 / F.r ^ 2 := by rw [hW0]; ring
    have h3 : ∑ j : Fin m, W j.succ ^ 2 = l ^ 2 - W 0 ^ 2 := by linarith
    rw [h3, h2, div_pow]; field_simp; rw [hr2]; ring
  set c := l / F.r with hc
  have hc0 : 0 ≤ c := div_nonneg hl F.r_pos.le
  -- the space part of the null vector
  have hWc : ∃ n : Fin m → ℝ, (0 < c → ∑ j, n j ^ 2 = 1) ∧ ∀ j, c * n j = W j.succ := by
    rcases hc0.eq_or_lt with h | h
    · refine ⟨0, fun hh => absurd h hh.ne, fun j => ?_⟩
      rw [← h] at hWs ⊢
      have := (sum_eq_zero_iff_of_nonneg fun j (_ : j ∈ univ) => sq_nonneg (W j.succ)).1
        (by simpa using hWs) j (mem_univ _)
      simpa using (pow_eq_zero_iff two_ne_zero).1 this |>.symm
    · refine ⟨fun j => W j.succ / c, fun _ => ?_, fun j => by field_simp⟩
      simp only [div_pow, ← sum_div]; rw [hWs, div_self (by positivity)]
  obtain ⟨n, hn1, hn2⟩ := hWc
  refine ⟨F, c, n, hc0, hn1, ?_⟩
  have hnull : -((((c : ℂ) * Complex.I) • nu n) none) ^ 2 +
      ∑ j, (((c : ℂ) * Complex.I) • nu n) (some j) ^ 2 = 0 := by
    rcases hc0.eq_or_lt with h | h
    · rw [← h]; simp
    · have h1 : ((∑ j, n j ^ 2 : ℝ) : ℂ) = 1 := by rw [hn1 h]; simp
      push_cast at h1
      simp only [nu, Pi.smul_apply, Option.elim, smul_eq_mul, mul_pow, ← mul_sum, h1]; ring
  rw [F.chart_null _ hnull]
  have hrb : (F.r : ℂ) ≠ 0 := by exact_mod_cast hr0
  funext o
  cases o with
  | none => simp [eO, Frame.rho, Frame.disp, Frame.fE, Frame.f, hs1]
  | some p =>
    refine Fin.cases ?_ (fun i => ?_) p
    · have : s (some 0) = (l : ℂ) + b * Complex.I := (Complex.re_add_im _).symm
      rw [this]
      simp only [eO, Frame.rho, Frame.disp, Frame.fE, Frame.f, nu, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Option.elim, Fin.cons_zero, mul_zero, sum_const_zero,
        hFa, hc]
      push_cast
      rw [Pi.single_eq_of_ne (by simp)]
      field_simp
      linear_combination (-(l : ℂ)) * Complex.I_sq
    · have : s (some i.succ) = (u i : ℂ) + w i * Complex.I := (Complex.re_add_im _).symm
      rw [this]
      simp only [eO, Frame.rho, Frame.disp, Frame.fE, Frame.f, nu, Pi.add_apply, Pi.smul_apply,
        Finset.sum_apply, smul_eq_mul, Option.elim, Fin.cons_succ, hFa]
      rw [Pi.single_eq_of_ne (by simp)]
      have hexp := F.expand w i
      rw [Fin.sum_univ_succ] at hexp
      have hexp' : W 0 * F.β 0 i + ∑ j : Fin m, c * n j * F.β j.succ i = w i := by
        rw [← hexp]; congr 1; exact sum_congr rfl fun j _ => by rw [hn2]
      have h5 : ((W 0 * F.β 0 i + ∑ j : Fin m, c * n j * F.β j.succ i : ℝ) : ℂ) = (w i : ℂ) := by
        rw [hexp']
      have h6 : (F.r : ℂ) * F.β 0 i = u i := by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) (hFu i)
      have h7 : ((W 0 : ℝ) : ℂ) = -(c * b) := by
        rw [hW0, hc]; push_cast; ring
      push_cast at h5 h6
      rw [h7] at h5
      have h8 : ∑ j, (c : ℂ) * Complex.I * (n j : ℂ) * (F.β j.succ i : ℂ) =
          Complex.I * ∑ j, (c : ℂ) * (n j : ℂ) * (F.β j.succ i : ℂ) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
      rw [h8, ← h6]
      push_cast
      linear_combination Complex.I * h5

end LeeYang
