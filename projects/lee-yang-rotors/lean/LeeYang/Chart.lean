import LeeYang.Defs
import LeeYang.Flat

/-! The Cayley chart at a real point `ρ` of the unit hyperboloid.  It maps the flat forward tube
into the cone over the Lie ball. -/

open MvPolynomial Finset

namespace LeeYang

variable {m : ℕ}

/-- Data of a chart: `ρ = (ρ₀, r β₀)` with `r² = 1 + ρ₀²` and an orthogonal matrix `β`. -/
structure Frame (m : ℕ) where
  a : ℝ
  r : ℝ
  hr : r ^ 2 = 1 + a ^ 2
  r_pos : 0 < r
  β : Fin (m + 1) → Fin (m + 1) → ℝ
  row : ∀ k l, ∑ i, β k i * β l i = if k = l then 1 else 0
  col : ∀ i j, ∑ k, β k i * β k j = if i = j then 1 else 0

variable (F : Frame m)

/-- `κ = ⟨v, v⟩ / 4`. -/
noncomputable def kap (v : Option (Fin m) → ℂ) : ℂ := (-(v none) ^ 2 + ∑ j, v (some j) ^ 2) / 4

/-- Coefficients of the transverse part in the basis `β`. -/
noncomputable def Frame.alpha (v : Option (Fin m) → ℂ) : Fin (m + 1) → ℂ :=
  Fin.cons ((1 - kap v) * F.r + v none * F.a) fun j => v (some j)

/-- The chart. -/
noncomputable def Frame.chart (v : Option (Fin m) → ℂ) : Option (Fin (m + 2)) → ℂ :=
  fun o => o.elim (1 + kap v)
    (Fin.cons (-Complex.I * ((1 - kap v) * F.a + v none * F.r))
      fun i => ∑ k, F.alpha v k * (F.β k i : ℂ))

theorem Frame.chart_none (v : Option (Fin m) → ℂ) : F.chart v none = 1 + kap v := rfl
theorem Frame.chart_zero (v : Option (Fin m) → ℂ) :
    F.chart v (some 0) = -Complex.I * ((1 - kap v) * F.a + v none * F.r) := rfl
theorem Frame.chart_succ (v : Option (Fin m) → ℂ) (i : Fin (m + 1)) :
    F.chart v (some i.succ) = ∑ k, F.alpha v k * (F.β k i : ℂ) := by simp [Frame.chart]

theorem Frame.parseval (x y : Fin (m + 1) → ℂ) :
    ∑ i, (∑ k, x k * (F.β k i : ℂ)) * (∑ l, y l * (F.β l i : ℂ)) = ∑ k, x k * y k := by
  have h : ∀ k l, ∑ i, (F.β k i : ℂ) * (F.β l i : ℂ) = if k = l then 1 else 0 := by
    intro k l
    have := congrArg (fun t : ℝ => (t : ℂ)) (F.row k l)
    push_cast at this
    rw [this]; split_ifs <;> simp
  calc ∑ i, (∑ k, x k * (F.β k i : ℂ)) * (∑ l, y l * (F.β l i : ℂ))
      = ∑ i, ∑ k, ∑ l, x k * y l * ((F.β k i : ℂ) * (F.β l i : ℂ)) := by
        refine sum_congr rfl fun i _ => ?_
        rw [sum_mul_sum]
        refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    _ = ∑ k, ∑ l, x k * y l * ∑ i, (F.β k i : ℂ) * (F.β l i : ℂ) := by
        rw [sum_comm]; refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]; refine sum_congr rfl fun l _ => by rw [mul_sum]
    _ = ∑ k, x k * y k := by
        refine sum_congr rfl fun k _ => ?_
        simp [h]

theorem Frame.chart_cone (v : Option (Fin m) → ℂ) :
    F.chart v (some 0) ^ 2 + ∑ i : Fin (m + 1), F.chart v (some i.succ) ^ 2 =
      F.chart v none ^ 2 := by
  have h := F.parseval (F.alpha v) (F.alpha v)
  have hr : (F.r : ℂ) ^ 2 = 1 + (F.a : ℂ) ^ 2 := by exact_mod_cast congrArg (fun t : ℝ => (t : ℂ)) F.hr
  simp only [F.chart_succ, F.chart_none, F.chart_zero, sq (∑ k, _)]
  rw [h, Fin.sum_univ_succ]
  simp only [Frame.alpha, Fin.cons_zero, Fin.cons_succ]
  have hk : ∑ j : Fin m, v (some j) * v (some j) = 4 * kap v + v none ^ 2 := by
    simp only [kap, ← sq]; ring
  rw [hk, mul_pow, neg_sq, Complex.I_sq]
  linear_combination ((1 - kap v) ^ 2 - v none ^ 2) * hr

/-- Real quantities attached to `v`. -/
theorem kap_re_im (v : Option (Fin m) → ℂ) :
    (kap v).re = (-(v none).re ^ 2 + (v none).im ^ 2 + ∑ j, (v (some j)).re ^ 2
      - ∑ j, (v (some j)).im ^ 2) / 4 ∧
    (kap v).im = (-(v none).re * (v none).im + ∑ j, (v (some j)).re * (v (some j)).im) / 2 := by
  have h4 : ∀ z : ℂ, (z / 4).re = z.re / 4 ∧ (z / 4).im = z.im / 4 := by
    intro z
    rw [show (4 : ℂ) = ((4 : ℝ) : ℂ) by norm_num]
    exact ⟨Complex.div_ofReal_re _ _, Complex.div_ofReal_im _ _⟩
  constructor
  · rw [kap, (h4 _).1, Complex.add_re, Complex.re_sum, Complex.neg_re, sq, Complex.mul_re]
    have : ∀ j, (v (some j) ^ 2).re = (v (some j)).re ^ 2 - (v (some j)).im ^ 2 := by
      intro j; rw [sq, Complex.mul_re]; ring
    rw [sum_congr rfl fun j _ => this j, sum_sub_distrib]; ring
  · rw [kap, (h4 _).2, Complex.add_im, Complex.im_sum, Complex.neg_im, sq, Complex.mul_im]
    have : ∀ j, (v (some j) ^ 2).im = 2 * ((v (some j)).re * (v (some j)).im) := by
      intro j; rw [sq, Complex.mul_im]; ring
    rw [sum_congr rfl fun j _ => this j, ← mul_sum]; ring

theorem Frame.chart_norm (v : Option (Fin m) → ℂ) :
    ‖F.chart v none‖ ^ 2 + ‖F.chart v (some 0)‖ ^ 2 -
      ∑ i : Fin (m + 1), ‖F.chart v (some i.succ)‖ ^ 2 =
      2 * ((v none).im ^ 2 - ∑ j, (v (some j)).im ^ 2) := by
  have h := F.parseval (F.alpha v) (fun k => star (F.alpha v k))
  have h1 : ∑ i : Fin (m + 1), ‖F.chart v (some i.succ)‖ ^ 2 = ∑ k, ‖F.alpha v k‖ ^ 2 := by
    have e1 : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      intro z; rw [← Complex.normSq_eq_norm_sq]; exact Complex.mul_conj z
    have : ((∑ i : Fin (m + 1), ‖F.chart v (some i.succ)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ k, ‖F.alpha v k‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum, Complex.ofReal_sum]
      simp only [← e1]
      rw [← h]
      refine sum_congr rfl fun i _ => ?_
      rw [F.chart_succ, star_sum]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      simp
    exact_mod_cast this
  rw [h1, Fin.sum_univ_succ]
  obtain ⟨hre, him⟩ := kap_re_im v
  have hU : ∑ j : Fin m, ‖v (some j)‖ ^ 2 =
      ∑ j, (v (some j)).re ^ 2 + ∑ j, (v (some j)).im ^ 2 := by
    rw [← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  simp only [Frame.alpha, Fin.cons_zero, Fin.cons_succ, F.chart_none, F.chart_zero, hU, norm_mul,
    norm_neg, Complex.norm_I, one_mul]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
  have hr := F.hr
  set kr := (kap v).re
  set ki := (kap v).im
  set U := ∑ j, (v (some j)).re ^ 2
  set W := ∑ j, (v (some j)).im ^ 2
  set a := (v none).re
  set b := (v none).im
  have hU' : U = 4 * kr + a ^ 2 - b ^ 2 + W := by rw [hre]; ring
  rw [hU']
  linear_combination (-(1 - kr) ^ 2 - ki ^ 2 + a ^ 2 + b ^ 2) * hr

theorem Frame.chart_re (v : Option (Fin m) → ℂ) (hv : v ∈ Tube m) :
    0 < (F.chart v (some 0) * star (F.chart v none)).re := by
  obtain ⟨hb, hW⟩ := hv
  obtain ⟨hre, him⟩ := kap_re_im v
  have hcs : (∑ j, (v (some j)).re * (v (some j)).im) ^ 2 ≤
      (∑ j, (v (some j)).re ^ 2) * ∑ j, (v (some j)).im ^ 2 := sum_mul_sq_le_sq_mul_sq _ _ _
  have hU0 : 0 ≤ ∑ j, (v (some j)).re ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  rw [F.chart_none, F.chart_zero]
  set kr := (kap v).re with hkr
  set ki := (kap v).im with hki
  set U := ∑ j, (v (some j)).re ^ 2
  set W := ∑ j, (v (some j)).im ^ 2
  set p := ∑ j, (v (some j)).re * (v (some j)).im
  set a := (v none).re with ha
  set b := (v none).im with hbdef
  have hexp : (-Complex.I * ((1 - kap v) * F.a + v none * F.r) * star (1 + kap v)).re =
      F.r * (b * (1 + kr) - a * ki) - F.a * (2 * ki) := by
    simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
      Complex.conj_im, ← hkr, ← hki, ← ha, ← hbdef]
    ring
  rw [hexp]
  have hUb : p ^ 2 ≤ U * b ^ 2 := hcs.trans (mul_le_mul_of_nonneg_left hW.le hU0)
  have hgap : 0 < b ^ 2 / 4 * (b ^ 2 - W) := by
    have : 0 < b ^ 2 - W := by linarith
    positivity
  have h1 : 0 < b * (b * (1 + kr) - a * ki - 2 * ki) := by
    rw [hre, him]
    nlinarith [sq_nonneg (b * (1 + a / 2) - p / 2)]
  have h2 : 0 < b * (b * (1 + kr) - a * ki + 2 * ki) := by
    rw [hre, him]
    nlinarith [sq_nonneg (b * (1 - a / 2) + p / 2)]
  have h1' := (mul_pos_iff_of_pos_left hb).1 h1
  have h2' := (mul_pos_iff_of_pos_left hb).1 h2
  have har : |F.a| < F.r := abs_lt_of_sq_lt_sq (by rw [F.hr]; linarith) F.r_pos.le
  rw [abs_lt] at har
  set T := b * (1 + kr) - a * ki
  have k1 := mul_pos (sub_pos.2 har.2) h2'
  have k2 := mul_pos (by linarith [har.1] : 0 < F.r + F.a) h1'
  linarith

end LeeYang
