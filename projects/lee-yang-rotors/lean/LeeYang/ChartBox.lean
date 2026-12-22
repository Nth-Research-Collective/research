import LeeYang.ChartLap
import LeeYang.Ball

/-! Transfer of the Laplacian, of the gradient and of zero-freeness through the Cayley chart. -/

open MvPolynomial Finset

namespace LeeYang

variable {m : ℕ} (F : Frame m)

/-- `P` in the Cayley chart. -/
noncomputable def Frame.pullF (P : MvPolynomial (Option (Fin (m + 2))) ℂ) :
    MvPolynomial (Option (Fin m)) ℂ := aeval F.chartP P

theorem Frame.eval_pullF (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (v : Option (Fin m) → ℂ) :
    eval v (F.pullF P) = eval (F.chart v) P := by
  rw [Frame.pullF, eval_aeval_mv, F.eval_chartP]

theorem Frame.first_none (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (v : Option (Fin m) → ℂ) :
    eval v (pderiv none (F.pullF P)) =
      D1 P (F.chart v) F.fE - v none / 2 * D1 P (F.chart v) F.w := by
  rw [Frame.pullF, first_chain, F.eval_chartP, F.tangent_none, D1_add, D1_smul]; ring

theorem Frame.first_some (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (v : Option (Fin m) → ℂ)
    (j : Fin m) : eval v (pderiv (some j) (F.pullF P)) =
      D1 P (F.chart v) (F.f j) + v (some j) / 2 * D1 P (F.chart v) F.w := by
  rw [Frame.pullF, first_chain, F.eval_chartP, F.tangent_some, D1_add, D1_smul]

theorem Frame.D1_disp (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (x : Option (Fin (m + 2)) → ℂ)
    (v : Option (Fin m) → ℂ) : D1 P x (F.disp v) =
      v none * D1 P x F.fE + ∑ j, v (some j) * D1 P x (F.f j) := by
  rw [Frame.disp, D1_add, D1_smul, D1_sum]; simp only [D1_smul]

theorem Frame.radial (P : MvPolynomial (Option (Fin (m + 2))) ℂ) (v : Option (Fin m) → ℂ)
    (hv : -(v none) ^ 2 + ∑ j, v (some j) ^ 2 = 0) :
    D1 (F.pullF P) v v = D1 P (F.chart v) (F.disp v) := by
  rw [D1, Fintype.sum_option, F.first_none, F.D1_disp]
  simp only [F.first_some, mul_add, sum_add_distrib]
  have : ∑ j, v (some j) * (v (some j) / 2 * D1 P (F.chart v) F.w) =
      (∑ j, v (some j) ^ 2) * (D1 P (F.chart v) F.w / 2) := by
    rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  rw [this]
  linear_combination D1 P (F.chart v) F.w / 2 * hv

theorem spat_chart (v : Option (Fin m) → ℂ) (hv : -(v none) ^ 2 + ∑ j, v (some j) ^ 2 = 0) :
    spat (F.chart v) = F.rho + F.disp v ∧ F.chart v none = 1 := by
  have h := F.chart_null v hv
  constructor
  · rw [h]; funext o
    cases o with
    | none => simp [spat, Frame.rho, Frame.disp, Frame.fE, Frame.f]
    | some j => simp [spat, eO]
  · rw [F.chart_none, kap, hv]; simp

theorem Frame.box_eq {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ} (hP : P.IsHomogeneous N)
    (v : Option (Fin m) → ℂ) (hv : -(v none) ^ 2 + ∑ j, v (some j) ^ 2 = 0)
    (h0 : eval (F.chart v) P = 0) (hD : D1 P (F.chart v) (F.disp v) = 0) :
    eval v (box (F.pullF P)) = eval (F.chart v) (lap P) := by
  obtain ⟨hs, hone⟩ := spat_chart F v hv
  have hx := F.chart_null v hv
  rw [eval_lap, hs, hone, ← F.complete_D2]
  have h1 : eval v (pderiv none (pderiv none (F.pullF P))) =
      D2 P (F.chart v) F.fE F.fE - v none * D2 P (F.chart v) F.fE F.w
        + v none ^ 2 / 4 * D2 P (F.chart v) F.w F.w - D1 P (F.chart v) F.w / 2 := by
    rw [Frame.pullF, second_chain, F.eval_chartP, F.tangent_none, F.second_none, D1_smul,
      D2_add_left, D2_add_right, D2_add_right, D2_smul_left, D2_smul_left, D2_smul_right,
      D2_smul_right, D2_symm P _ F.w F.fE]
    ring
  have h2 : ∀ j, eval v (pderiv (some j) (pderiv (some j) (F.pullF P))) =
      D2 P (F.chart v) (F.f j) (F.f j) + v (some j) * D2 P (F.chart v) (F.f j) F.w
        + v (some j) ^ 2 * (D2 P (F.chart v) F.w F.w / 4) + D1 P (F.chart v) F.w / 2 := by
    intro j
    rw [Frame.pullF, second_chain, F.eval_chartP, F.tangent_some, F.second_some, D1_smul,
      D2_add_left, D2_add_right, D2_add_right, D2_smul_left, D2_smul_left, D2_smul_right,
      D2_smul_right, D2_symm P _ F.w (F.f j)]
    ring
  have h3 : D2 P (F.chart v) (F.disp v) F.w = v none * D2 P (F.chart v) F.fE F.w +
      ∑ j, v (some j) * D2 P (F.chart v) (F.f j) F.w := by
    rw [Frame.disp, D2_add_left, D2_smul_left, D2_sum_left]; simp only [D2_smul_left]
  have h4 : D2 P (F.chart v) (F.disp v) F.w = D2 P (F.chart v) (F.disp v) eO
      - D2 P (F.chart v) (F.disp v) F.rho := by
    rw [F.w_eq, D2_add_right, D2_smul_right]; ring
  have h5 : D1 P (F.chart v) F.w = D1 P (F.chart v) eO - D1 P (F.chart v) F.rho := by
    rw [F.w_eq, D1_add, D1_smul]; ring
  have h6 : D1 P (F.chart v) eO + D1 P (F.chart v) F.rho = 0 := by
    have := euler_one hP (F.chart v)
    rw [h0, mul_zero] at this
    nth_rewrite 2 [hx] at this
    rw [D1_add, D1_add, hD, add_zero] at this
    exact this
  have h7 : D2 P (F.chart v) (F.disp v) eO + D2 P (F.chart v) (F.disp v) F.rho +
      D2 P (F.chart v) (F.disp v) (F.disp v) = 0 := by
    have := euler_two hP (F.chart v) (F.disp v)
    rw [hD, mul_zero, D2_symm] at this
    nth_rewrite 2 [hx] at this
    rw [D2_add_right, D2_add_right] at this
    exact this
  rw [box, map_add, map_neg, map_sum, h1, sum_congr rfl fun j _ => h2 j, sum_add_distrib,
    sum_add_distrib, sum_add_distrib, ← sum_mul, D1_add, hD, D2_add_left, D2_add_right,
    D2_add_right, D2_symm P _ F.rho (F.disp v)]
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  linear_combination (D2 P (F.chart v) F.w F.w / 4) * hv - h3 + h4 + h7
    + (m + 1 : ℂ) / 2 * h5 + (m + 1 : ℂ) / 2 * h6

theorem Frame.grad_zero {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ}
    (hP : P.IsHomogeneous N) (v : Option (Fin m) → ℂ)
    (hv : -(v none) ^ 2 + ∑ j, v (some j) ^ 2 = 0) (h0 : eval (F.chart v) P = 0)
    (hg : ∀ a, eval v (pderiv a (F.pullF P)) = 0) (u : Option (Fin (m + 2)) → ℂ)
    (hu : u none = ∑ j, F.chart v (some j) * u (some j)) : D1 P (F.chart v) u = 0 := by
  obtain ⟨hs, hone⟩ := spat_chart F v hv
  have hx := F.chart_null v hv
  have hD : D1 P (F.chart v) (F.disp v) = 0 := by
    rw [← F.radial P v hv, D1]; simp [hg]
  have h6 : D1 P (F.chart v) eO + D1 P (F.chart v) F.rho = 0 := by
    have := euler_one hP (F.chart v)
    rw [h0, mul_zero] at this
    nth_rewrite 2 [hx] at this
    rw [D1_add, D1_add, hD, add_zero] at this
    exact this
  have h5 : D1 P (F.chart v) F.w = -2 * D1 P (F.chart v) F.rho := by
    rw [F.w_eq, D1_add, D1_smul]; linear_combination h6
  have hE : D1 P (F.chart v) F.fE = -(v none) * D1 P (F.chart v) F.rho := by
    have := hg none
    rw [F.first_none, h5] at this; linear_combination this
  have hf : ∀ j, D1 P (F.chart v) (F.f j) = v (some j) * D1 P (F.chart v) F.rho := by
    intro j
    have := hg (some j)
    rw [F.first_some, h5] at this; linear_combination this
  have hdec : u = u none • eO + spat u := by
    funext o; cases o <;> simp [eO, spat]
  have hsum : ∑ p, spat (F.chart v) p * u p = u none := by
    rw [hu, Fintype.sum_option]; simp [spat]
  rw [hs] at hsum
  have hsum' : ∑ p, F.rho p * u p + (v none * ∑ p, F.fE p * u p +
      ∑ j, v (some j) * ∑ p, F.f j p * u p) = u none := by
    rw [← hsum]
    simp only [Frame.disp, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, add_mul,
      sum_add_distrib, mul_sum, sum_mul]
    congr 2
    · exact sum_congr rfl fun p _ => by ring
    · rw [sum_comm]; exact sum_congr rfl fun p _ => sum_congr rfl fun j _ => by ring
  rw [hdec, D1_add, D1_smul, ← F.complete_D1, hE]
  simp only [hf]
  have : ∑ j, (∑ p, F.f j p * u p) * (v (some j) * D1 P (F.chart v) F.rho) =
      (∑ j, v (some j) * ∑ p, F.f j p * u p) * D1 P (F.chart v) F.rho := by
    rw [sum_mul]; exact sum_congr rfl fun j _ => by ring
  rw [this]
  linear_combination u none * h6 + D1 P (F.chart v) F.rho * hsum'

/-- Zero-freeness on the Lie ball gives zero-freeness in the forward tube of every chart. -/
theorem Frame.zero_free {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ}
    (hP : P.IsHomogeneous N) (hz : ∀ q : Fin (m + 1) → ℂ, Ball q → eval (Xq q) P ≠ 0)
    (v : Option (Fin m) → ℂ) (hv : v ∈ Tube m) : eval v (F.pullF P) ≠ 0 := by
  have hcone := F.chart_cone v
  have hn := F.chart_norm v
  obtain ⟨hne, hb⟩ := ball_of_cone _ hcone (F.chart_re v hv) (by have := hv.2; linarith)
  rw [F.eval_pullF, lift_cone _ hcone hne, eval_smul_homog hP]
  exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hne two_ne_zero)) (hz _ hb)

theorem continuous_kap : Continuous (kap (m := m)) := by unfold kap; fun_prop

theorem Frame.continuous_chart : Continuous F.chart := by
  rw [show F.chart = fun v o => eval v (F.chartP o) from funext fun v => (F.eval_chartP v).symm]
  exact continuous_pi fun o => MvPolynomial.continuous_eval _

theorem Frame.chart_re_closed (v : Option (Fin m) → ℂ) (hv : ClosedIm v) :
    0 ≤ (F.chart v (some 0) * star (F.chart v none)).re := by
  have hc : Continuous fun η : ℝ => (F.chart (v + (η * Complex.I : ℂ) • E0 m) (some 0) *
      star (F.chart (v + (η * Complex.I : ℂ) • E0 m) none)).re := by
    have h1 : Continuous fun η : ℝ => F.chart (v + (η * Complex.I : ℂ) • E0 m) :=
      F.continuous_chart.comp (by fun_prop)
    have h2 := (continuous_apply (some (0 : Fin (m + 2)))).comp h1
    have h3 := (continuous_apply (none : Option (Fin (m + 2)))).comp h1
    exact Complex.continuous_re.comp (h2.mul h3.star)
  have ht := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simp only [Complex.ofReal_zero, zero_mul, zero_smul, add_zero] at ht
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  exact (F.chart_re _ (tube_of_closed hv (E0_mem (by simpa using hη)))).le

theorem lap_homog {P : MvPolynomial (Option (Fin (m + 2))) ℂ} {N : ℕ} (hP : P.IsHomogeneous N) :
    (lap P).IsHomogeneous N := by
  have he : ∀ {Q : MvPolynomial (Option (Fin (m + 2))) ℂ}, Q.IsHomogeneous N →
      (euler Q).IsHomogeneous N := by
    intro Q hQ
    refine IsHomogeneous.sum _ _ _ fun j _ => ?_
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h
      rw [(totalDegree_eq_zero_iff_eq_C).1 ((totalDegree_zero_iff_isHomogeneous _).2 hQ), pderiv_C,
        mul_zero]
      exact isHomogeneous_zero _ _ _
    · have := (isHomogeneous_X ℂ (some j : Option (Fin (m + 2)))).mul (hQ.pderiv (i := some j))
      rwa [Nat.add_sub_cancel' h] at this
  have h2 : (X none ^ 2 * ∑ j, pderiv (some j) (pderiv (some j) P) :
      MvPolynomial (Option (Fin (m + 2))) ℂ).IsHomogeneous N := by
    rcases Nat.lt_or_ge N 2 with h | h
    · have : ∀ j : Fin (m + 2), pderiv (some j) (pderiv (some j) P) = 0 := by
        intro j
        have h1 := hP.pderiv (i := some j)
        rw [show N - 1 = 0 by omega] at h1
        rw [(totalDegree_eq_zero_iff_eq_C).1 ((totalDegree_zero_iff_isHomogeneous _).2 h1), pderiv_C]
      simp only [this, sum_const_zero, mul_zero]
      exact isHomogeneous_zero _ _ _
    · have h3 : (∑ j : Fin (m + 2), pderiv (some j) (pderiv (some j) P)).IsHomogeneous (N - 2) :=
        IsHomogeneous.sum _ _ _ fun j _ => (hP.pderiv (i := some j)).pderiv (i := some j)
      have := (isHomogeneous_X_pow (R := ℂ) (none : Option (Fin (m + 2))) 2).mul h3
      rwa [Nat.add_sub_cancel' h] at this
  have h4 : ((m : ℂ) • euler P).IsHomogeneous N := by
    rw [smul_eq_C_mul]; exact (he hP).C_mul _
  exact (h2.sub (he (he hP))).sub h4

end LeeYang
