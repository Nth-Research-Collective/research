import LeeYang.FlowCalc
import LeeYang.UniPoly
import LeeYang.Margin
import LeeYang.Static

/-! The first-zero argument for the perturbed flow. -/

open MvPolynomial Finset Filter Topology

namespace LeeYang

variable {n m : ℕ}

theorem isOpen_ball : IsOpen {q : Fin (m + 1) → ℂ | Ball q} := by
  apply IsOpen.and
  · exact isOpen_lt (by fun_prop) continuous_const
  · exact isOpen_lt (by fun_prop) (by fun_prop)

theorem isCompact_cball : IsCompact {q : Fin (m + 1) → ℂ | CBall q} := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · apply IsClosed.and
    · exact isClosed_le (by fun_prop) continuous_const
    · exact isClosed_le (by fun_prop) (by fun_prop)
  · refine (Metric.isBounded_closedBall (x := (0 : Fin (m + 1) → ℂ)) (r := 1)).subset ?_
    intro q hq
    rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
    exact fun i => CBall.norm_le hq i

/-- A polynomial that is a limit of polynomials without zeros in the ball and has a zero in the
ball vanishes identically. -/
theorem limit_ball {ι : Type*} {l : Filter ι} [l.NeBot] (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ)
    (N : ℕ) (hN : ∀ w, (Φ w).totalDegree ≤ N) (w : ι → Co n) (w₀ : Co n)
    (hw : Tendsto w l (𝓝 w₀)) (hz : ∀ᶠ i in l, ∀ q, Ball q → eval q (Φ (w i)) ≠ 0)
    (q : Fin (m + 1) → ℂ) (hq : Ball q) (h0 : eval q (Φ w₀) = 0) : Φ w₀ = 0 := by
  apply MvPolynomial.funext
  intro y
  rw [map_zero]
  have hcont : Continuous fun ζ : ℂ => q + ζ • (y - q) := by fun_prop
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (isOpen_ball.preimage hcont) 0 (by simpa using hq)
  have key := limit_zero (l := l) (fun i => line (Φ (w i)) q (y - q)) N
    (fun i => (line_natDegree _ _ _).trans (hN _)) (fun ζ => eval (q + ζ • (y - q)) (Φ w₀))
    (fun ζ => by
      simp only [line_eval]
      have := ((continuous_eval_phi Φ).comp
        (Continuous.prodMk_left (q + ζ • (y - q)))).tendsto w₀
      exact this.comp hw) 0 hδ (by
      filter_upwards [hz] with i hi ζ hζ
      rw [line_eval]
      exact hi _ (hball hζ)) (by simpa using h0) 1
  simpa using key

theorem one_sub_exp_ge {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h2 := Real.add_one_le_exp x
  have h3 : Real.exp (-x) ≤ 1 / (1 + x) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have h4 : 1 / (1 + x) ≤ 1 - x / 2 := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  linarith

/-- Uniform bound for evaluations on the closed ball. -/
theorem eval_bound (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) :
    ∃ K2 : ℝ, 0 ≤ K2 ∧ ∀ y, CBall y → ∀ w, ‖eval y (Φ w)‖ ≤ K2 * ‖w‖ := by
  have h1 : ∀ b : Fin n, ∃ C, ∀ y ∈ {y : Fin (m + 1) → ℂ | CBall y},
      ‖eval y (Φ (Pi.single b 1))‖ ≤ C := fun b =>
    isCompact_cball.exists_bound_of_continuousOn (MvPolynomial.continuous_eval _).continuousOn
  choose C hC using h1
  refine ⟨∑ b, max (C b) 0, sum_nonneg fun _ _ => le_max_right _ _, fun y hy w => ?_⟩
  rw [eval_phi, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [norm_mul, mul_comm]
  exact mul_le_mul ((hC b y hy).trans (le_max_left _ _)) (norm_le_pi_norm w b) (norm_nonneg _)
    (le_max_right _ _)

/-- The earliest time at which a continuous curve has a zero in the closed ball. -/
theorem exists_first (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) (p : ℝ → Co n)
    (hpc : Continuous p) (h0 : ∀ q, CBall q → eval q (Φ (p 0)) ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (q : Fin (m + 1) → ℂ) (hq : CBall q) (hbad : eval q (Φ (p t)) = 0) :
    ∃ t₀ qs, 0 < t₀ ∧ CBall qs ∧ eval qs (Φ (p t₀)) = 0 ∧
      ∀ s, 0 ≤ s → s < t₀ → ∀ q, CBall q → eval q (Φ (p s)) ≠ 0 := by
  let Z : Set (ℝ × (Fin (m + 1) → ℂ)) :=
    (Set.Icc 0 t ×ˢ {q | CBall q}) ∩ {x | eval x.2 (Φ (p x.1)) = 0}
  have hFc : Continuous fun x : ℝ × (Fin (m + 1) → ℂ) => eval x.2 (Φ (p x.1)) :=
    Continuous.comp (g := fun y : Co n × (Fin (m + 1) → ℂ) => eval y.2 (Φ y.1))
      (f := fun x : ℝ × (Fin (m + 1) → ℂ) => (p x.1, x.2)) (continuous_eval_phi Φ)
      ((hpc.comp continuous_fst).prodMk continuous_snd)
  have hZc : IsCompact Z :=
    (isCompact_Icc.prod isCompact_cball).inter_right (isClosed_eq hFc continuous_const)
  have hZi := hZc.image continuous_fst
  obtain ⟨t₀, ⟨x, hx, hxt⟩, hmin⟩ :=
    hZi.exists_isLeast ⟨t, ⟨(t, q), ⟨⟨⟨ht, le_rfl⟩, hq⟩, hbad⟩, rfl⟩⟩
  have hx0 : 0 ≤ x.1 := hx.1.1.1
  have hxt' : x.1 ≤ t := hx.1.1.2
  have hxz : eval x.2 (Φ (p x.1)) = 0 := hx.2
  refine ⟨x.1, x.2, ?_, hx.1.2, hxz, ?_⟩
  · rcases hx0.eq_or_lt with h | h
    · rw [← h] at hxz; exact absurd hxz (h0 _ hx.1.2)
    · exact h
  · intro s hs0 hs1 y hy hy0
    have : t₀ ≤ s := hmin ⟨(s, y), ⟨⟨⟨hs0, hs1.le.trans hxt'⟩, hy⟩, hy0⟩, rfl⟩
    rw [← hxt] at this
    exact absurd hs1 (not_lt.2 this)

/-- One step back in time: the zero moves into the ball. -/
theorem step_back (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) (N : ℕ)
    (hN : ∀ w, (Φ w).totalDegree ≤ N) (L B : Co n →L[ℂ] Co n)
    (hB : ∀ w q, eval q (Φ (B w)) = -D1 (Φ w) q q) (ε : ℝ) (hε : 0 < ε) (w : Co n)
    (qs : Fin (m + 1) → ℂ) (i : Fin (m + 1)) (hi : eval qs (pderiv i (Φ w)) ≠ 0)
    (γ : ℝ → Fin (m + 1) → ℂ) (K : ℝ) (hγ : ∀ᶠ τ in 𝓝[>] (0 : ℝ), CBall (γ τ) ∧
        ‖eval (γ τ) (Φ w) - τ * eval (γ τ) (Φ (L w))‖ ≤ K * τ ^ 2)
    (hγt : Tendsto γ (𝓝[>] 0) (𝓝 qs)) (t₀ : ℝ) (hpos : 0 < t₀) :
    ∃ τ ∈ Set.Ioo 0 t₀, ∃ y, CBall y ∧
      eval y (Φ (NormedSpace.exp (τ • (-(L + ε • B))) w)) = 0 := by
  classical
  set A := L + ε • B with hA
  -- the rescaled earlier polynomials
  obtain ⟨K1, hK1, htay⟩ := taylor_exp (ε • B) (-A)
  let T : ℝ → (Co n →L[ℂ] Co n) := fun τ =>
    NormedSpace.exp (τ • ε • B) * NormedSpace.exp (τ • (-A))
  let g : ℝ → Co n := fun τ => T τ w
  have hgeval : ∀ τ y, eval y (Φ (g τ)) = eval ((Real.exp (-(τ * ε)) : ℂ) • y)
      (Φ (NormedSpace.exp (τ • (-A)) w)) := by
    intro τ y
    show eval y (Φ (NormedSpace.exp (τ • ε • B) (NormedSpace.exp (τ • (-A)) w))) = _
    rw [smul_smul, dilation Φ B hB]
  have hgdiff : ∀ τ ∈ Set.Icc (0 : ℝ) 1, ‖g τ - (w - (τ : ℂ) • L w)‖ ≤
      K1 * τ ^ 2 * ‖w‖ := by
    intro τ hτ
    have h1 := (T τ - (1 + τ • (ε • B + -A))).le_opNorm w
    have h2 : (T τ - (1 + τ • (ε • B + -A))) w = g τ - (w - (τ : ℂ) • L w) := by
      have : ε • B + -A = -L := by rw [hA]; abel
      rw [this]
      simp only [sub_apply, add_apply, smul_apply, neg_apply, g]
      have h3 : (1 : Co n →L[ℂ] Co n) w = w := rfl
      rw [h3, smul_neg, ← sub_eq_add_neg]
      rfl
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (htay τ hτ) (norm_nonneg _))
  -- uniform bound for evaluations on the closed ball
  obtain ⟨K2, hK2pos, hK2⟩ := eval_bound Φ
  set K3 := K + K2 * (K1 * ‖w‖) with hK3
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), ‖eval (γ τ) (Φ (g τ))‖ ≤ K3 * τ ^ 2 := by
    filter_upwards [hγ, Ioo_mem_nhdsGT one_pos] with τ hτ hτ1
    have h1 := hK2 _ hτ.1 (g τ - (w - (τ : ℂ) • L w))
    have h2 := hgdiff τ ⟨hτ1.1.le, hτ1.2.le⟩
    have h3 : eval (γ τ) (Φ (g τ)) = eval (γ τ) (Φ (g τ - (w - (τ : ℂ) • L w))) +
        (eval (γ τ) (Φ w) - τ * eval (γ τ) (Φ (L w))) := by
      simp only [map_sub, map_smul, smul_eval]; ring
    rw [h3]
    refine (norm_add_le _ _).trans ?_
    have h4 := mul_le_mul_of_nonneg_left h2 hK2pos
    rw [hK3]; nlinarith [hτ.2]
  -- the derivative in direction `i`
  set dd := ‖eval qs (pderiv i (Φ w))‖ with hdd
  have hdd0 : 0 < dd := norm_pos_iff.2 hi
  have hgt : Tendsto g (𝓝[>] 0) (𝓝 w) := by
    have h1 : Continuous g := by
      have h2 : Continuous T := ((contDiff_exp_smul (ε • B) 0).continuous).mul
        ((contDiff_exp_smul (-A) 0).continuous)
      exact h2.clm_apply continuous_const
    have h3 : g 0 = w := by simp [g, T, NormedSpace.exp_zero]
    rw [← h3]
    exact (h1.tendsto 0).mono_left nhdsWithin_le_nhds
  have hderiv : ∀ᶠ τ in 𝓝[>] (0 : ℝ), dd / 2 < ‖eval (γ τ) (pderiv i (Φ (g τ)))‖ := by
    have h1 := ((continuous_eval_pderiv_phi Φ i).tendsto (w, qs)).comp (hgt.prodMk_nhds hγt)
    exact h1.norm.eventually_const_lt (half_lt_self hdd0)
  set K4 := N * |K3| * (2 / dd) with hK4
  have hK4pos : 0 ≤ K4 := by positivity
  have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * (64 * K4) ≤ ε ∧ τ * (2 * ε) ≤ 1 / 2 := by
    have h1 : Tendsto (fun τ : ℝ => τ * (64 * K4)) (𝓝[>] 0) (𝓝 (0 * (64 * K4))) :=
      ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun τ : ℝ => τ * (2 * ε)) (𝓝[>] 0) (𝓝 (0 * (2 * ε))) :=
      ((continuous_id.mul continuous_const).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    filter_upwards [h1.eventually_lt_const (by simpa using hε),
      h2.eventually_lt_const (show 0 * (2 * ε) < 1 / 2 by norm_num)] with τ a b
    exact ⟨a.le, b.le⟩
  obtain ⟨τ, h1, h2, h3, h4, h5⟩ := (hsmall.and (hderiv.and (hev.and
    ((show ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ ∈ Set.Ioo 0 t₀ from Ioo_mem_nhdsGT hpos).and hγ)))).exists
  have hτ0 : 0 < τ := h4.1
  -- a root of the rescaled polynomial near `γ τ`
  set k := line (Φ (g τ)) (γ τ) (Pi.single i 1) with hk
  have hk0 : k.eval 0 = eval (γ τ) (Φ (g τ)) := by rw [hk, line_eval]; simp
  have hk1 : k.derivative.eval 0 = eval (γ τ) (pderiv i (Φ (g τ))) := by
    rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative, hk, line,
      zero_add, curve_coeff_one, D1_single]; simp
  have hk1pos : 0 < ‖k.derivative.eval 0‖ := by rw [hk1]; linarith
  obtain ⟨r, hr0, hr⟩ := root_near k N ((line_natDegree _ _ _).trans (hN _))
    (norm_pos_iff.1 hk1pos)
  have hrb : ‖r‖ ≤ K4 * τ ^ 2 := by
    rw [hk0, hk1] at hr
    have h6 : ‖r‖ * (dd / 2) ≤ N * (|K3| * τ ^ 2) := by
      calc ‖r‖ * (dd / 2) ≤ ‖r‖ * ‖eval (γ τ) (pderiv i (Φ (g τ)))‖ :=
            mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)
        _ ≤ N * ‖eval (γ τ) (Φ (g τ))‖ := hr
        _ ≤ N * (|K3| * τ ^ 2) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Nat.cast_nonneg _)
            exact mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)
    have h7 : ‖r‖ = ‖r‖ * (dd / 2) * (2 / dd) := by field_simp
    rw [h7, hK4]
    calc ‖r‖ * (dd / 2) * (2 / dd) ≤ N * (|K3| * τ ^ 2) * (2 / dd) :=
          mul_le_mul_of_nonneg_right h6 (by positivity)
      _ = _ := by ring
  set ρ := Real.exp (-(τ * ε)) with hρ
  set δ := 1 - Real.exp (-(2 * (τ * ε))) with hδ
  have hρ2 : ρ ^ 2 = 1 - δ := by
    rw [hρ, hδ, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hδl : τ * ε ≤ δ := by
    have := one_sub_exp_ge (x := 2 * (τ * ε)) (by positivity) (by nlinarith [h3.2])
    rw [hδ]; linarith
  have hδu : δ ≤ 1 / 2 := by
    have := Real.add_one_le_exp (-(2 * (τ * ε)))
    rw [hδ]; nlinarith [h3.2]
  have hrδ : ‖r‖ ≤ δ / 32 := by
    have : K4 * τ ^ 2 ≤ τ * ε / 64 := by nlinarith [mul_le_mul_of_nonneg_left h3.1 hτ0.le]
    have h8 : 0 < τ * ε := by positivity
    linarith
  have hin := margin h5.1 i r ρ δ (lt_of_lt_of_le (by positivity) hδl) hδu hρ2 hrδ
  refine ⟨τ, h4, _, hin, ?_⟩
  rw [hρ, ← hgeval]
  rw [hk, line_eval] at hr0
  exact hr0

end LeeYang
