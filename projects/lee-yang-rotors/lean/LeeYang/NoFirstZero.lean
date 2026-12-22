import LeeYang.FirstZero

/-! The first-zero argument for the perturbed flow. -/

open MvPolynomial Finset Filter Topology

namespace LeeYang

variable {n m : ℕ}

theorem continuous_exp_orbit (A : Co n →L[ℂ] Co n) (w₀ : Co n) :
    Continuous fun t : ℝ => NormedSpace.exp (t • A) w₀ :=
  continuous_iff_continuousAt.2 fun t => (hasDerivAt_exp_apply A w₀ t).continuousAt

theorem tendsto_exp_back (A : Co n →L[ℂ] Co n) (w₀ : Co n) (t₀ : ℝ) :
    Tendsto (fun τ : ℝ => NormedSpace.exp ((t₀ - τ) • A) w₀) (𝓝[>] 0)
      (𝓝 (NormedSpace.exp (t₀ • A) w₀)) := by
  have h0 : Tendsto (fun τ : ℝ => t₀ - τ) (𝓝[>] 0) (𝓝 t₀) := by
    have h : Continuous fun τ : ℝ => t₀ - τ := by fun_prop
    have h2 := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rwa [sub_zero] at h2
  exact Tendsto.comp (g := fun t : ℝ => NormedSpace.exp (t • A) w₀)
    ((continuous_exp_orbit A w₀).tendsto t₀) h0

theorem exp_back (A : Co n →L[ℂ] Co n) (w₀ : Co n) (t₀ τ : ℝ) :
    NormedSpace.exp ((t₀ - τ) • A) w₀ =
      NormedSpace.exp (τ • (-A)) (NormedSpace.exp (t₀ • A) w₀) := by
  have hc : Commute (τ • (-A)) (t₀ • A) :=
    (((Commute.refl A).neg_left).smul_left τ).smul_right t₀
  have h1 := exp_add_comm hc
  have h2 : τ • (-A) + t₀ • A = (t₀ - τ) • A := by module
  rw [h2] at h1
  rw [h1]; rfl

/-- Abstract form: a curve `p` with the back-step property has no first zero. -/
theorem no_first_zero_curve (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) (N : ℕ)
    (hN : ∀ w, (Φ w).totalDegree ≤ N) (p : ℝ → Co n) (hpc : Continuous p)
    (h0 : ∀ q, CBall q → eval q (Φ (p 0)) ≠ 0)
    (hback : ∀ t₀, Tendsto (fun τ : ℝ => p (t₀ - τ)) (𝓝[>] 0) (𝓝 (p t₀)))
    (hgen : ∀ (t : ℝ) (q : Fin (m + 1) → ℂ), eval q (Φ (p t)) = 0 →
      ∃ i, eval q (pderiv i (Φ (p t))) ≠ 0)
    (hstep : ∀ t₀, 0 < t₀ → (∀ y, Ball y → eval y (Φ (p t₀)) ≠ 0) → ∀ qs, CBall qs →
      ¬ Ball qs → eval qs (Φ (p t₀)) = 0 → (∃ i, eval qs (pderiv i (Φ (p t₀))) ≠ 0) →
      ∃ τ ∈ Set.Ioo 0 t₀, ∃ y, CBall y ∧ eval y (Φ (p (t₀ - τ))) = 0)
    (t : ℝ) (ht : 0 ≤ t) (q : Fin (m + 1) → ℂ) (hq : CBall q) :
    eval q (Φ (p t)) ≠ 0 := by
  intro hbad
  obtain ⟨t₀, qs, hpos, hqs, hzero, hbefore⟩ := exists_first Φ p hpc h0 t ht q hq hbad
  have hopen : ∀ y, Ball y → eval y (Φ (p t₀)) ≠ 0 := by
    intro y hy hy0
    have h2 := limit_ball Φ N hN _ _ (hback t₀) (by
      filter_upwards [Ioo_mem_nhdsGT hpos] with τ hτ y hy
      exact hbefore _ (by linarith [hτ.2]) (by linarith [hτ.1]) y hy.cball) y hy hy0
    obtain ⟨i, hi⟩ := hgen t₀ y hy0
    exact hi (by rw [h2]; simp)
  obtain ⟨τ, hτ, y, hy, hy0⟩ := hstep t₀ hpos hopen qs hqs (fun h => hopen qs h hzero) hzero
    (hgen t₀ qs hzero)
  exact hbefore (t₀ - τ) (by linarith [hτ.2]) (by linarith [hτ.1]) y hy hy0

/-- The perturbed flow creates no zeros in the closed ball. -/
theorem no_first_zero (Φ : Co n →ₗ[ℂ] MvPolynomial (Fin (m + 1)) ℂ) (N : ℕ)
    (hN : ∀ w, (Φ w).totalDegree ≤ N) (L B : Co n →L[ℂ] Co n)
    (hB : ∀ w q, eval q (Φ (B w)) = -D1 (Φ w) q q)
    (hstatic : ∀ w, (∀ q, Ball q → eval q (Φ w) ≠ 0) → ∀ q, CBall q → ¬ Ball q →
      eval q (Φ w) = 0 → (∃ i, eval q (pderiv i (Φ w)) ≠ 0) →
      ∃ (γ : ℝ → Fin (m + 1) → ℂ) (K : ℝ), (∀ᶠ τ in 𝓝[>] (0 : ℝ), CBall (γ τ) ∧
        ‖eval (γ τ) (Φ w) - τ * eval (γ τ) (Φ (L w))‖ ≤ K * τ ^ 2) ∧
        Tendsto γ (𝓝[>] 0) (𝓝 q))
    (ε : ℝ) (hε : 0 < ε) (w₀ : Co n) (h0 : ∀ q, CBall q → eval q (Φ w₀) ≠ 0)
    (hgen : ∀ (t : ℝ) (q : Fin (m + 1) → ℂ),
      eval q (Φ (NormedSpace.exp (t • (L + ε • B)) w₀)) = 0 →
        ∃ i, eval q (pderiv i (Φ (NormedSpace.exp (t • (L + ε • B)) w₀))) ≠ 0)
    (t : ℝ) (ht : 0 ≤ t) (q : Fin (m + 1) → ℂ) (hq : CBall q) :
    eval q (Φ (NormedSpace.exp (t • (L + ε • B)) w₀)) ≠ 0 := by
  refine no_first_zero_curve Φ N hN (fun t : ℝ => NormedSpace.exp (t • (L + ε • B)) w₀)
    (continuous_exp_orbit _ w₀) ?_ (tendsto_exp_back _ w₀) hgen ?_ t ht q hq
  · intro q hq
    have h : NormedSpace.exp ((0 : ℝ) • (L + ε • B)) w₀ = w₀ := by
      rw [zero_smul, NormedSpace.exp_zero]; rfl
    show eval q (Φ (NormedSpace.exp ((0 : ℝ) • (L + ε • B)) w₀)) ≠ 0
    rw [h]; exact h0 q hq
  · intro t₀ hpos hopen qs hqs hnb hzero hi
    obtain ⟨γ, K, hγ, hγt⟩ := hstatic _ hopen qs hqs hnb hzero hi
    obtain ⟨i, hi⟩ := hi
    obtain ⟨τ, hτ, y, hy, hy0⟩ :=
      step_back Φ N hN L B hB ε hε _ qs i hi γ K hγ hγt t₀ hpos
    refine ⟨τ, hτ, y, hy, ?_⟩
    show eval y (Φ (NormedSpace.exp ((t₀ - τ) • (L + ε • B)) w₀)) = 0
    rw [exp_back]; exact hy0

end LeeYang
