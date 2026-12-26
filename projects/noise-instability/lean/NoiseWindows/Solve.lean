import NoiseWindows.Growth
import NoiseWindows.Outward
import NoiseWindows.Bridge

/-! # The construction solves the window problem, given the outside theorems -/

noncomputable section

namespace NoiseWindows

open Complex St Set Filter Topology MeasureTheory
open scoped ENNReal

variable {J : Type} [Fintype J] [DecidableEq J]

/-- A parameter choice for which every estimate holds. -/
structure Ready (D : Par J) (l : ℕ) (H : Set ℕ) : Prop where
  l_eq : D.l = l
  good : Good D
  n4 : 3 ≤ D.N4
  tuned : Tuned D
  poly : ∀ i, PolyQ fun S => D.drift S i
  zero : ∀ n, 1 ≤ n → (Zero D n ↔ n ∈ H)

/-- The choice of all constants, in the order `c₀, c₁, p, E₁, E₂, N₁, N₂, N₃, N₄`. -/
theorem exists_ready {k : ℕ} (P : MvPolynomial (Fin (k + 1)) ℤ) (H : Set ℕ)
    (hP : ∀ n, n + 1 ∈ H ↔ ∃ m : Fin (k + 1) → ℕ, m 0 = n ∧
      MvPolynomial.aeval (fun j => (m j : ℤ)) P = 0) (l : ℕ) (hl : l ≤ 1) :
    ∃ D : Par (Fin (k + 1)), Ready D l H := by
  obtain ⟨c0, c1, p, hT⟩ := exists_tuned P (0 : Fin (k + 1))
  set D0 : Par (Fin (k + 1)) := ⟨c0, c1, p, P, 0, 0, 0, 0, 0, 0, 0, l⟩ with hD0
  have h0 : Tuned D0 := hT D0 rfl rfl rfl rfl
  obtain ⟨E1, E2, hE⟩ := exists_poly D0 h0.two_le h0.one_le
  obtain ⟨N1, N3, N4, -, h4, hG⟩ :=
    exists_good { D0 with E1 := E1, E2 := E2 } h0.two_le h0.one_le hl
  refine ⟨_, rfl, hG, h4, hT _ rfl rfl rfl rfl, hE N1 4 N3 N4 l, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hP]
  constructor
  · rintro ⟨m, h1, h2⟩; exact ⟨m, by simpa using h1, h2⟩
  · rintro ⟨m, h1, h2⟩; exact ⟨m, by simpa using h1, h2⟩

variable {D : Par J} {l : ℕ} {H : Set ℕ}

lemma ErgodicWith.mono {ι : Type} [Fintype ι] {b : Eu ι → Eu ι} {σ : ℝ} {V W : Eu ι → ℝ}
    (h : ErgodicWith b σ V) (hVW : ∀ x, V x ≤ W x) : ErgodicWith b σ W := by
  obtain ⟨p, h1, h2, π, h3, h4, κ, hκ, h5⟩ := h
  exact ⟨p, h1, h2, π, h3, h4, κ, hκ, fun t ht x A hA =>
    (h5 t ht x A hA).trans (by gcongr; exact hVW x)⟩

theorem ready_nonexplosive (O : OutsideTheorems) (h : Ready D 0 H) (hs : Smooth D.drift) (σ : ℝ) :
    Nonexplosive D.drift σ := by
  have hG := h.good
  obtain ⟨W, C, hW, hC, hV⟩ := no_explosion hG h.n4 h.l_eq (sq_nonneg σ) one_pos
  have dV := hG.contDiff_Vin (W := W) (sq_nonneg σ) one_pos
  refine O.nonexplosion (Idx J) D.drift σ 2 C (D.Vin (σ ^ 2) 1 W) hs dV (fun S => ?_)
    (Vin_tendsto hG.1 hG.2.2.2.1 (sq_nonneg σ) one_pos hW) fun S => ?_
  · have := D.Psi_nonneg (σ ^ 2) 1 (by linarith : 0 ≤ W) S; have := rr_pos S
    unfold Par.Vin; linarith
  · rw [generator_eq _ _ dV]; exact hV S

theorem ready_ergodic (O : OutsideTheorems) (h : Ready D l H) (hs : Smooth D.drift) {n : ℕ}
    (hn : 1 ≤ n) {σ : ℝ} (hσ : Win n σ) (hnH : n ∉ H) : ExpErgodic D.drift σ := by
  have hG := h.good
  have hσ0 := (hσ.bounds hn).1
  have hδ : 0 < σ ^ 3 / 1000 := by positivity
  obtain ⟨W, β, C, hW, hβ, hC, hV⟩ := inward hG h.n4 h.tuned hn hσ (mt (h.zero n hn).1 hnH)
  have dV := hG.contDiff_Vin (W := W) (sq_nonneg σ) hδ
  obtain ⟨M, hM, hE⟩ := O.harris (Idx J) D.drift σ β C (D.Vin (σ ^ 2) (σ ^ 3 / 1000) W) hs hσ0 hβ dV
    (fun S => by
      have := D.Psi_nonneg (σ ^ 2) (σ ^ 3 / 1000) (by linarith : 0 ≤ W) S; have := one_le_rr S
      unfold Par.Vin; linarith)
    (Vin_tendsto hG.1 hG.2.2.2.1 (sq_nonneg σ) hδ hW)
    (fun S => by rw [generator_eq _ _ dV]; exact hV S)
  obtain ⟨C', hC', hle⟩ := Vin_le (D := D) hG.1 hG.2.2.2.1 (sq_nonneg σ) hδ hW
  refine ⟨M * C', 20, hE.mono fun x => ?_⟩
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hle x) hM

theorem ready_escapes (O : OutsideTheorems) (h : Ready D 0 H) (hs : Smooth D.drift) {n : ℕ}
    (hn : 1 ≤ n) {σ : ℝ} (hσ : Win n σ) (hnH : n ∈ H) : Escapes D.drift σ := by
  have hσ0 := (hσ.bounds hn).1
  obtain ⟨V, dV, h1, h2, d, hd, h3⟩ := outward h.good h.n4 h.tuned hn hσ ((h.zero n hn).2 hnH)
  intro x Ω _ P B X ζ hX
  have a := ready_nonexplosive O h hs σ x Ω _ P B X ζ hX
  have b := O.transience (Idx J) D.drift σ d V hs hσ0 hd dV h1 h2 (fun S hS => by
    rw [generator_eq _ _ dV]
    refine (h3 S hS).trans ?_
    have := rr_pos S
    have : 0 ≤ rr S ^ D.l * (rr S)⁻¹ := by positivity
    linarith) x Ω _ P B X ζ hX
  filter_upwards [a, b] with ω h4 h5
  exact ⟨h4, h5 h4⟩

theorem ready_explodes (O : OutsideTheorems) (h : Ready D 1 H) (hs : Smooth D.drift) {n : ℕ}
    (hn : 1 ≤ n) {σ : ℝ} (hσ : Win n σ) (hnH : n ∈ H) : MayExplode D.drift σ := by
  have hσ0 := (hσ.bounds hn).1
  obtain ⟨V, dV, h1, h2, d, hd, h3⟩ := outward h.good h.n4 h.tuned hn hσ ((h.zero n hn).2 hnH)
  refine O.explosion (Idx J) D.drift σ d 1 V hs hσ0 hd one_pos dV h1 h2 fun S hS => ?_
  rw [generator_eq _ _ dV]
  refine (h3 S hS).trans (le_of_eq ?_)
  rw [h.l_eq, pow_one, mul_inv_cancel₀ (rr_pos S).ne']

lemma Ready.fast (h : Ready D l H) : D.Fast := by
  have := h.good.2.2.1; have := h.good.2.2.2.1; have := h.good.2.2.2.2.1; have := h.n4
  unfold Par.Fast; omega

/-- Without noise there is a solution from every point: well-posedness at `σ = 0`. -/
theorem exists_sol (O : OutsideTheorems) {ι : Type} [Fintype ι]
    {b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hb : Smooth b) (x : EuclideanSpace ℝ ι) :
    ∃ X ζ, MaxSol b x 0 X ζ := by
  obtain ⟨Ω, _, P, B, X, ζ, h⟩ := (O.wellPosed ι b 0 hb).2 x
  have := h.prob
  obtain ⟨ω, hω⟩ := h.path.exists
  refine ⟨fun t => X t ω, ζ ω, ?_⟩
  have h0 : (fun t : ℝ => (0 : ℝ) • B t.toNNReal ω) = 0 := by
    funext t; exact zero_smul ℝ _
  rwa [h0] at hω

/-- **Theorem 1**, from the outside theorems. -/
theorem windows_of (O : OutsideTheorems) : Statement.windows := by
  intro H hH
  have hH' : REPred fun n : ℕ => n + 1 ∈ H := hH.comp Computable.succ
  obtain ⟨k, P, hP⟩ := O.dprm {n | n + 1 ∈ H} hH'
  obtain ⟨D₀, h₀⟩ := exists_ready P H hP 0 (by norm_num)
  obtain ⟨D₁, h₁⟩ := exists_ready P H hP 1 le_rfl
  obtain ⟨p₀, e₀⟩ := exists_field h₀.poly
  obtain ⟨p₁, e₁⟩ := exists_field h₁.poly
  have s₀ := continuous_field p₀
  have s₁ := continuous_field p₁
  refine ⟨Idx (Fin (k + 1)), inferInstance, inferInstance, p₀, p₁, ?_⟩
  rw [e₀] at s₀ ⊢
  rw [e₁] at s₁ ⊢
  exact ⟨gas h₀.fast h₀.good.1 h₀.good.2.1 s₀.continuous (exists_sol O s₀),
    gas h₁.fast h₁.good.1 h₁.good.2.1 s₁.continuous (exists_sol O s₁), ready_nonexplosive O h₀ s₀,
    fun n σ hn hσ => ⟨fun h => ⟨ready_ergodic O h₀ s₀ hn hσ h, ready_ergodic O h₁ s₁ hn hσ h⟩,
      fun h => ⟨ready_escapes O h₀ s₀ hn hσ h, ready_explodes O h₁ s₁ hn hσ h⟩⟩⟩

end NoiseWindows
