import NoiseWindows.ODEStable
import NoiseWindows.Polynomiality
import NoiseWindows.Statement

/-! # From the estimates to the definitions of `Statement` -/

noncomputable section

namespace NoiseWindows

open Complex St Set Filter Topology MeasureTheory
open scoped ENNReal

section general
variable {ι : Type} [Fintype ι]

lemma start_life (ζ : ℝ≥0∞) : Start (life ζ) :=
  ⟨fun _ h => h.1, fun _ ht _ hx => ⟨hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht.2⟩⟩

lemma life_right (ζ : ℝ≥0∞) : ∀ t ∈ life ζ, ∃ t', t < t' ∧ t' ∈ life ζ := by
  intro t ht
  obtain ⟨c, hc1, hc2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 ht.2
  refine ⟨c, ?_, c.2, by simpa using hc2⟩
  have := (ENNReal.ofReal_lt_iff_lt_toReal ht.1 (by simp)).1 hc1
  simpa using this

lemma life_top : life ∞ = Ici 0 := by ext t; simp [life]

lemma continuous_field (p : ι → MvPolynomial ι ℚ) : Smooth (field p) := by
  unfold Smooth
  rw [contDiff_euclidean]
  intro i
  have h : ∀ q : MvPolynomial ι ℚ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      fun S : Eu ι => MvPolynomial.aeval (fun k => S k) q := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C a => simpa using contDiff_const
    | add p q hp hq => simpa using hp.add hq
    | mul_X p j hp => simpa using hp.mul (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff
  exact h (p i)

/-- A maximal solution without noise solves the differential equation. -/
lemma MaxSol.sol {b : Eu ι → Eu ι} (hb : Continuous b) {x : Eu ι} {X : ℝ → Eu ι} {ζ : ℝ≥0∞}
    (h : MaxSol b x 0 X ζ) : Sol b (life ζ) X ∧ X 0 = x := by
  have h0 : (0 : ℝ) ∈ life ζ := ⟨le_rfl, by simpa using h.pos⟩
  refine ⟨⟨h.cont, fun t ht => ?_⟩, by simpa using h.eq 0 h0⟩
  obtain ⟨t', htt', ht'⟩ := life_right ζ t ht
  have hd2 : HasDerivWithinAt (fun s => x + ∫ u in (0)..s, b (X u)) (b (X t)) (Ici t) t :=
    ((integral_deriv (start_life ζ) (life_right ζ) (hb.comp_continuousOn h.cont)).2 t ht).const_add x
  refine hd2.congr_of_eventuallyEq ?_ ?_
  · filter_upwards [Icc_mem_nhdsGE htt'] with s hs
    have := h.eq s ((start_life ζ).2 t' ht' ⟨ht.1.trans hs.1, hs.2⟩); simpa using this
  · have := h.eq t ht; simpa using this

end general

variable {J : Type} [Fintype J] [DecidableEq J] {D : Par J}

omit [DecidableEq J] in
lemma exists_field {b : St J → St J} (h : ∀ i, PolyQ fun S => b S i) :
    ∃ p : Idx J → MvPolynomial (Idx J) ℚ, field p = b := by
  choose p hp using h
  refine ⟨p, funext fun S => ?_⟩
  ext i; exact (hp i S).symm

lemma drift_zero (h0 : 2 ≤ D.c0) : D.drift 0 = 0 := by
  have h2 : (2 : ℝ) ≤ D.c0 := by exact_mod_cast h0
  have hg : gg (0 : St J) = 1 := by simp [gg]
  have hz : zeta (0 : St J) = 0 := by simp [zeta]
  have hγ : gam D.c0 (0 : St J) = 0 := by simp [gam, hz]
  have hzc : ∀ j, zc j (0 : St J) = 0 := fun j => by simp [zc]
  have hbz : ∀ j, D.bz j 0 = 0 := fun j => by simp [Par.bz, hγ, hzc]
  have hX : Xv (0 : St J) = 0 := by simp [Xv]
  have hR : rotV (0 : St J) = 0 := by simp [rotV]
  have hH : D.H1 0 = 0 := by simp [Par.H1, hg]
  simp only [Par.drift, hX, hR, hbz, hH]
  simp

/-- **Global asymptotic stability**. -/
theorem gas (hl : D.Fast) (h0 : 2 ≤ D.c0) (h1 : 1 ≤ D.c1) (hc : Continuous D.drift)
    (he : ∀ x, ∃ X ζ, MaxSol D.drift x 0 X ζ) : GAS D.drift := by
  refine ⟨drift_zero h0, he, fun x X ζ h => ?_, fun ε hε => ?_⟩
  · obtain ⟨hS, -⟩ := h.sol hc
    have hζ : ζ = ∞ := by
      by_contra hne
      obtain ⟨R, hR⟩ := ode_bounded hl h0 h1 (start_life ζ) hS (life_right ζ)
      have hpos : 0 < ζ.toReal := ENNReal.toReal_pos h.pos.ne' hne
      have hev := (h.blowup hne).eventually (eventually_gt_atTop (|R| + 1))
      have hev2 : ∀ᶠ t in 𝓝[<] ζ.toReal, t ∈ life ζ := by
        filter_upwards [Ioo_mem_nhdsLT hpos] with t ht
        exact ⟨ht.1.le, (ENNReal.ofReal_lt_iff_lt_toReal ht.1.le hne).2 ht.2⟩
      obtain ⟨t, ht1, ht2⟩ := (hev.and hev2).exists
      have := hR t ht2
      have h3 := le_abs_self R; have h4 := abs_nonneg R
      nlinarith
    refine ⟨hζ, ?_⟩
    rw [hζ, life_top] at hS
    exact ode_tendsto hl h0 h1 hS
  · obtain ⟨δ, hδ, h⟩ := ode_stable (D := D) h0 h1 hε
    refine ⟨δ, hδ, fun x X ζ hx hX t ht => ?_⟩
    obtain ⟨hS, hx0⟩ := hX.sol hc
    exact h _ X (start_life ζ) hS (by rwa [hx0]) t ht

omit [DecidableEq J] in
lemma generator_eq [DecidableEq (Idx J)] (b : St J → St J) (s : ℝ) {F : St J → ℝ}
    (hF : ContDiff ℝ 2 F) (S : St J) : generator b s F S = gen b s F S := by
  rw [generator, gen, lap_eq_laplacian hF, smul_eq_mul]

end NoiseWindows
