import Mathlib

/-! Elementary root estimates for complex polynomials in one variable.  They replace the
theorems of Rouché and Hurwitz in the proof of the heat-flow theorem. -/

open Polynomial Filter Topology

namespace LeeYang

/-- A polynomial of degree at most `n` has a root within `n * |p 0| / |p' 0|` of the origin. -/
theorem root_near (p : ℂ[X]) (n : ℕ) (hn : p.natDegree ≤ n) (hp' : p.derivative.eval 0 ≠ 0) :
    ∃ r, p.eval r = 0 ∧ ‖r‖ * ‖p.derivative.eval 0‖ ≤ n * ‖p.eval 0‖ := by
  by_cases h0 : p.eval 0 = 0
  · exact ⟨0, h0, by simp [h0]⟩
  by_contra hcon
  push Not at hcon
  have hp : p ≠ 0 := by rintro rfl; simp at h0
  have hsum := (IsAlgClosed.splits p).eval_derivative_eq_eval_mul_sum h0
  have hpos : 0 < ‖p.eval 0‖ := norm_pos_iff.2 h0
  have hpos' : 0 < ‖p.derivative.eval 0‖ := norm_pos_iff.2 hp'
  have hroot : ∀ z ∈ p.roots, n * ‖p.eval 0‖ < ‖z‖ * ‖p.derivative.eval 0‖ := fun z hz =>
    hcon z ((mem_roots hp).1 hz)
  have hcard : (p.roots.card : ℝ) ≤ n := by exact_mod_cast (card_roots' p).trans hn
  have hne : p.roots ≠ 0 := by
    intro h; rw [h] at hsum; simp at hsum; exact hp' hsum
  have hcpos : 0 < p.roots.card := Multiset.card_pos.2 hne
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (by exact_mod_cast hcpos) hcard
  have hA : 0 < n * ‖p.eval 0‖ := by positivity
  have h1 : ‖(p.roots.map fun z ↦ 1 / (0 - z)).sum‖
      < p.roots.card • (‖p.derivative.eval 0‖ / (n * ‖p.eval 0‖)) := by
    refine lt_of_le_of_lt (norm_multiset_sum_le _) ?_
    rw [Multiset.map_map]
    have : (p.roots.map (fun _ => ‖p.derivative.eval 0‖ / (n * ‖p.eval 0‖))).sum
      = p.roots.card • (‖p.derivative.eval 0‖ / (n * ‖p.eval 0‖)) := by simp
    rw [← this]
    refine Multiset.sum_lt_sum_of_nonempty hne ?_
    intro z hz
    have hz' := hroot z hz
    have hzpos : 0 < ‖z‖ := by
      by_contra hh
      have : ‖z‖ = 0 := le_antisymm (not_lt.1 hh) (norm_nonneg _)
      rw [this, zero_mul] at hz'; linarith
    simp only [Function.comp, zero_sub, norm_div, norm_one, norm_neg]
    rw [div_lt_div_iff₀ hzpos hA]; linarith
  have h2 : ‖p.derivative.eval 0‖ < ‖p.eval 0‖ *
      (p.roots.card • (‖p.derivative.eval 0‖ / (n * ‖p.eval 0‖))) := by
    conv_lhs => rw [hsum, norm_mul]
    exact mul_lt_mul_of_pos_left h1 hpos
  have h3 : ‖p.eval 0‖ * (p.roots.card • (‖p.derivative.eval 0‖ / (n * ‖p.eval 0‖)))
      = (p.roots.card / n) * ‖p.derivative.eval 0‖ := by
    rw [nsmul_eq_mul]; field_simp
  rw [h3] at h2
  have h4 : (p.roots.card : ℝ) / n ≤ 1 := (div_le_one hnpos).2 hcard
  nlinarith

/-- Growth estimate: no roots in a disc bounds the polynomial everywhere by its central value. -/
theorem growth (p : ℂ[X]) (n : ℕ) (hn : p.natDegree ≤ n) (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ z ∈ Metric.ball z₀ δ, p.eval z ≠ 0) (w : ℂ) :
    ‖p.eval w‖ ≤ ‖p.eval z₀‖ * (1 + ‖w - z₀‖ / δ) ^ n := by
  have hp : p ≠ 0 := by rintro rfl; exact hz z₀ (by simpa using hδ) (by simp)
  have key : ∀ x, ‖p.eval x‖ = ‖p.leadingCoeff‖ * (p.roots.map fun r => ‖x - r‖).prod := by
    intro x
    conv_lhs => rw [(IsAlgClosed.splits p).eval_eq_prod_roots]
    rw [norm_mul]
    congr 1
    have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (p.roots.map fun r => x - r)
    rw [Multiset.map_map] at this
    exact this
  have hb : 1 ≤ 1 + ‖w - z₀‖ / δ := by
    have : 0 ≤ ‖w - z₀‖ / δ := by positivity
    linarith
  rw [key w, key z₀, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 : (p.roots.map fun r => ‖w - r‖).prod ≤
      (p.roots.map fun r => ‖z₀ - r‖ * (1 + ‖w - z₀‖ / δ)).prod := by
    refine Multiset.prod_map_le_prod_map₀ _ _ (fun r _ => norm_nonneg _) ?_
    intro r hr
    have hr0 : p.eval r = 0 := (mem_roots hp).1 hr
    have hd : δ ≤ ‖z₀ - r‖ := by
      by_contra hh
      exact hz r (by rw [Metric.mem_ball, dist_comm, dist_eq_norm]; exact not_le.1 hh) hr0
    have h3 : ‖w - r‖ ≤ ‖w - z₀‖ + ‖z₀ - r‖ := by
      simpa using norm_add_le (w - z₀) (z₀ - r)
    have h4 : ‖w - z₀‖ ≤ ‖z₀ - r‖ * (‖w - z₀‖ / δ) := by
      rw [← mul_div_assoc, le_div_iff₀ hδ, mul_comm]
      exact mul_le_mul_of_nonneg_right hd (norm_nonneg _)
    linarith
  refine h1.trans ?_
  rw [Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb ((card_roots' p).trans hn)) ?_
  exact Multiset.prod_nonneg (by intro a ha; obtain ⟨r, _, rfl⟩ := Multiset.mem_map.1 ha; positivity)

/-- Limit form of `growth`: if polynomials of bounded degree converge pointwise and have no
roots near `z₀`, then a zero of the limit at `z₀` forces the limit to vanish identically. -/
theorem limit_zero {ι : Type*} {l : Filter ι} [l.NeBot] (f : ι → ℂ[X]) (n : ℕ)
    (hn : ∀ i, (f i).natDegree ≤ n) (F : ℂ → ℂ)
    (hlim : ∀ z, Tendsto (fun i => (f i).eval z) l (𝓝 (F z))) (z₀ : ℂ) {δ : ℝ} (hδ : 0 < δ)
    (hz : ∀ᶠ i in l, ∀ z ∈ Metric.ball z₀ δ, (f i).eval z ≠ 0) (h0 : F z₀ = 0) (w : ℂ) :
    F w = 0 := by
  have h1 : Tendsto (fun i => ‖(f i).eval z₀‖ * (1 + ‖w - z₀‖ / δ) ^ n) l (𝓝 0) := by
    simpa [h0] using ((hlim z₀).norm).mul_const ((1 + ‖w - z₀‖ / δ) ^ n)
  have h2 : Tendsto (fun i => (f i).eval w) l (𝓝 0) :=
    squeeze_zero_norm' (hz.mono fun i hi => growth (f i) n (hn i) z₀ hδ hi w) h1
  exact tendsto_nhds_unique (hlim w) h2

/-- The logarithmic derivative of a polynomial without zeros in the upper half-plane. -/
theorem im_logDeriv_nonpos (p : ℂ[X]) (hz : ∀ z : ℂ, 0 < z.im → p.eval z ≠ 0) (z : ℂ)
    (hzim : 0 ≤ z.im) (hpz : p.eval z ≠ 0) : (p.derivative.eval z / p.eval z).im ≤ 0 := by
  have hp : p ≠ 0 := by rintro rfl; simp at hpz
  rw [(IsAlgClosed.splits p).eval_derivative_div_eval_of_ne_zero hpz]
  have : ∀ s : Multiset ℂ, (∀ r ∈ s, r.im ≤ 0) → ((s.map fun r => 1 / (z - r)).sum).im ≤ 0 := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      rw [Multiset.map_cons, Multiset.sum_cons, Complex.add_im]
      have h1 := ih fun r hr => h r (Multiset.mem_cons_of_mem hr)
      have h2 : (1 / (z - a)).im ≤ 0 := by
        rw [one_div, Complex.inv_im]
        apply div_nonpos_of_nonpos_of_nonneg _ (Complex.normSq_nonneg _)
        have := h a (Multiset.mem_cons_self a s)
        simp; linarith
      linarith
  refine this _ fun r hr => ?_
  by_contra hh
  exact hz r (not_le.1 hh) ((mem_roots hp).1 hr)

/-- If the first `k` coefficients vanish, `ε⁻ᵏ p(ε)` tends to the `k`-th coefficient. -/
theorem tendsto_scaled (p : ℂ[X]) (k : ℕ) (h : ∀ j < k, p.coeff j = 0) :
    Tendsto (fun ε : ℝ => ((ε : ℂ) ^ k)⁻¹ * p.eval (ε : ℂ)) (𝓝[>] 0) (𝓝 (p.coeff k)) := by
  obtain ⟨q, rfl⟩ := X_pow_dvd_iff.2 h
  have h1 : Tendsto (fun ε : ℝ => q.eval (ε : ℂ)) (𝓝[>] 0) (𝓝 (q.eval 0)) := by
    have : Continuous fun ε : ℝ => q.eval (ε : ℂ) := q.continuous.comp Complex.continuous_ofReal
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : (X ^ k * q).coeff k = q.eval 0 := by
    rw [coeff_X_pow_mul']; simp [coeff_zero_eq_eval_zero]
  rw [h2]
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have : (ε : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hε)
  simp [this]

end LeeYang
