import SoftFinite

/-! Bounds that are uniform in the volume and in the temperature. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Topology
open Matrix ChallengeSoft Filter

namespace Bec.Soft

open Challenge (Torus torusWeights torusPhase normSq direction)
open TorusGeom TorusFlow

/-! ### Degree and single-site energy -/

theorem degree_le {d L : ℕ} {t : ℝ} (ht : 0 < t) (x : Torus d L) :
    ∑ y, torusWeights t x y ≤ 2 * ((d : ℝ) + 1) * t := by
  classical
  have h (y : Torus d L) : torusWeights t x y ≤ ∑ i : Fin (d + 1),
      ((if x - direction i = y then t else 0) + (if x + direction i = y then t else 0)) := by
    have hn (i : Fin (d + 1)) : 0 ≤ (if x - direction i = y then t else 0) +
        (if x + direction i = y then t else 0) := by split_ifs <;> linarith
    by_cases ha : TorusGeom.Adj x y
    · rw [weight_pos ha]
      obtain ⟨i, hi⟩ := ha
      refine le_trans ?_ (Finset.single_le_sum (fun i _ => hn i) (Finset.mem_univ i))
      rcases hi with hi | hi
      · rw [if_pos (by rw [hi, add_sub_cancel_right])]
        split_ifs <;> linarith
      · rw [if_pos hi.symm]
        split_ifs <;> linarith
    · rw [weight_zero ha]
      exact Finset.sum_nonneg fun i _ => hn i
  refine (Finset.sum_le_sum fun y _ => h y).trans (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem site_bound {A q : ℝ} (hq : 0 < q) (k : ℝ) : A * k - q * k ^ 2 ≤ A ^ 2 / (4 * q) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (A - 2 * q * k)]

/-- The constant in the pressure bound. -/
def pc (d : ℕ) (t u μ b₁ : ℝ) : ℝ :=
  (2 * ((d : ℝ) + 1) * t + μ + Real.log 2 / b₁ + u / 2) ^ 2 / (4 * (u / 2)) + Real.log 2 / b₁

variable {d L : ℕ} {hc : Bool} {t u μ b b₁ : ℝ}

theorem log_two_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- The pressure is bounded uniformly in the volume. -/
theorem logZ_le (ht : 0 < t) (hu : 0 < u) (hb₁ : 0 < b₁) (hb : b₁ ≤ b) :
    Real.log (Zt hc t u μ b d L) ≤ b * pc d t u μ b₁ * vol (Torus d L) := by
  have hb₀ := hb₁.trans_le hb
  have hl := log_two_pos
  have h := torus_sys (d := d) (L := L) ht hu hb₀
  set A := 2 * ((d : ℝ) + 1) * t + μ + Real.log 2 / b₁ + u / 2 with hA
  have h₁ := Zp_le (hard := hf d L hc) (v := fun _ => -μ) h (κ := 2 * ((d : ℝ) + 1) * t)
    (c := A ^ 2 / (4 * (u / 2))) (a := Real.log 2 / b₁) (degree_le ht) (fun x k => by
      have := site_bound (A := A) (half_pos hu) k
      rw [hA] at this ⊢
      linarith) (by
      calc Real.log 2 = b₁ * (Real.log 2 / b₁) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity))
  have h₂ := Real.log_le_log (Zp_pos h) h₁
  rw [Real.log_pow, Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp] at h₂
  refine h₂.trans ?_
  have hV := (vol_pos (X := Torus d L)).le
  have h₃ : Real.log 2 ≤ b * (Real.log 2 / b₁) := by
    calc Real.log 2 = b₁ * (Real.log 2 / b₁) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hb (by positivity)
  change vol (Torus d L) * _ ≤ _
  have h₄ : Real.log 2 + b * (A ^ 2 / (4 * (u / 2))) ≤ b * pc d t u μ b₁ := by
    rw [pc, ← hA, mul_add]
    linarith
  have := mul_le_mul_of_nonneg_left h₄ hV
  linarith

theorem logZ_nonneg (ht : 0 < t) (hu : 0 < u) (hb : 0 < b) : 0 ≤ Real.log (Zt hc t u μ b d L) :=
  Real.log_nonneg (one_le_Zp (torus_sys ht hu hb))

/-! ### The second moment -/

theorem nn_perm {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool} {w : X → X → ℝ} {U v : X → ℝ}
    {β : ℝ} (σ : Equiv.Perm X) (hw : ∀ x y, w (σ x) (σ y) = w x y) (hU : ∀ x, U (σ x) = U x)
    (hv : ∀ x, v (σ x) = v x) (hσ : ∀ x, hard (σ x) = hard x) (h : Sys w U β) (x : X) :
    xp hard w U v β (nu hard (σ x) * nu hard (σ x)) = xp hard w U v β (nu hard x * nu hard x) := by
  have key (N : ℕ) : trace (eK w U v β hard N * block (word hard (nu hard (σ x) * nu hard (σ x))) N) =
      trace (eK w U v β hard N * block (word hard (nu hard x * nu hard x)) N) := by
    have e (x : X) : block (word hard (nu hard x * nu hard x)) N =
        block (hop x x) N * block (hop x x) N := by
      rw [blk_word, ← blk_mul (hard := hard) (K := N) (N := N) (N' := N) (nu hard x) (Sh1.nu' x) rfl,
        hop_word]
      rfl
    have e₂ : (block (hard := hard) (hop x x) N).submatrix (sperm σ hσ N) (sperm σ hσ N) =
        block (hop (σ x) (σ x)) N := by
      ext p q
      exact hop_cperm σ hσ x x p.1 q.1
    rw [e, e]
    have e₁ := trace_submatrix (sperm σ hσ N)
      (eK w U v β hard N * (block (hop x x) N * block (hop x x) N))
    rw [← Matrix.submatrix_mul_equiv _ _ _ (sperm σ hσ N) _,
      ← Matrix.submatrix_mul_equiv _ _ _ (sperm σ hσ N) _, e₂, eK_sperm σ hσ hw hU hv] at e₁
    exact e₁
  have b (x : X) : EntB (nu hard x * nu hard x) := (EntB.nu x).hop x x
  have h₁ : ev hard w U v β (nu hard (σ x) * nu hard (σ x)) = ev hard w U v β (nu hard x * nu hard x) :=
    (ev_hasSum h (b (σ x))).unique ((ev_hasSum h (b x)).congr_fun key)
  rw [xp, xp, h₁]

/-- The second moment of the occupation is bounded uniformly. -/
theorem moment (ht : 0 < t) (hu : 0 < u) (hb₁ : 0 < b₁) (hb : b₁ ≤ b) (z : Torus d L) :
    xp (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b (nu (hf d L hc) z * nu (hf d L hc) z) ≤
      Gs hc t u μ b (0 : Torus d L) + 4 / u * pc d t (u / 2) μ b₁ := by
  have hb₀ := hb₁.trans_le hb
  have h := torus_sys (d := d) (L := L) ht hu hb₀
  have hm := torus_hom (d := d) (L := L) (hc := hc) t u μ
  have hV := vol_pos (X := Torus d L)
  set m := xp (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b
    (nu (hf d L hc) z * nu (hf d L hc) z)
  have hx (x : Torus d L) : xp (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b
      (nu (hf d L hc) x * nu (hf d L hc) x) = m := by
    have := nn_perm (hard := hf d L hc) (U := fun _ => u) (v := fun _ => -μ) (β := b)
      (Equiv.addLeft (x - z)) (hm.w (x - z)) (hm.U (x - z)) (hm.v (x - z)) (hm.hard (x - z)) h z
    have e : (Equiv.addLeft (x - z)) z = x := sub_add_cancel x z
    rw [e] at this
    exact this
  have hn (x : Torus d L) : xp (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) b
      (nu (hf d L hc) x) = Gs hc t u μ b (0 : Torus d L) := by
    rw [nu, xp_rl h, corr_gr hm h, sub_self]
    rfl
  have h₁ := half_repulsion (hard := hf d L hc) (v := fun _ => -μ) h
  simp only [hx, hn, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h₁
  have h₂ := logZ_le (hc := hc) (μ := μ) (d := d) (L := L) ht (half_pos hu) hb₁ hb
  have h₃ := logZ_nonneg (hc := hc) (μ := μ) (d := d) (L := L) ht hu hb₀
  unfold Zt at h₂ h₃
  have h₄ : (b * vol (Torus d L)) * (u / 4 * (m - Gs hc t u μ b (0 : Torus d L))) ≤
      (b * vol (Torus d L)) * pc d t (u / 2) μ b₁ := by
    change b * (vol (Torus d L) * _) ≤ _ at h₁
    linarith
  have h₅ := le_of_mul_le_mul_left h₄ (by positivity)
  have h₆ : m - Gs hc t u μ b (0 : Torus d L) ≤ 4 / u * pc d t (u / 2) μ b₁ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hu]
    linarith
  linarith

theorem pc_nonneg (hu : 0 < u) (hb₁ : 0 < b₁) : 0 ≤ pc d t u μ b₁ := by
  have := log_two_pos
  unfold pc
  positivity

/-! ### Large volumes -/

theorem vol_ge (d L : ℕ) : (L : ℝ) ≤ vol (Torus d L) := by
  have h : vol (Torus d L) = ((L : ℝ) + 3) ^ (d + 1) := TorusShape.vol_eq d L
  rw [h]
  have h₁ : (1 : ℝ) ≤ (L : ℝ) + 3 := by have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  exact (by linarith : (L : ℝ) ≤ (L : ℝ) + 3).trans (le_self_pow₀ h₁ (Nat.succ_ne_zero d))

theorem cut_of (ht : 0 < t) (hu : 0 < u) (hb₁ : 0 < b₁) {r r' δ σ : ℝ} (hr : 0 ≤ r) (hrr : r' < r)
    (hδ : 0 < δ) (hσ : 0 < σ) : ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ b, b₁ ≤ b →
      Zt hc t u (μ + δ) b d L ≤ Real.exp (b * δ * r' * vol (Torus d L)) * Zt hc t u μ b d L →
      Cut hc t u μ b r r' δ σ d L := by
  set K := max (1 / (b₁ * δ)) (max (1 / σ) ((r - Real.log (σ / 2)) / (b₁ * δ * (r - r'))))
  refine ⟨⌈K⌉₊, fun L hL b hb hz => ?_⟩
  have hb₀ := hb₁.trans_le hb
  have hV := vol_pos (X := Torus d L)
  have hK : K ≤ vol (Torus d L) := (Nat.le_ceil K).trans ((Nat.cast_le.mpr hL).trans (vol_ge d L))
  have k₁ : 1 / (b₁ * δ) ≤ vol (Torus d L) := (le_max_left _ _).trans hK
  have k₂ : 1 / σ ≤ vol (Torus d L) := ((le_max_left _ _).trans (le_max_right _ _)).trans hK
  have k₃ : (r - Real.log (σ / 2)) / (b₁ * δ * (r - r')) ≤ vol (Torus d L) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hK
  have hd : 0 < r - r' := by linarith
  refine ⟨ht, hu, hb₀, hr, ?_, hz, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)] at k₁
    rw [div_le_iff₀ hV]
    have : vol (Torus d L) * (b₁ * δ) ≤ vol (Torus d L) * (b * δ) := by gcongr
    linarith
  · rw [div_le_iff₀ (by positivity)] at k₃
    have h₁ : b₁ * δ * (r - r') * vol (Torus d L) ≤ b * δ * (r - r') * vol (Torus d L) := by gcongr
    have h₂ : Real.exp (r - b * δ * (r - r') * vol (Torus d L)) ≤ σ / 2 := by
      calc _ ≤ Real.exp (Real.log (σ / 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = _ := Real.exp_log (half_pos hσ)
    linarith
  · rw [div_le_iff₀ hσ] at k₂
    rw [div_le_iff₀ hV]
    linarith

/-! ### The two uniform statements -/

theorem ΦF_nonneg {r q σ : ℝ} (hr : 0 ≤ r) (hq : 0 ≤ q) (hσ : 0 ≤ σ) : 0 ≤ ΦF r q σ := by
  unfold ΦF; positivity

variable (hc t u μ b) in
/-- The response coefficient at finite temperature. -/
def Rs (a : Torus d L → ℝ) : ℝ :=
  curvature (hf d L hc) (torusWeights t) (fun _ => u) (fun _ => -μ) (torusPhase a) b /
    (2 * t * normSq a)

variable (μ) in
/-- A pointwise lower bound for the correlation, uniform in volume and temperature. -/
theorem uniform_kappa (d : ℕ) (hc : Bool) (ht : 0 < t) (hu : 0 < u) (hb₁ : 0 < b₁) {r r' δ ν σ₀ : ℝ}
    (hr : 0 ≤ r) (hrr : r' < r) (hδ : 0 < δ) (hν : 0 < ν) (hσ₀ : 0 < σ₀) :
    ∃ κ : ℝ, 0 < κ ∧ κ ≤ 1 / 2 ∧ ∃ σ₁ : ℝ, 0 < σ₁ ∧ ∀ σ, 0 < σ → σ ≤ σ₁ → ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      ∀ b, b₁ ≤ b →
      Zt hc t u (μ + δ) b d L ≤ Real.exp (b * δ * r' * vol (Torus d L)) * Zt hc t u μ b d L →
      ν * vol (Torus d L) ≤ ∑ s : Torus d L, Gs hc t u μ b s →
      Cut hc t u μ b r r' δ σ d L ∧ ∀ s : Torus d L, κ ≤ Gs hc t u μ b s := by
  obtain ⟨κ, hκ, ε, hε, L₁, hL₁⟩ := TorusShape.lower_bound d hν (le_max_right (r + 1) ν)
    (by linarith : 0 < 2 * r + 1)
  refine ⟨min κ (1 / 2), lt_min hκ (by norm_num), min_le_right _ _, min ε (min 1 σ₀),
    lt_min hε (lt_min one_pos hσ₀), fun σ hσ hσ₁ => ?_⟩
  obtain ⟨L₂, hL₂⟩ := cut_of (d := d) (hc := hc) (μ := μ) ht hu hb₁ hr hrr hδ hσ
  refine ⟨max L₁ L₂, fun L hL b hb hz hsum => ?_⟩
  have h := hL₂ L ((le_max_right _ _).trans hL) b hb hz
  have hσε : σ ≤ ε := hσ₁.trans (min_le_left _ _)
  have hσ1 : σ ≤ 1 := hσ₁.trans ((min_le_right _ _).trans (min_le_left _ _))
  refine ⟨h, fun s => (min_le_left _ _).trans ?_⟩
  refine hL₁ L ((le_max_left _ _).trans hL) _ (shape ht hu h.hb)
    (fun s => ((h.G_le s).trans (by linarith)).trans (le_max_left _ _)) hsum (fun s => ?_) s
  refine (h.conv s).trans (mul_le_mul_of_nonneg_left ?_ (vol_pos (X := Torus d L)).le)
  have := mul_le_mul_of_nonneg_right hσ1 (h.G_nonneg s)
  linarith

variable (μ) in
/-- Part (a) at finite volume and temperature. -/
theorem uniform_a (d : ℕ) (hc : Bool) (ht : 0 < t) (hu : 0 < u) (hb₁ : 0 < b₁) {r r' δ ν : ℝ}
    (hr : 0 ≤ r) (hrr : r' < r) (hδ : 0 < δ) (hν : 0 < ν) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ b, b₁ ≤ b →
      Zt hc t u (μ + δ) b d L ≤ Real.exp (b * δ * r' * vol (Torus d L)) * Zt hc t u μ b d L →
      ν * vol (Torus d L) ≤ ∑ s : Torus d L, Gs hc t u μ b s →
      ∀ a : Torus d L → ℝ, (∀ x, a (x + direction 0) = a x) → 0 < normSq a → c ≤ Rs hc t u μ b a := by
  obtain ⟨κ, hκ, hκ₁, σ, hσ, H⟩ := uniform_kappa μ d hc ht hu hb₁ hr hrr hδ hν one_pos
  obtain ⟨L₀, hL₀⟩ := H σ hσ le_rfl
  set B := (κ⁻¹ ^ 2) ^ 2 * ΦF r ((r + σ) ^ 2) σ + 1
  have hB : 0 < B := by
    have := ΦF_nonneg hr (sq_nonneg (r + σ)) hσ.le
    positivity
  refine ⟨4 / B, by positivity, L₀, fun L hL b hb hz hsum a ha hpos => ?_⟩
  obtain ⟨h, hG⟩ := hL₀ L hL b hb hz hsum
  have hV := vol_pos (X := Torus d L)
  refine stiff_ge ht hu h.hb a ha hpos hB ((h.cost_a hκ hG hκ₁ (q := (r + σ) ^ 2) ?_).trans ?_)
  · rw [msq, div_le_iff₀ hV]
    refine (Finset.sum_le_sum fun s _ => pow_le_pow_left₀ (h.G_nonneg s) (h.G_le s) 2).trans
      (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    rfl
  · exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

variable (μ) in
/-- Part (b) at finite volume and temperature. -/
theorem uniform_b (d : ℕ) (hc : Bool) (ht : 0 < t) (hu : 0 < u) (hb₁ : 0 < b₁) {r r' δ n θ B : ℝ}
    (hr : 0 ≤ r) (hrr : r' < r) (hδ : 0 < δ) (hn : 0 < n) (hθ : 0 < θ)
    (hB : (θ⁻¹ ^ 2) ^ 2 * (8 * (r * n ^ 2)) < B) :
    ∃ ξ : ℝ, 0 < ξ ∧ ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ b, b₁ ≤ b →
      Zt hc t u (μ + δ) b d L ≤ Real.exp (b * δ * r' * vol (Torus d L)) * Zt hc t u μ b d L →
      n / 2 * vol (Torus d L) ≤ ∑ s : Torus d L, Gs hc t u μ b s →
      msq hc t u μ b d L ≤ n ^ 2 + ξ →
      ∑ s : Torus d L, (if Gs hc t u μ b s < θ then 1 else 0 : ℝ) ≤ ξ * vol (Torus d L) →
      ∀ a : Torus d L → ℝ, (∀ x, a (x + direction 0) = a x) → 0 < normSq a →
        4 / B ≤ Rs hc t u μ b a := by
  obtain ⟨κ, hκ, hκ₁, σ₁, hσ₁, H⟩ := uniform_kappa μ d hc ht hu hb₁ hr hrr hδ (half_pos hn) one_pos
  set K := 4 / u * pc d t (u / 2) μ b₁
  have hK : 0 ≤ K := mul_nonneg (by positivity) (pc_nonneg (half_pos hu) hb₁)
  let Ψ : ℝ → ℝ := fun σ => (θ⁻¹ ^ 2) ^ 2 * ΦF r (n ^ 2 + σ) σ +
    (2 * θ⁻¹ ^ 2 * κ⁻¹ ^ 2 + (κ⁻¹ ^ 2) ^ 2) * ΦP r (r + σ + K) σ
  have hΨ : Continuous Ψ := by
    unfold Ψ ΦF ΦP
    fun_prop
  have hΨ₀ : Ψ 0 < B := by
    have : Ψ 0 = (θ⁻¹ ^ 2) ^ 2 * (8 * (r * n ^ 2)) := by
      unfold Ψ ΦF ΦP
      ring
    rwa [this]
  have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), Ψ σ < B ∧ σ ≤ σ₁ :=
    ((hΨ.tendsto 0).mono_left nhdsWithin_le_nhds |>.eventually_lt_const hΨ₀).and
      (nhdsWithin_le_nhds (eventually_le_nhds hσ₁))
  obtain ⟨σ, ⟨hσB, hσle⟩, hσ⟩ := (hev.and self_mem_nhdsWithin).exists
  have hσ₀ : 0 < σ := hσ
  obtain ⟨L₀, hL₀⟩ := H σ hσ₀ hσle
  have hBpos : 0 < B := lt_of_le_of_lt (by positivity) hB
  refine ⟨σ, hσ₀, L₀, fun L hL b hb hz hsum hq hcard a ha hpos => ?_⟩
  obtain ⟨h, hG⟩ := hL₀ L hL b hb hz hsum
  have hm (z : Torus d L) := (moment (hc := hc) (μ := μ) ht hu hb₁ hb z).trans
    (add_le_add_left h.density K)
  refine stiff_ge ht hu h.hb a ha hpos hBpos ((h.cost_b hκ hG hκ₁ hθ hq hm (by positivity) hcard).trans ?_)
  exact mul_le_mul_of_nonneg_left hσB.le (by positivity)

end Bec.Soft

#print axioms Bec.Soft.uniform_a
#print axioms Bec.Soft.uniform_b
