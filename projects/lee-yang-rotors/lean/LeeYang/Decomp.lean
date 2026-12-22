import LeeYang.PolyAux
import LeeYang.ConvexO

/-! Decompositions: fields in the tube, and couplings of norm at most `J`. -/

open Finset

namespace LeeYang

variable {m : ℕ}

/-- The bilinear pairing `h·s`. -/
def dot (h s : Fin (m + 2) → ℂ) : ℂ := ∑ j, h j * s j

/-- Index set of the decomposition in Lemma 2.1(d). -/
abbrev DIdx (m : ℕ) := (Unit ⊕ Unit) ⊕ (Fin (m + 1) × Bool)

/-- Lemma 2.1(d): every `h ∈ Ω` is a finite sum `∑ ζⱼ gⱼ` with `gⱼ = (1, i vⱼ)`, `|vⱼ| ≤ 1` and
`Re ζⱼ > 0`. -/
theorem tube_decomp {h : Fin (m + 2) → ℂ} (hh : h ∈ Omega m) :
    ∃ (ζ : DIdx m → ℂ) (v : DIdx m → Fin (m + 1) → ℝ), (∀ k, 0 < (ζ k).re) ∧
      (∀ k, ∑ i, v k i ^ 2 ≤ 1) ∧ ∀ s, dot h s = ∑ k, ζ k * gform (v k) s := by
  classical
  obtain ⟨ha, hw⟩ := (mem_Omega_iff h).1 hh
  set a := (h 0).re with hadef
  set b := (h 0).im with hbdef
  set W := Real.sqrt (∑ i : Fin (m + 1), (h i.succ).im ^ 2) with hW
  have hW0 : 0 ≤ W := Real.sqrt_nonneg _
  have hWa : W < a := hh
  have hW2 : W ^ 2 = ∑ i : Fin (m + 1), (h i.succ).im ^ 2 :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  set δ := (a - W) / (2 * (2 * m + 3)) with hδ
  have hden : (0 : ℝ) < 2 * (2 * m + 3) := by positivity
  have hδ0 : 0 < δ := div_pos (by linarith) hden
  set a' := a - (2 * m + 3) * δ with ha'
  have hδ2 : (2 * m + 3) * δ = (a - W) / 2 := by rw [hδ]; field_simp
  have hWa' : W < a' := by rw [ha', hδ2]; linarith
  have ha'0 : 0 < a' := hW0.trans_lt hWa'
  refine ⟨Sum.elim (Sum.elim (fun _ => (a' : ℂ)) fun _ => δ + Complex.I * b)
      (fun p => if p.2 then δ - Complex.I / 2 * (h p.1.succ).re else
        δ + Complex.I / 2 * (h p.1.succ).re),
    Sum.elim (Sum.elim (fun _ i => (h i.succ).im / a') fun _ _ => 0)
      (fun p => Pi.single p.1 (if p.2 then 1 else -1)), ?_, ?_, ?_⟩
  · rintro ((_ | _) | ⟨k, _ | _⟩)
    · simpa using ha'0
    · simpa using hδ0
    · simpa using hδ0
    · simpa using hδ0
  · rintro ((_ | _) | ⟨k, t⟩)
    · simp only [Sum.elim_inl, div_pow, ← sum_div]
      rw [div_le_one (by positivity), ← hW2]
      exact pow_le_pow_left₀ hW0 hWa'.le 2
    · simp
    · simp only [Sum.elim_inr]
      rw [sum_eq_single k (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) (by simp),
        Pi.single_eq_same]
      cases t <;> simp
  · intro s
    have hg : ∀ (k : Fin (m + 1)) (c : ℝ), gform (Pi.single k c) s = s 0 + Complex.I * c * s k.succ := by
      intro k c
      rw [gform, sum_eq_single k (fun i _ hi => by rw [Pi.single_eq_of_ne hi]; simp) (by simp),
        Pi.single_eq_same]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Fintype.sum_unique, Fintype.sum_bool, if_true, hg,
      Bool.false_eq_true, if_false]
    have e1 : (a' : ℂ) * gform (fun i => (h i.succ).im / a') s =
        a' * s 0 + ∑ i : Fin (m + 1), Complex.I * (h i.succ).im * s i.succ := by
      rw [gform, mul_add, mul_sum]
      congr 1
      refine sum_congr rfl fun i _ => ?_
      have : (a' : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ha'0.ne'
      push_cast; field_simp
    have e2 : gform (fun _ => (0 : ℝ)) s = s 0 := by simp [gform]
    have e3 : ∑ k : Fin (m + 1), ((δ - Complex.I / 2 * (h k.succ).re) *
          (s 0 + Complex.I * ((1 : ℝ) : ℂ) * s k.succ) +
        (δ + Complex.I / 2 * (h k.succ).re) * (s 0 + Complex.I * ((-1 : ℝ) : ℂ) * s k.succ)) =
        2 * (m + 1) * δ * s 0 + ∑ k : Fin (m + 1), ((h k.succ).re : ℂ) * s k.succ := by
      have : ∀ k : Fin (m + 1), ((δ - Complex.I / 2 * (h k.succ).re) *
          (s 0 + Complex.I * ((1 : ℝ) : ℂ) * s k.succ) +
        (δ + Complex.I / 2 * (h k.succ).re) * (s 0 + Complex.I * ((-1 : ℝ) : ℂ) * s k.succ)) =
          2 * δ * s 0 + ((h k.succ).re : ℂ) * s k.succ := by
        intro k; push_cast; linear_combination (-(h k.succ).re * s k.succ : ℂ) * Complex.I_sq
      simp only [this, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [e1, e2, e3, dot, Fin.sum_univ_succ]
    have e4 : ∑ i : Fin (m + 1), h i.succ * s i.succ =
        ∑ i : Fin (m + 1), Complex.I * (h i.succ).im * s i.succ +
          ∑ k : Fin (m + 1), ((h k.succ).re : ℂ) * s k.succ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      nth_rewrite 1 [← Complex.re_add_im (h i.succ)]; ring
    have e5 : h 0 = a + b * Complex.I := (Complex.re_add_im _).symm
    have e6 : (a' : ℂ) = a - (2 * m + 3) * δ := by rw [ha']; push_cast; ring
    rw [e4, e5, e6]; ring

/-- The pair coupling `J s₁ s₁' + s_⊥·K s_⊥'`. -/
def aform (J : ℝ) (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s s' : Fin (m + 2) → ℂ) : ℂ :=
  J * (s 0 * s' 0) + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), s i.succ * (K i j * s' j.succ)

theorem bform_eq (R : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (s s' : Fin (m + 2) → ℂ) :
    bform R s s' = s 0 * s' 0 + ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      s i.succ * (R i j * s' j.succ) := by
  rw [bform, Fin.sum_univ_succ, actT_zero]
  congr 1
  exact sum_congr rfl fun i _ => by rw [actT_succ, mul_sum]

theorem coupling_decomp {J : ℝ} (hJ : 0 ≤ J) (K : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (hK : ∀ u : Fin (m + 1) → ℝ, ∑ i, (K.mulVec u) i ^ 2 ≤ J ^ 2 * ∑ i, u i ^ 2) :
    ∃ (ι : Type) (_ : Fintype ι) (θ : ι → ℝ) (R : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ),
      (∀ i, 0 ≤ θ i) ∧ (∀ i, (R i).transpose * R i = 1) ∧
        ∀ s s', aform J K s s' = ∑ i, θ i * bform (R i) s s' := by
  classical
  have key : ∃ (ι : Type) (_ : Fintype ι) (θ : ι → ℝ)
      (R : ι → Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ), (∀ i, 0 ≤ θ i) ∧ ∑ i, θ i = 1 ∧
        (∀ i, (R i).transpose * R i = 1) ∧ K = J • ∑ i, θ i • R i := by
    rcases hJ.eq_or_lt with rfl | hpos
    · refine ⟨Unit, inferInstance, fun _ => 1, fun _ => 1, by simp, by simp, by simp, ?_⟩
      rw [zero_smul]
      ext i j
      have h1 := hK (Pi.single j 1)
      rw [zero_pow two_ne_zero, zero_mul] at h1
      have h2 := (sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1
        (le_antisymm h1 (sum_nonneg fun _ _ => sq_nonneg _)) i (mem_univ i)
      simpa using h2
    · obtain ⟨ι, hι, θ, R, h1, h2, h3, h4⟩ := convex_orth (J⁻¹ • K) (fun u => by
        have h1 := hK u
        simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]
        calc J⁻¹ ^ 2 * ∑ i, (K.mulVec u) i ^ 2 ≤ J⁻¹ ^ 2 * (J ^ 2 * ∑ i, u i ^ 2) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
          _ = _ := by field_simp)
      exact ⟨ι, hι, θ, R, h1, h2, h3, by rw [← h4, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]⟩
  obtain ⟨ι, hι, θ, R, h1, h2, h3, h4⟩ := key
  refine ⟨ι, hι, fun i => J * θ i, R, fun i => mul_nonneg hJ (h1 i), h3, fun s s' => ?_⟩
  have hKe : ∀ i j, (K i j : ℂ) = ∑ k, (J : ℂ) * θ k * R k i j := by
    intro i j
    have : K i j = ∑ k, J * θ k * R k i j := by
      conv_lhs => rw [h4]
      rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, mul_sum]
      exact sum_congr rfl fun k _ => by rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rw [this]; push_cast; rfl
  have h2' : ∑ k, (θ k : ℂ) = 1 := by exact_mod_cast h2
  simp only [bform_eq, mul_add, sum_add_distrib, aform]
  congr 1
  · push_cast
    rw [← sum_mul, ← mul_sum, h2', mul_one]
  · simp only [hKe, mul_sum, sum_mul]
    rw [sum_comm]
    simp only [sum_comm (s := (univ : Finset (Fin (m + 1)))) (t := (univ : Finset ι))]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    push_cast; ring

end LeeYang
