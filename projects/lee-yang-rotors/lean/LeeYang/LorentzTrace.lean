import Mathlib

/-! A quadratic form on Minkowski space that is `≤ 0` on the forward cone and `≥ 0` on the
orthogonal complement of a vector of the closed forward cone has Lorentzian trace `≥ 0`. -/

open Finset Filter Topology

namespace LeeYang

variable {m : ℕ}

/-- The quadratic form with matrix `B`. -/
def quad (B : Option (Fin m) → Option (Fin m) → ℝ) (x : Option (Fin m) → ℝ) : ℝ :=
  ∑ a, ∑ b, x a * x b * B a b

theorem quad_eq (B : Option (Fin m) → Option (Fin m) → ℝ) (x : Option (Fin m) → ℝ) :
    quad B x = x none ^ 2 * B none none
      + x none * ∑ j, x (some j) * (B none (some j) + B (some j) none)
      + ∑ i, ∑ j, x (some i) * x (some j) * B (some i) (some j) := by
  simp only [quad, Fintype.sum_option, sum_add_distrib, mul_add, mul_sum]
  have : ∀ j, x (some j) * x none * B (some j) none = x none * (x (some j) * B (some j) none) :=
    fun j => by ring
  have h2 : ∀ j, x none * x (some j) * B none (some j) = x none * (x (some j) * B none (some j)) :=
    fun j => by ring
  rw [sum_congr rfl fun j _ => this j, sum_congr rfl fun j _ => h2 j]
  ring

theorem lorentz_trace (B : Option (Fin m) → Option (Fin m) → ℝ) (w : Fin m → ℝ)
    (hw : ∑ j, w j ^ 2 ≤ 1)
    (hcone : ∀ x : Option (Fin m) → ℝ, ∑ j, x (some j) ^ 2 < x none ^ 2 → 0 < x none →
      quad B x ≤ 0)
    (hperp : ∀ x : Option (Fin m) → ℝ, x none = ∑ j, w j * x (some j) → 0 ≤ quad B x) :
    0 ≤ ∑ j, B (some j) (some j) - B none none := by
  set A := B none none with hA
  set W := ∑ j, w j ^ 2 with hW
  set b := ∑ j, w j * (B none (some j) + B (some j) none) with hb
  set β := ∑ i, ∑ j, w i * w j * B (some i) (some j) with hβ
  have hW0 : 0 ≤ W := sum_nonneg fun j _ => sq_nonneg _
  -- the vectors `(w_k, e_k)`
  have h1 : 0 ≤ W * A + b + ∑ j, B (some j) (some j) := by
    have h : ∀ k, 0 ≤ w k ^ 2 * A + w k * (B none (some k) + B (some k) none)
        + B (some k) (some k) := by
      intro k
      have := hperp (fun o => o.elim (w k) (Pi.single k 1)) (by simp [Pi.single_apply])
      rw [quad_eq] at this
      simpa [Pi.single_apply] using this
    have h' := sum_nonneg fun k (_ : k ∈ univ) => h k
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at h'
    exact h'
  -- the vector `(|w|², w)`
  have h2 : 0 ≤ W ^ 2 * A + W * b + β := by
    have := hperp (fun o => o.elim W w) (by simp [hW, sq])
    rw [quad_eq] at this
    simpa using this
  -- the vectors `(1, r w)`
  have h3 : ∀ r : ℝ, 0 ≤ r → r < 1 → A + r * b + r ^ 2 * β ≤ 0 := by
    intro r hr0 hr1
    have := hcone (fun o => o.elim 1 (fun j => r * w j)) (by
      simp only [Option.elim]
      have : ∑ j, (r * w j) ^ 2 = r ^ 2 * W := by rw [hW, mul_sum]; congr; ext; ring
      rw [this]; nlinarith) (by simp)
    rw [quad_eq] at this
    have e1 : ∑ j, r * w j * (B none (some j) + B (some j) none) = r * b := by
      rw [hb, mul_sum]; congr; ext; ring
    have e2 : ∑ i, ∑ j, r * w i * (r * w j) * B (some i) (some j) = r ^ 2 * β := by
      rw [hβ, mul_sum]; congr; ext; rw [mul_sum]; congr; ext; ring
    simp only [Option.elim] at this
    rw [e1, e2] at this
    linarith
  have h4 : ∀ r : ℝ, 0 ≤ r → r < 1 → (1 + r * W) * A + r * b ≤ 0 := by
    intro r hr0 hr1
    have h5 := h3 r hr0 hr1
    have hrW : r * W < 1 := by nlinarith
    have h6 : (1 - r * W) * ((1 + r * W) * A + r * b) ≤ 0 := by nlinarith [mul_nonneg (sq_nonneg r) h2]
    by_contra hh
    push Not at hh
    nlinarith [mul_pos (sub_pos.2 hrW) hh]
  have h5 : (1 + 1 * W) * A + 1 * b ≤ 0 := by
    have ht : Tendsto (fun r : ℝ => (1 + r * W) * A + r * b) (𝓝[<] 1)
        (𝓝 ((1 + 1 * W) * A + 1 * b)) := by
      have : Continuous fun r : ℝ => (1 + r * W) * A + r * b := by fun_prop
      exact (this.tendsto 1).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto ht ?_
    have : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) := Ioo_mem_nhdsLT (by norm_num)
    filter_upwards [this] with r hr
    exact h4 r hr.1.le hr.2
  linarith

end LeeYang
