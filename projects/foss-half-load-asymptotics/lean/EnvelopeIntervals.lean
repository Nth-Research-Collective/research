import QueueLimit
import Mathlib.Tactic.FieldSimp

namespace FossHalfLoad

open Filter
open scoped Topology

private theorem prefix_error (S : ℕ → ℝ) (r η : ℝ) (hη : 0 < η)
    (h : Tendsto (fun n => S n / (n : ℝ)) atTop (𝓝 r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |S n - r * (n : ℝ)| ≤ η * (n : ℝ) + C := by
  have hev := Metric.tendsto_nhds.mp h η hη
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let C := ∑ i ∈ Finset.range (N + 1), |S i - r * (i : ℝ)|
  have hC : 0 ≤ C := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨C, hC, fun n => ?_⟩
  by_cases hn : n ≤ N
  · have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
    have hsingle : |S n - r * (n : ℝ)| ≤ C :=
      Finset.single_le_sum (f := fun i => |S i - r * (i : ℝ)|) (fun _ _ => abs_nonneg _) hmem
    exact hsingle.trans (le_add_of_nonneg_left (mul_nonneg hη.le (Nat.cast_nonneg n)))
  · have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hh := hN n (by omega)
    rw [Real.dist_eq] at hh
    obtain ⟨lo, hi⟩ := abs_lt.mp hh
    have hlo : (-η + r) * (n : ℝ) ≤ S n :=
      (lt_div_iff₀ hn').mp (by linarith : -η + r < S n / (n : ℝ)) |>.le
    have hhi : S n ≤ (η + r) * (n : ℝ) :=
      (div_lt_iff₀ hn').mp (by linarith : S n / (n : ℝ) < η + r) |>.le
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The prefix averages imply an interval bound for all ages at once.
The free additive level absorbs the finitely many short prefixes. -/
theorem prefix_interval_envelope (S : ℕ → ℝ) (r e : ℝ) (he : 0 < e)
    (h : Tendsto (fun n => S n / (n : ℝ)) atTop (𝓝 r)) :
    ∃ x : ℝ, 1 ≤ x ∧ ∀ i j : ℕ, j ≤ i →
      |S i - S j - r * ((i : ℝ) - (j : ℝ))| ≤ e * (x + (i : ℝ)) := by
  obtain ⟨C, hC, hbound⟩ := prefix_error S r (e / 2) (by linarith) h
  let x := 1 + 2 * C / e
  refine ⟨x, ?_, ?_⟩
  · exact le_add_of_nonneg_right (div_nonneg (by linarith) he.le)
  · intro i j hij
    have hr : e * x = e + 2 * C := by dsimp [x]; field_simp
    have hij' : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast hij
    have hm := mul_le_mul_of_nonneg_left hij' (show 0 ≤ e / 2 by linarith)
    obtain ⟨a, b⟩ := abs_le.mp (hbound i)
    obtain ⟨c, d⟩ := abs_le.mp (hbound j)
    apply abs_le.mpr
    constructor <;> linarith [mul_add e x (i : ℝ)]

/-- Two convergent prefix averages give the service and gap inequalities and
the individual service cap. This statement has one level for every age. -/
theorem envelope_from_prefix_averages (S G : ℕ → ℝ) (ρ e δ : ℝ)
    (he : 0 < e) (hδ : 0 < δ)
    (hS : Tendsto (fun n => S n / (n : ℝ)) atTop (𝓝 ρ))
    (hG : Tendsto (fun n => G n / (n : ℝ)) atTop (𝓝 1)) :
    ∃ x : ℝ, 1 ≤ x ∧
      (∀ i j : ℕ, j ≤ i → S i - S j ≤ ρ * ((i : ℝ) - (j : ℝ)) + e * (x + i)) ∧
      (∀ i j : ℕ, j ≤ i → (i : ℝ) - (j : ℝ) - e * (x + i) ≤ G i - G j) ∧
      (∀ i : ℕ, S (i + 1) - S i ≤ δ * (x + ((i + 1 : ℕ) : ℝ))) := by
  let ζ := min e (δ / 2)
  have hζ : 0 < ζ := lt_min he (by linarith)
  obtain ⟨xS, hxS, hs⟩ := prefix_interval_envelope S ρ ζ hζ hS
  obtain ⟨xG, hxG, hg⟩ := prefix_interval_envelope G 1 e he hG
  let x := max xS xG + 2 * max 0 ρ / δ
  have hpad : 0 ≤ 2 * max 0 ρ / δ := by positivity
  have hxS' : xS ≤ x := (le_max_left _ _).trans (le_add_of_nonneg_right hpad)
  have hxG' : xG ≤ x := (le_max_right _ _).trans (le_add_of_nonneg_right hpad)
  have hx : 1 ≤ x := hxS.trans hxS'
  have widen (n : ℕ) : ζ * (xS + n) ≤ ζ * (x + n) :=
    mul_le_mul_of_nonneg_left (add_le_add hxS' le_rfl) hζ.le
  have hxpos (n : ℕ) : 0 ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · intro i j h
    have hh := (abs_le.mp (hs i j h)).2
    have leE := (widen i).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (hxpos i))
    linarith
  · intro i j h
    have hh := (abs_le.mp (hg i j h)).1
    have leE := mul_le_mul_of_nonneg_left (add_le_add hxG' (le_refl (i : ℝ))) he.le
    linarith
  · intro n
    have hh := (abs_le.mp (hs (n + 1) n (by omega))).2
    have hcast : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    rw [hcast, mul_one] at hh
    have hζδ := (widen (n + 1)).trans
      (mul_le_mul_of_nonneg_right (min_le_right _ _) (hxpos (n + 1)))
    have hpad' : (δ / 2) * (2 * max 0 ρ / δ) = max 0 ρ := by field_simp
    have hle : 2 * max 0 ρ / δ ≤ x + ((n + 1 : ℕ) : ℝ) := by
      dsimp [x]
      linarith [hxS.trans (le_max_left xS xG), Nat.cast_nonneg (α := ℝ) (n + 1)]
    have hρ := (le_max_right 0 ρ).trans
      (hpad' ▸ mul_le_mul_of_nonneg_left hle (show 0 ≤ δ / 2 by linarith))
    linarith

/-- Subtracting elapsed time improves the residual bound when the slope is
at most one. -/
theorem residual_envelope (a X t : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hX : 0 ≤ X) (ht : 0 ≤ t) : max 0 (a * (X + t) - t) ≤ a * X := by
  apply max_le (mul_nonneg ha hX)
  have h := mul_le_mul_of_nonneg_right ha' ht
  linarith [mul_add a X t]

theorem drift_envelope (a c d X t : ℝ) (hac : a ≤ c) (hcd : c ≤ d)
    (hX : 0 ≤ X) (ht : 0 ≤ t) : a * (X + t) - d * t ≤ c * X := by
  have h₁ := mul_le_mul_of_nonneg_right hac hX
  have h₂ := mul_le_mul_of_nonneg_right (hac.trans hcd) ht
  linarith [mul_add a X t]

#print axioms envelope_from_prefix_averages
#print axioms residual_envelope
#print axioms drift_envelope

end FossHalfLoad
