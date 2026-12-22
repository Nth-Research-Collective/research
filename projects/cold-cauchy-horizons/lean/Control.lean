import Solution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

open MeasureTheory Set

namespace Control

/-- A positive-area, positive-volume instance of every long-contact premise. -/
theorem inhabitedLongContacts : Challenge.LongContacts 1 1 1 2 := by
  intro c _hc hca R hR
  let b := R + 1
  have hb : 0 < b := by dsimp [b]; linarith
  let u := fun s : ℝ => Real.exp (-s)
  let theta := fun s => -u s
  let ric := fun s => -(u s + (u s)^2)
  let F := fun s => -u s - (u s)^2 / 2
  have hu : Continuous u := Real.continuous_exp.comp continuous_neg
  have hric : Continuous ric := (hu.add (hu.pow 2)).neg
  have hu' (s : ℝ) : HasDerivAt u (-u s) s := by
    have h := ((hasDerivAt_id s).neg).exp
    change HasDerivAt u (Real.exp (-s) * (-(1 : ℝ))) s at h
    have h' : Real.exp (-s) * (-(1 : ℝ)) = -u s := by simp [u]
    rwa [h'] at h
  refine ⟨b, by dsimp [b]; linarith, theta, u, ric, ?_, ?_⟩
  · refine ⟨?_, fun s _ => ?_, hu.continuousOn, hric.continuousOn, fun s _ => ?_⟩
    · simpa [theta, u] using hca.le
    · have h : HasDerivAt theta (-(-u s)) s := (hu' s).neg
      rwa [neg_neg] at h
    · dsimp [theta, ric]
      ring_nf
      simp
  · have hF (s : ℝ) : HasDerivAt F (u s + (u s)^2) s := by
      have h := ((hu' s).neg).sub (((hu' s).pow 2).div_const 2)
      norm_num only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one, Pi.pow_apply] at h
      have hd : -(-u s) - (2 * u s * -u s) / 2 = u s + (u s)^2 := by ring
      rw [hd] at h
      exact h
    have he : (fun s => max 0 (-ric s)) = fun s => u s + (u s)^2 := by
      funext s
      simp only [ric, neg_neg]
      exact max_eq_right (add_nonneg (Real.exp_pos (-s)).le (sq_nonneg _))
    rw [he, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hF s)
      ((hu.add (hu.pow 2)).continuousOn.intervalIntegrable_of_Icc hb.le)]
    have hF0 : F 0 = -(3 / 2 : ℝ) := by norm_num [F, u]
    have hFb : F b ≤ 0 := by
      dsimp [F]
      linarith only [(Real.exp_pos (-b)).le, sq_nonneg (u b), show 0 ≤ u b from (Real.exp_pos (-b)).le]
    rw [hF0]
    linarith

end Control
