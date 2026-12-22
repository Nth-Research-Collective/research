import Challenge
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Set

namespace Solution

theorem indexComparison : Challenge.IndexComparison := by
  intro n b c theta dTheta ric phi dPhi hn hb contact h0 h1 hphi hdPhi
  obtain ⟨hc, htheta, hdTheta, hric, hriccati⟩ := contact
  have ht : ContinuousOn theta (Icc 0 b) := fun s hs =>
    (htheta s hs).continuousAt.continuousWithinAt
  have hp : ContinuousOn phi (Icc 0 b) := fun s hs =>
    (hphi s hs).continuousAt.continuousWithinAt
  let F := fun s : ℝ => (phi s)^2 * theta s
  let D := fun s : ℝ => 2 * phi s * dPhi s * theta s + (phi s)^2 * dTheta s
  let Q := fun s : ℝ => n * (dPhi s)^2 - ric s * (phi s)^2
  have hD : ContinuousOn D (Icc 0 b) :=
    (((continuousOn_const.mul hp).mul hdPhi).mul ht).add ((hp.pow 2).mul hdTheta)
  have hQ : ContinuousOn Q (Icc 0 b) :=
    (continuousOn_const.mul (hdPhi.pow 2)).sub (hric.mul (hp.pow 2))
  have hderiv : ∀ s ∈ uIcc 0 b, HasDerivAt F (D s) s := by
    intro s hs
    rw [uIcc_of_le hb.le] at hs
    have h := ((hphi s hs).pow 2).mul (htheta s hs)
    norm_num only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 by decide, pow_one, Pi.pow_apply] at h
    exact h
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hD.intervalIntegrable_of_Icc hb.le)
  have hcmp : ∀ s ∈ Icc 0 b, D s ≤ Q s := by
    intro s hs
    have hr := mul_le_mul_of_nonneg_left (hriccati s hs) (sq_nonneg (phi s))
    rw [neg_div, mul_sub, mul_neg] at hr
    have hsq : 0 ≤ (n * dPhi s - phi s * theta s)^2 / n := by positivity
    have hid : (n * dPhi s - phi s * theta s)^2 / n =
        n * (dPhi s)^2 - 2 * phi s * dPhi s * theta s + (phi s)^2 * ((theta s)^2 / n) := by
      field_simp [ne_of_gt hn]
      ring
    rw [hid] at hsq
    dsimp [D, Q]
    nlinarith only [hr, hsq]
  calc
    c ≤ -theta 0 := hc
    _ = F b - F 0 := by simp [F, h0, h1]
    _ = ∫ s in 0..b, D s := hFTC.symm
    _ ≤ ∫ s in 0..b, Q s := intervalIntegral.integral_mono_on hb.le
      (hD.intervalIntegrable_of_Icc hb.le) (hQ.intervalIntegrable_of_Icc hb.le) hcmp

private theorem linearTest (n b c : ℝ) (theta dTheta ric : ℝ → ℝ)
    (hn : 0 < n) (hb : 0 < b) (contact : Challenge.Contact n b c theta dTheta ric) :
    c ≤ n / b + ∫ s in 0..b, max 0 (-ric s) := by
  let phi : ℝ → ℝ := fun s => 1 - s / b
  have hp0 : phi 0 = 1 := by simp [phi]
  have hp1 : phi b = 0 := by simp [phi, hb.ne']
  have hpd : ∀ s ∈ Icc 0 b, HasDerivAt phi (-1 / b) s := by
    intro s _
    have h : HasDerivAt (fun x : ℝ => x / b) (1 / b) s := (hasDerivAt_id s).div_const b
    have h' : 0 - (1 : ℝ) / b = -1 / b := by rw [zero_sub, neg_div]
    have hraw : HasDerivAt phi (0 - (1 : ℝ) / b) s := (hasDerivAt_const s (1 : ℝ)).sub h
    rwa [h'] at hraw
  have hi := indexComparison n b c theta dTheta ric phi (fun _ => -1 / b)
    hn hb contact hp0 hp1 hpd continuousOn_const
  have hric := contact.2.2.2.1
  have hp : ContinuousOn phi (Icc 0 b) := fun s hs =>
    (hpd s hs).continuousAt.continuousWithinAt
  let M : ℝ → ℝ := fun s => max 0 (-ric s)
  let K : ℝ := n * (-1 / b)^2
  have hM : ContinuousOn M (Icc 0 b) := continuousOn_const.sup hric.neg
  have hL : ContinuousOn (fun s => K - ric s * (phi s)^2) (Icc 0 b) :=
    continuousOn_const.sub (hric.mul (hp.pow 2))
  have hU : ContinuousOn (fun s => K + M s) (Icc 0 b) := continuousOn_const.add hM
  have hcmp : ∀ s ∈ Icc 0 b, K - ric s * (phi s)^2 ≤ K + M s := by
    intro s hs
    have hlow : 0 ≤ phi s := sub_nonneg.mpr ((div_le_one hb).mpr hs.2)
    have hhigh : phi s ≤ 1 := sub_le_self _ (div_nonneg hs.1 hb.le)
    have hsq : (phi s)^2 ≤ 1 := by nlinarith only [hlow, hhigh, mul_nonneg hlow (sub_nonneg.mpr hhigh)]
    have hm : 0 ≤ M s := le_max_left _ _
    have h1 := mul_le_mul_of_nonneg_right (le_max_right 0 (-ric s)) (sq_nonneg (phi s))
    have h2 := mul_le_mul_of_nonneg_left hsq hm
    change -ric s * (phi s)^2 ≤ M s * (phi s)^2 at h1
    linarith only [h1, h2]
  have hconst : (∫ _ in (0 : ℝ)..b, K) = n / b := by
    rw [intervalIntegral.integral_const]
    simp only [sub_zero, smul_eq_mul, K]
    field_simp [hb.ne']
  calc
    c ≤ ∫ s in 0..b, (K - ric s * (phi s)^2) := hi
    _ ≤ ∫ s in 0..b, (K + M s) := intervalIntegral.integral_mono_on hb.le
      (hL.intervalIntegrable_of_Icc hb.le) (hU.intervalIntegrable_of_Icc hb.le) hcmp
    _ = n / b + ∫ s in 0..b, max 0 (-ric s) := by
      rw [intervalIntegral.integral_add intervalIntegrable_const (hM.intervalIntegrable_of_Icc hb.le), hconst]

theorem integralComparison : Challenge.IntegralComparison := by
  intro n a w N hn _ha _hw hN hf
  by_contra! hfalse
  let c := (N + a / w) / 2
  have hcN : N < c := by dsimp [c]; linarith
  have hc : 0 < c := lt_of_le_of_lt hN hcN
  have hca : c < a / w := by dsimp [c]; linarith
  have hd : 0 < c - N := sub_pos.mpr hcN
  let R := n / (c - N)
  have hR : 0 < R := div_pos hn hd
  obtain ⟨b, hb, theta, dTheta, ric, contact, hB⟩ := hf c hc hca R hR
  have hb' : 0 < b := hR.trans hb
  have hshort := linearTest n b c theta dTheta ric hn hb' contact
  have hlt : n / b < c - N := by
    apply (div_lt_iff₀ hb').2
    have hmul := (div_lt_iff₀ hd).1 hb
    simpa only [mul_comm] using hmul
  linarith only [hshort, hB, hlt]

theorem answer : Challenge.frozen := ⟨indexComparison, integralComparison⟩

end Solution
