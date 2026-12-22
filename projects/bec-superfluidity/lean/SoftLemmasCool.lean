import SoftLemmas

/-! The product inequality of Lemma 4.2 at zero temperature. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder Topology
open Matrix ChallengeSoft Filter

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}
variable {w : X → X → ℝ} {U v : X → ℝ}

/-- The expectation of each exponentially bounded word converges on cooling. -/
theorem xp_cool (h : Sys w U 1) {S : Op1 X} (hS : EntB S) :
    ∃ l, Tendsto (fun b => xp hard w U v b S) atTop (𝓝 l) := by
  obtain ⟨E₀, g, hg, hex, hE⟩ := ground h v hard
  obtain ⟨l, hl⟩ := Qs_tendsto (hard := hard) (v := v) h hg hE (T := fun N => block (word hard S) N)
    hS.mild.block
  obtain ⟨D, hD⟩ := Qs_tendsto (hard := hard) (v := v) h hg hE (T := fun _ => 1) one_EB
  have hD₁ : 1 ≤ D := ge_of_tendsto hD (by
    filter_upwards [eventually_gt_atTop 0] with b hb
    exact Ds_ge h hex hb)
  refine ⟨l / D, (hl.div hD (by linarith)).congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with b hb
  have h₁ := (Complex.hasSum_re (ev_hasSum (hard := hard) (v := v) (h.at hb) hS)).tsum_eq
  have h₂ : ∑' N, (trace (eK w U v b hard N * block (word hard S) N)).re =
      Real.exp (-b * E₀) * ∑' N, Qs hard h v E₀ (fun N => block (word hard S) N) b N := by
    rw [← tsum_mul_left]
    exact tsum_congr fun N => Qs_eq h E₀ (fun N => block (word hard S) N) b N
  have hD₀ : 0 < Ds h v hard E₀ b := lt_of_lt_of_le one_pos (Ds_ge h hex hb)
  have h₃ : (ev hard w U v b S).re =
      Real.exp (-b * E₀) * ∑' N, Qs hard h v E₀ (fun N => block (word hard S) N) b N :=
    h₁.symm.trans h₂
  rw [xp, h₃, Zp_Ds h E₀ hb, mul_div_mul_left _ _ (Real.exp_pos _).ne']
  rfl

/-- Lemma 4.2 for the cooled state. Each expectation has a limit, and the limits satisfy both forms. -/
theorem product_cooled (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (hU : ∀ x, 0 < U x)
    (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (hd : ∀ x, w x x = 0)
    (x y u : X) (hy : y ≠ u) :
    ∃ (G : X → X → ℝ) (n : ℝ), (∀ x y, Tendsto (fun β => corr hard w U v β x y) atTop (𝓝 (G x y))) ∧
      Tendsto (fun β => ChallengeLemmas.corrNumber hard w U v β x y u) atTop (𝓝 n) ∧
      G x u * G u y ≤ n + G u u * G x y ∧ (hard u = true → G x u * G u y ≤ G x y) := by
  have h : Sys w U 1 := ⟨one_pos, hU, hw, hs, hd⟩
  choose G hG using fun x y => corr_cool (hard := hard) (v := v) h x y
  obtain ⟨n, hn⟩ := xp_cool (hard := hard) (v := v) h ((EntB.rl (hard := hard) x y).hop (hard := hard) u u)
  have hn' : Tendsto (fun β => ChallengeLemmas.corrNumber hard w U v β x y u) atTop (𝓝 n) := by
    refine hn.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact (corrNumber_eq (h.at hβ) x y u).symm
  refine ⟨G, n, hG, hn', ?_, fun hu => ?_⟩
  · refine le_of_tendsto_of_tendsto ((hG x u).mul (hG u y)) (hn'.add ((hG u u).mul (hG x y))) ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    rw [corrNumber_eq (h.at hβ)]
    exact corr_product (h.at hβ) hy
  · refine le_of_tendsto_of_tendsto ((hG x u).mul (hG u y)) (hG x y) ?_
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact corr_product_hard (h.at hβ) hy hu

end Bec.Soft

#print axioms Bec.Soft.product_cooled
