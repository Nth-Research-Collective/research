import NoiseWindows.System
import NoiseWindows.Arith

/-! # The generator on functions of one coordinate -/

noncomputable section

namespace NoiseWindows

open Complex St

variable {J : Type*} [Fintype J] [DecidableEq J]

omit [DecidableEq J] in
lemma pr_eq (i : Idx J) : (fun S : St J => pr i S) = fun S => S i := rfl

omit [DecidableEq J] in
lemma contDiff_coord (i : Idx J) : ContDiff ℝ 2 (fun S : St J => S i) := (pr i).contDiff

lemma pd_coord (i k : Idx J) (S : St J) : pd k (fun S : St J => S i) S = if i = k then 1 else 0 := by
  have : fderiv ℝ (fun S : St J => S i) S = pr i := (pr i).fderiv
  rw [pd, this, pr_apply, e_apply]

omit [DecidableEq J] in
lemma norm_pr_le (i : Idx J) : ‖pr i‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun S => ?_
  rw [one_mul]; exact PiLp.norm_apply_le S i

lemma gen_coord (b : St J → St J) (s : ℝ) (i : Idx J) (S : St J) :
    gen b s (fun S => S i) S = b S i := gen_clm b s (pr i) S

/-- `L (Z²) = 2 Z b_Z + s`. -/
lemma gen_sq (b : St J → St J) (s : ℝ) (i : Idx J) (S : St J) :
    gen b s (fun S => S i ^ 2) S = 2 * S i * b S i + s := by
  have h := gen_mul (b := b) (s := s) (contDiff_coord i) (contDiff_coord i) S
  simp only [pd_coord, gen_coord] at h
  simp only [pow_two]
  rw [h]; simp; ring

lemma inner_real (a b : ℝ) : inner ℝ a b = b * a := by simp [inner]

end NoiseWindows
