import C01.Riesz2
import C01.Signs
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.UnitInterval
set_option linter.all false

/-! # Upper estimates for disjoint elements of a lattice that is complemented in `C[0,1]` -/

open Set Finset
open scoped unitInterval

noncomputable section

namespace C01

variable {X : Type*} [NormedAddCommGroup X] [Lattice X] [HasSolidNorm X] [IsOrderedAddMonoid X]
  [NormedSpace ℝ X] [IsOrderedModule ℝ X] {ι : Type*} [DecidableEq ι]

/-- Cut a function at the levels `-1` and `1`. -/
def cutOne (f : C(I, ℝ)) : C(I, ℝ) := ⟨fun t => max (-1) (min 1 (f t)), by fun_prop⟩

lemma norm_cutOne_le (f : C(I, ℝ)) : ‖cutOne f‖ ≤ 1 := (ContinuousMap.norm_le _ zero_le_one).2 fun t => by
  rw [Real.norm_eq_abs, abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma sub_cutOne_sq (a : ℝ) : (a - max (-1) (min 1 a)) ^ 2 ≤ a ^ 4 / 16 := by
  have h : ∀ b : ℝ, 0 ≤ b → b ≤ a ^ 2 / 4 → b ^ 2 ≤ a ^ 4 / 16 := fun b hb h => by
    have := pow_le_pow_left₀ hb h 2; calc b ^ 2 ≤ (a ^ 2 / 4) ^ 2 := this
      _ = _ := by ring
  rcases le_total a (-1) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left h1, ← neg_sq]
    exact h _ (by linarith) (by nlinarith [sq_nonneg (a + 2)])
  rcases le_total 1 a with h2 | h2
  · rw [min_eq_left h2, max_eq_right (by norm_num)]
    exact h _ (by linarith) (by nlinarith [sq_nonneg (a - 2)])
  · rw [min_eq_right h2, max_eq_right h1, sub_self]
    have : 0 ≤ a ^ 4 / 16 := by positivity
    simpa using this

/-- Grothendieck's inequality in the form that is needed here: the images of functions with `∑ g_i² ≤ 1`
have a common bound with norm at most `2 ‖S‖`, up to a small error. -/
theorem dominated (S : C(I, ℝ) →L[ℝ] X) (s : Finset ι) (k : ℕ) : ∀ g : ι → C(I, ℝ), (∀ t, ∑ i ∈ s, g i t ^ 2 ≤ 1) →
    ∃ w : X, 0 ≤ w ∧ (∀ i ∈ s, |S (g i)| ≤ w) ∧ ‖w‖ ≤ 2 * ‖S‖ + (1 / 2) ^ k * (s.card * ‖S‖) := by
  induction k with
  | zero =>
    intro g hg
    refine ⟨∑ i ∈ s, |S (g i)|, sum_nonneg fun i _ => abs_nonneg _, fun i hi =>
      single_le_sum (f := fun i => |S (g i)|) (fun j _ => abs_nonneg _) hi, ?_⟩
    have h1 : ∀ i ∈ s, ‖|S (g i)|‖ ≤ ‖S‖ := fun i hi => by
      rw [norm_abs_eq_norm]
      refine S.le_of_opNorm_le_of_le le_rfl ((ContinuousMap.norm_le _ zero_le_one).2 fun t => ?_) |>.trans (le_of_eq (mul_one _))
      have h2 := (single_le_sum (f := fun i => g i t ^ 2) (fun j _ => sq_nonneg _) hi).trans (hg t)
      rw [Real.norm_eq_abs]; exact abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h2)
    refine (norm_sum_le_of_le _ h1).trans ?_
    rw [sum_const, nsmul_eq_mul, pow_zero, one_mul]
    linarith [norm_nonneg S]
  | succ k ih =>
    intro g hg
    let N : ℝ := 2 ^ s.card
    have hN : 0 < N := by positivity
    let G : Finset ι → C(I, ℝ) := fun A => ∑ i ∈ s, sg A i • g i
    have hG : ∀ A t, G A t = ssum s (fun i => g i t) A := fun A t => by
      simp only [G, ContinuousMap.coe_sum, Finset.sum_apply, ssum, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
    let r : ι → C(I, ℝ) := fun i => N⁻¹ • ∑ A ∈ s.powerset, sg A i • (G A - cutOne (G A))
    have hr : ∀ t, ∑ i ∈ s, r i t ^ 2 ≤ 1 / 4 := fun t => by
      have h1 : ∀ i, r i t = (2 ^ s.card)⁻¹ * ∑ A ∈ s.powerset, sg A i * (G A t - cutOne (G A) t) := fun i => by
        simp only [r, N, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul,
          ContinuousMap.coe_sub, Pi.sub_apply]
      simp only [h1]
      refine (bessel s fun A => G A t - cutOne (G A) t).trans ?_
      have h2 : ∑ A ∈ s.powerset, (G A t - cutOne (G A) t) ^ 2 ≤ ∑ A ∈ s.powerset, ssum s (fun i => g i t) A ^ 4 / 16 :=
        sum_le_sum fun A _ => by rw [← hG]; exact sub_cutOne_sq (G A t)
      rw [← sum_div] at h2
      have h3 := fourth_moment s fun i => g i t
      have h4 : (∑ i ∈ s, g i t ^ 2) ^ 2 ≤ 1 := pow_le_one₀ (sum_nonneg fun _ _ => sq_nonneg _) (hg t)
      have h5 : ∑ A ∈ s.powerset, (G A t - cutOne (G A) t) ^ 2 ≤ N * (1 / 4) := by
        have := mul_le_mul_of_nonneg_left h4 (show 0 ≤ 3 * N by positivity)
        have h6 : 3 * N * (∑ i ∈ s, g i t ^ 2) ^ 2 = 3 * 2 ^ s.card * (∑ i ∈ s, g i t ^ 2) ^ 2 := rfl
        linarith
      calc (2 ^ s.card)⁻¹ * ∑ A ∈ s.powerset, (G A t - cutOne (G A) t) ^ 2 ≤ N⁻¹ * (N * (1 / 4)) :=
            mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = 1 / 4 := by field_simp
    have hgr : ∀ i ∈ s, g i = N⁻¹ • ∑ A ∈ s.powerset, sg A i • cutOne (G A) + r i := fun i hi => by
      ext t
      have h1 := sum_sg_ssum s (fun i => g i t) hi
      simp only [r, ContinuousMap.coe_add, Pi.add_apply, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
        Pi.smul_apply, smul_eq_mul, ContinuousMap.coe_sub, Pi.sub_apply, hG, mul_sub, sum_sub_distrib]
      rw [h1]
      change _ = N⁻¹ * _ + (N⁻¹ * (N * g i t) - N⁻¹ * _)
      rw [inv_mul_cancel_left₀ hN.ne']; ring
    obtain ⟨w, hw0, hw, hwn⟩ := ih (fun i => (2 : ℝ) • r i) fun t => by
      have h1 : ∑ i ∈ s, ((2 : ℝ) • r i) t ^ 2 = 4 * ∑ i ∈ s, r i t ^ 2 := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [ContinuousMap.smul_apply, smul_eq_mul]; ring
      rw [h1]; linarith [hr t]
    have hU0 : 0 ≤ N⁻¹ • ∑ A ∈ s.powerset, |S (cutOne (G A))| := smul_nonneg (by positivity) (sum_nonneg fun _ _ => abs_nonneg _)
    refine ⟨N⁻¹ • ∑ A ∈ s.powerset, |S (cutOne (G A))| + (1 / 2 : ℝ) • w, add_nonneg hU0 (smul_nonneg (by norm_num) hw0),
      fun i hi => ?_, ?_⟩
    · have h1 : S (g i) = N⁻¹ • ∑ A ∈ s.powerset, sg A i • S (cutOne (G A)) + (1 / 2 : ℝ) • S ((2 : ℝ) • r i) := by
        have h2 : S (r i) = (1 / 2 : ℝ) • S ((2 : ℝ) • r i) := by
          rw [S.map_smul (2 : ℝ) (r i), smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]
        rw [← h2]
        conv_lhs => rw [hgr i hi]
        rw [map_add, map_smul, map_sum]
        simp only [map_smul]
      rw [h1]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (abs_smul_le _ _).trans ?_
        rw [abs_of_pos (by positivity)]
        refine smul_le_smul_of_nonneg_left ((abs_sum_le' _ _).trans (sum_le_sum fun A _ => ?_)) (by positivity)
        exact (abs_smul_le _ _).trans (by rw [abs_sg, one_smul])
      · refine (abs_smul_le _ _).trans ?_
        rw [abs_of_pos (by norm_num)]
        exact smul_le_smul_of_nonneg_left (hw i hi) (by norm_num)
    · have h1 : ‖∑ A ∈ s.powerset, |S (cutOne (G A))|‖ ≤ N * ‖S‖ := by
        refine (norm_sum_le_of_le (f := fun A => |S (cutOne (G A))|) (n := fun _ => ‖S‖) _ fun A _ => ?_).trans ?_
        · rw [norm_abs_eq_norm]
          exact (S.le_of_opNorm_le_of_le le_rfl (norm_cutOne_le _)).trans (le_of_eq (mul_one _))
        · rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; exact le_rfl
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by norm_num)]
      have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ N⁻¹ by positivity)
      rw [inv_mul_cancel_left₀ hN.ne'] at h2
      rw [pow_succ]; linarith

/-! ### Disjoint elements -/

section Disjoint

variable (S : C(I, ℝ) →L[ℝ] X) (T : X →L[ℝ] C(I, ℝ)) (hST : ∀ x, S (T x) = x) (s : Finset ι)
include hST

lemma disjoint_step {x : ι → X} (hx : ∀ i ∈ s, 0 ≤ x i) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ⊓ x j = 0) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ a : ι → ℝ, ∑ i ∈ s, a i ^ 2 ≤ 1 → ‖∑ i ∈ s, a i • x i‖ ≤ B) :
    ‖∑ i ∈ s, x i‖ ≤ (2 * ‖S‖ + 1) * (‖T‖ * B + 1) := by
  let β : ℝ := ‖T‖ * B + 1
  have hβ : 0 < β := by positivity
  have h1 : ∀ t, ∑ i ∈ s, (T (x i) t) ^ 2 ≤ β ^ 2 := fun t => by
    set q := ∑ i ∈ s, (T (x i) t) ^ 2 with hq
    have hq0 : 0 ≤ q := sum_nonneg fun _ _ => sq_nonneg _
    rcases hq0.eq_or_lt with h | h
    · rw [← h]; positivity
    have hs : 0 < √q := Real.sqrt_pos.2 h
    have h2 := hB (fun i => T (x i) t / √q) (by
      simp only [div_pow, Real.sq_sqrt hq0]; rw [← sum_div, ← hq, div_self h.ne'])
    have h3 : T (∑ i ∈ s, (T (x i) t / √q) • x i) t = √q := by
      rw [map_sum]
      simp only [map_smul, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [show ∑ i ∈ s, T (x i) t / √q * T (x i) t = (∑ i ∈ s, T (x i) t ^ 2) / √q by
        rw [sum_div]; exact sum_congr rfl fun i _ => by ring, ← hq, Real.div_sqrt]
    have h4 := ((T (∑ i ∈ s, (T (x i) t / √q) • x i)).norm_coe_le_norm t).trans (T.le_of_opNorm_le_of_le le_rfl h2)
    rw [h3, Real.norm_of_nonneg hs.le] at h4
    rw [← Real.sq_sqrt hq0]
    exact pow_le_pow_left₀ hs.le (by simp only [β]; linarith) 2
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < 1 / (s.card * ‖S‖ + 1) by positivity) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨w, hw0, hw, hwn⟩ := dominated S s k (fun i => β⁻¹ • T (x i)) fun t => by
    simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_pow]
    rw [← mul_sum, inv_pow, inv_mul_le_iff₀ (by positivity), mul_one]; exact h1 t
  have h2 : ∑ i ∈ s, x i ≤ β • w := sum_le_of_disjoint (smul_nonneg hβ.le hw0) s hx hd fun i hi => by
    have h3 := smul_le_smul_of_nonneg_left (hw i hi) hβ.le
    rw [map_smul, hST] at h3
    have h4 : β⁻¹ • x i ≤ |β⁻¹ • x i| := le_abs_self _
    have h5 := (smul_le_smul_of_nonneg_left h4 hβ.le).trans h3
    rwa [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul] at h5
  refine (norm_mono (sum_nonneg hx) h2).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hβ.le, mul_comm]
  refine mul_le_mul_of_nonneg_right (hwn.trans ?_) hβ.le
  rw [lt_div_iff₀ (by positivity)] at hk
  have : (0 : ℝ) < (1 / 2) ^ k := by positivity
  nlinarith

/-- The constant of the upper estimate. -/
def upC : ℝ := (2 * ‖S‖ + 1) * (‖T‖ * ((2 * ‖S‖ + 1) * (‖T‖ * 1 + 1)) + 1)

omit hST in
lemma upC_pos : 0 < upC S T := by unfold upC; positivity

/-- Disjoint elements of the unit ball have a bounded sum. -/
theorem norm_sum_disjoint_le {x : ι → X} (hx : ∀ i ∈ s, 0 ≤ x i) (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → x i ⊓ x j = 0)
    (h1 : ∀ i ∈ s, ‖x i‖ ≤ 1) : ‖∑ i ∈ s, x i‖ ≤ upC S T := by
  refine disjoint_step S T hST s hx hd (by positivity) fun a ha => ?_
  have h2 : ‖∑ i ∈ s, a i • x i‖ ≤ ‖∑ i ∈ s, |a i| • x i‖ := by
    refine norm_le_norm_of_abs_le_abs ?_
    rw [abs_of_nonneg (sum_nonneg fun i hi => smul_nonneg (abs_nonneg _) (hx i hi))]
    exact (abs_sum_le' _ _).trans (sum_le_sum fun i hi => (abs_smul_le _ _).trans (by rw [abs_of_nonneg (hx i hi)]))
  refine h2.trans (disjoint_step S T hST s (fun i hi => smul_nonneg (abs_nonneg _) (hx i hi)) (fun i hi j hj hij => ?_)
    zero_le_one fun b hb => ?_)
  · have h3 : ∀ i ∈ s, |a i| • x i ≤ x i := fun i hi => by
      have h4 : a i ^ 2 ≤ 1 := (single_le_sum (f := fun i => a i ^ 2) (fun j _ => sq_nonneg _) hi).trans ha
      have h5 : |a i| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by rw [← sq]; exact h4)
      have := smul_le_smul_of_nonneg_right h5 (hx i hi)
      rwa [one_smul] at this
    exact le_antisymm ((inf_le_inf (h3 i hi) (h3 j hj)).trans (hd i hi j hj hij).le)
      (le_inf (smul_nonneg (abs_nonneg _) (hx i hi)) (smul_nonneg (abs_nonneg _) (hx j hj)))
  · refine (norm_sum_le _ _).trans ?_
    have h3 : ∀ i ∈ s, ‖b i • |a i| • x i‖ ≤ (a i ^ 2 + b i ^ 2) / 2 := fun i hi => by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs]
      have h4 := mul_le_mul_of_nonneg_left (h1 i hi) (mul_nonneg (abs_nonneg (b i)) (abs_nonneg (a i)))
      nlinarith [sq_nonneg (|a i| - |b i|), sq_abs (a i), sq_abs (b i)]
    refine (sum_le_sum h3).trans ?_
    rw [← sum_div, sum_add_distrib]; linarith

end Disjoint

end C01
