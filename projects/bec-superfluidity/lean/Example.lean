import Main

/-! Nondegenerate examples: the hypotheses of the two frozen statements can hold together. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator BigOperators
open Matrix Challenge

namespace Bec.Example

open Gibbs Cooling TorusGeom TorusFlow SiteAlgebra

/-- The ring with three sites. -/
abbrev Ring := Torus 0 0

/-- Integer entries of the sum of all directed hops and number operators. -/
def hopZ (p q : Config Ring) : ℤ := ∑ x : Ring, ∑ y : Ring,
  if p x = true ∧ q y = true ∧ Function.update p x false = Function.update q y false then 1 else 0

/-- The projection-like matrix on the sector with two particles. -/
def pairZ (p q : Config Ring) : ℤ :=
  if (∑ x : Ring, if p x then (1 : ℤ) else 0) = 2 ∧ (∑ x : Ring, if q x then (1 : ℤ) else 0) = 2
    then 1 else 0

theorem pairZ_eigen : ∀ p q : Config Ring, ∑ r, hopZ p r * pairZ r q = 4 * pairZ p q := by
  decide +kernel

theorem pairZ_trace : ∑ p : Config Ring, pairZ p p = 3 := by decide +kernel

theorem all_adj : ∀ x y : Ring, x ≠ y → ∃ i, x = y + direction i ∨ y = x + direction i := by
  decide +kernel

theorem ring_card : Fintype.card Ring = 3 := by decide +kernel

def H : Challenge.Op Ring := hamiltonian (torusWeights 1) (fun _ => -1) (fun _ _ => 0) 0

theorem H_eq : H = -∑ x : Ring, ∑ y : Ring, hop x y := by
  unfold H hamiltonian
  have h : ∀ x y : Ring, (((torusWeights 1 x y : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((0 * 0 : ℝ) : ℂ))) • hop x y =
      (if x = y then (0 : ℂ) else 1) • hop x y := by
    intro x y
    by_cases hxy : x = y
    · subst y
      rw [weight_diag]
      simp
    · rw [weight_pos (all_adj x y hxy)]
      simp [hxy]
  simp only [h]
  have h' : ∀ x : Ring, ∑ y : Ring, hop x y =
      ∑ y : Ring, (if x = y then (0 : ℂ) else 1) • hop x y + hop x x := by
    intro x
    have : ∀ y : Ring, hop x y = (if x = y then (0 : ℂ) else 1) • hop x y +
        if x = y then hop x x else 0 := by
      intro y
      by_cases hxy : x = y
      · subst y
        simp
      · simp [hxy]
    conv_lhs => enter [2, y]; rw [this y]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  simp only [h', Finset.sum_add_distrib]
  simp [neg_add, add_comm]

theorem H_entry (p q : Config Ring) : H p q = ((-hopZ p q : ℤ) : ℂ) := by
  rw [H_eq, Matrix.neg_apply]
  simp only [Matrix.sum_apply, hop_apply]
  unfold hopZ
  push_cast
  rfl

theorem H_herm : H.IsHermitian := hamiltonian_isHermitian _ (weight_symm 1)

/-- Minus four is an eigenvalue: two particles in the uniform state. -/
theorem eigenvalue_exists : ∃ i, H_herm.eigenvalues i = -4 := by
  let R : Challenge.Op Ring := fun p q => (pairZ p q : ℂ)
  have hR : H * R = (-4 : ℂ) • R := by
    ext p q
    rw [Matrix.mul_apply, Matrix.smul_apply]
    simp only [H_entry, R, ← Int.cast_mul, ← Int.cast_sum, neg_mul, Finset.sum_neg_distrib,
      pairZ_eigen]
    push_cast
    simp
  have htr : trace (eig H_herm R) ≠ 0 := by
    rw [eig_trace]
    have : trace R = ((∑ p : Config Ring, pairZ p p : ℤ) : ℂ) := by
      push_cast
      rfl
    rw [this, pairZ_trace]
    norm_num
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero htr
  refine ⟨i, ?_⟩
  have h := congrArg (eig H_herm) hR
  rw [map_mul, map_smul, eig_self] at h
  have h' := congrFun (congrFun h i) i
  rw [Matrix.diagonal_mul, Matrix.smul_apply, smul_eq_mul] at h'
  have h'' := mul_right_cancel₀ hi h'
  exact_mod_cast h''

theorem exists_condensed : ∃ β : ℝ, 0 < β ∧ 1 / (((0 : ℕ) : ℝ) + 3) < condensate 0 0 1 1 β := by
  classical
  set E := H_herm.eigenvalues with hE
  obtain ⟨m, hm⟩ := eigenvalue_exists
  set C := ∑ i, |E i + 3| with hC
  have hC₀ : 0 ≤ C := Finset.sum_nonneg fun i _ => abs_nonneg _
  refine ⟨C + 1, by linarith, ?_⟩
  set β := C + 1 with hβ
  have hβpos : 0 < β := by linarith
  have hZ := trace_exp_eq (fun _ : Ring => -1) hβpos.le (weight_nonneg (d := 0) (L := 0) one_pos)
  have hsum : (∑ x : Ring, ∑ y : Ring, corr (torusWeights 1) (fun _ => -1) β x y) *
      Z (torusWeights 1) (fun _ : Ring => -1) β = ∑ i, Real.exp (-β * E i) * -E i := by
    have h₁ : (((∑ x : Ring, ∑ y : Ring, corr (torusWeights 1) (fun _ => -1) β x y) *
        Z (torusWeights 1) (fun _ : Ring => -1) β : ℝ) : ℂ) =
        trace (NormedSpace.exp ((-β : ℂ) • H) * -H) := by
      rw [H_eq, neg_neg, ← H_eq, Finset.mul_sum, trace_sum]
      simp only [Finset.mul_sum, trace_sum, Finset.sum_mul]
      push_cast
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      have := F_eq_corr (fun _ : Ring => -1) hβpos.le (weight_nonneg (d := 0) (L := 0) one_pos) x y
      push_cast at this
      exact this.symm
    have h₂ := congrArg Complex.re h₁
    rw [Complex.ofReal_re, trace_spectral H_herm] at h₂
    rw [h₂]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_neg, eig_self, Matrix.neg_apply, Matrix.diagonal_apply_eq, Complex.neg_re,
      Complex.ofReal_re]
  have hZs : Z (torusWeights 1) (fun _ : Ring => -1) β = ∑ i, Real.exp (-β * E i) :=
    Z_spectral _ (weight_symm 1) β
  have hterm (i) : (if i = m then Real.exp (4 * β) else 0) - |E i + 3| * Real.exp (3 * β) ≤
      Real.exp (-β * E i) * (-E i - 3) := by
    by_cases hi : i = m
    · subst hi
      have h₄ : E i = -4 := hm
      rw [if_pos rfl, h₄]
      have : Real.exp (-β * -4) = Real.exp (4 * β) := by congr 1; ring
      rw [this]
      norm_num
      positivity
    · rw [if_neg hi, zero_sub]
      rcases le_total (E i) (-3) with h | h
      · have h₁ : 0 ≤ Real.exp (-β * E i) * (-E i - 3) :=
          mul_nonneg (Real.exp_pos _).le (by linarith)
        have h₂ : 0 ≤ |E i + 3| * Real.exp (3 * β) := by positivity
        linarith
      · have h₁ : Real.exp (-β * E i) ≤ Real.exp (3 * β) :=
          Real.exp_le_exp.mpr (by nlinarith)
        rw [abs_of_nonneg (by linarith)]
        nlinarith
  have hlower : 0 < ∑ i, Real.exp (-β * E i) * (-E i - 3) := by
    refine lt_of_lt_of_le ?_ (Finset.sum_le_sum fun i _ => hterm i)
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ m, if_pos (Finset.mem_univ m),
      ← Finset.sum_mul, ← hC]
    have h₁ : Real.exp (4 * β) = Real.exp β * Real.exp (3 * β) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have h₂ := Real.add_one_le_exp β
    rw [h₁, ← sub_mul]
    exact mul_pos (by linarith) (Real.exp_pos _)
  have h₃ : 3 < ∑ x : Ring, ∑ y : Ring, corr (torusWeights 1) (fun _ => -1) β x y := by
    have : 3 * Z (torusWeights 1) (fun _ : Ring => -1) β <
        (∑ x : Ring, ∑ y : Ring, corr (torusWeights 1) (fun _ => -1) β x y) *
          Z (torusWeights 1) (fun _ : Ring => -1) β := by
      rw [hsum, hZs, Finset.mul_sum, ← sub_pos, ← Finset.sum_sub_distrib]
      refine lt_of_lt_of_eq hlower (Finset.sum_congr rfl fun i _ => by ring)
    exact lt_of_mul_lt_mul_right this hZ.2.le
  unfold condensate
  rw [ring_card, lt_div_iff₀ (by norm_num)]
  norm_num
  exact h₃

/-- The uniform profile on the ring. -/
theorem profile_pos : 0 < normSq (profile (0 : Ring) 0) := by
  have h : ∀ x, profile (0 : Ring) 0 x = 1 := by
    intro x
    simp [profile]
  unfold normSq
  simp only [h]
  norm_num

/-- All hypotheses of the hard-core theorem hold together on a ring with three sites. -/
theorem hardCore_example : ∃ β : ℝ, 0 < β ∧ (0 : Ring) 0 = 0 ∧
    0 < normSq (profile (0 : Ring) 0) ∧ 1 / (((0 : ℕ) : ℝ) + 3) < condensate 0 0 1 1 β ∧
    bound 0 (condensate 0 0 1 1 β) ≤ stiffness 1 1 β (profile (0 : Ring) 0) := by
  obtain ⟨β, hβ, hn⟩ := exists_condensed
  exact ⟨β, hβ, rfl, profile_pos, hn, (Bec.hardCoreFinite 0 0 1 1 one_pos 0 0 rfl profile_pos).1 β hβ hn⟩

/-- The flow inequality has a nonzero right side for the uniform flow on every torus. -/
theorem folding_example (d L : ℕ) (t : ℝ) (ht : 0 < t) :
    IsAntisymm (torusPhase fun _ : Torus d L => 1) ∧
    (∀ u, IsAntisymm (flow t (fun _ : Torus d L => 1) u)) ∧
    (∀ u x, ∑ y, flow t (fun _ : Torus d L => 1) u x y = 0) ∧
    0 < ∑ u, ∑ x, ∑ y, torusPhase (fun _ : Torus d L => 1) x y *
      flow t (fun _ : Torus d L => 1) u x y := by
  refine ⟨phase_antisymm _, flow_antisymm t _, flow_div t _ fun _ => rfl, ?_⟩
  rw [flow_pairing]
  have : 0 < normSq fun _ : Torus d L => (1 : ℝ) := by
    unfold normSq
    exact Finset.sum_pos (fun _ _ => by norm_num) Finset.univ_nonempty
  positivity

end Bec.Example

#print axioms Bec.Example.hardCore_example
#print axioms Bec.Example.folding_example
