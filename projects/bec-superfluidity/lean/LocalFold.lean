import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-! One hard-core rung. Columns of `basis` are the folded vectors in the occupation basis. -/

noncomputable section

open scoped Matrix Kronecker

namespace Bec.LocalFold

abbrev Rung := Matrix (Fin 4) (Fin 4) ℂ

def q : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

@[simp] theorem star_q : star q = q := Complex.conj_ofReal _
@[simp] theorem starRingEnd_q : starRingEnd ℂ q = q := star_q

theorem q_sq : q ^ 2 = 1 / 2 := by
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h' : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by nlinarith
  unfold q
  have hc := congrArg (fun x : ℝ => (x : ℂ)) h'
  push_cast at hc ⊢
  exact hc

private theorem iq_sq : (Complex.I * q) * (Complex.I * q) = -(1 / 2) := by
  calc
    _ = Complex.I ^ 2 * q ^ 2 := by ring
    _ = _ := by norm_num [Complex.I_sq, q_sq]

/-- Occupation order: `00, 10, 01, 11`. -/
def b₁ : Rung := !![0, 1, 0, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]
def b₂ : Rung := !![0, 0, 1, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]

/-- Folded order: `0, c, s, p`. -/
def basis : Rung :=
  !![1, 0, 0, 0; 0, q, Complex.I * q, 0; 0, q, -(Complex.I * q), 0; 0, 0, 0, 1]

def cLadder : Rung := !![0, 1, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0]
def sLadder : Rung := !![0, 0, 1, 0; 0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0]

def cOcc : Rung := q • (b₁ + b₂)
def sOcc : Rung := (-Complex.I * q) • (b₁ - b₂)

theorem basis_left : basisᴴ * basis = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Complex.I_sq] <;>
    ring_nf <;> norm_num [q_sq, Complex.I_sq]

theorem basis_right : basis * basisᴴ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ,
      Matrix.one_apply, Complex.I_sq] <;>
    ring_nf <;> norm_num [q_sq, Complex.I_sq]

theorem c_intertwine : cOcc * basis = basis * cLadder := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [cOcc, basis, b₁, b₂, cLadder, Matrix.mul_apply, Matrix.add_apply,
      Matrix.smul_apply, Fin.sum_univ_succ]; ring_nf; norm_num [q_sq]

theorem s_intertwine : sOcc * basis = basis * sLadder := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [sOcc, basis, b₁, b₂, sLadder, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, Fin.sum_univ_succ, Complex.I_sq];
    ring_nf; norm_num [q_sq, Complex.I_sq]

theorem fold_c : basisᴴ * cOcc * basis = cLadder := by
  rw [mul_assoc, c_intertwine, ← mul_assoc, basis_left, one_mul]

theorem fold_s : basisᴴ * sOcc * basis = sLadder := by
  rw [mul_assoc, s_intertwine, ← mul_assoc, basis_left, one_mul]

theorem fold_number :
    basisᴴ * (b₁ᴴ * b₁ + b₂ᴴ * b₂) * basis = Matrix.diagonal ![0, 1, 1, 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, b₁, b₂, Matrix.diagonal, Matrix.mul_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, Complex.I_sq, iq_sq];
    ring_nf; norm_num [q_sq, Complex.I_sq]

theorem fold_exchange :
    basisᴴ * (b₁ᴴ * b₂ + b₂ᴴ * b₁) * basis = Matrix.diagonal ![0, 1, -1, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [basis, b₁, b₂, Matrix.diagonal, Matrix.mul_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_succ, Complex.I_sq, iq_sq];
    ring_nf; norm_num [q_sq, Complex.I_sq]

private theorem fold_adj (O C : Rung) (h : basisᴴ * O * basis = C) :
    basisᴴ * Oᴴ * basis = Cᴴ := by
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc] using
    congrArg Matrix.conjTranspose h

private theorem fold_channel (O C : Rung) (h : basisᴴ * O * basis = C) :
    (basis ⊗ₖ basis)ᴴ * (Oᴴ ⊗ₖ O) * (basis ⊗ₖ basis) = Cᴴ ⊗ₖ C := by
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    ← Matrix.mul_kronecker_mul, h, fold_adj O C h]

private theorem hop_sum_split :
    b₁ᴴ ⊗ₖ b₁ + b₂ᴴ ⊗ₖ b₂ = cOccᴴ ⊗ₖ cOcc + sOccᴴ ⊗ₖ sOcc := by
  ext i j
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, cOcc, sOcc];
    ring_nf; norm_num [q_sq, Complex.I_sq]; ring

private theorem hop_cross_split :
    b₁ᴴ ⊗ₖ b₂ + b₂ᴴ ⊗ₖ b₁ = cOccᴴ ⊗ₖ cOcc - sOccᴴ ⊗ₖ sOcc := by
  ext i j
  simp [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, cOcc, sOcc];
    ring_nf; norm_num [q_sq, Complex.I_sq]; ring

theorem fold_hop_sum :
    (basis ⊗ₖ basis)ᴴ * (b₁ᴴ ⊗ₖ b₁ + b₂ᴴ ⊗ₖ b₂) * (basis ⊗ₖ basis) =
      cLadderᴴ ⊗ₖ cLadder + sLadderᴴ ⊗ₖ sLadder := by
  rw [hop_sum_split, mul_add, add_mul, fold_channel cOcc cLadder fold_c,
    fold_channel sOcc sLadder fold_s]

theorem fold_hop_cross :
    (basis ⊗ₖ basis)ᴴ * (b₁ᴴ ⊗ₖ b₂ + b₂ᴴ ⊗ₖ b₁) * (basis ⊗ₖ basis) =
      cLadderᴴ ⊗ₖ cLadder - sLadderᴴ ⊗ₖ sLadder := by
  rw [hop_cross_split, mul_sub, sub_mul, fold_channel cOcc cLadder fold_c,
    fold_channel sOcc sLadder fold_s]

theorem ladder_entries (i j : Fin 4) :
    (cLadder i j = 0 ∨ cLadder i j = 1) ∧
    (sLadder i j = 0 ∨ sLadder i j = 1) ∧ cLadder i j * sLadder i j = 0 := by
  fin_cases i <;> fin_cases j <;> norm_num [cLadder, sLadder]

/-- The two channels cannot occupy the same directed transition. -/
theorem hop_channels_disjoint (i j : Fin 4 × Fin 4) :
    (cLadderᴴ ⊗ₖ cLadder) i j * (sLadderᴴ ⊗ₖ sLadder) i j = 0 := by
  rcases i with ⟨x, y⟩
  rcases j with ⟨u, v⟩
  change (star (cLadder u x) * cLadder y v) *
    (star (sLadder u x) * sLadder y v) = 0
  rcases mul_eq_zero.mp (ladder_entries y v).2.2 with hc | hs
  · simp [hc]
  · simp [hs]

/-- Move a symmetric particle from the second rung to the first. -/
example : (cLadderᴴ ⊗ₖ cLadder - sLadderᴴ ⊗ₖ sLadder) (1, 0) (0, 1) = 1 := by
  norm_num [cLadder, sLadder, Matrix.sub_apply, Matrix.conjTranspose_apply]

/-- The same crossed hop for an antisymmetric particle has the opposite sign. -/
example : (cLadderᴴ ⊗ₖ cLadder - sLadderᴴ ⊗ₖ sLadder) (2, 0) (0, 2) = -1 := by
  change star (0 : ℂ) * 0 - star (1 : ℂ) * 1 = -1
  simp

#print axioms fold_c
#print axioms fold_s
#print axioms fold_number
#print axioms fold_exchange
#print axioms fold_hop_sum
#print axioms fold_hop_cross
#print axioms hop_channels_disjoint

end Bec.LocalFold
