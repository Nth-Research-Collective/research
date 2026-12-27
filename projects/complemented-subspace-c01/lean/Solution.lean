import C01.Main2
import C01.Cor10

/-!
# Proofs of the statements in `Challenge.lean`

Each theorem has exactly the type that `Challenge.lean` defines. The proofs are in the folder `C01`.
-/

namespace C01.Solution

universe u

theorem theorem1_real : Theorem1.{u} ℝ := C01.theorem1 ℝ
theorem theorem1_complex : Theorem1.{u} ℂ := C01.theorem1 ℂ

theorem theorem2_real : Theorem2 ℝ := C01.theorem2 ℝ
theorem theorem2_complex : Theorem2 ℂ := C01.theorem2 ℂ

theorem proposition3_real : Proposition3.{u} ℝ := C01.proposition3 ℝ
theorem proposition3_complex : Proposition3.{u} ℂ := C01.proposition3 ℂ

theorem lemma4_real : Lemma4.{u} ℝ := C01.lemma4 ℝ
theorem lemma4_complex : Lemma4.{u} ℂ := C01.lemma4 ℂ

theorem lemma5 : Lemma5 := C01.lemma5

theorem lemma6_real : Lemma6 ℝ := C01.lemma6
theorem lemma6_complex : Lemma6 ℂ := C01.lemma6

theorem lemma7_real : Lemma7 ℝ := C01.lemma7
theorem lemma7_complex : Lemma7 ℂ := C01.lemma7

theorem coordinateNorm : CoordinateNorm := C01.coordinateNorm

theorem proposition8_real : Proposition8 ℝ := C01.proposition8
theorem proposition8_complex : Proposition8 ℂ := C01.proposition8

theorem lemma9_real : Lemma9.{u} ℝ := C01.lemma9
theorem lemma9_complex : Lemma9.{u} ℂ := C01.lemma9

theorem corollary10 : Corollary10.{u} := C01.corollary10

theorem proposition11_real : Proposition11 ℝ := C01.proposition11 ℝ
theorem proposition11_complex : Proposition11 ℂ := C01.proposition11 ℂ

theorem lemma12_real : Lemma12 ℝ := C01.lemma12 ℝ
theorem lemma12_complex : Lemma12 ℂ := C01.lemma12 ℂ

end C01.Solution
