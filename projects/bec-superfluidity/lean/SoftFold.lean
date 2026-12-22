import SoftBlock
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The two-copy rotation at soft and hard-core sites. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] (hard : X → Bool)

/-! ### One-copy facts at one site -/

def nu (x : X) : Op1 X := rai hard x * low hard x

variable {hard}

omit [Fintype X] in
theorem hard_facts {x : X} (hx : hard x = true) :
    low hard x * low hard x = 0 ∧ low hard x * rai hard x = 1 - nu hard x ∧
    low hard x * nu hard x = low hard x ∧ nu hard x * low hard x = 0 ∧
    nu hard x * rai hard x = rai hard x ∧ rai hard x * nu hard x = 0 := by
  have h₁ := low_sq hard hx
  have h₂ := rai_sq hard hx
  have h₃ := car hard hx
  have h₄ : nu hard x * low hard x = 0 := by rw [nu, mul_assoc, h₁, mul_zero]
  have h₅ : rai hard x * nu hard x = 0 := by rw [nu, ← mul_assoc, h₂, zero_mul]
  refine ⟨h₁, h₃, ?_, h₄, ?_, h₅⟩
  · rw [nu, ← mul_assoc, h₃, sub_mul, one_mul]
    change low hard x - nu hard x * low hard x = _
    rw [h₄, sub_zero]
  · rw [nu, mul_assoc, h₃, mul_sub, mul_one]
    change rai hard x - rai hard x * nu hard x = _
    rw [h₅, sub_zero]

variable (hard)

/-! ### Rung parts of the two lowering operators -/

/-- `L0 = A0 + B0` and `L1 = A1 + B1`. The `B` parts start from the doubly occupied hard rung. -/
def A0 (x : X) : Op2 X := if hard x then ten (low hard x) (1 - nu hard x) else ten (low hard x) 1
def B0 (x : X) : Op2 X := if hard x then ten (low hard x) (nu hard x) else 0
def A1 (x : X) : Op2 X := if hard x then ten (1 - nu hard x) (low hard x) else ten 1 (low hard x)
def B1 (x : X) : Op2 X := if hard x then ten (nu hard x) (low hard x) else 0

/-- The rotation generator at one site. -/
def rot (x : X) : Op2 X := ten (low hard x) (rai hard x) - ten (rai hard x) (low hard x)

variable {hard}

omit [Fintype X] in
theorem A0_add_B0 (x : X) : A0 hard x + B0 hard x = ten (low hard x) 1 := by
  unfold A0 B0
  split_ifs
  · rw [← ten_add_right, sub_add_cancel]
  · rw [add_zero]

omit [Fintype X] in
theorem A1_add_B1 (x : X) : A1 hard x + B1 hard x = ten 1 (low hard x) := by
  unfold A1 B1
  split_ifs
  · rw [← ten_add_left, sub_add_cancel]
  · rw [add_zero]

omit [Fintype X] in
theorem rot_rel (x : X) :
    A0 hard x * rot hard x = rot hard x * A0 hard x - A1 hard x ∧
    A1 hard x * rot hard x = rot hard x * A1 hard x + A0 hard x ∧
    B0 hard x * rot hard x = rot hard x * B0 hard x + B1 hard x ∧
    B1 hard x * rot hard x = rot hard x * B1 hard x - B0 hard x := by
  unfold A0 A1 B0 B1 rot
  cases hx : hard x
  · have h := ccr hard hx
    simp only [Bool.false_eq_true, if_false, mul_sub, sub_mul, ten_mul, mul_one, one_mul, h,
      ten_add_left, ten_add_right, zero_mul, mul_zero, sub_self, add_zero]
    exact ⟨by abel, by abel, trivial, trivial⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hard_facts hx
    simp only [if_true, mul_sub, sub_mul, ten_mul, mul_one, one_mul, h₁, h₂, h₃, h₄, h₅, h₆,
      ten_zero_left, ten_zero_right, sub_self, sub_zero, zero_sub, zero_add]
    have e₁ : rai hard x * low hard x = nu hard x := rfl
    simp only [e₁]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> first | trivial | abel

/-! ### Operators at different sites commute -/

omit [Fintype X] in
theorem comm_low_low (x y : X) : Commute (low hard x) (low hard y) := low_low hard x y
omit [Fintype X] in
theorem comm_rai_rai (x y : X) : Commute (rai hard x) (rai hard y) := rai_rai hard x y
omit [Fintype X] in
theorem comm_low_rai {x y : X} (h : x ≠ y) : Commute (low hard x) (rai hard y) := low_rai hard h
omit [Fintype X] in
theorem comm_nu_low {x y : X} (h : x ≠ y) : Commute (nu hard x) (low hard y) :=
  (comm_low_rai h.symm).symm.mul_left (comm_low_low x y)
omit [Fintype X] in
theorem comm_nu_rai {x y : X} (h : x ≠ y) : Commute (nu hard x) (rai hard y) :=
  (comm_rai_rai x y).mul_left (comm_low_rai h)

omit [Fintype X] [DecidableEq X] in
theorem ten_commute {S S' T T' : Op1 X} (h₁ : Commute S S') (h₂ : Commute T T') :
    Commute (ten S T) (ten S' T') := by
  change _ * _ = _ * _
  rw [ten_mul, ten_mul, h₁.eq, h₂.eq]

omit [Fintype X] in
theorem rot_commute {x y : X} (h : x ≠ y) : Commute (A0 hard x) (rot hard y) ∧
    Commute (A1 hard x) (rot hard y) ∧ Commute (B0 hard x) (rot hard y) ∧
    Commute (B1 hard x) (rot hard y) := by
  have l₁ := comm_low_low (hard := hard) x y
  have l₂ := comm_low_rai (hard := hard) h
  have n₁ := comm_nu_low (hard := hard) h
  have n₂ := comm_nu_rai (hard := hard) h
  have m₁ : Commute (1 - nu hard x) (low hard y) := (Commute.one_left _).sub_left n₁
  have m₂ : Commute (1 - nu hard x) (rai hard y) := (Commute.one_left _).sub_left n₂
  have o₁ : Commute (1 : Op1 X) (low hard y) := Commute.one_left _
  have o₂ : Commute (1 : Op1 X) (rai hard y) := Commute.one_left _
  unfold A0 A1 B0 B1 rot
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs
  · exact (ten_commute l₁ m₂).sub_right (ten_commute l₂ m₁)
  · exact (ten_commute l₁ o₂).sub_right (ten_commute l₂ o₁)
  · exact (ten_commute m₁ l₂).sub_right (ten_commute m₂ l₁)
  · exact (ten_commute o₁ l₂).sub_right (ten_commute o₂ l₁)
  · exact (ten_commute l₁ n₂).sub_right (ten_commute l₂ n₁)
  · exact Commute.zero_left _
  · exact (ten_commute n₁ l₂).sub_right (ten_commute n₂ l₁)
  · exact Commute.zero_left _

variable (hard) in
def gen2 : Op2 X := ∑ x, rot hard x

theorem gen2_split (x : X) : gen2 hard = rot hard x + ∑ y ∈ Finset.univ.erase x, rot hard y :=
  (Finset.add_sum_erase _ _ (Finset.mem_univ x)).symm

theorem gen2_rel (x : X) :
    A0 hard x * gen2 hard = gen2 hard * A0 hard x - A1 hard x ∧
    A1 hard x * gen2 hard = gen2 hard * A1 hard x + A0 hard x ∧
    B0 hard x * gen2 hard = gen2 hard * B0 hard x + B1 hard x ∧
    B1 hard x * gen2 hard = gen2 hard * B1 hard x - B0 hard x := by
  obtain ⟨r₁, r₂, r₃, r₄⟩ := rot_rel (hard := hard) x
  have hc (T : Op2 X) (h : ∀ y, x ≠ y → Commute T (rot hard y)) :
      T * ∑ y ∈ Finset.univ.erase x, rot hard y = (∑ y ∈ Finset.univ.erase x, rot hard y) * T :=
    (Commute.sum_right _ _ _ fun y hy => h y (Finset.ne_of_mem_erase hy).symm).eq
  rw [gen2_split x]
  simp only [mul_add, add_mul]
  rw [hc _ fun y h => (rot_commute h).1, hc _ fun y h => (rot_commute h).2.1,
    hc _ fun y h => (rot_commute h).2.2.1, hc _ fun y h => (rot_commute h).2.2.2, r₁, r₂, r₃, r₄]
  refine ⟨by abel, by abel, by abel, by abel⟩

/-! ### Number shifts and adjoints -/

theorem Sh1.nu' (x : X) : Sh1 hard (nu hard x) 0 0 := Sh1.occu x

theorem parts_sh (x : X) : Sh hard (A0 hard x) 1 0 ∧ Sh hard (A1 hard x) 1 0 ∧
    Sh hard (B0 hard x) 1 0 ∧ Sh hard (B1 hard x) 1 0 := by
  unfold A0 A1 B0 B1
  refine ⟨?_, ?_, ?_, ?_⟩ <;> split_ifs
  · exact (Sh1.low x).ten (Sh1.one.sub (Sh1.nu' x))
  · exact (Sh1.low x).ten Sh1.one
  · exact (Sh1.one.sub (Sh1.nu' x)).ten (Sh1.low x)
  · exact Sh1.one.ten (Sh1.low x)
  · exact (Sh1.low x).ten (Sh1.nu' x)
  · exact Sh.zero _ _
  · exact (Sh1.nu' x).ten (Sh1.low x)
  · exact Sh.zero _ _

theorem gen2_sh : Sh hard (gen2 hard) 0 0 := by
  refine Sh.sum _ fun x _ => Sh.sub ?_ ?_
  · exact ((Sh1.low x).ten (Sh1.rai x)).cancel
  · exact ((Sh1.rai x).ten (Sh1.low x)).cancel

theorem star_low (x : X) (p q : Occ X) : ent (low hard x) p q = star (ent (rai hard x) q p) := by
  rw [ent_rai, ent_low_real]

theorem star_rai (x : X) (p q : Occ X) : ent (rai hard x) p q = star (ent (low hard x) q p) := by
  rw [ent_rai, ent_low_real]

theorem gen2_star (M : ℕ) : (mat hard M M (gen2 hard))ᴴ = -mat hard M M (gen2 hard) := by
  rw [← mat_neg]
  refine mat_star (fun p q => ?_) M M
  rw [gen2, ent_neg, ent_sum, ent_sum, star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rot, ent_sub, ent_sub, ent_ten, ent_ten, ent_ten, ent_ten, star_sub, star_mul', star_mul',
    ← star_low, ← star_rai, ← star_low, ← star_rai]
  ring

/-! ### Exponentials between two sectors -/

theorem exp_intertwine {m n : Type} [Fintype m] [DecidableEq m] [Fintype n] [DecidableEq n]
    {A : Matrix n n ℂ} {B : Matrix m m ℂ} {T : Matrix m n ℂ} (h : T * A = B * T) :
    T * NormedSpace.exp A = NormedSpace.exp B * T := by
  have hp (k : ℕ) : T * A ^ k = B ^ k * T := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h, ← Matrix.mul_assoc,
        ← pow_succ]
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply]
  have h₁ : HasSum (fun k : ℕ => ∑ l, T i l * ((k.factorial⁻¹ : ℂ) * (A ^ k) l j))
      (∑ l, T i l * NormedSpace.exp A l j) :=
    hasSum_sum fun l _ => (Cone.exp_entry_hasSum A l j).mul_left _
  have h₂ : HasSum (fun k : ℕ => ∑ l, ((k.factorial⁻¹ : ℂ) * (B ^ k) i l) * T l j)
      (∑ l, NormedSpace.exp B i l * T l j) :=
    hasSum_sum fun l _ => (Cone.exp_entry_hasSum B i l).mul_right _
  refine h₁.unique (h₂.congr_fun fun k => ?_)
  have e := congrFun (congrFun (hp k) i) j
  rw [Matrix.mul_apply, Matrix.mul_apply] at e
  calc _ = (k.factorial⁻¹ : ℂ) * ∑ l, T i l * (A ^ k) l j := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring
    _ = (k.factorial⁻¹ : ℂ) * ∑ l, (B ^ k) i l * T l j := by rw [e]
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ => by ring

variable (hard) in
/-- The quarter rotation in one sector. -/
def R (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • mat hard M M (gen2 hard))

theorem R_unitary (M : ℕ) : (R hard M)ᴴ * R hard M = 1 ∧ R hard M * (R hard M)ᴴ = 1 := by
  have h : (R hard M)ᴴ = NormedSpace.exp (-(((Real.pi / 4 : ℝ) : ℂ) • mat hard M M (gen2 hard))) := by
    rw [R, ← Matrix.exp_conjTranspose, conjTranspose_smul, gen2_star, smul_neg]
    simp
  rw [h, R]
  generalize ((Real.pi / 4 : ℝ) : ℂ) • mat hard M M (gen2 hard) = A
  have hc : Commute (-A) A := (Commute.refl A).neg_left
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ hc.symm, add_neg_cancel, NormedSpace.exp_zero]

/-- A weight vector of the generator picks up a scalar. -/
theorem weight_R {T : Op2 X} (hT : Sh hard T 1 0) {κ : ℂ}
    (h : T * gen2 hard = gen2 hard * T + κ • T) (M : ℕ) :
    mat hard M (M + 1) T * R hard (M + 1) =
      Complex.exp ((Real.pi / 4 : ℝ) * κ) • (R hard M * mat hard M (M + 1) T) := by
  let θ : ℂ := ((Real.pi / 4 : ℝ) : ℂ)
  have e : mat hard M (M + 1) T * (θ • mat hard (M + 1) (M + 1) (gen2 hard)) =
      (θ • mat hard M M (gen2 hard) + (θ * κ) • 1) * mat hard M (M + 1) T := by
    rw [Matrix.mul_smul, mat_mul T gen2_sh rfl, h, mat_add, mat_smul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, mat_mul (gen2 hard) hT (by omega), smul_add,
      smul_smul]
  have h₂ := exp_intertwine e
  rw [Cone.exp_shift, Matrix.smul_mul, ← Complex.exp_eq_exp_ℂ] at h₂
  exact h₂

theorem weight_values : Complex.exp ((Real.pi / 4 : ℝ) * Complex.I) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 + Complex.I) ∧
    Complex.exp ((Real.pi / 4 : ℝ) * (-Complex.I)) =
      ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - Complex.I) := by
  have h (t : ℝ) : Complex.exp (t * Complex.I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  constructor
  · rw [h, Real.cos_pi_div_four, Real.sin_pi_div_four]
    ring
  · have e : ((Real.pi / 4 : ℝ) : ℂ) * (-Complex.I) = ((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [e, h, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    push_cast
    ring

/-- A rotation pair turns by a quarter angle. -/
theorem pair_R {S T : Op2 X} (hS : Sh hard S 1 0) (hT : Sh hard T 1 0)
    (h₁ : S * gen2 hard = gen2 hard * S - T) (h₂ : T * gen2 hard = gen2 hard * T + S) (M : ℕ) :
    mat hard M (M + 1) S * R hard (M + 1) =
        R hard M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (S - T)) ∧
    mat hard M (M + 1) T * R hard (M + 1) =
        R hard M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (T + S)) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have w₁ : (S + Complex.I • T) * gen2 hard =
      gen2 hard * (S + Complex.I • T) + Complex.I • (S + Complex.I • T) := by
    rw [add_mul, smul_mul_assoc, h₁, h₂, mul_add, mul_smul_comm, smul_add, smul_add, smul_smul, hI,
      neg_smul, one_smul]
    abel
  have w₂ : (S - Complex.I • T) * gen2 hard =
      gen2 hard * (S - Complex.I • T) + (-Complex.I) • (S - Complex.I • T) := by
    rw [sub_mul, smul_mul_assoc, h₁, h₂, mul_sub, mul_smul_comm, smul_sub, smul_add, smul_smul,
      neg_mul, hI, neg_neg, one_smul, neg_smul]
    abel
  have r₁ := weight_R (hS.add (hT.smul Complex.I)) w₁ M
  have r₂ := weight_R (hS.sub (hT.smul Complex.I)) w₂ M
  rw [weight_values.1] at r₁
  rw [weight_values.2] at r₂
  have e₁ : S = (1 / 2 : ℂ) • (S + Complex.I • T) + (1 / 2 : ℂ) • (S - Complex.I • T) := by
    module
  have e₂ : T = (-Complex.I / 2 : ℂ) • (S + Complex.I • T) +
      (Complex.I / 2 : ℂ) • (S - Complex.I • T) := by
    have : (-Complex.I / 2 * Complex.I - Complex.I / 2 * Complex.I : ℂ) = 1 := by
      linear_combination -hI
    calc T = (1 : ℂ) • T := (one_smul _ _).symm
      _ = _ := by rw [← this]; module
  constructor
  · conv_lhs => rw [e₁]
    rw [mat_add, mat_smul, mat_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, r₁, r₂]
    simp only [mat_smul, mat_add, mat_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (R hard M * mat hard M (M + 1) T) p q * hI
  · conv_lhs => rw [e₂]
    rw [mat_add, mat_smul, mat_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, r₁, r₂]
    simp only [mat_smul, mat_add, mat_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((R hard M * mat hard M (M + 1) S) p q +
      (R hard M * mat hard M (M + 1) T) p q) * hI

theorem parts_R (x : X) (M : ℕ) :
    mat hard M (M + 1) (A0 hard x) * R hard (M + 1) =
      R hard M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (A0 hard x - A1 hard x)) ∧
    mat hard M (M + 1) (A1 hard x) * R hard (M + 1) =
      R hard M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (A1 hard x + A0 hard x)) ∧
    mat hard M (M + 1) (B0 hard x) * R hard (M + 1) =
      R hard M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (B0 hard x + B1 hard x)) ∧
    mat hard M (M + 1) (B1 hard x) * R hard (M + 1) =
      R hard M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (B1 hard x - B0 hard x)) := by
  obtain ⟨g₁, g₂, g₃, g₄⟩ := gen2_rel (hard := hard) x
  obtain ⟨s₁, s₂, s₃, s₄⟩ := parts_sh (hard := hard) x
  obtain ⟨a, b⟩ := pair_R s₁ s₂ g₁ g₂ M
  obtain ⟨c, d⟩ := pair_R s₄ s₃ g₄ g₃ M
  exact ⟨a, b, d, c⟩

end Bec.Soft

#print axioms Bec.Soft.parts_R
#print axioms Bec.Soft.R_unitary
