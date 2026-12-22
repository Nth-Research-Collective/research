import SoftQuad

/-! The rotation of two copies at a chosen set of sites. The other sites stay in the occupation basis. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool} {A : Finset X}

/-! ### The generator -/

variable (hard A) in
def genS : Op2 X := ∑ x ∈ A, rot hard x

omit [Fintype X] in
theorem genS_comm {T : Op2 X} (h : ∀ y ∈ A, Commute T (rot hard y)) :
    T * genS hard A = genS hard A * T := (Commute.sum_right _ _ _ h).eq

omit [Fintype X] in
theorem genS_rel {x : X} (hx : x ∈ A) :
    A0 hard x * genS hard A = genS hard A * A0 hard x - A1 hard x ∧
    A1 hard x * genS hard A = genS hard A * A1 hard x + A0 hard x ∧
    B0 hard x * genS hard A = genS hard A * B0 hard x + B1 hard x ∧
    B1 hard x * genS hard A = genS hard A * B1 hard x - B0 hard x := by
  obtain ⟨r₁, r₂, r₃, r₄⟩ := rot_rel (hard := hard) x
  have hs : genS hard A = rot hard x + ∑ y ∈ A.erase x, rot hard y :=
    (Finset.add_sum_erase _ _ hx).symm
  have hc (T : Op2 X) (h : ∀ y, x ≠ y → Commute T (rot hard y)) :
      T * ∑ y ∈ A.erase x, rot hard y = (∑ y ∈ A.erase x, rot hard y) * T :=
    (Commute.sum_right _ _ _ fun y hy => h y (Finset.ne_of_mem_erase hy).symm).eq
  rw [hs]
  simp only [mul_add, add_mul]
  rw [hc _ fun y h => (rot_commute h).1, hc _ fun y h => (rot_commute h).2.1,
    hc _ fun y h => (rot_commute h).2.2.1, hc _ fun y h => (rot_commute h).2.2.2, r₁, r₂, r₃, r₄]
  refine ⟨by abel, by abel, by abel, by abel⟩

theorem genS_sh : Sh hard (genS hard A) 0 0 := by
  refine Sh.sum _ fun x _ => Sh.sub ?_ ?_
  · exact ((Sh1.low x).ten (Sh1.rai x)).cancel
  · exact ((Sh1.rai x).ten (Sh1.low x)).cancel

theorem genS_star (M : ℕ) : (mat hard M M (genS hard A))ᴴ = -mat hard M M (genS hard A) := by
  rw [← mat_neg]
  refine mat_star (fun p q => ?_) M M
  rw [genS, ent_neg, ent_sum, ent_sum, star_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [rot, ent_sub, ent_sub, ent_ten, ent_ten, ent_ten, ent_ten, star_sub, star_mul', star_mul',
    ← star_low, ← star_rai, ← star_low, ← star_rai]
  ring

/-! ### The rotation -/

variable (hard) in
def RG (G : Op2 X) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  NormedSpace.exp (((Real.pi / 4 : ℝ) : ℂ) • mat hard M M G)

theorem RG_unitary (M : ℕ) : (RG hard (genS hard A) M)ᴴ * RG hard (genS hard A) M = 1 ∧
    RG hard (genS hard A) M * (RG hard (genS hard A) M)ᴴ = 1 := by
  have h : (RG hard (genS hard A) M)ᴴ =
      NormedSpace.exp (-(((Real.pi / 4 : ℝ) : ℂ) • mat hard M M (genS hard A))) := by
    rw [RG, ← Matrix.exp_conjTranspose, conjTranspose_smul, genS_star, smul_neg]
    simp
  rw [h, RG]
  generalize ((Real.pi / 4 : ℝ) : ℂ) • mat hard M M (genS hard A) = B
  have hc : Commute (-B) B := (Commute.refl B).neg_left
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ hc, neg_add_cancel, NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ hc.symm, add_neg_cancel, NormedSpace.exp_zero]

section
variable {G : Op2 X} (hG : Sh hard G 0 0)
include hG

/-- A weight vector of the generator picks up a scalar. -/
theorem weight_RG {T : Op2 X} (hT : Sh hard T 1 0) {κ : ℂ}
    (h : T * G = G * T + κ • T) (M : ℕ) :
    mat hard M (M + 1) T * RG hard G (M + 1) =
      Complex.exp ((Real.pi / 4 : ℝ) * κ) • (RG hard G M * mat hard M (M + 1) T) := by
  let θ : ℂ := ((Real.pi / 4 : ℝ) : ℂ)
  have e : mat hard M (M + 1) T * (θ • mat hard (M + 1) (M + 1) (G)) =
      (θ • mat hard M M (G) + (θ * κ) • 1) * mat hard M (M + 1) T := by
    rw [Matrix.mul_smul, mat_mul T hG rfl, h, mat_add, mat_smul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.one_mul, mat_mul (G) hT (by omega), smul_add,
      smul_smul]
  have h₂ := exp_intertwine e
  rw [Cone.exp_shift, Matrix.smul_mul, ← Complex.exp_eq_exp_ℂ] at h₂
  exact h₂

/-- A rotation pair turns by a quarter angle. -/
theorem pair_RG {S T : Op2 X} (hS : Sh hard S 1 0) (hT : Sh hard T 1 0)
    (h₁ : S * G = G * S - T) (h₂ : T * G = G * T + S) (M : ℕ) :
    mat hard M (M + 1) S * RG hard G (M + 1) =
        RG hard G M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (S - T)) ∧
    mat hard M (M + 1) T * RG hard G (M + 1) =
        RG hard G M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (T + S)) := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have w₁ : (S + Complex.I • T) * G =
      G * (S + Complex.I • T) + Complex.I • (S + Complex.I • T) := by
    rw [add_mul, smul_mul_assoc, h₁, h₂, mul_add, mul_smul_comm, smul_add, smul_add, smul_smul, hI,
      neg_smul, one_smul]
    abel
  have w₂ : (S - Complex.I • T) * G =
      G * (S - Complex.I • T) + (-Complex.I) • (S - Complex.I • T) := by
    rw [sub_mul, smul_mul_assoc, h₁, h₂, mul_sub, mul_smul_comm, smul_sub, smul_add, smul_smul,
      neg_mul, hI, neg_neg, one_smul, neg_smul]
    abel
  have r₁ := weight_RG hG (hS.add (hT.smul Complex.I)) w₁ M
  have r₂ := weight_RG hG (hS.sub (hT.smul Complex.I)) w₂ M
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
    linear_combination ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (RG hard G M * mat hard M (M + 1) T) p q * hI
  · conv_lhs => rw [e₂]
    rw [mat_add, mat_smul, mat_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, r₁, r₂]
    simp only [mat_smul, mat_add, mat_sub, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_sub]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination -((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((RG hard G M * mat hard M (M + 1) S) p q +
      (RG hard G M * mat hard M (M + 1) T) p q) * hI

end

theorem parts_RS {x : X} (hx : x ∈ A) (M : ℕ) :
    mat hard M (M + 1) (A0 hard x) * RG hard (genS hard A) (M + 1) =
      RG hard (genS hard A) M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (A0 hard x - A1 hard x)) ∧
    mat hard M (M + 1) (A1 hard x) * RG hard (genS hard A) (M + 1) =
      RG hard (genS hard A) M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (A1 hard x + A0 hard x)) ∧
    mat hard M (M + 1) (B0 hard x) * RG hard (genS hard A) (M + 1) =
      RG hard (genS hard A) M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (B0 hard x + B1 hard x)) ∧
    mat hard M (M + 1) (B1 hard x) * RG hard (genS hard A) (M + 1) =
      RG hard (genS hard A) M * mat hard M (M + 1) (((Real.sqrt 2 / 2 : ℝ) : ℂ) • (B1 hard x - B0 hard x)) := by
  obtain ⟨g₁, g₂, g₃, g₄⟩ := genS_rel (hard := hard) hx
  obtain ⟨s₁, s₂, s₃, s₄⟩ := parts_sh (hard := hard) x
  obtain ⟨a, b⟩ := pair_RG genS_sh s₁ s₂ g₁ g₂ M
  obtain ⟨c, d⟩ := pair_RG genS_sh s₄ s₃ g₄ g₃ M
  exact ⟨a, b, d, c⟩


/-- An operator that commutes with the generator commutes with the rotation. -/
theorem RG_comm {G T : Op2 X} (hG : Sh hard G 0 0) {k k' : ℕ} (hT : Sh hard T k k')
    (h : T * G = G * T) {M M' : ℕ} (hM : M + k = M' + k') :
    mat hard M M' T * RG hard G M' = RG hard G M * mat hard M M' T := by
  refine exp_intertwine ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, mat_mul T hG rfl, h, mat_mul G hT hM]

/-! ### The phases -/

variable (hard A) in
def expoS (q : Occ2 X) : ℕ := ∑ x ∈ A, ex hard x q

omit [Fintype X] in
theorem expoS_off {x : X} (hx : x ∈ A) {p q : Occ2 X} (h : Off x p q) :
    expoS hard A q + ex hard x p = expoS hard A p + ex hard x q := by
  unfold expoS
  rw [← Finset.add_sum_erase _ _ hx, ← Finset.add_sum_erase _ (fun y => ex hard y p) hx]
  have : ∑ y ∈ A.erase x, ex hard y q = ∑ y ∈ A.erase x, ex hard y p :=
    Finset.sum_congr rfl fun y hy => by
      obtain ⟨h₁, h₂⟩ := h y (Finset.ne_of_mem_erase hy)
      simp only [ex, h₁, h₂]
  omega

variable (hard A) in
def phS (q : Occ2 X) : ℂ := (-Complex.I) ^ expoS hard A q

omit [Fintype X] in
theorem phS_star_mul (q : Occ2 X) : star (phS hard A q) * phS hard A q = 1 := by
  rw [phS, star_pow, ← mul_pow]
  simp

variable (hard A) in
def DS (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ := diagonal fun q => phS hard A (occ q)

theorem mat_DS {T : Op2 X} {c : ℂ} (h : ∀ p q, good hard q → ent T p q ≠ 0 →
    phS hard A q = c * phS hard A p) (M M' : ℕ) :
    mat hard M M' T * DS hard A M' = DS hard A M * mat hard M M' (c • T) := by
  ext p q
  rw [DS, DS, Matrix.mul_diagonal, Matrix.diagonal_mul, mat, mat, ent_smul]
  by_cases h0 : ent T (occ p) (occ q) = 0
  · simp [h0]
  · rw [h _ _ (occ_good q) h0]
    ring

theorem parts_DS {x : X} (hx' : x ∈ A) (M M' : ℕ) :
    mat hard M M' (A0 hard x) * DS hard A M' = DS hard A M * mat hard M M' (A0 hard x) ∧
    mat hard M M' (A1 hard x) * DS hard A M' = DS hard A M * mat hard M M' ((-Complex.I) • A1 hard x) ∧
    mat hard M M' (B0 hard x) * DS hard A M' = DS hard A M * mat hard M M' (Complex.I • B0 hard x) ∧
    mat hard M M' (B1 hard x) * DS hard A M' = DS hard A M * mat hard M M' (B1 hard x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mat_DS (hard := hard) (A := A) (T := A0 hard x) (c := 1) (fun p q hq h => ?_) M M'
    · rwa [one_smul] at this
    · obtain ⟨a, b⟩ := A0_local hq h
      have e := expoS_off (hard := hard) hx' a
      have : expoS hard A q = expoS hard A p := by
        unfold ex at e
        split_ifs at b e <;> omega
      rw [phS, phS, this, one_mul]
  · refine mat_DS (fun p q hq h => ?_) M M'
    obtain ⟨a, b⟩ := A1_local hq h
    have e := expoS_off (hard := hard) hx' a
    have : expoS hard A q = expoS hard A p + 1 := by
      unfold ex at e
      split_ifs at b e <;> omega
    rw [phS, phS, this, pow_succ, mul_comm]
  · refine mat_DS (fun p q hq h => ?_) M M'
    obtain ⟨a, hx, b⟩ := B0_local hq h
    have e := expoS_off (hard := hard) hx' a
    have : expoS hard A p = expoS hard A q + 1 := by
      unfold ex at e
      simp only [hx, if_true] at e
      split_ifs at e <;> omega
    rw [phS, phS, this, pow_succ]
    linear_combination ((-Complex.I) ^ expoS hard A q) * Complex.I_mul_I
  · have := mat_DS (hard := hard) (A := A) (T := B1 hard x) (c := 1) (fun p q hq h => ?_) M M'
    · rwa [one_smul] at this
    · obtain ⟨a, hx, b⟩ := B1_local hq h
      have e := expoS_off (hard := hard) hx' a
      have : expoS hard A q = expoS hard A p := by
        unfold ex at e
        simp only [hx, if_true] at e
        split_ifs at e <;> omega
      rw [phS, phS, this, one_mul]

/-! ### The folded basis -/

variable (hard A) in
def VS (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ := RG hard (genS hard A) M * DS hard A M

theorem DS_unitary (M : ℕ) : (DS hard A M)ᴴ * DS hard A M = 1 := by
  rw [DS, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext q
  exact phS_star_mul _

theorem VS_unitary (M : ℕ) : (VS hard A M)ᴴ * VS hard A M = 1 := by
  rw [VS, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (RG hard (genS hard A) M),
    (RG_unitary M).1, Matrix.one_mul, DS_unitary]

theorem VS_unitary' (M : ℕ) : VS hard A M * (VS hard A M)ᴴ = 1 :=
  mul_eq_one_comm.mp (VS_unitary M)

theorem VS_low {x : X} (hx : x ∈ A) (M : ℕ) :
    mat hard M (M + 1) (ten (low hard x) 1) * VS hard A (M + 1) =
      VS hard A M * mat hard M (M + 1) (F0 hard x) ∧
    mat hard M (M + 1) (ten 1 (low hard x)) * VS hard A (M + 1) =
      VS hard A M * mat hard M (M + 1) (F1 hard x) := by
  obtain ⟨r₁, r₂, r₃, r₄⟩ := parts_RS (hard := hard) hx M
  obtain ⟨d₁, d₂, d₃, d₄⟩ := parts_DS (hard := hard) hx M (M + 1)
  change _ = RG hard (genS hard A) M * mat hard M (M + 1) (rt • _) at r₁ r₂ r₃ r₄
  constructor
  · rw [← A0_add_B0, mat_add, VS, VS, ← Matrix.mul_assoc, Matrix.add_mul, r₁, r₃, ← Matrix.mul_add,
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [← mat_add, ← smul_add, mat_smul, Matrix.smul_mul, mat_add, mat_sub, mat_add, Matrix.add_mul,
      Matrix.sub_mul, Matrix.add_mul, d₁, d₂, d₃, d₄, F0, C, S, mat_smul, Matrix.mul_smul]
    simp only [mat_add, mat_smul, Matrix.mul_add, Matrix.mul_smul]
    module
  · rw [← A1_add_B1, mat_add, VS, VS, ← Matrix.mul_assoc, Matrix.add_mul, r₂, r₄, ← Matrix.mul_add,
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [← mat_add, ← smul_add, mat_smul, Matrix.smul_mul, mat_add, mat_add, mat_sub, Matrix.add_mul,
      Matrix.add_mul, Matrix.sub_mul, d₁, d₂, d₃, d₄, F1, C, S, mat_smul, Matrix.mul_smul]
    simp only [mat_add, mat_sub, mat_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
    module

/-- The adjoint of an intertwining relation. -/
theorem VS_adj {T F Td Fd : Op2 X} (hT : Adj Td T) (hF : Adj Fd F) {M M' : ℕ}
    (h : mat hard M M' T * VS hard A M' = VS hard A M * mat hard M M' F) :
    mat hard M' M Td * VS hard A M = VS hard A M' * mat hard M' M Fd := by
  have e := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, mat_star hT, mat_star hF] at e
  calc mat hard M' M Td * VS hard A M
      = (VS hard A M' * (VS hard A M')ᴴ) * mat hard M' M Td * VS hard A M := by
        rw [VS_unitary', Matrix.one_mul]
    _ = VS hard A M' * ((VS hard A M')ᴴ * mat hard M' M Td) * VS hard A M := by
        rw [← Matrix.mul_assoc (VS hard A M')]
    _ = VS hard A M' * mat hard M' M Fd * ((VS hard A M)ᴴ * VS hard A M) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = _ := by rw [VS_unitary, Matrix.mul_one]

/-- A lowering operator followed by a raising operator, in one sector. -/
theorem VS_bil {T F T' Fd : Op2 X} (hT : Sh hard T 1 0) (hF : Sh hard F 1 0)
    (h : ∀ M, mat hard M (M + 1) T * VS hard A (M + 1) = VS hard A M * mat hard M (M + 1) F)
    (h' : ∀ M, mat hard (M + 1) M T' * VS hard A M = VS hard A (M + 1) * mat hard (M + 1) M Fd) (M : ℕ) :
    mat hard M M (T' * T) * VS hard A M = VS hard A M * mat hard M M (Fd * F) := by
  rcases M with - | M
  · have hz {S T : Op2 X} (hT : Sh hard T 1 0) : mat hard 0 0 (S * T) = 0 := by
      ext p q
      by_contra hne
      obtain ⟨r, _, h₂⟩ := exists_mid hne
      have := (hT r _ (occ_good q) h₂).2
      rw [occ_num] at this
      omega
    rw [hz hT, hz hF, Matrix.zero_mul, Matrix.mul_zero]
  · rw [← mat_mul T' hT (M := M) (by omega), Matrix.mul_assoc, h, ← Matrix.mul_assoc, h',
      Matrix.mul_assoc, mat_mul Fd hF (by omega)]

/-- An operator that does not touch the chosen sites keeps its form. -/
theorem VS_other {T : Op2 X} {k k' : ℕ} (hT : Sh hard T k k')
    (h : ∀ y ∈ A, Commute T (rot hard y))
    (h' : ∀ p q, ent T p q ≠ 0 → ∀ y ∈ A, p.1 y = q.1 y ∧ p.2 y = q.2 y)
    {M M' : ℕ} (hM : M + k = M' + k') :
    mat hard M M' T * VS hard A M' = VS hard A M * mat hard M M' T := by
  have hD : mat hard M M' T * DS hard A M' = DS hard A M * mat hard M M' T := by
    have := mat_DS (hard := hard) (A := A) (T := T) (c := 1) (fun p q _ hne => ?_) M M'
    · rwa [one_smul] at this
    · rw [one_mul, phS, phS]
      congr 1
      refine Finset.sum_congr rfl fun y hy => ?_
      obtain ⟨h₁, h₂⟩ := h' p q hne y hy
      simp only [ex, h₁, h₂]
  rw [VS, VS, ← Matrix.mul_assoc, RG_comm genS_sh hT (genS_comm h) hM, Matrix.mul_assoc, hD,
    Matrix.mul_assoc]

/-- A diagonal function of the other sites commutes with the change of basis. -/
theorem VS_diagonal {d : Occ2 X → ℂ}
    (h : ∀ p q : Occ2 X, (∀ y, y ∉ A → p.1 y = q.1 y ∧ p.2 y = q.2 y) → d p = d q) (M : ℕ) :
    diagonal (fun p : Sector₂ hard M => d (occ p)) * VS hard A M =
      VS hard A M * diagonal fun p : Sector₂ hard M => d (occ p) := by
  have hR : diagonal (fun p : Sector₂ hard M => d (occ p)) * RG hard (genS hard A) M =
      RG hard (genS hard A) M * diagonal fun p : Sector₂ hard M => d (occ p) := by
    refine exp_intertwine ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    ext p q
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases h0 : mat hard M M (genS hard A) p q = 0
    · rw [h0, mul_zero, zero_mul]
    · have : d (occ p) = d (occ q) := by
        rw [mat, genS, ent_sum] at h0
        obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h0
        refine h _ _ fun y hy => ?_
        have hyx : y ≠ x := fun e => hy (e ▸ hx)
        have key (S T : Op1 X) (hS : ∀ p q : Occ X, ent S p q ≠ 0 → p y = q y)
            (hT : ∀ p q : Occ X, ent T p q ≠ 0 → p y = q y) (p q : Occ2 X)
            (hne : ent (ten S T) p q ≠ 0) : p.1 y = q.1 y ∧ p.2 y = q.2 y := by
          rw [ent_ten] at hne
          exact ⟨hS _ _ (left_ne_zero_of_mul hne), hT _ _ (right_ne_zero_of_mul hne)⟩
        have hl (p q : Occ X) (hne : ent (low hard x) p q ≠ 0) : p y = q y := by
          rw [(low_support hne).1, Function.update_of_ne hyx]
        have hr (p q : Occ X) (hne : ent (rai hard x) p q ≠ 0) : p y = q y := by
          rw [ent_rai] at hne
          exact (hl q p hne).symm
        rw [rot, ent_sub] at hne
        by_cases h1 : ent (ten (low hard x) (rai hard x)) (occ p) (occ q) = 0
        · rw [h1, zero_sub] at hne
          exact key _ _ hr hl _ _ (neg_ne_zero.mp hne)
        · exact key _ _ hl hr _ _ h1
      rw [this, mul_comm]
  rw [VS, ← Matrix.mul_assoc, hR, Matrix.mul_assoc, Matrix.mul_assoc]
  congr 1
  rw [DS, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext p
  rw [mul_comm]

end Bec.Soft

#print axioms Bec.Soft.VS_low
#print axioms Bec.Soft.VS_diagonal
