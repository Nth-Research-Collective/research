import SoftFold

/-! The folded two-copy basis: rotation followed by a diagonal phase. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### Supports of the rung parts -/

omit [Fintype X] in
theorem nu_eq (x : X) : nu hard x =
    loc x (fun n => if hard x then (if n % 2 = 1 then 1 else 0) else (n : ℂ)) id := rai_low_eq hard x

theorem ent_nu (x : X) (p q : Occ X) : ent (nu hard x) p q =
    if p = q then (if hard x then (if q x % 2 = 1 then 1 else 0) else (q x : ℂ)) else 0 := by
  rw [nu_eq, ent_loc]
  simp

theorem ent_one_sub_nu (x : X) (p q : Occ X) : ent (1 - nu hard x) p q =
    if p = q then 1 - (if hard x then (if q x % 2 = 1 then 1 else 0) else (q x : ℂ)) else 0 := by
  rw [ent_sub, ent_one, ent_nu]
  split_ifs <;> simp

/-- Two states that agree away from one site. -/
def Off (x : X) (p q : Occ2 X) : Prop := ∀ y, y ≠ x → p.1 y = q.1 y ∧ p.2 y = q.2 y

/-- The local transitions of the two folded lowering operators. -/
def CMove (h : Bool) (p₁ p₂ q₁ q₂ : ℕ) : Prop :=
  if h then (q₁ = 1 ∧ q₂ = 0 ∧ p₁ = 0 ∧ p₂ = 0) ∨ (q₁ = 1 ∧ q₂ = 1 ∧ p₁ = 1 ∧ p₂ = 0)
  else p₁ + 1 = q₁ ∧ p₂ = q₂
def SMove (h : Bool) (p₁ p₂ q₁ q₂ : ℕ) : Prop :=
  if h then (q₁ = 0 ∧ q₂ = 1 ∧ p₁ = 0 ∧ p₂ = 0) ∨ (q₁ = 1 ∧ q₂ = 1 ∧ p₁ = 0 ∧ p₂ = 1)
  else p₁ = q₁ ∧ p₂ + 1 = q₂

theorem low_local {x : X} {p q : Occ X} (hq : ok hard q) (h : ent (low hard x) p q ≠ 0) :
    p x + 1 = q x ∧ (hard x = true → q x = 1) ∧ ∀ y, y ≠ x → p y = q y := by
  obtain ⟨hp, hc⟩ := low_support h
  have hpos := lowC_pos hc
  refine ⟨?_, fun hx => ?_, fun y hy => by rw [hp, Function.update_of_ne hy]⟩
  · rw [hp, Function.update_self]
    omega
  · have := hq x hx
    omega

theorem nu_local {x : X} {p q : Occ X} (h : ent (nu hard x) p q ≠ 0) (hx : hard x = true)
    (hq : ok hard q) : p = q ∧ q x = 1 := by
  rw [ent_nu] at h
  split_ifs at h with h₁ h₂
  · exact ⟨h₁, by have := hq x hx; omega⟩
  all_goals exact absurd rfl h

theorem one_sub_nu_local {x : X} {p q : Occ X} (h : ent (1 - nu hard x) p q ≠ 0)
    (hx : hard x = true) (hq : ok hard q) : p = q ∧ q x = 0 := by
  rw [ent_one_sub_nu] at h
  split_ifs at h with h₁ h₂
  · simp at h
  · exact ⟨h₁, by have := hq x hx; omega⟩
  all_goals exact absurd rfl h

theorem one_local {p q : Occ X} (h : ent (1 : Op1 X) p q ≠ 0) : p = q := by
  rw [ent_one] at h
  split_ifs at h with h₁
  · exact h₁
  · exact absurd rfl h

/-- Local data of the four rung parts. -/
theorem A0_local {x : X} {p q : Occ2 X} (hq : good hard q) (h : ent (A0 hard x) p q ≠ 0) :
    Off x p q ∧ if hard x then (q.1 x = 1 ∧ q.2 x = 0 ∧ p.1 x = 0 ∧ p.2 x = 0)
      else (p.1 x + 1 = q.1 x ∧ p.2 x = q.2 x) := by
  unfold A0 at h
  split_ifs at h ⊢ with hx <;> rw [ent_ten] at h
  · obtain ⟨a, b, c⟩ := low_local hq.1 (left_ne_zero_of_mul h)
    obtain ⟨d, e⟩ := one_sub_nu_local (right_ne_zero_of_mul h) hx hq.2
    have := b hx
    exact ⟨fun y hy => ⟨c y hy, by rw [d]⟩, by omega, e, by omega, by rw [d, e]⟩
  · obtain ⟨a, b, c⟩ := low_local hq.1 (left_ne_zero_of_mul h)
    have d := one_local (right_ne_zero_of_mul h)
    exact ⟨fun y hy => ⟨c y hy, by rw [d]⟩, a, by rw [d]⟩

theorem A1_local {x : X} {p q : Occ2 X} (hq : good hard q) (h : ent (A1 hard x) p q ≠ 0) :
    Off x p q ∧ if hard x then (q.1 x = 0 ∧ q.2 x = 1 ∧ p.1 x = 0 ∧ p.2 x = 0)
      else (p.1 x = q.1 x ∧ p.2 x + 1 = q.2 x) := by
  unfold A1 at h
  split_ifs at h ⊢ with hx <;> rw [ent_ten] at h
  · obtain ⟨a, b, c⟩ := low_local hq.2 (right_ne_zero_of_mul h)
    obtain ⟨d, e⟩ := one_sub_nu_local (left_ne_zero_of_mul h) hx hq.1
    have := b hx
    exact ⟨fun y hy => ⟨by rw [d], c y hy⟩, e, by omega, by rw [d, e], by omega⟩
  · obtain ⟨a, b, c⟩ := low_local hq.2 (right_ne_zero_of_mul h)
    have d := one_local (left_ne_zero_of_mul h)
    exact ⟨fun y hy => ⟨by rw [d], c y hy⟩, by rw [d], a⟩

theorem B0_local {x : X} {p q : Occ2 X} (hq : good hard q) (h : ent (B0 hard x) p q ≠ 0) :
    Off x p q ∧ hard x = true ∧ q.1 x = 1 ∧ q.2 x = 1 ∧ p.1 x = 0 ∧ p.2 x = 1 := by
  unfold B0 at h
  split_ifs at h with hx
  · rw [ent_ten] at h
    obtain ⟨a, b, c⟩ := low_local hq.1 (left_ne_zero_of_mul h)
    obtain ⟨d, e⟩ := nu_local (right_ne_zero_of_mul h) hx hq.2
    have := b hx
    exact ⟨fun y hy => ⟨c y hy, by rw [d]⟩, hx, by omega, e, by omega, by rw [d, e]⟩
  · exact absurd (ent_zero _ _) h

theorem B1_local {x : X} {p q : Occ2 X} (hq : good hard q) (h : ent (B1 hard x) p q ≠ 0) :
    Off x p q ∧ hard x = true ∧ q.1 x = 1 ∧ q.2 x = 1 ∧ p.1 x = 1 ∧ p.2 x = 0 := by
  unfold B1 at h
  split_ifs at h with hx
  · rw [ent_ten] at h
    obtain ⟨a, b, c⟩ := low_local hq.2 (right_ne_zero_of_mul h)
    obtain ⟨d, e⟩ := nu_local (left_ne_zero_of_mul h) hx hq.1
    have := b hx
    exact ⟨fun y hy => ⟨by rw [d], c y hy⟩, hx, e, by omega, by rw [d, e], by omega⟩
  · exact absurd (ent_zero _ _) h

/-! ### The diagonal phase -/

variable (hard) in
def ex (x : X) (q : Occ2 X) : ℕ :=
  if hard x then (if q.1 x = 0 ∧ q.2 x = 1 then 1 else 0) else q.2 x

variable (hard) in
def expo (q : Occ2 X) : ℕ := ∑ x, ex hard x q

theorem expo_off {x : X} {p q : Occ2 X} (h : Off x p q) :
    expo hard q + ex hard x p = expo hard p + ex hard x q := by
  unfold expo
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
    ← Finset.add_sum_erase _ (fun y => ex hard y p) (Finset.mem_univ x)]
  have : ∑ y ∈ Finset.univ.erase x, ex hard y q = ∑ y ∈ Finset.univ.erase x, ex hard y p :=
    Finset.sum_congr rfl fun y hy => by
      obtain ⟨h₁, h₂⟩ := h y (Finset.ne_of_mem_erase hy)
      simp only [ex, h₁, h₂]
  omega

variable (hard) in
def ph (q : Occ2 X) : ℂ := (-Complex.I) ^ expo hard q

theorem ph_star_mul (q : Occ2 X) : star (ph hard q) * ph hard q = 1 := by
  rw [ph, star_pow, ← mul_pow]
  simp

variable (hard) in
def D (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ := diagonal fun q => ph hard (occ q)

theorem mat_D {T : Op2 X} {c : ℂ} (h : ∀ p q, good hard q → ent T p q ≠ 0 →
    ph hard q = c * ph hard p) (M M' : ℕ) :
    mat hard M M' T * D hard M' = D hard M * mat hard M M' (c • T) := by
  ext p q
  rw [D, D, Matrix.mul_diagonal, Matrix.diagonal_mul, mat, mat, ent_smul]
  by_cases h0 : ent T (occ p) (occ q) = 0
  · simp [h0]
  · rw [h _ _ (occ_good q) h0]
    ring

theorem parts_D (x : X) (M M' : ℕ) :
    mat hard M M' (A0 hard x) * D hard M' = D hard M * mat hard M M' (A0 hard x) ∧
    mat hard M M' (A1 hard x) * D hard M' = D hard M * mat hard M M' ((-Complex.I) • A1 hard x) ∧
    mat hard M M' (B0 hard x) * D hard M' = D hard M * mat hard M M' (Complex.I • B0 hard x) ∧
    mat hard M M' (B1 hard x) * D hard M' = D hard M * mat hard M M' (B1 hard x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := mat_D (hard := hard) (T := A0 hard x) (c := 1) (fun p q hq h => ?_) M M'
    · rwa [one_smul] at this
    · obtain ⟨a, b⟩ := A0_local hq h
      have e := expo_off (hard := hard) a
      have : expo hard q = expo hard p := by
        unfold ex at e
        split_ifs at b e <;> omega
      rw [ph, ph, this, one_mul]
  · refine mat_D (fun p q hq h => ?_) M M'
    obtain ⟨a, b⟩ := A1_local hq h
    have e := expo_off (hard := hard) a
    have : expo hard q = expo hard p + 1 := by
      unfold ex at e
      split_ifs at b e <;> omega
    rw [ph, ph, this, pow_succ, mul_comm]
  · refine mat_D (fun p q hq h => ?_) M M'
    obtain ⟨a, hx, b⟩ := B0_local hq h
    have e := expo_off (hard := hard) a
    have : expo hard p = expo hard q + 1 := by
      unfold ex at e
      simp only [hx, if_true] at e
      split_ifs at e <;> omega
    rw [ph, ph, this, pow_succ]
    linear_combination ((-Complex.I) ^ expo hard q) * Complex.I_mul_I
  · have := mat_D (hard := hard) (T := B1 hard x) (c := 1) (fun p q hq h => ?_) M M'
    · rwa [one_smul] at this
    · obtain ⟨a, hx, b⟩ := B1_local hq h
      have e := expo_off (hard := hard) a
      have : expo hard q = expo hard p := by
        unfold ex at e
        simp only [hx, if_true] at e
        split_ifs at e <;> omega
      rw [ph, ph, this, one_mul]

/-! ### The folded basis -/

variable (hard) in
def V (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ := R hard M * D hard M

theorem D_unitary (M : ℕ) : (D hard M)ᴴ * D hard M = 1 := by
  rw [D, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext q
  exact ph_star_mul _

theorem V_unitary (M : ℕ) : (V hard M)ᴴ * V hard M = 1 := by
  rw [V, conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (R hard M), (R_unitary M).1,
    Matrix.one_mul, D_unitary]

theorem V_unitary' (M : ℕ) : V hard M * (V hard M)ᴴ = 1 :=
  mul_eq_one_comm.mp (V_unitary M)

variable (hard) in
/-- The two folded lowering operators and their adjoints. -/
def C (x : X) : Op2 X := A0 hard x + B1 hard x
variable (hard) in
def S (x : X) : Op2 X := A1 hard x + B0 hard x
variable (hard) in
def Cd (x : X) : Op2 X :=
  if hard x then ten (rai hard x) (1 - nu hard x) + ten (nu hard x) (rai hard x) else ten (rai hard x) 1
variable (hard) in
def Sd (x : X) : Op2 X :=
  if hard x then ten (1 - nu hard x) (rai hard x) + ten (rai hard x) (nu hard x) else ten 1 (rai hard x)

theorem C_sh (x : X) : Sh hard (C hard x) 1 0 := (parts_sh x).1.add (parts_sh x).2.2.2
theorem S_sh (x : X) : Sh hard (S hard x) 1 0 := (parts_sh x).2.1.add (parts_sh x).2.2.1

theorem star_nu (x : X) (p q : Occ X) : ent (nu hard x) p q = star (ent (nu hard x) q p) := by
  rw [ent_nu, ent_nu]
  by_cases h : p = q
  · subst h
    simp only [if_true]
    split_ifs <;> simp
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

theorem star_one (p q : Occ X) : ent (1 : Op1 X) p q = star (ent (1 : Op1 X) q p) := by
  rw [ent_one, ent_one]
  by_cases h : p = q
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), star_zero]

theorem star_one_sub (x : X) (p q : Occ X) :
    ent (1 - nu hard x) p q = star (ent (1 - nu hard x) q p) := by
  rw [ent_sub, ent_sub, star_sub, ← star_one, ← star_nu]

theorem Cd_adj (x : X) : Adj (Cd hard x) (C hard x) := by
  intro p q
  unfold Cd C A0 B1
  split_ifs
  · rw [ent_add, ent_add, star_add, ent_ten, ent_ten, ent_ten, ent_ten, star_mul', star_mul',
      ← star_rai, ← star_rai, ← star_one_sub, ← star_nu]
  · rw [add_zero, ent_ten, ent_ten, star_mul', ← star_rai, ← star_one]

theorem Sd_adj (x : X) : Adj (Sd hard x) (S hard x) := by
  intro p q
  unfold Sd S A1 B0
  split_ifs
  · rw [ent_add, ent_add, star_add, ent_ten, ent_ten, ent_ten, ent_ten, star_mul', star_mul',
      ← star_rai, ← star_rai, ← star_one_sub, ← star_nu]
  · rw [add_zero, ent_ten, ent_ten, star_mul', ← star_rai, ← star_one]

/-- `F0 = (C + i S) / √2` and `F1 = (C - i S) / √2`. -/
def rt : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ)

theorem rt_sq : rt * rt = 1 / 2 := by
  rw [rt, ← Complex.ofReal_mul]
  have : Real.sqrt 2 / 2 * (Real.sqrt 2 / 2) = 1 / 2 := by
    have := Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    linarith
  rw [this]
  norm_num

theorem rt_star : star rt = rt := Complex.conj_ofReal _

variable (hard) in
def F0 (x : X) : Op2 X := rt • (C hard x + Complex.I • S hard x)
variable (hard) in
def F1 (x : X) : Op2 X := rt • (C hard x - Complex.I • S hard x)
variable (hard) in
def F0d (x : X) : Op2 X := rt • (Cd hard x - Complex.I • Sd hard x)
variable (hard) in
def F1d (x : X) : Op2 X := rt • (Cd hard x + Complex.I • Sd hard x)

theorem F0_adj (x : X) : Adj (F0d hard x) (F0 hard x) := by
  intro p q
  rw [F0d, F0, ent_smul, ent_smul, ent_sub, ent_add, ent_smul, ent_smul, Cd_adj x p q, Sd_adj x p q,
    star_mul', star_add, star_mul', rt_star]
  have : star Complex.I = -Complex.I := Complex.conj_I
  rw [this]
  ring

theorem F1_adj (x : X) : Adj (F1d hard x) (F1 hard x) := by
  intro p q
  rw [F1d, F1, ent_smul, ent_smul, ent_sub, ent_add, ent_smul, ent_smul, Cd_adj x p q, Sd_adj x p q,
    star_mul', star_sub, star_mul', rt_star]
  have : star Complex.I = -Complex.I := Complex.conj_I
  rw [this]
  ring

theorem F0_sh (x : X) : Sh hard (F0 hard x) 1 0 :=
  ((C_sh x).add ((S_sh x).smul _)).smul _
theorem F1_sh (x : X) : Sh hard (F1 hard x) 1 0 :=
  ((C_sh x).sub ((S_sh x).smul _)).smul _

theorem V_low (x : X) (M : ℕ) :
    mat hard M (M + 1) (ten (low hard x) 1) * V hard (M + 1) =
      V hard M * mat hard M (M + 1) (F0 hard x) ∧
    mat hard M (M + 1) (ten 1 (low hard x)) * V hard (M + 1) =
      V hard M * mat hard M (M + 1) (F1 hard x) := by
  obtain ⟨r₁, r₂, r₃, r₄⟩ := parts_R (hard := hard) x M
  obtain ⟨d₁, d₂, d₃, d₄⟩ := parts_D (hard := hard) x M (M + 1)
  change _ = R hard M * mat hard M (M + 1) (rt • _) at r₁ r₂ r₃ r₄
  constructor
  · rw [← A0_add_B0, mat_add, V, V, ← Matrix.mul_assoc, Matrix.add_mul, r₁, r₃, ← Matrix.mul_add,
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [← mat_add, ← smul_add, mat_smul, Matrix.smul_mul, mat_add, mat_sub, mat_add, Matrix.add_mul,
      Matrix.sub_mul, Matrix.add_mul, d₁, d₂, d₃, d₄, F0, C, S, mat_smul, Matrix.mul_smul]
    simp only [mat_add, mat_smul, Matrix.mul_add, Matrix.mul_smul]
    module
  · rw [← A1_add_B1, mat_add, V, V, ← Matrix.mul_assoc, Matrix.add_mul, r₂, r₄, ← Matrix.mul_add,
      Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    rw [← mat_add, ← smul_add, mat_smul, Matrix.smul_mul, mat_add, mat_add, mat_sub, Matrix.add_mul,
      Matrix.add_mul, Matrix.sub_mul, d₁, d₂, d₃, d₄, F1, C, S, mat_smul, Matrix.mul_smul]
    simp only [mat_add, mat_sub, mat_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul]
    module

/-- The adjoint of an intertwining relation. -/
theorem V_adj {T F Td Fd : Op2 X} (hT : Adj Td T) (hF : Adj Fd F) {M M' : ℕ}
    (h : mat hard M M' T * V hard M' = V hard M * mat hard M M' F) :
    mat hard M' M Td * V hard M = V hard M' * mat hard M' M Fd := by
  have e := congrArg conjTranspose h
  rw [conjTranspose_mul, conjTranspose_mul, mat_star hT, mat_star hF] at e
  calc mat hard M' M Td * V hard M
      = (V hard M' * (V hard M')ᴴ) * mat hard M' M Td * V hard M := by
        rw [V_unitary', Matrix.one_mul]
    _ = V hard M' * ((V hard M')ᴴ * mat hard M' M Td) * V hard M := by
        rw [← Matrix.mul_assoc (V hard M')]
    _ = V hard M' * mat hard M' M Fd * ((V hard M)ᴴ * V hard M) := by
        rw [e, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = _ := by rw [V_unitary, Matrix.mul_one]

/-- A lowering operator followed by a raising operator, in one sector. -/
theorem V_bil {T F T' Fd : Op2 X} (hT : Sh hard T 1 0) (hF : Sh hard F 1 0)
    (h : ∀ M, mat hard M (M + 1) T * V hard (M + 1) = V hard M * mat hard M (M + 1) F)
    (h' : ∀ M, mat hard (M + 1) M T' * V hard M = V hard (M + 1) * mat hard (M + 1) M Fd) (M : ℕ) :
    mat hard M M (T' * T) * V hard M = V hard M * mat hard M M (Fd * F) := by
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

omit [Fintype X] [DecidableEq X] in
theorem adj_ten {S S' T T' : Op1 X} (h₁ : ∀ p q, ent S p q = star (ent S' q p))
    (h₂ : ∀ p q, ent T p q = star (ent T' q p)) : Adj (ten S T) (ten S' T') := by
  intro p q
  rw [ent_ten, ent_ten, star_mul', ← h₁, ← h₂]

theorem low_sh2 (x : X) : Sh hard (ten (low hard x) 1) 1 0 ∧ Sh hard (ten 1 (low hard x)) 1 0 :=
  ⟨(Sh1.low x).ten Sh1.one, Sh1.one.ten (Sh1.low x)⟩

/-! ### The number-preserving bilinears -/

variable (hard) in
/-- The bond operator of both copies. -/
def K2 (x y : X) : Op2 X := ten (rai hard x * low hard y) 1 + ten 1 (rai hard x * low hard y)
variable (hard) in
/-- The bond operator that exchanges the copies. -/
def E2 (x y : X) : Op2 X := ten (rai hard x) (low hard y) + ten (low hard y) (rai hard x)
variable (hard) in
def Del (x : X) : Op2 X := ten (nu hard x) 1 - ten 1 (nu hard x)

theorem V_four (x y : X) (M : ℕ) :
    mat hard M M (ten (rai hard x * low hard y) 1) * V hard M =
      V hard M * mat hard M M (F0d hard x * F0 hard y) ∧
    mat hard M M (ten 1 (rai hard x * low hard y)) * V hard M =
      V hard M * mat hard M M (F1d hard x * F1 hard y) ∧
    mat hard M M (ten (rai hard x) (low hard y)) * V hard M =
      V hard M * mat hard M M (F0d hard x * F1 hard y) ∧
    mat hard M M (ten (low hard y) (rai hard x)) * V hard M =
      V hard M * mat hard M M (F1d hard x * F0 hard y) := by
  have r₀ (M : ℕ) := V_adj (adj_ten (star_rai x) star_one) (F0_adj x) (V_low (hard := hard) x M).1
  have r₁ (M : ℕ) := V_adj (adj_ten star_one (star_rai x)) (F1_adj x) (V_low (hard := hard) x M).2
  have l₀ (M : ℕ) := (V_low (hard := hard) y M).1
  have l₁ (M : ℕ) := (V_low (hard := hard) y M).2
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := V_bil (low_sh2 y).1 (F0_sh y) l₀ r₀ M
    rwa [ten_mul, one_mul] at this
  · have := V_bil (low_sh2 y).2 (F1_sh y) l₁ r₁ M
    rwa [ten_mul, one_mul] at this
  · have := V_bil (low_sh2 y).2 (F1_sh y) l₁ r₀ M
    rwa [ten_mul, one_mul, mul_one] at this
  · have := V_bil (low_sh2 y).1 (F0_sh y) l₀ r₁ M
    rwa [ten_mul, one_mul, mul_one] at this

omit [Fintype X] in
theorem F_products (x y : X) :
    F0d hard x * F0 hard y + F1d hard x * F1 hard y = Cd hard x * C hard y + Sd hard x * S hard y ∧
    F0d hard x * F1 hard y + F1d hard x * F0 hard y = Cd hard x * C hard y - Sd hard x * S hard y ∧
    F0d hard x * F0 hard y - F1d hard x * F1 hard y =
      Complex.I • (Cd hard x * S hard y - Sd hard x * C hard y) := by
  have hI := Complex.I_mul_I
  have hr := rt_sq
  unfold F0d F0 F1d F1
  refine ⟨?_, ?_, ?_⟩ <;>
  · refine ent_ext fun p q => ?_
    simp only [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_sub, sub_mul, smul_add, smul_sub,
      ent_add, ent_sub, ent_smul]
    generalize ent (Cd hard x * C hard y) p q = a
    generalize ent (Sd hard x * S hard y) p q = b
    generalize ent (Cd hard x * S hard y) p q = c
    generalize ent (Sd hard x * C hard y) p q = d
    first
    | linear_combination (2 * a - 2 * Complex.I * Complex.I * b) * hr - b * hI
    | linear_combination (2 * a + 2 * Complex.I * Complex.I * b) * hr + b * hI
    | linear_combination (2 * Complex.I * c - 2 * Complex.I * d) * hr

/-- The exact form of the folded bilinears. -/
theorem V_K2 (x y : X) (M : ℕ) : mat hard M M (K2 hard x y) * V hard M =
    V hard M * mat hard M M (Cd hard x * C hard y + Sd hard x * S hard y) := by
  obtain ⟨h₁, h₂, _, _⟩ := V_four (hard := hard) x y M
  rw [K2, mat_add, Matrix.add_mul, h₁, h₂, ← Matrix.mul_add, ← mat_add, (F_products x y).1]

theorem V_E2 (x y : X) (M : ℕ) : mat hard M M (E2 hard x y) * V hard M =
    V hard M * mat hard M M (Cd hard x * C hard y - Sd hard x * S hard y) := by
  obtain ⟨_, _, h₁, h₂⟩ := V_four (hard := hard) x y M
  rw [E2, mat_add, Matrix.add_mul, h₁, h₂, ← Matrix.mul_add, ← mat_add, (F_products x y).2.1]

theorem V_Del (x : X) (M : ℕ) : mat hard M M (Del hard x) * V hard M =
    V hard M * mat hard M M (Complex.I • (Cd hard x * S hard x - Sd hard x * C hard x)) := by
  obtain ⟨h₁, h₂, _, _⟩ := V_four (hard := hard) x x M
  change mat hard M M (ten (rai hard x * low hard x) 1 - ten 1 (rai hard x * low hard x)) * _ = _
  rw [mat_sub, Matrix.sub_mul, h₁, h₂, ← Matrix.mul_sub, ← mat_sub, (F_products x x).2.2]

/-- The folded number operators are diagonal at every site. -/
theorem Cd_C (x : X) : Cd hard x * C hard x = ten (nu hard x) 1 ∧
    Sd hard x * S hard x = ten 1 (nu hard x) := by
  unfold Cd C Sd S A0 A1 B0 B1
  cases hx : hard x
  · simp only [Bool.false_eq_true, if_false, add_zero, ten_mul, one_mul]
    exact ⟨rfl, rfl⟩
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hard_facts hx
    have e : rai hard x * low hard x = nu hard x := rfl
    have n₂ : nu hard x * nu hard x = nu hard x := by
      conv_lhs => rw [nu, mul_assoc]
      change rai hard x * (low hard x * nu hard x) = _
      rw [h₃, e]
    simp only [if_true, mul_add, add_mul, ten_mul, mul_sub, sub_mul, mul_one, one_mul, h₃, h₄, h₅, h₆,
      n₂, e, sub_self, sub_zero, ten_zero_left, ten_zero_right, add_zero, zero_add]
    rw [← ten_add_right, ← ten_add_left, sub_add_cancel]
    exact ⟨rfl, rfl⟩

end Bec.Soft

#print axioms Bec.Soft.V_K2
#print axioms Bec.Soft.V_E2
#print axioms Bec.Soft.V_Del
#print axioms Bec.Soft.Cd_C
