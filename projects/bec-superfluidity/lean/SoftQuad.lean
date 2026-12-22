import SoftLevel

/-! The nonnegative quadratic form of bond phases in one sector. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

open Cone SecondVar

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### The part without hopping -/

/-- A matrix that keeps every site total. -/
def Keeps {M : ℕ} (T : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) : Prop :=
  ∀ p q, T p q ≠ 0 → ∀ z, tot (occ p) z = tot (occ q) z

section
variable {M : ℕ} {P Q : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ}

omit [DecidableEq X] in
theorem Keeps.add (hP : Keeps P) (hQ : Keeps Q) : Keeps (P + Q) := fun p q h => by
  by_cases h₁ : P p q = 0
  · exact hQ p q fun h₂ => h (by rw [Matrix.add_apply, h₁, h₂, add_zero])
  · exact hP p q h₁
omit [DecidableEq X] in
theorem Keeps.smul (hP : Keeps P) (c : ℂ) : Keeps (c • P) := fun p q h =>
  hP p q (right_ne_zero_of_mul h)
omit [DecidableEq X] in
theorem Keeps.sub (hP : Keeps P) (hQ : Keeps Q) : Keeps (P - Q) := fun p q h => by
  by_cases h₁ : P p q = 0
  · exact hQ p q fun h₂ => h (by rw [Matrix.sub_apply, h₁, h₂, sub_zero])
  · exact hP p q h₁
theorem Keeps.mul (hP : Keeps P) (hQ : Keeps Q) : Keeps (P * Q) := fun p q h z => by
  rw [Matrix.mul_apply] at h
  obtain ⟨r, _, hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact (hP p r (left_ne_zero_of_mul hr) z).trans (hQ r q (right_ne_zero_of_mul hr) z)
omit [DecidableEq X] in
theorem Keeps.sum {ι : Type} (s : Finset ι) {T : ι → Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ}
    (h : ∀ i, Keeps (T i)) : Keeps (∑ i ∈ s, T i) := fun p q hne => by
  rw [Matrix.sum_apply] at hne
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact h i p q hi
theorem Keeps.diagonal (d : Sector₂ hard M → ℂ) : Keeps (Matrix.diagonal d) := fun p q h z => by
  by_cases e : p = q
  · rw [e]
  · exact absurd (Matrix.diagonal_apply_ne d e) h
end

theorem keeps_CS (x : X) (M : ℕ) : Keeps (mat hard M M (Cd hard x * S hard x)) ∧
    Keeps (mat hard M M (Sd hard x * C hard x)) := by
  constructor <;> intro p q h z
  · obtain ⟨r, h₁, h₂⟩ := exists_mid h
    obtain ⟨a, b⟩ := S_local (occ_good q) h₂
    rw [Cd_adj] at h₁
    obtain ⟨c, d⟩ := C_local (occ_good p) (star_ne_zero.mp h₁)
    have := b.total
    have := d.total
    unfold tot
    by_cases hz : z = x
    · subst hz; omega
    · have := a z hz
      have := c z hz
      omega
  · obtain ⟨r, h₁, h₂⟩ := exists_mid h
    obtain ⟨a, b⟩ := C_local (occ_good q) h₂
    rw [Sd_adj] at h₁
    obtain ⟨c, d⟩ := S_local (occ_good p) (star_ne_zero.mp h₁)
    have := b.total
    have := d.total
    unfold tot
    by_cases hz : z = x
    · subst hz; omega
    · have := a z hz
      have := c z hz
      omega

variable (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ)

theorem rest_keeps (M : ℕ) : Keeps (rest U v β hard M) := by
  refine Keeps.sum _ fun x => ?_
  obtain ⟨k₁, k₂⟩ := keeps_CS (hard := hard) x M
  obtain ⟨h₁, h₂⟩ := CS_sh (hard := hard) x
  rw [mat_add, ← mat_mul _ h₁ (M := M) (by omega), ← mat_mul _ h₂ (M := M) (by omega),
    ← mat_mul _ h₂ (M := M) (by omega), ← mat_mul _ h₁ (M := M) (by omega)]
  have kt : Keeps (Tt hard x M) := Keeps.diagonal _
  exact ((((k₁.mul k₁).add (k₂.mul k₂)).sub ((k₁.mul k₂).add (k₂.mul k₁))).smul _).sub
    (((kt.mul kt).sub (kt.smul _)).smul _) |>.sub (kt.smul _)

theorem mat_nn {T : Op2 X} (h : Pos T) (M : ℕ) : Nn (mat hard M M T) := fun _ _ => h _ _

theorem cross_diag {x : X} (hx : hard x = false) (M : ℕ) :
    mat hard M M (Cd hard x * S hard x * (Sd hard x * C hard x) +
      Sd hard x * C hard x * (Cd hard x * S hard x)) = diagonal fun p =>
      ((2 * (p.1.1.1 x : ℝ) * (p.1.2.1 x : ℝ) + (p.1.1.1 x : ℝ) + (p.1.2.1 x : ℝ) : ℝ) : ℂ) := by
  have h := ccr hard hx
  have e : Cd hard x * S hard x * (Sd hard x * C hard x) +
      Sd hard x * C hard x * (Cd hard x * S hard x) =
      (2 : ℂ) • (ten (nu hard x) 1 * ten 1 (nu hard x)) + ten (nu hard x) 1 + ten 1 (nu hard x) := by
    unfold Cd C Sd S A0 A1 B0 B1
    simp only [hx, Bool.false_eq_true, if_false, add_zero, ten_mul, one_mul, mul_one, h,
      ten_add_left, ten_add_right]
    change ten (nu hard x) (nu hard x) + ten (nu hard x) 1 +
      (ten (nu hard x) (nu hard x) + ten 1 (nu hard x)) = _
    rw [two_smul]
    abel
  have hs : Sh hard (ten 1 (nu hard x)) 0 0 := Sh1.one.ten (Sh1.nu' x)
  rw [e, mat_add, mat_add, mat_smul, ← mat_mul _ hs (M := M) (by omega), mat_n0, mat_n1,
    diagonal_mul_diagonal, ← diagonal_smul, diagonal_add, diagonal_add]
  congr 1
  funext p
  simp only [Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem rest_metzler (hb : 0 ≤ β) (hU : ∀ x, 0 ≤ U x) (M : ℕ) : Metzler (rest U v β hard M) := by
  refine Metzler.sum _ fun x _ => ?_
  obtain ⟨h₁, h₂⟩ := CS_sh (hard := hard) x
  have p₁ : Nn (mat hard M M (Cd hard x * S hard x * (Cd hard x * S hard x))) :=
    mat_nn (((Cd_pos x).mul (S_pos x)).mul ((Cd_pos x).mul (S_pos x))) M
  have p₂ : Nn (mat hard M M (Sd hard x * C hard x * (Sd hard x * C hard x))) :=
    mat_nn (((Sd_pos x).mul (C_pos x)).mul ((Sd_pos x).mul (C_pos x))) M
  have hT : Metzler (-(((β * rep hard U x : ℝ) : ℂ) • (Tt hard x M * Tt hard x M -
      (2 : ℂ) • Tt hard x M)) - ((β * v x : ℝ) : ℂ) • Tt hard x M) := by
    have e : (-(((β * rep hard U x : ℝ) : ℂ) • (Tt hard x M * Tt hard x M -
        (2 : ℂ) • Tt hard x M)) - ((β * v x : ℝ) : ℂ) • Tt hard x M) = diagonal fun p =>
        ((-(β * rep hard U x * (((p.1.1.1 x : ℝ) + (p.1.2.1 x : ℝ)) ^ 2 -
          2 * ((p.1.1.1 x : ℝ) + (p.1.2.1 x : ℝ)))) - β * v x *
          ((p.1.1.1 x : ℝ) + (p.1.2.1 x : ℝ)) : ℝ) : ℂ) := by
      unfold Tt
      rw [diagonal_mul_diagonal, ← diagonal_smul, diagonal_sub, ← diagonal_smul, ← diagonal_smul,
        diagonal_neg, diagonal_sub]
      congr 1
      funext p
      simp only [Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      push_cast
      ring
    rw [e]
    exact Metzler.diagonal _
  rw [sub_sub, sub_eq_add_neg, neg_add, ← sub_eq_add_neg (-_)]
  refine Metzler.add ?_ hT
  cases hx : hard x
  · have hc : 0 ≤ β * rep hard U x := by
      rw [rep, hx]
      exact mul_nonneg hb (div_nonneg (hU x) (by norm_num))
    refine Metzler.smul ?_ hc
    rw [cross_diag hx, sub_eq_add_neg]
    refine (p₁.add p₂).metzler.add ?_
    have := Metzler.diagonal (n := Sector₂ hard M) fun p =>
      -(2 * (p.1.1.1 x : ℝ) * (p.1.2.1 x : ℝ) + (p.1.1.1 x : ℝ) + (p.1.2.1 x : ℝ))
    refine (congrArg Metzler ?_).mp this
    rw [diagonal_neg]
    congr 1
    funext p
    push_cast
    ring
  · have hc : β * rep hard U x = 0 := by rw [rep, hx]; simp
    rw [hc, Complex.ofReal_zero, zero_smul]
    exact Metzler.zero

theorem folded_metzler (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hU : ∀ x, 0 ≤ U x) (M : ℕ) :
    Metzler (cj hard M (A2 w U v β hard M)) := by
  rw [cj_A2]
  refine Metzler.add ?_ (rest_metzler U v β hb hU M)
  exact Metzler.sum _ fun x _ => Metzler.sum _ fun y _ => Metzler.smul
    (mat_nn (((Cd_pos x).mul (C_pos y)).add ((Sd_pos x).mul (S_pos y))) M).metzler
    (mul_nonneg hb (hw x y))

/-! ### The phase quadratic form -/

/-- A function of the bond phase acts bond by bond. -/
theorem folded_mulE (hd : ∀ x, w x x = 0) (α γ : X → X → Occ2 X → Occ2 X → ℝ) (f : ℝ → ℝ)
    (h0 : f 0 = 0) (M : ℕ) (p q : Sector₂ hard M) :
    cj hard M (A2 w U v β hard M) p q * (f (ang hard α γ (occ p) (occ q)) : ℂ) =
      ∑ x, ∑ y, ((β * w x y : ℝ) : ℂ) *
        (mat hard M M (Cd hard x * C hard y) p q * (f (α x y (occ p) (occ q)) : ℂ) +
          mat hard M M (Sd hard x * S hard y) p q * (f (γ x y (occ p) (occ q)) : ℂ)) := by
  rw [cj_A2, Matrix.add_apply, add_mul]
  have hr : rest U v β hard M p q * (f (ang hard α γ (occ p) (occ q)) : ℂ) = 0 := by
    by_cases h : rest U v β hard M p q = 0
    · rw [h, zero_mul]
    · rw [ang_same (rest_keeps U v β M p q h), h0, Complex.ofReal_zero, mul_zero]
  rw [hr, add_zero, Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.smul_apply, smul_eq_mul, mul_assoc, mat_add, Matrix.add_apply, add_mul]
  by_cases hxy : x = y
  · subst hxy
    rw [hd, mul_zero, Complex.ofReal_zero, zero_mul, zero_mul]
  congr 2
  · by_cases h : mat hard M M (Cd hard x * C hard y) p q = 0
    · rw [h, zero_mul, zero_mul]
    · rw [ang_C hxy (bond_C hxy (occ_good p) (occ_good q) h)]
  · by_cases h : mat hard M M (Sd hard x * S hard y) p q = 0
    · rw [h, zero_mul, zero_mul]
    · rw [ang_S hxy (bond_S hxy (occ_good p) (occ_good q) h)]

variable (a : X → X → ℝ) (c : X → X → X → ℝ)

/-- The anchor operator of the bond `(x, y)` with real weights `c u x y`. -/
def anch (hard : X → Bool) (x y : X) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ u, (c u x y : ℂ) • mat hard M M (E2 hard u u)

def ancV (x y : X) (p : Occ2 X) : ℝ := ∑ u, c u x y * ((p.1 u : ℝ) - (p.2 u : ℝ))

theorem cj_anch (x y : X) (M : ℕ) : cj hard M (anch c hard x y M) =
    diagonal fun p => (ancV c x y (occ p) : ℂ) := by
  rw [anch, map_sum]
  ext p q
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [map_smul, cj_exchange, Matrix.smul_apply, Dt, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs
  · rw [ancV, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun u _ => by push_cast; rfl
  · simp

/-- The two first-order operators. -/
def curA (hard : X → Bool) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ x, ∑ y, ((w x y * a x y : ℝ) : ℂ) • mat hard M M (K2 hard x y)
def curB (hard : X → Bool) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ x, ∑ y, (w x y : ℂ) • ((1 / 2 : ℂ) • antiComm (anch c hard x y M) (mat hard M M (E2 hard x y)))
/-- The three second-order operators. -/
def quadA (hard : X → Bool) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ x, ∑ y, ((w x y * a x y ^ 2 : ℝ) : ℂ) • mat hard M M (K2 hard x y)
def quadX (hard : X → Bool) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ x, ∑ y, ((w x y * a x y : ℝ) : ℂ) •
    ((1 / 2 : ℂ) • antiComm (anch c hard x y M) (mat hard M M (E2 hard x y)))
def quadB (hard : X → Bool) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ x, ∑ y, (w x y : ℂ) • ((1 / 4 : ℂ) • antiComm (anch c hard x y M)
    (antiComm (anch c hard x y M) (mat hard M M (K2 hard x y))))

theorem cj_antiComm (M : ℕ) (P Q : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    cj hard M (antiComm P Q) = antiComm (cj hard M P) (cj hard M Q) := by
  rw [antiComm, antiComm, map_add, map_mul, map_mul]

theorem antiComm_diag {n : Type} [Fintype n] [DecidableEq n] (d : n → ℂ) (T : Matrix n n ℂ) (p q : n) :
    antiComm (diagonal d) T p q = (d p + d q) * T p q := by
  rw [antiComm, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  ring

/-- The quadratic inequality in the sector with `M` particles. -/
theorem level_quadratic (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0)
    (hU : ∀ x, 0 ≤ U x) (τ μ : ℝ) (M : ℕ) :
    0 ≤ β * (trace (NormedSpace.exp (A2 w U v β hard M) * (((τ ^ 2 : ℝ) : ℂ) • quadA w a hard M +
        ((2 * τ * μ : ℝ) : ℂ) • quadX w a c hard M + ((μ ^ 2 : ℝ) : ℂ) • quadB w c hard M))).re +
      β ^ 2 * (Pairing.pair (A2 w U v β hard M) ((τ : ℂ) • curA w a hard M + (μ : ℂ) • curB w c hard M)
        ((τ : ℂ) • curA w a hard M + (μ : ℂ) • curB w c hard M)).re := by
  let α : X → X → Occ2 X → Occ2 X → ℝ := fun x y p q =>
    τ * a x y + μ * ((ancV c x y p + ancV c x y q) / 2)
  let γ : X → X → Occ2 X → Occ2 X → ℝ := fun x y p q =>
    τ * a x y - μ * ((ancV c x y p + ancV c x y q) / 2)
  let θ : Sector₂ hard M → Sector₂ hard M → ℝ := fun p q => ang hard α γ (occ p) (occ q)
  have hm := folded_metzler (hard := hard) w U v β hb hw hU M
  have key := second_variation_nonneg hm θ fun p => ang_same fun _ => rfl
  have e₁ : mulE (cj hard M (A2 w U v β hard M)) θ = cj hard M ((β : ℂ) •
      ((τ : ℂ) • curA w a hard M + (μ : ℂ) • curB w c hard M)) := by
    ext p q
    refine (folded_mulE w U v β hd α γ id rfl M p q).trans ?_
    rw [map_smul, map_add, map_smul, map_smul, curA, curB]
    simp only [map_sum, map_smul, cj_antiComm, cj_anch, cj_K2, cj_E2, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sum_apply, antiComm_diag, smul_eq_mul, mat_add, mat_sub,
      Matrix.sub_apply, id_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [α, γ]
    push_cast
    ring
  have e₂ : mulE (cj hard M (A2 w U v β hard M)) (fun p q => θ p q ^ 2) = cj hard M ((β : ℂ) •
      (((τ ^ 2 : ℝ) : ℂ) • quadA w a hard M + ((2 * τ * μ : ℝ) : ℂ) • quadX w a c hard M +
        ((μ ^ 2 : ℝ) : ℂ) • quadB w c hard M)) := by
    ext p q
    refine (folded_mulE w U v β hd α γ (fun t => t ^ 2) (by simp) M p q).trans ?_
    rw [map_smul, map_add, map_add, map_smul, map_smul, map_smul, quadA, quadX, quadB]
    simp only [map_sum, map_smul, cj_antiComm, cj_anch, cj_K2, cj_E2, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sum_apply, antiComm_diag, smul_eq_mul, mat_add, mat_sub,
      Matrix.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    simp only [α, γ]
    push_cast
    ring
  rw [e₁, e₂, trace_exp_cj, pair_cj, Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul,
    Pairing.pair_smul_left, Pairing.pair_smul_right, ← mul_assoc, ← Complex.ofReal_mul,
    Complex.re_ofReal_mul, ← pow_two] at key
  exact key

end Bec.Soft

#print axioms Bec.Soft.level_quadratic
