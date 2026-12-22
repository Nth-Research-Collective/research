import SoftSupport

/-! The quadratic inequality in one sector of fixed total particle number. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator ComplexOrder
open Matrix ChallengeSoft

namespace Bec.Soft

variable {X : Type} [Fintype X] [DecidableEq X] {hard : X → Bool}

/-! ### Challenge blocks as ladder blocks -/

theorem double_eq (T : Config hard → Config hard → ℂ) (T' : Op1 X)
    (h : ∀ p q, T p q = ent T' p.1 q.1) (M : ℕ) :
    block₂ (double T) M = mat hard M M (ten T' 1 + ten 1 T') := by
  ext p q
  rw [block₂, double, mat, ent_add, ent_ten, ent_ten, ent_one, ent_one, h, h]
  congr 1
  · congr 1
    exact if_congr Subtype.ext_iff rfl rfl
  · congr 1
    exact if_congr Subtype.ext_iff rfl rfl

theorem block₂_hop (x y : X) (M : ℕ) :
    block₂ (hard := hard) (double (hop x y)) M = mat hard M M (K2 hard x y) :=
  double_eq _ _ (hop_eq x y) M

theorem block₂_exchange (u : X) (M : ℕ) :
    block₂ (hard := hard) (exchange u) M = mat hard M M (E2 hard u u) := by
  ext p q
  rw [block₂, exchange, mat, E2, ent_add, ent_ten, ent_ten, cre_eq, ann_eq, ann_eq, cre_eq]
  rfl

theorem ham_zero (w : X → X → ℝ) (U v : X → ℝ) (p q : Config hard) :
    ham w U v (fun _ _ => 0) 0 p q = -(∑ x, ∑ y, (w x y : ℂ) * hop x y p q) +
      if p = q then (energy U v p : ℂ) else 0 := by
  simp [ham]

def hopSum (hard : X → Bool) (c : X → X → ℝ) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ x, ∑ y, (c x y : ℂ) • mat hard M M (K2 hard x y)

def en2 (U v : X → ℝ) {M : ℕ} (p : Sector₂ hard M) : ℝ := energy U v p.1.1 + energy U v p.1.2

theorem block₂_ham (w : X → X → ℝ) (U v : X → ℝ) (M : ℕ) :
    block₂ (hard := hard) (double (ham w U v (fun _ _ => 0) 0)) M =
      -hopSum hard w M + diagonal fun p => (en2 U v p : ℂ) := by
  ext p q
  have hK (x y : X) : mat hard M M (K2 hard x y) p q = double (hop x y) p.1 q.1 := by
    rw [← block₂_hop]
    rfl
  rw [block₂, double, ham_zero, ham_zero, Matrix.add_apply, Matrix.neg_apply, hopSum,
    Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, hK, double, mul_add,
    Finset.sum_add_distrib, add_mul, neg_mul, Finset.sum_mul, Finset.mul_sum, mul_neg]
  have e : p = q ↔ p.1.1 = q.1.1 ∧ p.1.2 = q.1.2 := by rw [Subtype.ext_iff, Prod.ext_iff]
  have h₁ : (if p.1.1 = q.1.1 then (energy U v p.1.1 : ℂ) else 0) * (if p.1.2 = q.1.2 then 1 else 0) +
      (if p.1.1 = q.1.1 then 1 else 0) * (if p.1.2 = q.1.2 then (energy U v p.1.2 : ℂ) else 0) =
      if p = q then (en2 U v p : ℂ) else 0 := by
    by_cases a : p.1.1 = q.1.1 <;> by_cases b : p.1.2 = q.1.2 <;> simp [e, a, b, en2]
  rw [← h₁]
  have r₁ : ∑ x, ∑ y, (if p.1.1 = q.1.1 then (1 : ℂ) else 0) * ((w x y : ℂ) * hop x y p.1.2 q.1.2) =
      ∑ x, ∑ y, (w x y : ℂ) * ((if p.1.1 = q.1.1 then 1 else 0) * hop x y p.1.2 q.1.2) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have r₂ : ∑ x, ∑ y, (w x y : ℂ) * hop x y p.1.1 q.1.1 * (if p.1.2 = q.1.2 then 1 else 0) =
      ∑ x, ∑ y, (w x y : ℂ) * (hop x y p.1.1 q.1.1 * (if p.1.2 = q.1.2 then 1 else 0)) :=
    Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [r₁, r₂]
  ring

/-! ### Diagonal operators -/

theorem mat_n0 (x : X) (M : ℕ) : mat hard M M (ten (nu hard x) 1) =
    diagonal fun p => ((p.1.1.1 x : ℕ) : ℂ) := by
  ext p q
  rw [mat, ent_ten, ent_nu, ent_one, Matrix.diagonal_apply]
  have e : p = q ↔ (occ p).1 = (occ q).1 ∧ (occ p).2 = (occ q).2 := by
    rw [← occ_injective.eq_iff, Prod.ext_iff]
  have h1 := q.1.1.2 x
  by_cases a : (occ p).1 = (occ q).1 <;> by_cases b : (occ p).2 = (occ q).2 <;> simp [e, a, b]
  rw [show p.1.1.1 = (occ p).1 from rfl, a]
  split_ifs with hx h
  · have : (occ q).1 x = 1 := by
      have := h1 hx
      change (occ q).1 x ≤ 1 at this
      omega
    simp [this]
  · have : (occ q).1 x = 0 := by
      have := h1 hx
      change (occ q).1 x ≤ 1 at this
      omega
    simp [this]
  · rfl

theorem mat_n1 (x : X) (M : ℕ) : mat hard M M (ten 1 (nu hard x)) =
    diagonal fun p => ((p.1.2.1 x : ℕ) : ℂ) := by
  ext p q
  rw [mat, ent_ten, ent_nu, ent_one, Matrix.diagonal_apply]
  have e : p = q ↔ (occ p).1 = (occ q).1 ∧ (occ p).2 = (occ q).2 := by
    rw [← occ_injective.eq_iff, Prod.ext_iff]
  have h1 := q.1.2.2 x
  by_cases a : (occ p).1 = (occ q).1 <;> by_cases b : (occ p).2 = (occ q).2 <;> simp [e, a, b]
  rw [show p.1.2.1 = (occ p).2 from rfl, b]
  split_ifs with hx h
  · have : (occ q).2 x = 1 := by
      have := h1 hx
      change (occ q).2 x ≤ 1 at this
      omega
    simp [this]
  · have : (occ q).2 x = 0 := by
      have := h1 hx
      change (occ q).2 x ≤ 1 at this
      omega
    simp [this]
  · rfl

/-- Site total and site difference. -/
def Tt (hard : X → Bool) (x : X) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  diagonal fun p => ((p.1.1.1 x : ℕ) : ℂ) + ((p.1.2.1 x : ℕ) : ℂ)
def Dt (hard : X → Bool) (x : X) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  diagonal fun p => ((p.1.1.1 x : ℕ) : ℂ) - ((p.1.2.1 x : ℕ) : ℂ)

theorem mat_K2_self (x : X) (M : ℕ) : mat hard M M (K2 hard x x) = Tt hard x M := by
  change mat hard M M (ten (nu hard x) 1 + ten 1 (nu hard x)) = _
  rw [mat_add, mat_n0, mat_n1, diagonal_add]
  rfl

theorem mat_Del (x : X) (M : ℕ) : mat hard M M (Del hard x) = Dt hard x M := by
  rw [Del, mat_sub, mat_n0, mat_n1, diagonal_sub]
  rfl

theorem mat_CC_add (x : X) (M : ℕ) :
    mat hard M M (Cd hard x * C hard x + Sd hard x * S hard x) = Tt hard x M := by
  rw [(Cd_C x).1, (Cd_C x).2, ← mat_K2_self]
  rfl

theorem mat_CC_sub (x : X) (M : ℕ) :
    mat hard M M (Cd hard x * C hard x - Sd hard x * S hard x) = Dt hard x M := by
  rw [(Cd_C x).1, (Cd_C x).2, ← mat_Del]
  rfl

/-- The repulsion strength that acts, divided by four. -/
def rep (hard : X → Bool) (U : X → ℝ) (x : X) : ℝ := if hard x then 0 else U x / 4

theorem energy_diag (U v : X → ℝ) (M : ℕ) :
    (diagonal fun p : Sector₂ hard M => (en2 U v p : ℂ)) =
      ∑ x, ((rep hard U x : ℂ) • (Tt hard x M * Tt hard x M + Dt hard x M * Dt hard x M -
        (2 : ℂ) • Tt hard x M) + (v x : ℂ) • Tt hard x M) := by
  have h (x : X) : ((rep hard U x : ℂ) • (Tt hard x M * Tt hard x M + Dt hard x M * Dt hard x M -
        (2 : ℂ) • Tt hard x M) + (v x : ℂ) • Tt hard x M) = diagonal fun p =>
      (((U x / 2 * ((p.1.1.1 x : ℝ) * ((p.1.1.1 x : ℝ) - 1)) + v x * (p.1.1.1 x : ℝ)) +
        (U x / 2 * ((p.1.2.1 x : ℝ) * ((p.1.2.1 x : ℝ) - 1)) + v x * (p.1.2.1 x : ℝ)) : ℝ) : ℂ) := by
    unfold Tt Dt
    rw [diagonal_mul_diagonal, diagonal_mul_diagonal, diagonal_add, ← diagonal_smul, diagonal_sub,
      ← diagonal_smul, ← diagonal_smul, diagonal_add]
    congr 1
    funext p
    simp only [Pi.smul_apply, smul_eq_mul]
    unfold rep
    split_ifs with hx
    · have h₁ := p.1.1.2 x hx
      have h₂ := p.1.2.2 x hx
      have e₁ : (p.1.1.1 x : ℝ) * ((p.1.1.1 x : ℝ) - 1) = 0 := by
        interval_cases p.1.1.1 x <;> simp
      have e₂ : (p.1.2.1 x : ℝ) * ((p.1.2.1 x : ℝ) - 1) = 0 := by
        interval_cases p.1.2.1 x <;> simp
      rw [e₁, e₂]
      push_cast
      ring
    · push_cast
      ring
  rw [Finset.sum_congr rfl fun x _ => h x]
  ext p q
  rw [Matrix.sum_apply, Matrix.diagonal_apply]
  simp only [Matrix.diagonal_apply]
  split_ifs
  · rw [en2, energy, energy, ← Finset.sum_add_distrib, Complex.ofReal_sum]
  · simp

/-! ### Change of basis -/

def cj (hard : X → Bool) (M : ℕ) :
    Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ →ₐ[ℂ] Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  AlgHom.ofLinearMap
    { toFun := fun T => (V hard M)ᴴ * T * V hard M
      map_add' := fun S T => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c T => by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl }
    (by change (V hard M)ᴴ * 1 * V hard M = 1; rw [Matrix.mul_one, V_unitary])
    (by
      intro S T
      change (V hard M)ᴴ * (S * T) * V hard M = (V hard M)ᴴ * S * V hard M * ((V hard M)ᴴ * T * V hard M)
      calc _ = (V hard M)ᴴ * S * (V hard M * (V hard M)ᴴ) * T * V hard M := by
            rw [V_unitary', Matrix.mul_one, Matrix.mul_assoc (V hard M)ᴴ S T]
        _ = _ := by simp only [Matrix.mul_assoc])

theorem cj_apply (M : ℕ) (T : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    cj hard M T = (V hard M)ᴴ * T * V hard M := rfl

theorem cj_of {M : ℕ} {T T' : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ}
    (h : T * V hard M = V hard M * T') : cj hard M T = T' := by
  rw [cj_apply, Matrix.mul_assoc, h, ← Matrix.mul_assoc, V_unitary, Matrix.one_mul]

theorem trace_cj (M : ℕ) (T : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    trace (cj hard M T) = trace T := by
  rw [cj_apply, trace_mul_cycle, V_unitary', Matrix.one_mul]

theorem exp_cj (M : ℕ) (A : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    cj hard M (NormedSpace.exp A) = NormedSpace.exp (cj hard M A) := by
  refine cj_of ?_
  refine (exp_intertwine ?_).symm
  rw [cj_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, V_unitary', Matrix.one_mul]

theorem trace_exp_cj (M : ℕ) (A T : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    trace (NormedSpace.exp (cj hard M A) * cj hard M T) = trace (NormedSpace.exp A * T) := by
  rw [← exp_cj, ← map_mul, trace_cj]

theorem pair_cj (M : ℕ) (A Y W : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ) :
    Pairing.pair (cj hard M A) (cj hard M Y) (cj hard M W) = Pairing.pair A Y W := by
  have h := Kernel.map_kernel ((cj hard M).restrictScalars ℝ) A Y
  change cj hard M _ = TraceDerivatives.kernel (cj hard M A) (cj hard M A) (cj hard M Y) at h
  unfold Pairing.pair
  rw [← h, ← map_mul, trace_cj]

theorem cj_K2 (x y : X) (M : ℕ) : cj hard M (mat hard M M (K2 hard x y)) =
    mat hard M M (Cd hard x * C hard y + Sd hard x * S hard y) := cj_of (V_K2 x y M)
theorem cj_E2 (x y : X) (M : ℕ) : cj hard M (mat hard M M (E2 hard x y)) =
    mat hard M M (Cd hard x * C hard y - Sd hard x * S hard y) := cj_of (V_E2 x y M)
theorem cj_exchange (u : X) (M : ℕ) : cj hard M (mat hard M M (E2 hard u u)) = Dt hard u M := by
  rw [cj_E2, mat_CC_sub]
theorem cj_Tt (x : X) (M : ℕ) : cj hard M (Tt hard x M) = Tt hard x M := by
  rw [← mat_K2_self, cj_K2, mat_CC_add, mat_K2_self]
theorem cj_Dt (x : X) (M : ℕ) : cj hard M (Dt hard x M) =
    Complex.I • mat hard M M (Cd hard x * S hard x - Sd hard x * C hard x) := by
  rw [← mat_Del]
  exact cj_of (V_Del x M)

/-! ### The folded generator -/

variable (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ)

def A2 (hard : X → Bool) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  (-β : ℂ) • block₂ (double (ham w U v (fun _ _ => 0) 0)) M

/-- The part of the folded generator without hopping between sites. -/
def rest (hard : X → Bool) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ x, (((β * rep hard U x : ℝ) : ℂ) •
      (mat hard M M (Cd hard x * S hard x * (Cd hard x * S hard x)) +
        mat hard M M (Sd hard x * C hard x * (Sd hard x * C hard x)) -
        mat hard M M (Cd hard x * S hard x * (Sd hard x * C hard x) +
          Sd hard x * C hard x * (Cd hard x * S hard x))) -
    ((β * rep hard U x : ℝ) : ℂ) • (Tt hard x M * Tt hard x M - (2 : ℂ) • Tt hard x M) -
    ((β * v x : ℝ) : ℂ) • Tt hard x M)

theorem CS_sh (x : X) : Sh hard (Cd hard x * S hard x) 0 0 ∧ Sh hard (Sd hard x * C hard x) 0 0 := by
  have h₁ : Sh hard (Cd hard x) 0 1 := by
    unfold Cd
    split_ifs
    · exact ((Sh1.rai x).ten (Sh1.one.sub (Sh1.nu' x))).add ((Sh1.nu' x).ten (Sh1.rai x))
    · exact (Sh1.rai x).ten Sh1.one
  have h₂ : Sh hard (Sd hard x) 0 1 := by
    unfold Sd
    split_ifs
    · exact ((Sh1.one.sub (Sh1.nu' x)).ten (Sh1.rai x)).add ((Sh1.rai x).ten (Sh1.nu' x))
    · exact Sh1.one.ten (Sh1.rai x)
  exact ⟨(h₁.mul (S_sh x)).cancel, (h₂.mul (C_sh x)).cancel⟩

theorem cj_A2 (M : ℕ) : cj hard M (A2 w U v β hard M) =
    (∑ x, ∑ y, ((β * w x y : ℝ) : ℂ) •
      mat hard M M (Cd hard x * C hard y + Sd hard x * S hard y)) + rest U v β hard M := by
  have hI := Complex.I_mul_I
  rw [A2, block₂_ham, energy_diag, hopSum, map_smul, map_add, map_neg, map_sum, map_sum, smul_add,
    smul_neg, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib, rest]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [map_smul, cj_K2]
    push_cast
    module
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_add, map_smul, map_smul, map_sub, map_add, map_mul, map_mul, map_smul, cj_Tt, cj_Dt]
    obtain ⟨h₁, h₂⟩ := CS_sh (hard := hard) x
    have e : Complex.I • mat hard M M (Cd hard x * S hard x - Sd hard x * C hard x) *
        Complex.I • mat hard M M (Cd hard x * S hard x - Sd hard x * C hard x) =
        -(mat hard M M (Cd hard x * S hard x * (Cd hard x * S hard x)) +
        mat hard M M (Sd hard x * C hard x * (Sd hard x * C hard x)) -
        mat hard M M (Cd hard x * S hard x * (Sd hard x * C hard x) +
          Sd hard x * C hard x * (Cd hard x * S hard x))) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hI, neg_one_smul, mat_sub, mat_add,
        ← mat_mul _ h₁ (M := M) (by omega), ← mat_mul _ h₂ (M := M) (by omega),
        ← mat_mul _ h₂ (M := M) (by omega), ← mat_mul _ h₁ (M := M) (by omega)]
      noncomm_ring
    rw [e]
    push_cast
    module

end Bec.Soft

#print axioms Bec.Soft.cj_A2
