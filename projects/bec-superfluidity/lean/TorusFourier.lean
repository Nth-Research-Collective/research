import TorusShape
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-! Fourier sums on the torus. -/

noncomputable section

open scoped BigOperators ComplexConjugate Topology
open Filter

namespace Bec.TorusFourier

open Challenge (Torus)

variable {d L : ℕ}

/-- The character `e^{i q·r}`. -/
def chi (q r : Torus d L) : ℂ := ZMod.stdAddChar (∑ i, q i * r i)

theorem chi_exp (q r : Torus d L) : Complex.exp (Complex.I * ((2 * Real.pi / ((L : ℝ) + 3) *
    ∑ i, ((q i).val : ℝ) * (r i).val : ℝ) : ℂ)) = chi q r := by
  have e : (∑ i, q i * r i) = (((∑ i, ((q i).val : ℤ) * (r i).val : ℤ)) : ZMod (L + 3)) := by
    push_cast
    exact Finset.sum_congr rfl fun i _ => by rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [chi, e, ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring

theorem chi_add_left (p q r : Torus d L) : chi (p + q) r = chi p r * chi q r := by
  rw [chi, chi, chi, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, add_mul]

theorem chi_add_right (q r s : Torus d L) : chi q (r + s) = chi q r * chi q s := by
  rw [chi, chi, chi, ← AddChar.map_add_eq_mul, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.add_apply, mul_add]

theorem chi_zero_left (r : Torus d L) : chi 0 r = 1 := by
  simp [chi]

theorem chi_zero_right (q : Torus d L) : chi q 0 = 1 := by
  simp [chi]

theorem chi_neg (q r : Torus d L) : chi q (-r) = conj (chi q r) := by
  have e : (∑ i, q i * (-r) i) = -∑ i, q i * r i := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [Pi.neg_apply, mul_neg]
  rw [chi, chi, e, AddChar.map_neg_eq_conj]

/-- Orthogonality of the characters. -/
theorem chi_sum (r : Torus d L) :
    ∑ q, chi q r = if r = 0 then (Fintype.card (Torus d L) : ℂ) else 0 := by
  split_ifs with h
  · subst h
    simp only [chi_zero_right, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  · obtain ⟨i, hi⟩ : ∃ i, r i ≠ 0 := by
      by_contra hn
      exact h (funext fun i => not_not.mp fun hne => hn ⟨i, hne⟩)
    have hne : chi (Pi.single i 1) r ≠ 1 := by
      have e : (∑ k, (Pi.single i 1 : Torus d L) k * r k) = r i := by
        rw [Finset.sum_eq_single i]
        · rw [Pi.single_eq_same, one_mul]
        · intro k _ hk
          rw [Pi.single_eq_of_ne hk, zero_mul]
        · exact fun hn => absurd (Finset.mem_univ i) hn
      rw [chi, e]
      intro h₁
      exact hi (ZMod.injective_stdAddChar (h₁.trans (AddChar.map_zero_eq_one _).symm))
    have h₁ : chi (Pi.single i 1) r * ∑ q, chi q r = ∑ q, chi q r := by
      rw [Finset.mul_sum]
      calc ∑ q, chi (Pi.single i 1) r * chi q r = ∑ q, chi (Pi.single i 1 + q) r :=
            Finset.sum_congr rfl fun q _ => (chi_add_left _ q r).symm
        _ = _ := Equiv.sum_comp (Equiv.addLeft (Pi.single i 1 : Torus d L)) fun q => chi q r
    have h₂ : (chi (Pi.single i 1) r - 1) * ∑ q, chi q r = 0 := by rw [sub_mul, h₁, one_mul, sub_self]
    exact (mul_eq_zero.mp h₂).resolve_left (sub_ne_zero.mpr hne)

/-- An even function with nonnegative values, largest at the origin, and positive semidefinite. -/
structure Pos (g : Torus d L → ℝ) : Prop where
  nonneg : ∀ r, 0 ≤ g r
  even : ∀ r, g (-r) = g r
  top : ∀ r, g r ≤ g 0
  psd : ∀ c : Torus d L → ℝ, 0 ≤ ∑ x, ∑ y, c x * c y * g (y - x)

/-- These properties pass to limits. -/
theorem Pos.limit {ι : Type} {l : Filter ι} [l.NeBot] {g : ι → Torus d L → ℝ} {g₀ : Torus d L → ℝ}
    (hg : ∀ r, Tendsto (fun i => g i r) l (𝓝 (g₀ r))) (h : ∀ᶠ i in l, Pos (g i)) : Pos g₀ :=
  ⟨fun r => ge_of_tendsto (hg r) (h.mono fun _ hi => hi.nonneg r),
    fun r => tendsto_nhds_unique_of_eventuallyEq (hg (-r)) (hg r) (h.mono fun _ hi => hi.even r),
    fun r => le_of_tendsto_of_tendsto (hg r) (hg 0) (h.mono fun _ hi => hi.top r),
    fun c => ge_of_tendsto (tendsto_finset_sum _ fun x _ => tendsto_finset_sum _ fun y _ =>
      (hg (y - x)).const_mul (c x * c y)) (h.mono fun _ hi => hi.psd c)⟩

/-- `V⁻¹ ∑_r e^{i q·r} g(r)`. -/
def md (g : Torus d L → ℝ) (q : Torus d L) : ℝ :=
  (∑ r, chi q r * (g r : ℂ)).re / Fintype.card (Torus d L)

variable {g : Torus d L → ℝ}

theorem card_pos' : (0 : ℝ) < Fintype.card (Torus d L) := Nat.cast_pos.mpr Fintype.card_pos

theorem F_real (h : Pos g) (q : Torus d L) :
    ∑ r, chi q r * (g r : ℂ) = ((Fintype.card (Torus d L) * md g q : ℝ) : ℂ) := by
  have e : (Fintype.card (Torus d L) * md g q : ℝ) = (∑ r, chi q r * (g r : ℂ)).re := by
    rw [md, mul_div_cancel₀ _ card_pos'.ne']
  rw [e]
  refine (Complex.conj_eq_iff_re.mp ?_).symm
  rw [map_sum]
  calc ∑ r, conj (chi q r * (g r : ℂ)) = ∑ r, chi q (-r) * (g (-r) : ℂ) :=
        Finset.sum_congr rfl fun r _ => by rw [map_mul, Complex.conj_ofReal, chi_neg, h.even]
    _ = _ := Equiv.sum_comp (Equiv.neg (Torus d L)) fun r => chi q r * (g r : ℂ)

theorem md_zero : md g 0 = (∑ r, g r) / Fintype.card (Torus d L) := by
  rw [md]
  simp only [chi_zero_left, one_mul]
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

theorem sum_md (h : Pos g) : ∑ q, md g q = g 0 := by
  have hV := card_pos' (d := d) (L := L)
  have h₁ : ((∑ q, Fintype.card (Torus d L) * md g q : ℝ) : ℂ) =
      ((Fintype.card (Torus d L) * g 0 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc ∑ q, ((Fintype.card (Torus d L) * md g q : ℝ) : ℂ) = ∑ q, ∑ r, chi q r * (g r : ℂ) :=
          Finset.sum_congr rfl fun q _ => (F_real h q).symm
      _ = ∑ r, (∑ q, chi q r) * (g r : ℂ) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => (Finset.sum_mul _ _ _).symm
      _ = _ := by
          simp only [chi_sum, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
          push_cast
          rfl
  have h₂ := Complex.ofReal_injective h₁
  rw [← Finset.mul_sum] at h₂
  exact mul_left_cancel₀ hV.ne' h₂

/-- Parseval. -/
theorem sum_md_sq (h : Pos g) : ∑ q, md g q ^ 2 = (∑ r, g r ^ 2) / Fintype.card (Torus d L) := by
  have hV := card_pos' (d := d) (L := L)
  set V : ℝ := (Fintype.card (Torus d L) : ℝ) with hVd
  have hVc : (Fintype.card (Torus d L) : ℂ) = (V : ℂ) := (Complex.ofReal_natCast _).symm
  have h₁ : ((∑ q, (V * md g q) ^ 2 : ℝ) : ℂ) = ((V * ∑ r, g r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    calc ∑ q, (((V * md g q) ^ 2 : ℝ) : ℂ) =
          ∑ q, ∑ r, ∑ s, chi q (r - s) * ((g r : ℂ) * (g s : ℂ)) := by
          refine Finset.sum_congr rfl fun q _ => ?_
          have e₁ := F_real h q
          have e₂ : (((V * md g q) ^ 2 : ℝ) : ℂ) = (∑ r, chi q r * (g r : ℂ)) *
              conj (∑ s, chi q s * (g s : ℂ)) := by
            rw [e₁, Complex.conj_ofReal]
            push_cast
            rw [hVc]
            ring
          rw [e₂, map_sum, Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
          rw [map_mul, Complex.conj_ofReal, sub_eq_add_neg, chi_add_right, chi_neg]
          ring
      _ = ∑ r, ∑ s, (∑ q, chi q (r - s)) * ((g r : ℂ) * (g s : ℂ)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ => (Finset.sum_mul _ _ _).symm
      _ = _ := by
          simp only [chi_sum, sub_eq_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
            if_true]
          rw [Finset.mul_sum, hVc]
          push_cast
          exact Finset.sum_congr rfl fun r _ => by rw [pow_two]
  have h₂ := Complex.ofReal_injective h₁
  simp only [mul_pow] at h₂
  rw [← Finset.mul_sum, pow_two, mul_assoc] at h₂
  have h₃ := mul_left_cancel₀ hV.ne' h₂
  rw [eq_div_iff hV.ne', ← h₃, mul_comm]

theorem md_nonneg (h : Pos g) (q : Torus d L) : 0 ≤ md g q := by
  have hV := card_pos' (d := d) (L := L)
  have h₁ := h.psd fun x => (chi q x).re
  have h₂ := h.psd fun x => (chi q x).im
  have key : ∑ x, ∑ y, ((chi q x).re * (chi q y).re * g (y - x) + (chi q x).im * (chi q y).im * g (y - x)) =
      Fintype.card (Torus d L) * (∑ r, chi q r * (g r : ℂ)).re := by
    have e (x : Torus d L) : ∑ y, ((chi q x).re * (chi q y).re * g (y - x) +
        (chi q x).im * (chi q y).im * g (y - x)) = (∑ r, chi q r * (g r : ℂ)).re := by
      rw [Complex.re_sum, ← Equiv.sum_comp (Equiv.subRight x) fun r => (chi q r * (g r : ℂ)).re]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Equiv.subRight_apply, sub_eq_add_neg y x, chi_add_right, chi_neg, Complex.re_mul_ofReal,
        Complex.mul_re, Complex.conj_re, Complex.conj_im]
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [Finset.sum_add_distrib] at key
  have h₃ : 0 ≤ (Fintype.card (Torus d L) : ℝ) * (∑ r, chi q r * (g r : ℂ)).re := by
    rw [← key]
    exact add_nonneg h₁ h₂
  exact div_nonneg (nonneg_of_mul_nonneg_right h₃ hV) hV.le

/-- The variance of `g` about `n` is controlled by the other modes. -/
theorem variance_le (h : Pos g) (n : ℝ) :
    (∑ r, (g r - n) ^ 2) / Fintype.card (Torus d L) ≤
      (md g 0 - n) ^ 2 + (⨆ q : {q : Torus d L // q ≠ 0}, md g q.1) * g 0 := by
  classical
  have hV := card_pos' (d := d) (L := L)
  set S := ⨆ q : {q : Torus d L // q ≠ 0}, md g q.1
  have hS (q : Torus d L) (hq : q ≠ 0) : md g q ≤ S :=
    le_ciSup (f := fun q : {q : Torus d L // q ≠ 0} => md g q.1) (Set.finite_range _).bddAbove ⟨q, hq⟩
  have e : (∑ r, (g r - n) ^ 2) / Fintype.card (Torus d L) =
      ∑ q, md g q ^ 2 - 2 * n * md g 0 + n ^ 2 := by
    rw [sum_md_sq h, md_zero]
    have : ∑ r, (g r - n) ^ 2 = ∑ r, g r ^ 2 - 2 * n * ∑ r, g r + Fintype.card (Torus d L) * n ^ 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← nsmul_eq_mul, ← Finset.card_univ,
        ← Finset.sum_const, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    rw [this]
    field_simp
  have h₁ : ∑ q ∈ Finset.univ.erase (0 : Torus d L), md g q ^ 2 ≤
      ∑ q ∈ Finset.univ.erase (0 : Torus d L), S * md g q := by
    refine Finset.sum_le_sum fun q hq => ?_
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (hS q (Finset.ne_of_mem_erase hq)) (md_nonneg h q)
  have h₂ := Finset.add_sum_erase Finset.univ (fun q => md g q ^ 2) (Finset.mem_univ (0 : Torus d L))
  have h₃ := Finset.add_sum_erase Finset.univ (fun q => md g q) (Finset.mem_univ (0 : Torus d L))
  rw [sum_md h] at h₃
  have hS₀ : 0 ≤ S := Real.iSup_nonneg fun q => md_nonneg h q.1
  rw [← Finset.mul_sum] at h₁
  have h₄ : S * ∑ q ∈ Finset.univ.erase (0 : Torus d L), md g q ≤ S * g 0 :=
    mul_le_mul_of_nonneg_left (by linarith [md_nonneg h 0]) hS₀
  rw [e, ← h₂]
  linarith

end Bec.TorusFourier

#print axioms Bec.TorusFourier.variance_le
