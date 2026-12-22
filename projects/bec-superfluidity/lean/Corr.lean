import FlowMain

/-! Correlation inequalities for hard-core sites on a finite graph. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.Corr

open LocalFold ProductFold OccupationFold BondSupport SiteAlgebra Cone Kernel TraceDerivatives
  Gibbs PhysicalPhase Pairing FoldMap GibbsPath Flow

variable {X : Type} [Fintype X] [DecidableEq X]

/-! ### Positive operators -/

theorem trace_exp_mul_star_nonneg {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (D : Matrix n n ℂ) :
    0 ≤ (trace (NormedSpace.exp A * (Dᴴ * D))).re := by
  have half : NormedSpace.exp A =
      NormedSpace.exp ((1 / 2 : ℝ) • A) * NormedSpace.exp ((1 / 2 : ℝ) • A) := by
    have h₁ := NormedSpace.exp_add_of_commute (Commute.refl ((1 / 2 : ℝ) • A))
    rw [← add_smul, add_halves, one_smul] at h₁
    exact h₁
  have herm : (NormedSpace.exp ((1 / 2 : ℝ) • A))ᴴ = NormedSpace.exp ((1 / 2 : ℝ) • A) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hA.eq, star_trivial]
  set P := NormedSpace.exp ((1 / 2 : ℝ) • A)
  have h : trace (NormedSpace.exp A * (Dᴴ * D)) = trace ((D * P)ᴴ * (D * P)) := by
    rw [half, Matrix.conjTranspose_mul, herm]
    calc trace (P * P * (Dᴴ * D)) = trace (P * (P * (Dᴴ * D))) := by rw [mul_assoc]
      _ = trace ((P * (Dᴴ * D)) * P) := Matrix.trace_mul_comm _ _
      _ = trace (P * Dᴴ * (D * P)) := by simp only [mul_assoc]
  rw [h]
  exact (Complex.le_def.mp (Matrix.posSemidef_conjTranspose_mul_self (D * P)).trace_nonneg).1

section

variable {w : X → X → ℝ} (v : X → ℝ) {β : ℝ}

/-- Off-diagonal hard-core correlations are at most one half. -/
theorem corr_le_half (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x)
    {x y : X} (hxy : x ≠ y) : corr w v β x y ≤ 1 / 2 := by
  have hZ := trace_exp_eq v hb hw
  have hM := gen_isHermitian w v β hs
  have h₁ := trace_exp_mul_star_nonneg hM (annihilate x - annihilate y)
  have h₂ := trace_exp_mul_star_nonneg hM (annihilate x - annihilate y)ᴴ
  have e₁ : (annihilate x - annihilate y)ᴴ * (annihilate x - annihilate y) =
      hop x x + hop y y - hop x y - hop y x := by
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, hop]
    abel
  have e₂ : ((annihilate x - annihilate y)ᴴ)ᴴ * (annihilate x - annihilate y)ᴴ =
      (1 - hop x x) + (1 - hop y y) - hop x y - hop y x := by
    rw [Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, annihilate_anti,
      annihilate_comm x y hxy, annihilate_comm y x hxy.symm]
    abel
  rw [e₁] at h₁
  rw [e₂] at h₂
  simp only [mul_sub, mul_add, mul_one, trace_sub, trace_add] at h₁ h₂
  change 0 ≤ (F (gen w v β) x x + F (gen w v β) y y - F (gen w v β) x y - F (gen w v β) y x).re at h₁
  change 0 ≤ (trace _ - F (gen w v β) x x + (trace _ - F (gen w v β) y y) -
    F (gen w v β) x y - F (gen w v β) y x).re at h₂
  rw [corr_symm v hb hw hs] at *
  simp only [F_eq_corr v hb hw, hZ.1, ← Complex.ofReal_sub, ← Complex.ofReal_add,
    Complex.ofReal_re, corr_symm v hb hw hs x y] at h₁ h₂
  have h : corr w v β y x * Z w v β ≤ 1 / 2 * Z w v β := by linarith
  exact le_of_mul_le_mul_right h hZ.2

/-! ### Nonnegative operators in the folded basis -/

theorem psi_gen (hd : ∀ x, w x x = 0) :
    psi (double (gen w v β)) = taggedTwist (siteDiagonal v β) (wt w β) (fun _ _ _ => 0) := by
  have h := physicalGenerator w v (fun _ _ => 0) β 0 hd
  simp only [mul_zero] at h
  rw [psi_double, gen, map_smul, h]
  rfl

theorem bond_nn (t : Tag X) : Nn (bond t) := fun p q => by
  rcases bond_entries t p q with h | h
  · exact h.symm.le
  · rw [h]
    exact zero_le_one

theorem psi_gen_metzler (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0) :
    Metzler (psi (double (gen w v β))) := by
  rw [psi_gen v hd]
  have e : taggedTwist (siteDiagonal v β) (wt w β) (fun _ _ _ => 0) =
      (Matrix.diagonal fun p => (siteDiagonal v β p : ℂ)) + ∑ t, (wt w β t : ℂ) • bond t := by
    ext p q
    simp [taggedTwist, Matrix.add_apply, Matrix.diagonal_apply, Matrix.sum_apply]
  rw [e]
  exact (Metzler.diagonal _).add (Metzler.sum _ fun t _ =>
    (bond_nn t).metzler.smul (mul_nonneg hb (hw _ _)))

theorem expect_nonneg (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0)
    {T : DoubleOp X} (hT : Nn (psi T)) :
    0 ≤ trace (NormedSpace.exp (double (gen w v β)) * T) := by
  rw [← trace_psi, map_mul]
  have hψ : Continuous (psi : DoubleOp X → ProductFold.Op X) :=
    (psi : DoubleOp X →ₐ[ℂ] ProductFold.Op X).toLinearMap.continuous_of_finiteDimensional
  have he : psi (NormedSpace.exp (double (gen w v β))) = NormedSpace.exp (psi (double (gen w v β))) :=
    NormedSpace.map_exp (psi : DoubleOp X →ₐ[ℂ] ProductFold.Op X).toRingHom hψ _
  rw [he]
  exact ((psi_gen_metzler v hb hw hd).exp.mul hT).trace

/-- The product inequality at a hard-core intermediate site. -/
theorem corr_mul_le (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0)
    {x y u : X} (hxy : x ≠ y) (huy : u ≠ y) :
    corr w v β x u * corr w v β u y ≤ corr w v β x y := by
  have hZ := trace_exp_eq v hb hw
  have hA := charge_gen w v β
  have hn : Nn (psi ((doubleHop x y - cross x y) * (1 + exchange u))) := by
    rw [map_mul, map_sub, map_add, map_one, psi_hop hxy, psi_cross hxy, psi_exchange]
    have e : bond (false, x, y) + bond (true, x, y) - (bond (false, x, y) - bond (true, x, y)) =
        (2 : ℂ) • bond (true, x, y) := by
      rw [two_smul]
      abel
    rw [e]
    refine ((bond_nn _).smul (by norm_num)).mul fun p q => ?_
    rw [Matrix.add_apply, Matrix.one_apply, Matrix.diagonal_apply]
    by_cases h : p = q
    · rw [if_pos h, if_pos h]
      have := neg_abs_le (mval (p u))
      have h' := mval_abs (p u)
      have : (0 : ℝ) ≤ 1 + mval (p u) := by linarith
      simpa using Complex.zero_le_real.mpr this
    · simp [h]
  have h := expect_nonneg v hb hw hd hn
  have h₂ (a b : X) : trace (NormedSpace.exp (gen w v β) *
      ((annihilate a)ᴴ * (annihilate b)ᴴ)) = 0 :=
    trace_charge hA ((charge_annihilate a).star.mul (charge_annihilate b).star) (by norm_num)
  have h₃ (a : X) : trace (NormedSpace.exp (gen w v β) * (annihilate a)ᴴ) = 0 :=
    trace_charge hA (charge_annihilate a).star (by norm_num)
  have h₄ (a b c : X) : trace (NormedSpace.exp (gen w v β) *
      ((annihilate a)ᴴ * annihilate b * (annihilate c)ᴴ)) = 0 :=
    trace_charge hA (((charge_annihilate a).star.mul (charge_annihilate b)).mul
      (charge_annihilate c).star) (by norm_num)
  have e : trace (NormedSpace.exp (double (gen w v β)) *
      ((doubleHop x y - cross x y) * (1 + exchange u))) =
      2 * (trace (NormedSpace.exp (gen w v β)) * F (gen w v β) x y -
        F (gen w v β) x u * Fr (gen w v β) u y) := by
    rw [double_exp]
    change trace (tensor (NormedSpace.exp (gen w v β)) (NormedSpace.exp (gen w v β)) * _) = _
    unfold doubleHop exchange cross hop
    simp only [mul_add, mul_sub, sub_mul, add_mul, mul_one, trace_add, trace_sub, tensor_mul,
      one_mul, trace_tensor, h₂, h₃, h₄, zero_mul, mul_zero, add_zero, zero_add]
    unfold F Fr hop
    ring
  rw [e, Fr_eq, if_neg huy, hZ.1, F_eq_corr v hb hw, F_eq_corr v hb hw, F_eq_corr v hb hw] at h
  have h' : 0 ≤ 2 * (Z w v β * (corr w v β x y * Z w v β) -
      corr w v β x u * Z w v β * (corr w v β u y * Z w v β)) := by
    rw [← Complex.zero_le_real]
    push_cast at h ⊢
    exact h
  have h'' : 0 ≤ Z w v β ^ 2 * (corr w v β x y - corr w v β x u * corr w v β u y) := by nlinarith
  linarith [(mul_nonneg_iff_of_pos_left (pow_pos hZ.2 2)).mp h'']

/-! ### Cost of a flow -/

theorem double_expect_nonneg (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0)
    {T : DoubleOp X} (hT : Nn (psi T)) :
    0 ≤ (doubledExpect (hamiltonian w v (fun _ _ => 0) 0) β T).re := by
  have hZ := trace_exp_eq v hb hw
  have h := expect_nonneg v hb hw hd hT
  rw [double_exp] at h
  unfold doubledExpect
  rw [heat_eq, hZ.1, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  exact div_nonneg (Complex.le_def.mp h).1 (sq_nonneg _)

theorem double_expect_hop (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (x y : X) :
    (doubledExpect (hamiltonian w v (fun _ _ => 0) 0) β (doubleHop x y)).re =
      2 * corr w v β x y := by
  have hZ := trace_exp_eq v hb hw
  have h := trace_double (gen w v β) (hop x y)
  rw [double_exp] at h
  unfold doubledExpect
  rw [heat_eq]
  change (trace (tensor _ _ * doubleHop x y) / _).re = _
  have h' : trace (tensor (NormedSpace.exp (gen w v β)) (NormedSpace.exp (gen w v β)) *
      doubleHop x y) = 2 * trace (NormedSpace.exp (gen w v β)) * F (gen w v β) x y := h
  rw [h', hZ.1, F_eq_corr v hb hw, ← Complex.ofReal_pow, Complex.div_ofReal_re]
  have hne := hZ.2.ne'
  have : (2 * (Z w v β : ℂ) * ((corr w v β x y * Z w v β : ℝ) : ℂ)).re =
      2 * Z w v β * (corr w v β x y * Z w v β) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [this]
  field_simp

theorem flowCost_nonneg (j : X → X → X → ℝ) (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y)
    (hd : ∀ x, w x x = 0) : 0 ≤ flowCost w v β j := by
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
  by_cases h : x = y
  · subst y
    rw [hd, zero_mul]
  refine mul_nonneg (hw x y) (double_expect_nonneg v hb hw hd fun p q => ?_)
  rw [psi_quarter, psi_hop h]
  exact mul_nonneg (Complex.zero_le_real.mpr (sq_nonneg _))
    (add_nonneg (bond_nn _ p q) (bond_nn _ p q))

/-- The midpoint cost is controlled by the size of the anchor weights. -/
theorem flowCost_le (j : X → X → X → ℝ) (K : X → X → ℝ) (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y)
    (hd : ∀ x, w x x = 0) (hK : ∀ x y, w x y ≠ 0 → ∑ u, |coef w v β j u x y| ≤ K x y) :
    flowCost w v β j ≤ ∑ x, ∑ y, w x y * (K x y ^ 2 * (2 * corr w v β x y)) := by
  refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
  by_cases h₀ : w x y = 0
  · rw [h₀, zero_mul, zero_mul]
  have h : x ≠ y := by
    rintro rfl
    exact h₀ (hd x)
  refine mul_le_mul_of_nonneg_left ?_ (hw x y)
  have hbv (p : Spin X) : |bval w v β j x y p| ≤ K x y := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun u _ => ?_).trans (hK x y h₀))
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (mval_abs _)
  have hn : Nn (psi (((K x y ^ 2 : ℝ) : ℂ) • doubleHop x y - (1 / 4 : ℂ) •
      antiComm (anchorOp w v β j x y) (antiComm (anchorOp w v β j x y) (doubleHop x y)))) := by
    intro p q
    rw [map_sub, map_smul, Matrix.sub_apply, psi_quarter, Matrix.smul_apply, psi_hop h,
      smul_eq_mul, ← sub_mul, ← Complex.ofReal_sub]
    refine mul_nonneg (Complex.zero_le_real.mpr (sub_nonneg.mpr ?_))
      (add_nonneg (bond_nn _ p q) (bond_nn _ p q))
    have h₁ := abs_le.mp (hbv p)
    have h₂ := abs_le.mp (hbv q)
    unfold mid
    exact sq_le_sq' (by linarith) (by linarith)
  have h' := double_expect_nonneg v hb hw hd hn
  have e : doubledExpect (hamiltonian w v (fun _ _ => 0) 0) β (((K x y ^ 2 : ℝ) : ℂ) • doubleHop x y -
      (1 / 4 : ℂ) • antiComm (anchorOp w v β j x y) (antiComm (anchorOp w v β j x y) (doubleHop x y))) =
      ((K x y ^ 2 : ℝ) : ℂ) * doubledExpect (hamiltonian w v (fun _ _ => 0) 0) β (doubleHop x y) -
        doubledExpect (hamiltonian w v (fun _ _ => 0) 0) β ((1 / 4 : ℂ) •
          antiComm (anchorOp w v β j x y) (antiComm (anchorOp w v β j x y) (doubleHop x y))) := by
    unfold doubledExpect
    rw [mul_sub, trace_sub, sub_div, Matrix.mul_smul _ ((K x y ^ 2 : ℝ) : ℂ), trace_smul,
      smul_eq_mul, mul_div_assoc]
  rw [e, Complex.sub_re, Complex.re_ofReal_mul, double_expect_hop v hb hw] at h'
  linarith

/-! ### Relabelling -/

/-- Relabel the sites of an operator. -/
def relabel (σ : Equiv.Perm X) : Challenge.Op X →ₐ[ℂ] Challenge.Op X :=
  (Matrix.reindexAlgEquiv ℂ ℂ (Equiv.arrowCongr σ (Equiv.refl Bool))).toAlgHom

theorem relabel_apply (σ : Equiv.Perm X) (T : Challenge.Op X) (p q : Config X) :
    relabel σ T p q = T (p ∘ σ) (q ∘ σ) := rfl

theorem relabel_trace (σ : Equiv.Perm X) (T : Challenge.Op X) :
    trace (relabel σ T) = trace T :=
  (Equiv.arrowCongr σ (Equiv.refl Bool)).symm.sum_comp fun p => T p p

theorem relabel_annihilate (σ : Equiv.Perm X) (x : X) :
    relabel σ (annihilate x) = annihilate (σ x) := by
  ext p q
  rw [relabel_apply]
  unfold annihilate
  have h : p ∘ σ = Function.update (q ∘ σ) x false ↔ p = Function.update q (σ x) false := by
    rw [← Function.update_comp_eq_of_injective q σ.injective x false]
    exact σ.surjective.injective_comp_right.eq_iff
  simp only [h, Function.comp]

theorem relabel_star (σ : Equiv.Perm X) (T : Challenge.Op X) :
    relabel σ Tᴴ = (relabel σ T)ᴴ := rfl

theorem relabel_hop (σ : Equiv.Perm X) (x y : X) :
    relabel σ (hop x y) = hop (σ x) (σ y) := by
  rw [hop, map_mul, relabel_star, relabel_annihilate, relabel_annihilate]
  rfl

theorem relabel_gen (σ : Equiv.Perm X) (hσ : ∀ x y, w (σ x) (σ y) = w x y)
    (hv : ∀ x, v (σ x) = v x) : relabel σ (gen w v β) = gen w v β := by
  unfold gen hamiltonian
  simp only [map_smul, map_add, map_neg, map_sum, relabel_hop]
  refine congrArg _ (congrArg₂ _ (congrArg _ ?_) ?_)
  · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (Equiv.sum_comp σ _)
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (Equiv.sum_comp σ _)
    rw [hσ]
  · refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (Equiv.sum_comp σ _)
    rw [hv]

theorem F_relabel (σ : Equiv.Perm X) (hσ : ∀ x y, w (σ x) (σ y) = w x y)
    (hv : ∀ x, v (σ x) = v x) (x y : X) :
    F (gen w v β) (σ x) (σ y) = F (gen w v β) x y := by
  unfold F
  rw [← relabel_trace σ (NormedSpace.exp (gen w v β) * hop x y), map_mul, relabel_hop]
  congr 2
  have hc : Continuous (relabel σ : Challenge.Op X → Challenge.Op X) :=
    (relabel σ).toLinearMap.continuous_of_finiteDimensional
  have h : relabel σ (NormedSpace.exp (gen w v β)) = NormedSpace.exp (relabel σ (gen w v β)) :=
    NormedSpace.map_exp (relabel σ).toRingHom hc _
  rw [h, relabel_gen v σ hσ hv]

theorem corr_relabel (σ : Equiv.Perm X) (hσ : ∀ x y, w (σ x) (σ y) = w x y)
    (hv : ∀ x, v (σ x) = v x) (x y : X) :
    corr w v β (σ x) (σ y) = corr w v β x y := by
  have h (x y : X) : corr w v β x y =
      (F (gen w v β) x y / trace (NormedSpace.exp (gen w v β))).re := rfl
  rw [h, h, F_relabel v σ hσ hv]

end

end Bec.Corr

#print axioms Bec.Corr.corr_le_half
#print axioms Bec.Corr.corr_mul_le
#print axioms Bec.Corr.flowCost_le
#print axioms Bec.Corr.corr_relabel
