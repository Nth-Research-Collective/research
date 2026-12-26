import Orthant.Escape
import Orthant.Fluid
import Orthant.Challenge

/-! # The matrix of a network, Lemma 2.3 (completely `S`), and the extra coordinates -/

namespace Orthant
open Finset Filter Topology Net
open scoped NNReal

section matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] (n : Net ℝ ι)

omit [Fintype ι] [DecidableEq ι] in
theorem qq_lin (a : ℝ) (Y Y' : Crd ι → ℝ) (k : ℕ) : qq (fun i => Y i + a * Y' i) k = qq Y k + a * qq Y' k := by
  unfold qq; split_ifs <;> ring
omit [Fintype ι] [DecidableEq ι] in
theorem sig_lin (a : ℝ) (Y Y' : Crd ι → ℝ) (k : ℕ) : sig (fun i => Y i + a * Y' i) k = sig Y k + a * sig Y' k := by
  unfold sig; rw [qq_lin, qq_lin]; ring
omit [DecidableEq ι] in
theorem ds_lin (a : ℝ) (Y Y' : Crd ι → ℝ) (j : ι) : n.ds (fun i => Y i + a * Y' i) j = n.ds Y j + a * n.ds Y' j := by
  unfold Net.ds; rw [sig_lin]; ring
omit [DecidableEq ι] in
theorem row_lin (a : ℝ) (Y Y' : Crd ι → ℝ) (i : Crd ι) : n.row (fun i => Y i + a * Y' i) i = n.row Y i + a * n.row Y' i := by
  cases i with
  | z j =>
    simp only [Net.row, ds_lin, sig_lin, mul_add, sum_add_distrib]
    rw [show ∑ i, n.w j i * (a * n.ds Y' i) = a * ∑ i, n.w j i * n.ds Y' i by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
    ring
  | c =>
    simp only [Net.row, ds_lin, sig_lin, mul_add, sum_add_distrib]
    rw [show ∑ i, n.φ i * (a * n.ds Y' i) = a * ∑ i, n.φ i * n.ds Y' i by
      rw [mul_sum]; exact sum_congr rfl fun i _ => by ring]
    ring
  | s j => exact ds_lin n a Y Y' j
  | _ => simp only [Net.row]; ring

/-- The reflection matrix of a network. -/
noncomputable def Net.mat : Matrix (Crd ι) (Crd ι) ℝ := fun i j => n.row (Pi.single j 1) i

theorem row_eq (Y : Crd ι → ℝ) (i : Crd ι) : n.row Y i = ∑ j, n.mat i j * Y j := by
  let T : (Crd ι → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun Y => n.row Y i
      map_add' := fun Y Y' => by have := row_lin n 1 Y Y' i; simp only [one_mul] at this; exact this
      map_smul' := fun a Y => by
        have h0 : n.row (fun _ => 0) i = 0 := by have := row_lin n (-1) Y Y i; simpa using this
        have := row_lin n a (fun _ => 0) Y i
        rw [h0] at this; simp only [zero_add] at this; exact this }
  have := LinearMap.pi_apply_eq_sum_univ T Y
  change n.row Y i = _ at this
  rw [this]
  refine sum_congr rfl fun j _ => ?_
  rw [smul_eq_mul, mul_comm]
  congr 1
  exact congrArg T (funext fun k => by simp [Pi.single_apply, eq_comm])

/-- The order in which the regulators are chosen: clock, timers, stores and sensors, backlog. -/
def Crd.rk : Crd ι → ℕ
  | .C0 => 0 | .C1 => 0 | .C2 => 0 | .T _ => 1 | .z _ => 2 | .s _ => 2 | .c => 3

omit [Fintype ι] in
theorem sig_zero {j : Crd ι} (hj : 2 ≤ j.rk) (k : ℕ) : sig (Pi.single j (1 : ℝ)) k = 0 := by
  have h : ∀ k, qq (Pi.single j (1 : ℝ)) k = 0 := fun k => by
    unfold qq; cases j <;> simp [Crd.rk] at hj ⊢
  unfold sig; rw [h, h]; ring

variable {n} (g : n.Good)
include g

theorem mat_nonneg {i j : Crd ι} (h : i.rk ≤ j.rk) : 0 ≤ n.mat i j := by
  have hB := g.B0; have hM := g.Mpos
  have p0 : ∀ k, (0 : ℝ) ≤ (Pi.single j (1 : ℝ) : Crd ι → ℝ) k := fun k => by
    rw [Pi.single_apply]; split_ifs <;> norm_num
  have d0 : 2 ≤ j.rk → ∀ k, 0 ≤ n.ds (Pi.single j (1 : ℝ)) k := fun hj k => by
    unfold Net.ds; rw [sig_zero hj]; have := p0 (.z k); have := p0 (.s k); linarith
  unfold Net.mat
  cases i with
  | C0 => simp only [Net.row]; have := p0 .C0; have := p0 .C1; positivity
  | C1 => simp only [Net.row]; have := p0 .C1; have := p0 .C2; have := p0 .c; positivity
  | C2 => simp only [Net.row]; have := p0 .C2; have := p0 .C0; positivity
  | T k =>
    have h2 : (Pi.single j (1 : ℝ) : Crd ι → ℝ) .C2 = 0 := by cases j <;> simp [Crd.rk] at h ⊢
    simp only [Net.row]; rw [h2, sub_zero]
    have := p0 .C1; have := p0 (.T k); positivity
  | s k => exact d0 h k
  | z k =>
    simp only [Net.row]; rw [sig_zero h, sig_zero h, sig_zero h]
    have := sum_nonneg fun i (_ : i ∈ univ) => mul_nonneg (g.w0 k i) (d0 h i)
    have := p0 (.z k); linarith
  | c =>
    have hj : j = .c := by cases j <;> simp [Crd.rk] at h ⊢
    subst hj
    simp only [Net.row]; rw [sig_zero (by simp [Crd.rk])]
    · have : ∀ k, n.ds (Pi.single Crd.c (1 : ℝ)) k = 0 := fun k => by
        unfold Net.ds; rw [sig_zero (by simp [Crd.rk])]; simp
      simp [this]

theorem mat_diag (i : Crd ι) : n.mat i i = 1 := by
  unfold Net.mat
  cases i with
  | z k =>
    have hw : ∀ i, n.w k i * n.ds (Pi.single (Crd.z k) (1 : ℝ)) i = 0 := fun i => by
      by_cases hi : i = k
      · subst hi
        have : n.w i i = 0 := by
          by_contra hne
          rcases g.reads i i hne with h | h | h <;> omega
        rw [this, zero_mul]
      · unfold Net.ds; rw [sig_zero (by simp [Crd.rk])]; simp [hi]
    simp only [Net.row, hw]; rw [sig_zero (by simp [Crd.rk]), sig_zero (by simp [Crd.rk]), sig_zero (by simp [Crd.rk])]; simp
  | s k => simp only [Net.row]; unfold Net.ds; rw [sig_zero (by simp [Crd.rk])]; simp
  | c =>
    have : ∀ k, n.ds (Pi.single Crd.c (1 : ℝ)) k = 0 := fun k => by
      unfold Net.ds; rw [sig_zero (by simp [Crd.rk])]; simp
    simp only [Net.row, this]; rw [sig_zero (by simp [Crd.rk])]; simp
  | _ => simp [Net.row]
end matrix

/-- A matrix whose negative entries lead from lower to higher rank is completely `S`. -/
theorem compS {κ : Type} [Fintype κ] [DecidableEq κ] (R : Matrix κ κ ℝ) (r : κ → ℕ) (h1 : ∀ i, R i i = 1)
    (h2 : ∀ i j, r i ≤ r j → 0 ≤ R i j) (J : Finset κ) :
    ∃ x : κ → ℝ, (∀ i ∈ J, 0 < x i) ∧ ∀ i ∈ J, 0 < ∑ j ∈ J, R i j * x j := by
  obtain ⟨S, hS⟩ : ∃ S, S = ∑ i, ∑ j, |R i j| := ⟨_, rfl⟩
  have S0 : 0 ≤ S := hS ▸ sum_nonneg fun i _ => sum_nonneg fun j _ => abs_nonneg _
  have K0 : 0 < 1 + S := by linarith
  refine ⟨fun j => (1 + S) ^ r j, fun i _ => by positivity, fun i hi => ?_⟩
  rw [← add_sum_erase _ _ hi, h1, one_mul]
  have key : ∀ j, -(|R i j| * ((1 + S) ^ r i / (1 + S))) ≤ R i j * (1 + S) ^ r j := fun j => by
    rcases le_or_gt (r i) (r j) with h | h
    · have := h2 i j h
      have : 0 ≤ R i j * (1 + S) ^ r j := by positivity
      have : 0 ≤ |R i j| * ((1 + S) ^ r i / (1 + S)) := by positivity
      linarith
    · have h3 : (1 + S) ^ r j ≤ (1 + S) ^ r i / (1 + S) := by
        rw [le_div_iff₀ K0, ← pow_succ]; exact pow_le_pow_right₀ (by linarith) h
      have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (R i j))
      have h5 := mul_le_mul_of_nonneg_right (neg_abs_le (R i j)) (by positivity : 0 ≤ (1 + S) ^ r j)
      linarith
  have s1 := sum_le_sum fun j (_ : j ∈ J.erase i) => key j
  rw [sum_neg_distrib, ← sum_mul] at s1
  have s2 : ∑ j ∈ J.erase i, |R i j| ≤ S := by
    rw [hS]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => abs_nonneg _).trans
      (single_le_sum (f := fun i => ∑ j, |R i j|) (fun i _ => sum_nonneg fun j _ => abs_nonneg _) (mem_univ i))
  have P : 0 < (1 + S) ^ r i / (1 + S) := by positivity
  have s3 := mul_le_mul_of_nonneg_right s2 P.le
  have s4 : (1 + S) * ((1 + S) ^ r i / (1 + S)) = (1 + S) ^ r i := by field_simp
  linarith

/-! ## Extra coordinates and the change of index set -/

section pad
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d p : ℕ} (e : Fin d ≃ Crd ι ⊕ Fin p) (n : Net ℝ ι)

/-- The drift in dimension `d`: `-1` on the extra coordinates. -/
noncomputable def padθ : Fin d → ℝ := fun i => Sum.elim Net.drift (fun _ => -1) (e i)
/-- The matrix in dimension `d`: the extra coordinates have only their own regulator. -/
noncomputable def padR : Matrix (Fin d) (Fin d) ℝ := fun i j => Matrix.fromBlocks n.mat 0 0 1 (e i) (e j)

theorem pad_adm (g : n.Good) : Adm (padR e n) := by
  have h1 : ∀ i, padR e n i i = 1 := fun i => by
    unfold padR; cases e i <;> simp [Matrix.fromBlocks, mat_diag g]
  refine ⟨h1, fun J _ => compS (padR e n) (fun i => Sum.elim Crd.rk (fun _ => 0) (e i)) h1 (fun i j h => ?_) J⟩
  unfold padR
  cases hi : e i with
  | inl a =>
    cases hj : e j with
    | inl b => rw [hi, hj] at h; exact mat_nonneg g h
    | inr b => simp [Matrix.fromBlocks]
  | inr a =>
    cases hj : e j with
    | inl b => simp [Matrix.fromBlocks]
    | inr b => simp only [Matrix.fromBlocks, Matrix.of_apply, Sum.elim_inr, Matrix.one_apply]; split_ifs <;> norm_num

variable {e n} {z : Fin d → ℝ} {B Z Y : ℝ≥0 → Fin d → ℝ}

theorem mulVec_inl (y : Fin d → ℝ) (i : Crd ι) :
    (padR e n).mulVec y (e.symm (.inl i)) = n.row (fun j => y (e.symm (.inl j))) i := by
  rw [row_eq]
  simp only [Matrix.mulVec, dotProduct, padR]
  rw [← e.symm.sum_comp, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks]

theorem mulVec_inr (y : Fin d → ℝ) (a : Fin p) : (padR e n).mulVec y (e.symm (.inr a)) = y (e.symm (.inr a)) := by
  simp only [Matrix.mulVec, dotProduct, padR]
  rw [← e.symm.sum_comp, Fintype.sum_sum_type]
  simp [Matrix.fromBlocks, Matrix.one_apply]

/-- A solution in dimension `d` contains a solution of the reflection problem of the network. -/
theorem Reflects.sol (h : Reflects (padθ e) (padR e n) z B Z Y) (hB : B 0 = 0) :
    Sol n (fun i t => Z t.toNNReal (e.symm (.inl i))) (fun i t => Y t.toNNReal (e.symm (.inl i)))
      (fun i t => B t.toNNReal (e.symm (.inl i))) := by
  have z0 : ∀ k, Z 0 k = z k := fun k => by
    have := congrFun (h.eq 0) k; rw [hB, h.zero] at this; simpa using this
  have cn : ∀ (F : ℝ≥0 → Fin d → ℝ), Continuous F → ∀ k, ContinuousOn (fun t : ℝ => F t.toNNReal k) (Set.Ici 0) :=
    fun F hF k => ((continuous_apply k).comp (hF.comp continuous_real_toNNReal)).continuousOn
  refine ⟨fun i t ht => ?_, fun i t _ => h.nonneg _ _, fun i => cn Z h.contZ _, fun i => cn Y h.contY _, fun i => ?_,
    fun i s t _ hst => h.mono (Real.toNNReal_le_toNNReal hst) _, fun i s t hs hst H => ?_⟩
  · have := congrFun (h.eq t.toNNReal) (e.symm (.inl i))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_inl, Real.coe_toNNReal t ht, padθ, Equiv.apply_symm_apply,
      Sum.elim_inl] at this
    rw [this, Real.toNNReal_zero, z0]; ring
  · rw [Real.toNNReal_zero, h.zero]; rfl
  · refine h.flat _ _ _ (Real.toNNReal_le_toNNReal hst) fun u h1 h2 => ?_
    have := H u ⟨by rw [Real.toNNReal_le_iff_le_coe] at h1; exact h1, (Real.le_toNNReal_iff_coe_le (hs.trans hst)).1 h2⟩
    simpa using this

/-- On a fluid path, an extra coordinate that starts at `ζ` is `0` from time `ζ` on. -/
theorem Reflects.extra (h : Reflects (padθ e) (padR e n) z 0 Z Y) (a : Fin p) {t : ℝ≥0} (ht : z (e.symm (.inr a)) ≤ t) :
    Z t (e.symm (.inr a)) = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, k = e.symm (.inr a) := ⟨_, rfl⟩
  have E : ∀ t, Z t k = z k - t + Y t k := fun t => by
    have := congrFun (h.eq t) k
    subst hk
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec_inr, padθ, Equiv.apply_symm_apply, Sum.elim_inr,
      Pi.zero_apply] at this
    rw [this]; ring
  have R : Refl (fun t => Z t.toNNReal k) (fun t => -t) (fun t => Y t.toNNReal k) := by
    refine ⟨fun s t hs hst => ?_, fun t _ => h.nonneg _ _,
      ((continuous_apply k).comp (h.contZ.comp continuous_real_toNNReal)).continuousOn,
      ((continuous_apply k).comp (h.contY.comp continuous_real_toNNReal)).continuousOn,
      fun s t _ hst => h.mono (Real.toNNReal_le_toNNReal hst) _, ?_⟩
    · simp only [E, Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (hs.trans hst)]; ring
    · intro s t hs hst H
      refine h.flat _ _ _ (Real.toNNReal_le_toNNReal hst) fun u h1 h2 => ?_
      have := H u ⟨by rw [Real.toNNReal_le_iff_le_coe] at h1; exact h1, (Real.le_toNNReal_iff_coe_le (hs.trans hst)).1 h2⟩
      simpa using this
  have y0 : Y 0 k = 0 := by rw [h.zero]; rfl
  have := R.val_le (M := 0) le_rfl t.2 (by
    simp only [Real.toNNReal_zero, E, y0]; rw [← hk] at ht; simp only [NNReal.coe_zero]
    change z k - 0 + 0 + (-(t : ℝ) - -0) ≤ 0; linarith) (fun u hu _ => by have := hu.2; change -(t : ℝ) - -u ≤ 0; change u ≤ (t : ℝ) at this; linarith)
  rw [← hk]
  have e1 : Real.toNNReal t.1 = t := Real.toNNReal_coe
  simp only [e1] at this
  exact le_antisymm this (h.nonneg _ _)
end pad
end Orthant
