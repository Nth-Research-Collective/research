import SiteAlgebra
import GibbsPath
import Kernel

/-! One-copy Gibbs correlations and their response to a real antisymmetric current. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.Gibbs

open SiteAlgebra Cone Kernel TraceDerivatives

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The exponent of the untwisted Gibbs matrix. -/
def gen (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) : Challenge.Op X :=
  (-β : ℂ) • hamiltonian w v (fun _ _ => 0) 0

/-- A real combination of directed hops. -/
def hops (c : X → X → ℝ) : Challenge.Op X := ∑ x, ∑ y, (c x y : ℂ) • hop x y

theorem gen_eq (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) :
    gen w v β = (β : ℂ) • hops w + Matrix.diagonal fun p : Config X =>
      ((-β * ∑ x, v x * if p x then 1 else 0 : ℝ) : ℂ) := by
  have h₁ : ∑ x, (v x : ℂ) • hop x x = Matrix.diagonal fun p : Config X =>
      ((∑ x, v x * if p x then 1 else 0 : ℝ) : ℂ) := by
    ext p q
    simp only [hop_self, Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases h : p = q
    · subst q
      simp only [if_true, smul_eq_mul]
      push_cast
      rfl
    · simp [h]
  unfold gen hamiltonian hops
  rw [h₁, smul_add]
  congr 1
  · simp
  · ext p q
    simp only [Matrix.smul_apply, Matrix.diagonal_apply]
    by_cases h : p = q <;> simp [h]

theorem hops_transpose (c : X → X → ℝ) : (hops c)ᵀ = hops fun x y => c y x := by
  unfold hops
  simp only [Matrix.transpose_sum, Matrix.transpose_smul, hop_transpose]
  exact Finset.sum_comm

theorem hops_star (c : X → X → ℝ) : (hops c)ᴴ = hops fun x y => c y x := by
  unfold hops
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hop_star]
  rw [Finset.sum_comm]
  simp

theorem charge_hops (c : X → X → ℝ) : Charge 0 (hops c) :=
  Charge.sum _ fun x => Charge.sum _ fun y => (charge_hop x y).smul _

theorem charge_diagonal (d : Config X → ℂ) : Charge 0 (Matrix.diagonal d) := by
  intro p q h
  by_cases he : p = q
  · simp [he]
  · exact absurd (Matrix.diagonal_apply_ne _ he) h

theorem charge_gen (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) : Charge 0 (gen w v β) := by
  rw [gen_eq]
  exact ((charge_hops w).smul _).add (charge_diagonal _)

theorem gen_transpose (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (hs : ∀ x y, w x y = w y x) :
    (gen w v β)ᵀ = gen w v β := by
  rw [gen_eq, Matrix.transpose_add, Matrix.transpose_smul, hops_transpose,
    Matrix.diagonal_transpose, show (fun x y => w y x) = w from funext₂ fun x y => hs y x]

theorem gen_isHermitian (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (hs : ∀ x y, w x y = w y x) :
    (gen w v β).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [gen_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hops_star,
    Matrix.diagonal_conjTranspose, show (fun x y => w y x) = w from funext₂ fun x y => hs y x]
  congr 1
  · simp
  · congr 1
    funext p
    simp only [Pi.star_apply]
    exact Complex.conj_ofReal _

theorem gen_metzler (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) (hb : 0 ≤ β)
    (hw : ∀ x y, 0 ≤ w x y) : Metzler (gen w v β) := by
  rw [gen_eq]
  refine (Metzler.smul (Metzler.sum _ fun x _ => Metzler.sum _ fun y _ => ?_) hb).add
    (Metzler.diagonal _)
  exact (hop_nn x y).metzler.smul (hw x y)

/-- The Gibbs matrix of the frozen statement. -/
theorem heat_eq (w : X → X → ℝ) (v : X → ℝ) (β : ℝ) :
    heat (hamiltonian w v (fun _ _ => 0) 0) β = NormedSpace.exp (gen w v β) := rfl

/-! ### Correlations along a line of generators -/

/-- Unnormalized correlation for the generator `A`. -/
def F (A : Challenge.Op X) (z u : X) : ℂ := trace (NormedSpace.exp A * hop z u)

/-- The same correlation with the two operators in the reverse order. -/
def Fr (A : Challenge.Op X) (z u : X) : ℂ :=
  trace (NormedSpace.exp A * (annihilate u * (annihilate z)ᴴ))

theorem Fr_eq (A : Challenge.Op X) (z u : X) :
    Fr A z u = if z = u then trace (NormedSpace.exp A) - F A z z else F A z u := by
  unfold Fr F
  split_ifs with h
  · subst u
    rw [annihilate_anti, mul_sub, mul_one, trace_sub]
  · rw [annihilate_comm u z (Ne.symm h)]

theorem F_transpose (A : Challenge.Op X) (z u : X) : F A z u = F Aᵀ u z := by
  unfold F
  rw [← Matrix.trace_transpose, Matrix.transpose_mul, hop_transpose, Matrix.trace_mul_comm,
    Matrix.exp_transpose]

/-- The response of a correlation to the current `J`. -/
def E (M J : Challenge.Op X) (z u : X) : ℂ := trace (kernel M M J * hop z u)

theorem hasDerivAt_F (M J : Challenge.Op X) (z u : X) :
    HasDerivAt (fun s : ℝ => F (M + s • J) z u) (E M J z u) 0 :=
  hasDerivAt_trace_line M J (hop z u)

theorem hasDerivAt_Z (M J : Challenge.Op X) :
    HasDerivAt (fun s : ℝ => trace (NormedSpace.exp (M + s • J))) (trace (kernel M M J)) 0 := by
  simpa using hasDerivAt_trace_line M J 1

theorem hasDerivAt_reflect {f : ℝ → ℂ} {c : ℂ} (h : HasDerivAt f c 0) :
    HasDerivAt (fun s => f (-s)) (-c) 0 := by
  rw [← neg_zero (G := ℝ)] at h
  have h' := h.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
  rw [neg_one_smul] at h'
  exact h'

section Response

variable {M J : Challenge.Op X} (hM : Mᵀ = M) (hJ : Jᵀ = -J)

include hM hJ

theorem line_transpose (s : ℝ) : (M + s • J)ᵀ = M + (-s) • J := by
  rw [Matrix.transpose_add, Matrix.transpose_smul, hM, hJ, smul_neg, neg_smul]

theorem trace_kernel_zero : trace (kernel M M J) = 0 := by
  have h₁ := hasDerivAt_Z M J
  have h₂ : HasDerivAt (fun s : ℝ => trace (NormedSpace.exp (M + (-s) • J)))
      (-trace (kernel M M J)) 0 := hasDerivAt_reflect h₁
  have he : (fun s : ℝ => trace (NormedSpace.exp (M + s • J))) =
      fun s : ℝ => trace (NormedSpace.exp (M + (-s) • J)) := by
    funext s
    rw [← line_transpose hM hJ s, Matrix.exp_transpose, Matrix.trace_transpose]
  rw [he] at h₁
  have := h₁.unique h₂
  exact self_eq_neg.mp this

theorem E_antisymm (z u : X) : E M J u z = -E M J z u := by
  have h₁ := hasDerivAt_F M J z u
  have h₂ : HasDerivAt (fun s : ℝ => F (M + (-s) • J) z u) (-E M J z u) 0 :=
    hasDerivAt_reflect h₁
  have he : (fun s : ℝ => F (M + s • J) u z) = fun s : ℝ => F (M + (-s) • J) z u := by
    funext s
    rw [F_transpose, line_transpose hM hJ s]
  have h₃ := hasDerivAt_F M J u z
  rw [he] at h₃
  exact h₃.unique h₂

theorem E_self (z : X) : E M J z z = 0 := self_eq_neg.mp (E_antisymm hM hJ z z)

theorem hasDerivAt_Fr (z u : X) :
    HasDerivAt (fun s : ℝ => Fr (M + s • J) z u) (E M J z u) 0 := by
  simp only [Fr_eq]
  by_cases h : z = u
  · subst u
    simp only [if_true]
    have := (hasDerivAt_Z M J).sub (hasDerivAt_F M J z z)
    rw [trace_kernel_zero hM hJ, E_self hM hJ, sub_zero] at this
    rw [E_self hM hJ]
    exact this
  · simp only [if_neg h]
    exact hasDerivAt_F M J z u

end Response

/-! ### Values at zero current -/

section Values

variable (w : X → X → ℝ) (v : X → ℝ) (β : ℝ)

/-- The one-copy partition trace. -/
def Z : ℝ := (trace (NormedSpace.exp (gen w v β))).re

variable {w β}

theorem trace_exp_eq (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) :
    trace (NormedSpace.exp (gen w v β)) = (Z w v β : ℂ) ∧ 0 < Z w v β := by
  have h := (gen_metzler w v β hb hw).trace_exp_pos
  have h' := Complex.lt_def.mp h
  exact ⟨Complex.ext rfl (by simpa using h'.2.symm), h'.1⟩

theorem F_nonneg (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (x y : X) : 0 ≤ F (gen w v β) x y :=
  ((gen_metzler w v β hb hw).exp.mul (hop_nn x y)).trace

theorem F_eq_corr (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (x y : X) :
    F (gen w v β) x y = ((corr w v β x y * Z w v β : ℝ) : ℂ) := by
  obtain ⟨hZ, hpos⟩ := trace_exp_eq v hb hw
  have h : corr w v β x y = (F (gen w v β) x y / trace (NormedSpace.exp (gen w v β))).re := rfl
  rw [h, hZ, Complex.div_ofReal_re, div_mul_cancel₀ _ hpos.ne']
  exact Complex.ext rfl (by simpa using (Complex.le_def.mp (F_nonneg v hb hw x y)).2.symm)

theorem corr_nonneg (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (x y : X) : 0 ≤ corr w v β x y := by
  have h := F_nonneg v hb hw x y
  rw [F_eq_corr v hb hw, Complex.zero_le_real] at h
  exact nonneg_of_mul_nonneg_left h (trace_exp_eq v hb hw).2

theorem corr_symm (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) (hs : ∀ x y, w x y = w y x) (x y : X) :
    corr w v β x y = corr w v β y x := by
  have h := F_transpose (gen w v β) x y
  rw [gen_transpose w v β hs, F_eq_corr v hb hw, F_eq_corr v hb hw] at h
  exact mul_right_cancel₀ (trace_exp_eq v hb hw).2.ne' (Complex.ofReal_injective h)

/-- The one-particle configuration at a site. -/
def single (x : X) : Config X := fun z => decide (z = x)

omit [Fintype X] in
theorem single_ne {x y : X} (h : x ≠ y) : single x ≠ single y := by
  intro he
  have := congrFun he x
  simp [single, h] at this

theorem hop_single (x y : X) : hop x y (single x) (single y) = 1 := by
  rw [hop_apply, if_pos]
  refine ⟨by simp [single], by simp [single], ?_⟩
  funext z
  by_cases hx : z = x <;> by_cases hy : z = y <;> simp [Function.update_apply, single, hx, hy]

theorem gen_single_pos (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) {x y : X} (hne : x ≠ y)
    (h : 0 < w x y) : 0 < gen w v β (single x) (single y) := by
  rw [gen_eq, Matrix.add_apply, Matrix.diagonal_apply_ne _ (single_ne hne), add_zero,
    Matrix.smul_apply, smul_eq_mul]
  refine mul_pos (Complex.zero_lt_real.mpr hb) ?_
  unfold hops
  have hn (a b : X) : 0 ≤ ((w a b : ℂ) • hop a b) (single x) (single y) :=
    mul_nonneg (Complex.zero_le_real.mpr (hw a b)) (hop_nn a b _ _)
  simp only [Matrix.sum_apply]
  refine lt_of_lt_of_le ?_ ((Finset.single_le_sum (f := fun b =>
      ((w x b : ℂ) • hop x b) (single x) (single y)) (fun b _ => hn x b) (Finset.mem_univ y)).trans
    (Finset.single_le_sum (f := fun a => ∑ b, ((w a b : ℂ) • hop a b) (single x) (single y))
      (fun a _ => Finset.sum_nonneg fun b _ => hn a b) (Finset.mem_univ x)))
  rw [Matrix.smul_apply, hop_single, smul_eq_mul, mul_one]
  exact Complex.zero_lt_real.mpr h

theorem corr_pos (hb : 0 < β) (hw : ∀ x y, 0 ≤ w x y) (hd : ∀ x, w x x = 0)
    (hc : ∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y) (x y : X) :
    0 < corr w v β x y := by
  have hM := gen_metzler w v β hb.le hw
  have hp : 0 < (NormedSpace.exp (gen w v β)) (single y) (single x) := by
    apply hM.exp_pos_of_path
    refine (hc y x).lift single fun a b hab => ?_
    have hne : a ≠ b := by
      rintro rfl
      exact absurd hab (by simp [hd])
    exact ⟨single_ne hne, gen_single_pos v hb hw hne hab⟩
  have hn := hM.exp
  have h : 0 < F (gen w v β) x y := by
    unfold F Matrix.trace
    simp only [Matrix.diag_apply, Matrix.mul_apply]
    have hh (p q : Config X) : 0 ≤ (NormedSpace.exp (gen w v β)) p q * hop x y q p :=
      mul_nonneg (hn p q) (hop_nn x y q p)
    refine lt_of_lt_of_le ?_ ((Finset.single_le_sum (f := fun q =>
        (NormedSpace.exp (gen w v β)) (single y) q * hop x y q (single y))
        (fun q _ => hh _ q) (Finset.mem_univ (single x))).trans
      (Finset.single_le_sum (f := fun p => ∑ q, (NormedSpace.exp (gen w v β)) p q * hop x y q p)
        (fun p _ => Finset.sum_nonneg fun q _ => hh p q) (Finset.mem_univ (single y))))
    rw [hop_single, mul_one]
    exact hp
  rw [F_eq_corr v hb.le hw, Complex.zero_lt_real] at h
  exact pos_of_mul_pos_left h (trace_exp_eq v hb.le hw).2.le

end Values

end Bec.Gibbs

#print axioms Bec.Gibbs.corr_pos
#print axioms Bec.Gibbs.hasDerivAt_Fr
#print axioms Bec.Gibbs.gen_isHermitian
#print axioms Bec.Gibbs.corr_symm
