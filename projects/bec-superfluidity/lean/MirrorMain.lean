import MirrorFold

/-! Correlations do not increase when one endpoint crosses the reflection plane. -/

noncomputable section

open scoped Matrix Matrix.Norms.Operator ComplexOrder BigOperators Kronecker Topology
open Matrix Challenge

namespace Bec.Reflect

open LocalFold ProductFold OccupationFold SiteAlgebra Cone Gibbs PhysicalPhase Pairing Corr FoldMap

variable {X : Type} [Fintype X] [DecidableEq X] {w : X → X → ℝ} {v : X → ℝ} (R : Mirror w v)

theorem atSite_nn {B : Rung} (h : Nn B) (x : X) : Nn (atSite x B) := fun p q => by
  rw [atSite_apply]
  exact mul_nonneg (h _ _) (Finset.prod_nonneg fun z _ => Nn.one _ _)

theorem star_nn {n : Type*} {T : Matrix n n ℂ} (h : Nn T) : Nn Tᴴ := fun p q => by
  rw [Matrix.conjTranspose_apply]
  exact star_nonneg_iff.mpr (h q p)

theorem cLadder_nn : Nn cLadder := fun i j => by
  rcases (ladder_entries i j).1 with h | h <;> rw [h] <;> norm_num

theorem sLadder_nn : Nn sLadder := fun i j => by
  rcases (ladder_entries i j).2.1 with h | h <;> rw [h] <;> norm_num

theorem b₁_nn : Nn b₁ := fun i j => by
  fin_cases i <;> fin_cases j <;> simp [b₁]

theorem Cs_nn (x : X) : Nn (Cs x) := atSite_nn cLadder_nn x
theorem Ss_nn (x : X) : Nn (Ss x) := atSite_nn sLadder_nn x
theorem Bs_nn (x : X) : Nn (Bs x) := atSite_nn b₁_nn x

/-- A real diagonal operator. -/
def RealDiag (T : ProductFold.Op X) : Prop := ∃ d : Spin X → ℝ, T = Matrix.diagonal fun p => (d p : ℂ)

theorem RealDiag.metzler {T : ProductFold.Op X} (h : RealDiag T) (c : ℝ) :
    Metzler ((c : ℂ) • T) := by
  obtain ⟨d, rfl⟩ := h
  have e : (c : ℂ) • Matrix.diagonal (fun p : Spin X => (d p : ℂ)) =
      Matrix.diagonal fun p => ((c * d p : ℝ) : ℂ) := by
    ext p q
    by_cases h : p = q <;> simp [Matrix.diagonal_apply, h]
  rw [e]
  exact Metzler.diagonal _

theorem ladder_square : cLadderᴴ * cLadder = Matrix.diagonal ![0, 1, 0, 1] ∧
    sLadderᴴ * sLadder = Matrix.diagonal ![0, 0, 1, 1] ∧
    b₁ᴴ * b₁ = Matrix.diagonal ![0, 1, 0, 1] := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [cLadder, sLadder, b₁, Matrix.mul_apply, Fin.sum_univ_four, Matrix.conjTranspose_apply]

theorem square_apply (x : X) : (∃ d : Spin X → ℝ, (Cs x)ᴴ * Cs x = Matrix.diagonal fun p => (d p : ℂ)) ∧
    (∃ d : Spin X → ℝ, (Ss x)ᴴ * Ss x = Matrix.diagonal fun p => (d p : ℂ)) ∧
    (∃ d : Spin X → ℝ, (Bs x)ᴴ * Bs x = Matrix.diagonal fun p => (d p : ℂ)) := by
  have real (a b c e : ℝ) (i : Fin 4) :
      (![(a : ℂ), b, c, e] : Fin 4 → ℂ) i = ((![a, b, c, e] : Fin 4 → ℝ) i : ℂ) := by
    fin_cases i <;> rfl
  refine ⟨⟨fun p => ![0, 1, 0, 1] (p x), ?_⟩, ⟨fun p => ![0, 0, 1, 1] (p x), ?_⟩,
    ⟨fun p => ![0, 1, 0, 1] (p x), ?_⟩⟩
  · rw [Cs, atSite_star, atSite_mul, ladder_square.1, atSite_diagonal]
    congr 1
    funext p
    simpa using real 0 1 0 1 (p x)
  · rw [Ss, atSite_star, atSite_mul, ladder_square.2.1, atSite_diagonal]
    congr 1
    funext p
    simpa using real 0 0 1 1 (p x)
  · rw [Bs, atSite_star, atSite_mul, ladder_square.2.2, atSite_diagonal]
    congr 1
    funext p
    simpa using real 0 1 0 1 (p x)

theorem RealDiag.add {S T : ProductFold.Op X} (hS : RealDiag S) (hT : RealDiag T) :
    RealDiag (S + T) := by
  obtain ⟨d, rfl⟩ := hS
  obtain ⟨e, rfl⟩ := hT
  exact ⟨fun p => d p + e p, by rw [Matrix.diagonal_add]; congr 1; funext p; push_cast; rfl⟩

theorem RealDiag.sub {S T : ProductFold.Op X} (hS : RealDiag S) (hT : RealDiag T) :
    RealDiag (S - T) := by
  obtain ⟨d, rfl⟩ := hS
  obtain ⟨e, rfl⟩ := hT
  exact ⟨fun p => d p - e p, by rw [Matrix.diagonal_sub]; congr 1; funext p; push_cast; rfl⟩

theorem q_two_nonneg : (0 : ℂ) ≤ 2 * q := by
  have : (0 : ℝ) ≤ 2 * (Real.sqrt 2 / 2) := by positivity
  unfold q
  exact_mod_cast Complex.zero_le_real.mpr this

/-- The number operators of a mirror pair. -/
theorem phi_number (x : X) : RealDiag (phi R (hop x x + hop (R.θ x) (R.θ x))) := by
  rw [map_add, phi_hop, phi_hop]
  rcases R.cover x with h | h | h
  · rw [phi_half R h, phi_mirror R h, channel_sum]
    exact RealDiag.add (square_apply x).1 (square_apply x).2.1
  · have e₁ := phi_half R h
    have e₂ := phi_mirror R h
    rw [R.invol] at e₂
    rw [e₁, e₂, add_comm, channel_sum]
    exact RealDiag.add (square_apply _).1 (square_apply _).2.1
  · rw [h, phi_fixed R h]
    exact RealDiag.add (square_apply x).2.2 (square_apply x).2.2

/-- A hop and its mirror image have nonnegative off-diagonal entries together. -/
theorem phi_pair {x y : X} (hw : w x y ≠ 0) :
    Metzler (phi R (hop x y + hop (R.θ x) (R.θ y))) := by
  have hw' : w (R.θ x) (R.θ y) ≠ 0 := by rwa [R.weight]
  rw [map_add, phi_hop, phi_hop]
  have hadd (P Q : ProductFold.Op X) : (q • (P + Complex.I • Q)) + q • (P - Complex.I • Q) =
      (2 * q) • P := by module
  have hstar (x : X) : (q • (Cs x + Complex.I • Ss x))ᴴ + (q • (Cs x - Complex.I • Ss x))ᴴ =
      (2 * q) • (Cs x)ᴴ := by
    rw [← Matrix.conjTranspose_add, hadd, Matrix.conjTranspose_smul]
    congr 1
    simp
  rcases R.cover x with hx | hx | hx <;> rcases R.cover y with hy | hy | hy
  · rw [phi_half R hx, phi_half R hy, phi_mirror R hx, phi_mirror R hy, channel_sum]
    exact (((star_nn (Cs_nn x)).mul (Cs_nn y)).add ((star_nn (Ss_nn x)).mul (Ss_nn y))).metzler
  · obtain rfl := R.bridge x y hx hy hw
    rw [R.invol, phi_half R hx, phi_mirror R hx, channel_cross]
    have h := RealDiag.metzler (RealDiag.sub (square_apply x).1 (square_apply x).2.1) 1
    simpa using h
  · rw [hy, phi_fixed R hy, phi_half R hx, phi_mirror R hx, ← add_mul, hstar, Matrix.smul_mul]
    exact (((star_nn (Cs_nn x)).mul (Bs_nn y)).smul q_two_nonneg).metzler
  · have h := R.bridge (R.θ x) (R.θ y) hx (by rwa [R.invol]) hw'
    rw [R.invol] at h
    subst h
    have e₁ := phi_half R hy
    have e₂ := phi_mirror R hy
    rw [R.invol] at *
    rw [e₁, e₂, add_comm, channel_cross]
    have h := RealDiag.metzler (RealDiag.sub (square_apply y).1 (square_apply y).2.1) 1
    simpa using h
  · have e₁ := phi_half R hx
    have e₂ := phi_mirror R hx
    have e₃ := phi_half R hy
    have e₄ := phi_mirror R hy
    rw [R.invol] at e₂ e₄
    rw [e₁, e₂, e₃, e₄, add_comm, channel_sum]
    exact (((star_nn (Cs_nn _)).mul (Cs_nn _)).add ((star_nn (Ss_nn _)).mul (Ss_nn _))).metzler
  · have e₁ := phi_half R hx
    have e₂ := phi_mirror R hx
    rw [R.invol] at e₂
    rw [hy, phi_fixed R hy, e₁, e₂, ← add_mul, add_comm, hstar, Matrix.smul_mul]
    exact (((star_nn (Cs_nn _)).mul (Bs_nn y)).smul q_two_nonneg).metzler
  · rw [hx, phi_fixed R hx, phi_half R hy, phi_mirror R hy, ← mul_add, hadd, Matrix.mul_smul]
    exact (((star_nn (Bs_nn x)).mul (Cs_nn y)).smul q_two_nonneg).metzler
  · have e₁ := phi_half R hy
    have e₂ := phi_mirror R hy
    rw [R.invol] at e₂
    rw [hx, phi_fixed R hx, e₁, e₂, ← mul_add, add_comm, hadd, Matrix.mul_smul]
    exact (((star_nn (Bs_nn x)).mul (Cs_nn _)).smul q_two_nonneg).metzler
  · rw [hx, hy, phi_fixed R hx, phi_fixed R hy]
    exact (((star_nn (Bs_nn x)).mul (Bs_nn y)).add ((star_nn (Bs_nn x)).mul (Bs_nn y))).metzler

def perm : Equiv.Perm X := ⟨R.θ, R.θ, R.invol, R.invol⟩

/-- The generator as a sum over mirror pairs of terms. -/
theorem gen_pairs (β : ℝ) : gen w v β =
    (∑ x, ∑ y, ((β * w x y / 2 : ℝ) : ℂ) • (hop x y + hop (R.θ x) (R.θ y))) +
      ∑ x, ((-β * v x / 2 : ℝ) : ℂ) • (hop x x + hop (R.θ x) (R.θ x)) := by
  have h₁ : ∑ x, ∑ y, ((β * w x y / 2 : ℝ) : ℂ) • hop (R.θ x) (R.θ y) =
      (∑ x, ∑ y, ((β * w x y / 2 : ℝ) : ℂ) • hop x y : Challenge.Op X) := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (Equiv.sum_comp (perm R) _)
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (Equiv.sum_comp (perm R) _)
    change _ = ((β * w (R.θ x) (R.θ y) / 2 : ℝ) : ℂ) • hop (R.θ x) (R.θ y)
    rw [R.weight]
  have h₂ : ∑ x, ((-β * v x / 2 : ℝ) : ℂ) • hop (R.θ x) (R.θ x) =
      ∑ x, ((-β * v x / 2 : ℝ) : ℂ) • hop x x := by
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (Equiv.sum_comp (perm R) _)
    change _ = ((-β * v (R.θ x) / 2 : ℝ) : ℂ) • hop (R.θ x) (R.θ x)
    rw [R.energy]
  have e₁ : ∑ x, ∑ y, ((β * w x y / 2 : ℝ) : ℂ) • (hop x y + hop (R.θ x) (R.θ y)) =
      ∑ x, ∑ y, (((β * w x y / 2 : ℝ) : ℂ) + ((β * w x y / 2 : ℝ) : ℂ)) • hop x y := by
    simp only [smul_add, Finset.sum_add_distrib, add_smul, h₁]
  have e₂ : ∑ x, ((-β * v x / 2 : ℝ) : ℂ) • (hop x x + hop (R.θ x) (R.θ x)) =
      ∑ x, (((-β * v x / 2 : ℝ) : ℂ) + ((-β * v x / 2 : ℝ) : ℂ)) • hop x x := by
    simp only [smul_add, Finset.sum_add_distrib, add_smul, h₂]
  rw [e₁, e₂]
  unfold gen hamiltonian
  rw [smul_add, smul_neg, ← neg_smul, neg_neg, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [smul_smul]
    congr 1
    push_cast
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    ring
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [smul_smul]
    congr 1
    push_cast
    ring

theorem phi_gen_metzler {β : ℝ} (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) :
    Metzler (phi R (gen w v β)) := by
  rw [gen_pairs R β, map_add, map_sum, map_sum]
  refine (Metzler.sum _ fun x _ => ?_).add (Metzler.sum _ fun x _ => ?_)
  · rw [map_sum]
    refine Metzler.sum _ fun y _ => ?_
    rw [map_smul]
    by_cases h : w x y = 0
    · simpa [h] using (Metzler.zero : Metzler (0 : ProductFold.Op X))
    · exact (phi_pair R h).smul (by have := hw x y; positivity)
  · rw [map_smul]
    exact (phi_number R x).metzler _

/-- Moving one endpoint to its mirror image does not increase the correlation. -/
theorem corr_mirror_le {β : ℝ} (hb : 0 ≤ β) (hw : ∀ x y, 0 ≤ w x y) {x y : X} (hx : R.A x)
    (hy : R.A y) : corr w v β x (R.θ y) ≤ corr w v β x y := by
  have hZ := trace_exp_eq v hb hw
  set T : Challenge.Op X := (annihilate x - annihilate (R.θ x))ᴴ *
    (annihilate y - annihilate (R.θ y)) with hT
  have hn : Nn (phi R T) := by
    rw [hT, map_mul, phi_star, map_sub, map_sub, phi_half R hx, phi_mirror R hx, phi_half R hy,
      phi_mirror R hy, channel_diff]
    exact ((star_nn (Ss_nn x)).mul (Ss_nn y)).smul (by norm_num)
  have hc : Continuous (phi R : Challenge.Op X → ProductFold.Op X) :=
    (phi R).toLinearMap.continuous_of_finiteDimensional
  have he : phi R (NormedSpace.exp (gen w v β)) = NormedSpace.exp (phi R (gen w v β)) :=
    NormedSpace.map_exp (phi R).toRingHom hc _
  have h := ((phi_gen_metzler R hb hw).exp.mul hn).trace
  rw [← he, ← map_mul, trace_phi] at h
  have hcard : (0 : ℝ) < Fintype.card (Config X) := by
    exact_mod_cast Fintype.card_pos
  have e : trace (NormedSpace.exp (gen w v β) * T) = F (gen w v β) x y - F (gen w v β) x (R.θ y) -
      F (gen w v β) (R.θ x) y + F (gen w v β) (R.θ x) (R.θ y) := by
    rw [hT]
    simp only [Matrix.conjTranspose_sub, sub_mul, mul_sub, trace_sub, F, hop]
    ring
  have hr (x y : X) : F (gen w v β) (R.θ x) (R.θ y) = F (gen w v β) x y :=
    F_relabel v (perm R) R.weight R.energy x y
  have hr' : F (gen w v β) (R.θ x) y = F (gen w v β) x (R.θ y) := by
    rw [← hr x (R.θ y), R.invol]
  rw [e, hr, hr', F_eq_corr v hb hw, F_eq_corr v hb hw] at h
  have h' : 0 ≤ (corr w v β x y * Z w v β - corr w v β x (R.θ y) * Z w v β -
      corr w v β x (R.θ y) * Z w v β + corr w v β x y * Z w v β) * Fintype.card (Config X) := by
    rw [← Complex.zero_le_real]
    push_cast at h ⊢
    exact h
  have h'' := (mul_nonneg_iff_of_pos_right hcard).mp h'
  have : corr w v β x (R.θ y) * Z w v β ≤ corr w v β x y * Z w v β := by linarith
  exact le_of_mul_le_mul_right this hZ.2

end Bec.Reflect

#print axioms Bec.Reflect.corr_mirror_le
