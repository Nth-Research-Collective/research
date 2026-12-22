import PhysicalPhase
import TraceDerivatives
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

noncomputable section

open scoped Matrix Matrix.Norms.Operator Topology
open Filter Matrix NormedSpace

namespace Bec.GibbsPath

open TraceDerivatives BondSupport PhysicalPhase

private abbrev Mat (n : Type*) := Matrix n n ℂ

theorem hasDerivAt_deriv_mul_log_of_stationary {Z : ℝ → ℝ} {x c z₂ : ℝ}
    (hZ : ∀ s, DifferentiableAt ℝ Z s) (hne : Z x ≠ 0) (h₀ : deriv Z x = 0)
    (h₂ : HasDerivAt (deriv Z) z₂ x) :
    HasDerivAt (deriv (fun s => c * Real.log (Z s))) (c * (z₂ / Z x)) x := by
  have h₁ := (hZ x).hasDerivAt
  have he : deriv (fun s => c * Real.log (Z s)) =ᶠ[𝓝 x] fun s => c * (deriv Z s / Z s) := by
    filter_upwards [h₁.continuousAt.eventually_ne hne] with s hs
    exact ((hZ s).hasDerivAt.log hs |>.const_mul c).deriv
  have hh := (h₂.div h₁ hne).const_mul c
  have hc : z₂ * Z x / Z x ^ 2 = z₂ / Z x := by field_simp
  simp only [h₀, zero_mul, sub_zero, hc] at hh
  have hz : HasDerivAt (fun s => c * (deriv Z s / Z s)) (c * (z₂ / Z x)) x := by
    exact hh
  exact hz.congr_of_eventuallyEq he

private def phase (a s : ℝ) : ℂ := Complex.exp ((↑(s * a) : ℂ) * Complex.I)

private theorem hasDerivAt_phase (a s : ℝ) :
    HasDerivAt (phase a) (phase a s * ((a : ℂ) * Complex.I)) s := by
  have h : HasDerivAt (fun t : ℝ => (↑(t * a) : ℂ) * Complex.I) ((a : ℂ) * Complex.I) s :=
    ((hasDerivAt_mul_const a (x := s)).ofReal_comp).mul_const _
  have hh := ((Complex.hasDerivAt_exp _).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt s h
  change HasDerivAt (phase a) (((a : ℂ) * Complex.I) * phase a s) s at hh
  rwa [mul_comm] at hh

section Finite

variable {n ι : Type*} [Fintype n] [Fintype ι] [DecidableEq n]

/-- The derivatives of the hopping part. Order zero is the hopping part itself. -/
def phaseJet (K : ι → Mat n) (a : ι → n → n → ℝ) (k : ℕ) (s : ℝ) : Mat n :=
  fun p q => ∑ u, (K u p q * ((a u p q : ℂ) * Complex.I) ^ k) * phase (a u p q) s

omit [DecidableEq n] in
theorem hasDerivAt_matrix_of_entry {A : ℝ → Mat n} {B : Mat n} {s : ℝ}
    (h : ∀ p q, HasDerivAt (fun z => A z p q) (B p q) s) : HasDerivAt A B s := by
  apply hasDerivAt_iff_tendsto_slope.mpr
  change Tendsto (fun z => slope A s z) (𝓝[≠] s) (𝓝 (show n → n → ℂ from B))
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_pi_nhds.mpr
  intro q
  exact (h p q).tendsto_slope

omit [DecidableEq n] in
theorem hasDerivAt_phaseJet (K : ι → Mat n) (a : ι → n → n → ℝ) (k : ℕ) (s : ℝ) :
    HasDerivAt (phaseJet K a k) (phaseJet K a (k + 1) s) s := by
  apply hasDerivAt_matrix_of_entry
  intro p q
  unfold phaseJet
  apply HasDerivAt.fun_sum
  intro u _
  let c := (a u p q : ℂ) * Complex.I
  have he : K u p q * c ^ (k + 1) * phase (a u p q) s =
      (K u p q * c ^ k) * (phase (a u p q) s * c) := by rw [pow_succ]; ring
  change HasDerivAt (fun z => K u p q * c ^ k * phase (a u p q) z)
    (K u p q * c ^ (k + 1) * phase (a u p q) s) s
  rw [he]
  exact (hasDerivAt_phase (a u p q) s).const_mul _

theorem hasDerivAt_phasePath_trace (D : Mat n) (K : ι → Mat n) (a : ι → n → n → ℝ) (s : ℝ) :
    HasDerivAt (fun z => realTrace (exp (D + phaseJet K a 0 z)))
      (realTrace (exp (D + phaseJet K a 0 s) * phaseJet K a 1 s)) s :=
  hasDerivAt_realTrace_exp ((hasDerivAt_phaseJet K a 0 s).const_add D)

theorem hasDerivAt_deriv_phasePath_trace (D : Mat n) (K : ι → Mat n) (a : ι → n → n → ℝ) (s : ℝ) :
    let A := D + phaseJet K a 0 s
    let B := phaseJet K a 1 s
    let C := phaseJet K a 2 s
    HasDerivAt (deriv (fun z => realTrace (exp (D + phaseJet K a 0 z))))
      (realTrace (exp A * C + kernel A A B * B)) s :=
  hasDerivAt_deriv_realTrace_exp (fun z => (hasDerivAt_phaseJet K a 0 z).const_add D)
    (hasDerivAt_phaseJet K a 1 s)

end Finite

section Physical

variable {X : Type} [Fintype X] [DecidableEq X]

def taggedHopping (w : Tag X → ℝ) (u : Tag X) : ProductFold.Op X := (w u : ℂ) • bond u

theorem tagged_eq (d : ProductFold.Spin X → ℝ) (w : Tag X → ℝ)
    (a : Tag X → ProductFold.Spin X → ProductFold.Spin X → ℝ) (s : ℝ) :
    taggedTwist d w (fun u p q => s * a u p q) =
      Matrix.diagonal (fun p => (d p : ℂ)) + phaseJet (taggedHopping w) a 0 s := by
  ext p q
  simp only [taggedTwist, Matrix.add_apply, phaseJet, pow_zero, mul_one, phase, taggedHopping,
    Matrix.smul_apply, smul_eq_mul]
  rw [Matrix.diagonal_apply]

def physicalD (v : X → ℝ) (β : ℝ) : Challenge.Op X :=
  (-β : ℂ) • ∑ x, (v x : ℂ) • Challenge.hop x x

def physicalK (w : X → X → ℝ) (β : ℝ) (u : X × X) : Challenge.Op X :=
  ((β : ℂ) * (w u.1 u.2 : ℂ)) • Challenge.hop u.1 u.2

theorem physical_eq (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (β s : ℝ) :
    (-β : ℂ) • Challenge.hamiltonian w v a s =
      physicalD v β + phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 0 s := by
  ext p q
  simp only [Challenge.hamiltonian, physicalD, physicalK, phaseJet, phase, pow_zero, mul_one,
    Finset.smul_sum, Matrix.add_apply, Matrix.neg_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [mul_add, add_comm]
  simp only [mul_neg, neg_mul, Finset.mul_sum]
  congr 1
  simp only [← Finset.sum_neg_distrib, neg_neg]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [mul_comm _ Complex.I]
  ring

/-- The real part of the frozen one-copy partition trace. -/
def partition (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (β s : ℝ) : ℝ :=
  (Matrix.trace (Challenge.heat (Challenge.hamiltonian w v a s) β)).re

/-- The real trace of the entry-dependent two-channel Gibbs generator. -/
def taggedPartition (d : ProductFold.Spin X → ℝ) (w : Tag X → ℝ)
    (a : Tag X → ProductFold.Spin X → ProductFold.Spin X → ℝ) (s : ℝ) : ℝ :=
  (Matrix.trace (exp (taggedTwist d w (fun u p q => s * a u p q)))).re

theorem hasDerivAt_taggedPartition (d : ProductFold.Spin X → ℝ) (w : Tag X → ℝ)
    (a : Tag X → ProductFold.Spin X → ProductFold.Spin X → ℝ) (s : ℝ) :
    let A := taggedTwist d w (fun u p q => s * a u p q)
    HasDerivAt (taggedPartition d w a)
      (realTrace (exp A * phaseJet (taggedHopping w) a 1 s)) s := by
  have he : taggedPartition d w a = fun z => realTrace (exp
      (Matrix.diagonal (fun p => (d p : ℂ)) + phaseJet (taggedHopping w) a 0 z)) :=
    funext fun z => congrArg (fun A => realTrace (exp A)) (tagged_eq d w a z)
  dsimp only
  rw [he, tagged_eq]
  exact hasDerivAt_phasePath_trace _ _ _ s

theorem hasDerivAt_deriv_taggedPartition (d : ProductFold.Spin X → ℝ) (w : Tag X → ℝ)
    (a : Tag X → ProductFold.Spin X → ProductFold.Spin X → ℝ) (s : ℝ) :
    let A := taggedTwist d w (fun u p q => s * a u p q)
    let B := phaseJet (taggedHopping w) a 1 s
    let C := phaseJet (taggedHopping w) a 2 s
    HasDerivAt (deriv (taggedPartition d w a)) (realTrace (exp A * C + kernel A A B * B)) s := by
  have he : taggedPartition d w a = fun z => realTrace (exp
      (Matrix.diagonal (fun p => (d p : ℂ)) + phaseJet (taggedHopping w) a 0 z)) :=
    funext fun z => congrArg (fun A => realTrace (exp A)) (tagged_eq d w a z)
  dsimp only
  rw [he, tagged_eq]
  exact hasDerivAt_deriv_phasePath_trace _ _ _ s

theorem hasDerivAt_partition (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (β s : ℝ) :
    let A := (-β : ℂ) • Challenge.hamiltonian w v a s
    HasDerivAt (partition w v a β)
      (realTrace (exp A * phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 1 s)) s := by
  have he : partition w v a β = fun z => realTrace (exp
      (physicalD v β + phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 0 z)) :=
    funext fun z => congrArg (fun A => realTrace (exp A)) (physical_eq w v a β z)
  dsimp only
  rw [he, physical_eq]
  exact hasDerivAt_phasePath_trace _ _ _ s

theorem hasDerivAt_deriv_partition (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (β s : ℝ) :
    let A := (-β : ℂ) • Challenge.hamiltonian w v a s
    let B := phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 1 s
    let C := phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 2 s
    HasDerivAt (deriv (partition w v a β)) (realTrace (exp A * C + kernel A A B * B)) s := by
  have he : partition w v a β = fun z => realTrace (exp
      (physicalD v β + phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 0 z)) :=
    funext fun z => congrArg (fun A => realTrace (exp A)) (physical_eq w v a β z)
  dsimp only
  rw [he, physical_eq]
  exact hasDerivAt_deriv_phasePath_trace _ _ _ s

/-- The frozen curvature in terms of the trace derivatives, at a stationary nonzero trace. -/
theorem curvature_of_stationary (w : X → X → ℝ) (v : X → ℝ) (a : X → X → ℝ) (β : ℝ)
    (hne : partition w v a β 0 ≠ 0) (h₀ : deriv (partition w v a β) 0 = 0) :
    let A := (-β : ℂ) • Challenge.hamiltonian w v a 0
    let B := phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 1 0
    let C := phaseJet (physicalK w β) (fun u _ _ => a u.1 u.2) 2 0
    Challenge.curvature w v a β =
      -(1 / β) * (realTrace (exp A * C + kernel A A B * B) / partition w v a β 0) := by
  exact (hasDerivAt_deriv_mul_log_of_stationary
    (fun s => (hasDerivAt_partition w v a β s).differentiableAt)
    hne h₀ (hasDerivAt_deriv_partition w v a β 0)).deriv

end Physical

end Bec.GibbsPath

#print axioms Bec.GibbsPath.hasDerivAt_deriv_phasePath_trace
#print axioms Bec.GibbsPath.tagged_eq
#print axioms Bec.GibbsPath.physical_eq
#print axioms Bec.GibbsPath.hasDerivAt_taggedPartition
#print axioms Bec.GibbsPath.hasDerivAt_deriv_taggedPartition
#print axioms Bec.GibbsPath.hasDerivAt_partition
#print axioms Bec.GibbsPath.hasDerivAt_deriv_partition
#print axioms Bec.GibbsPath.curvature_of_stationary
