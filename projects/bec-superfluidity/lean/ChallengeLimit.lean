import Challenge
import ChallengeSoft
import Mathlib.Data.ENNReal.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Topology.Instances.EReal.Lemmas

/-! Frozen statement of Theorem 2 of the paper: every positive on-site repulsion.
This file imports only the two earlier statement files and Mathlib. It imports no solution.
The repulsion `U` and the inverse temperature `β` are extended nonnegative numbers, so `U = ∞` is
the hard-core model and `β = ∞` is the cooled state. The dimension is `d + 1` and the side is `L + 3`. -/

noncomputable section

open scoped BigOperators ENNReal Topology
open Filter Challenge

namespace ChallengeLimit

variable {d L : ℕ}

/-- Every site is hard core exactly when `U = ∞`. -/
def hardAt (d L : ℕ) (U : ℝ≥0∞) : Torus d L → Bool := fun _ => open Classical in decide (U = ∞)

/-- The number of sites. -/
def volume (d L : ℕ) : ℝ := Fintype.card (Torus d L)

/-! ### Finite volume and finite inverse temperature `b`. At `U = ∞`, `U.toReal = 0`. -/

def gibbsCorr (t : ℝ) (U : ℝ≥0∞) (μ b : ℝ) (x y : Torus d L) : ℝ :=
  ChallengeSoft.corr (hardAt d L U) (torusWeights t) (fun _ => U.toReal) (fun _ => -μ) b x y

def response (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (a : Torus d L → ℝ) (b : ℝ) : ℝ :=
  ChallengeSoft.curvature (hardAt d L U) (torusWeights t) (fun _ => U.toReal) (fun _ => -μ)
    (torusPhase a) b / (2 * t * normSq a)

/-- The value at `β`. At `β = ∞` this is the cooling limit at fixed volume. -/
def thermal (β : ℝ≥0∞) (f : ℝ → ℝ) : ℝ := open Classical in
  if β = ∞ then limUnder atTop f else f β.toReal

/-! ### The quantities of the paper -/

/-- `G(r) = ⟨b_x† b_{x+r}⟩` at `x = 0`. -/
def green (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (β : ℝ≥0∞) (r : Torus d L) : ℝ :=
  thermal β fun b => gibbsCorr t U μ b 0 r

/-- `n_0 = V⁻¹ ∑_r G(r)`. -/
def condensate (d L : ℕ) (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (β : ℝ≥0∞) : ℝ :=
  (∑ r : Torus d L, green t U μ β r) / volume d L

/-- `V⁻¹ ∑_r e^{i q·r} G(r)`. The sum is real because `G` is even. -/
def mode (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (β : ℝ≥0∞) (q : Torus d L) : ℝ :=
  (∑ r : Torus d L, Complex.exp (Complex.I * ((2 * Real.pi / ((L : ℝ) + 3) *
    ∑ i, ((q i).val : ℝ) * (r i).val : ℝ) : ℂ)) * (green t U μ β r : ℂ)).re / volume d L

/-- `n_s(k)` for the profile `a`. At `β = ∞` the Hessian is taken before the cooling limit. -/
def stiffness (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (β : ℝ≥0∞) (a : Torus d L → ℝ) : ℝ :=
  thermal β (response t U μ a)

/-- `min_{k_1 = 0} n_s(k)` over every nonzero profile `cos(k·x + α)`. -/
def minStiffness (d L : ℕ) (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (β : ℝ≥0∞) : EReal :=
  ⨅ k : {k : Torus d L × ℝ // k.1 0 = 0 ∧ 0 < normSq (profile k.1 k.2)},
    (stiffness t U μ β (profile k.1.1 k.1.2) : EReal)

/-- The energy levels of `H` over all sectors. -/
def levels (d L : ℕ) (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) : Set ℝ :=
  {E | ∃ N, (E : ℂ) ∈ spectrum ℂ (ChallengeSoft.block (hard := hardAt d L U)
    (ChallengeSoft.ham (torusWeights t) (fun _ => U.toReal) (fun _ => -μ) (fun _ _ => 0) 0) N)}

/-- `p_Λ(μ)`: `(βV)⁻¹ log Tr e^{-βH}`, and `-min spec(H) / V` at `β = ∞`. -/
def pressure (d L : ℕ) (t : ℝ) (U : ℝ≥0∞) (β : ℝ≥0∞) (μ : ℝ) : ℝ := open Classical in
  if β = ∞ then -sInf (levels d L t U μ) / volume d L
  else Real.log (ChallengeSoft.partition (hardAt d L U) (torusWeights t) (fun _ => U.toReal)
    (fun _ => -μ) (fun _ _ => 0) β.toReal 0) / (β.toReal * volume d L)

/-- The upper density slope `ρ₊` along the sequence of sides `ℱ`. -/
def densitySlope (ℱ : Filter ℕ) (d : ℕ) (t : ℝ) (U : ℝ≥0∞) (β : ℝ≥0∞) (μ : ℝ) : EReal :=
  ⨅ δ : {δ : ℝ // 0 < δ}, limsup
    (fun L => (((pressure d L t U β (μ + δ) - pressure d L t U β μ) / δ : ℝ) : EReal)) ℱ

/-! ### The statements -/

/-- The definitions are meaningful at each volume: the series and derivatives exist, both cooling
limits exist, `G` does not depend on the base point, and `H` has a lowest level. -/
def Defined (d L : ℕ) (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) : Prop :=
  (∀ (b : ℝ) (a : Torus d L → ℝ), 0 < b → ChallengeSoft.WellPosed (hardAt d L U) (torusWeights t)
    (fun _ => U.toReal) (fun _ => -μ) b (torusPhase a) 0) ∧
  (∀ x y : Torus d L, ∃ g, Tendsto (fun b => gibbsCorr t U μ b x y) atTop (𝓝 g)) ∧
  (∀ a : Torus d L → ℝ, ∃ s, Tendsto (response t U μ a) atTop (𝓝 s)) ∧
  (∀ (b : ℝ) (x r : Torus d L), 0 < b → gibbsCorr t U μ b x (x + r) = gibbsCorr t U μ b 0 r) ∧
  IsLeast (levels d L t U μ) (sInf (levels d L t U μ))

/-- Theorem 2, with the remarks on `ρ₊`. The side runs along any filter `ℱ ≤ atTop`. The choice
`ℱ = atTop` is the theorem, and the other choices are the subsequences that the paper mentions. -/
def everyRepulsion : Prop :=
  ∀ (d : ℕ) (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (β : ℝ≥0∞), 0 < t → 0 < U → 0 < β →
    (∀ L, Defined d L t U μ) ∧
    ∀ ℱ : Filter ℕ, ℱ.NeBot → ℱ ≤ atTop →
      -- (a)
      (0 < liminf (fun L => (condensate d L t U μ β : EReal)) ℱ →
        0 < liminf (fun L => minStiffness d L t U μ β) ℱ) ∧
      -- `ρ₊` is finite
      ∃ ρ : ℝ, densitySlope ℱ d t U β μ = ρ ∧
        -- (b)
        (∀ n : ℝ, 0 < n → Tendsto (fun L => condensate d L t U μ β) ℱ (𝓝 n) →
          Tendsto (fun L => ⨆ q : {q : Torus d L // q ≠ 0}, mode t U μ β q.1) ℱ (𝓝 0) →
          0 < ρ ∧ ((n ^ 2 / (2 * ρ) : ℝ) : EReal) ≤
            liminf (fun L => minStiffness d L t U μ β) ℱ) ∧
        -- the value of `ρ₊` when the thermodynamic pressure exists near `μ`
        (∀ p : ℝ → ℝ, (∀ᶠ ν in 𝓝 μ, Tendsto (fun L => pressure d L t U β ν) ℱ (𝓝 (p ν))) →
          HasDerivWithinAt p ρ (Set.Ioi μ) μ ∧
          (DifferentiableAt ℝ p μ → Tendsto (fun L => green (d := d) (L := L) t U μ β 0) ℱ (𝓝 ρ)))

end ChallengeLimit

#check ChallengeLimit.everyRepulsion
#print axioms ChallengeLimit.everyRepulsion
