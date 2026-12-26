import Mathlib

/-!
# Noise windows: definitions, outside theorems, and the statements

Everything needed to read the theorems is in this file. It imports only Mathlib.

* `MaxSol` : maximal solutions of `X_t = x + ∫₀ᵗ b(X_s) ds + w_t` for one continuous path `w`.
* `IsSDE`  : solutions of `dX = b(X) dt + σ dB`, `X_0 = x`, up to their lifetime `ζ`.
* `GAS`, `Nonexplosive`, `ExpErgodic`, `Escapes`, `MayExplode` : the long-time behaviours.
* `Outside.*` : theorems that are **assumed**, not proved, in this development. Four are known
  theorems. `TransienceTest` and `ExplosionTest` are proved in the text of the paper (Section 8).
* `Statement.windows`, `Statement.undecidable` : the two results.
-/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace NoiseWindows

/-- A polynomial vector field on `ℝ^ι` with rational coefficients. -/
def field {ι : Type} (p : ι → MvPolynomial ι ℚ) (S : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 fun i => MvPolynomial.aeval (fun k => S k) (p i)

/-- The time interval `[0, ζ)`. -/
def life (ζ : ℝ≥0∞) : Set ℝ := {t | 0 ≤ t ∧ ENNReal.ofReal t < ζ}

section defs
variable {ι : Type} [Fintype ι]

/-- `X` is the maximal solution of `X_t = x + ∫₀ᵗ b(X_s) ds + w_t`, with lifetime `ζ`: the equation
holds on `[0, ζ)`, and `|X_t| → ∞` as `t ↑ ζ` if `ζ < ∞`. Values `X t` with `t ∉ [0, ζ)` are
irrelevant. -/
structure MaxSol (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (x : EuclideanSpace ℝ ι)
    (w X : ℝ → EuclideanSpace ℝ ι) (ζ : ℝ≥0∞) : Prop where
  pos : 0 < ζ
  cont : ContinuousOn X (life ζ)
  eq : ∀ t ∈ life ζ, X t = x + (∫ s in (0)..t, b (X s)) + w t
  blowup : ζ ≠ ∞ → Tendsto (fun t => ‖X t‖) (𝓝[<] ζ.toReal) atTop

/-- The origin is an equilibrium of `S' = b(S)`, there is a solution from every point, every
solution is global and converges to the origin, and the origin is Lyapunov stable. -/
def GAS (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  b 0 = 0 ∧ (∀ x, ∃ X ζ, MaxSol b x 0 X ζ) ∧
  (∀ x X ζ, MaxSol b x 0 X ζ → ζ = ∞ ∧ Tendsto X atTop (𝓝 0)) ∧
  ∀ ε > 0, ∃ δ > 0, ∀ x X ζ, ‖x‖ < δ → MaxSol b x 0 X ζ → ∀ t ∈ life ζ, ‖X t‖ < ε

/-- Brownian motion in `ℝ^ι`: the coordinates are independent real Brownian motions. -/
structure IsBM {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι) : Prop where
  coord : ∀ i, IsBrownianReal (fun t ω => B t ω i) P
  indep : iIndepFun (fun i ω => fun t : ℝ≥0 => B t ω i) P

/-- `(X, ζ)` solves `dX = b(X) dt + σ dB`, `X_0 = x`, up to its lifetime `ζ`. -/
structure IsSDE (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
    (X : ℝ → Ω → EuclideanSpace ℝ ι) (ζ : Ω → ℝ≥0∞) : Prop where
  prob : IsProbabilityMeasure P
  bm : IsBM P B
  meas : ∀ t, 0 ≤ t → AEMeasurable (X t) P
  measζ : AEMeasurable ζ P
  path : ∀ᵐ ω ∂P, MaxSol b x (fun t => σ • B t.toNNReal ω) (fun t => X t ω) (ζ ω)

/-- `p t x` is the law of `X_t` on `{t < ζ}` for every solution started from `x`. -/
def IsTrans (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ)
    (p : ℝ → EuclideanSpace ℝ ι → Measure (EuclideanSpace ℝ ι)) : Prop :=
  ∀ x (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) B X ζ, IsSDE b σ x P B X ζ →
    ∀ t, 0 ≤ t → p t x = (P.restrict {ω | ENNReal.ofReal t < ζ ω}).map (X t)

/-- No solution explodes. -/
def Nonexplosive (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ) : Prop :=
  ∀ x (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) B X ζ, IsSDE b σ x P B X ζ →
    ∀ᵐ ω ∂P, ζ ω = ∞

/-- Harris ergodicity with weight `W`: the process does not explode, there is exactly one invariant
probability measure `π`, and `|P_t(x, A) - π(A)| ≤ W(x) e^{-κt}` for all `t`, `x`, `A`. -/
def ErgodicWith (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ)
    (W : EuclideanSpace ℝ ι → ℝ) : Prop :=
  ∃ p, IsTrans b σ p ∧ (∀ t, 0 ≤ t → ∀ x, p t x univ = 1) ∧
    ∃ π : Measure (EuclideanSpace ℝ ι), IsProbabilityMeasure π ∧
      (∀ μ : Measure (EuclideanSpace ℝ ι), IsProbabilityMeasure μ →
        ((∀ t, 0 ≤ t → ∀ A, MeasurableSet A → ∫⁻ x, p t x A ∂μ = μ A) ↔ μ = π)) ∧
      ∃ κ > 0, ∀ t, 0 ≤ t → ∀ x A, MeasurableSet A →
        |(p t x).real A - π.real A| ≤ W x * Real.exp (-κ * t)

/-- Exponential ergodicity with a weight of polynomial growth. -/
def ExpErgodic (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ) : Prop :=
  ∃ (C : ℝ) (m : ℕ), ErgodicWith b σ fun x => C * (1 + ‖x‖) ^ m

/-- From every starting point, almost surely, the solution is global and `|X_t| → ∞`. -/
def Escapes (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ) : Prop :=
  ∀ x (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) B X ζ, IsSDE b σ x P B X ζ →
    ∀ᵐ ω ∂P, ζ ω = ∞ ∧ Tendsto (fun t => ‖X t ω‖) atTop atTop

/-- From every starting point the lifetime is finite with positive probability. -/
def MayExplode (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ) : Prop :=
  ∀ x (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) B X ζ, IsSDE b σ x P B X ζ →
    0 < P {ω | ζ ω < ∞}

/-- Infinitely differentiable. -/
def Smooth (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) b

/-- The generator `L F = b · ∇F + (s/2) ΔF`, with `s = σ²`. -/
def generator (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (s : ℝ)
    (F : EuclideanSpace ℝ ι → ℝ) (S : EuclideanSpace ℝ ι) : ℝ :=
  fderiv ℝ F S (b S) + s / 2 * Laplacian.laplacian F S

end defs

/-! ### Outside theorems, assumed and not proved here -/

namespace Outside

/-- **Assumed** (Picard–Lindelöf, Wiener). For a smooth drift the equation has a maximal solution
from every point, and its law is determined: there is a transition function. -/
def WellPosed : Prop :=
  ∀ (ι : Type) [Fintype ι] (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (σ : ℝ),
    Smooth b → (∃ p, IsTrans b σ p) ∧
      ∀ x, ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (B : ℝ≥0 → Ω → EuclideanSpace ℝ ι)
        (X : ℝ → Ω → EuclideanSpace ℝ ι) (ζ : Ω → ℝ≥0∞), IsSDE b σ x P B X ζ

/-- **Assumed** (Khasminskii's test for nonexplosion). -/
def NonexplosionTest : Prop :=
  ∀ (ι : Type) [Fintype ι] (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ c C : ℝ) (V : EuclideanSpace ℝ ι → ℝ),
    Smooth b → ContDiff ℝ 2 V → (∀ S, 0 ≤ V S) → Tendsto V (cocompact _) atTop →
    (∀ S, generator b (σ ^ 2) V S ≤ c * V S + C) → Nonexplosive b σ

/-- **Assumed** (Harris' theorem; compare Meyn and Tweedie 1993, Theorem 6.1, and Hairer and
Mattingly 2011, Theorem 1.2). A drift condition and nondegenerate noise give exponential ergodicity
with weight a multiple of `V`. -/
def HarrisTheorem : Prop :=
  ∀ (ι : Type) [Fintype ι] (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ β C : ℝ) (V : EuclideanSpace ℝ ι → ℝ),
    Smooth b → 0 < σ → 0 < β → ContDiff ℝ 2 V → (∀ S, 1 ≤ V S) →
    Tendsto V (cocompact _) atTop →
    (∀ S, generator b (σ ^ 2) V S ≤ -β * V S + C) → ∃ M : ℝ, 0 ≤ M ∧ ErgodicWith b σ fun x => M * V x

/-- **Assumed** (transience test). If `V > 0`, `inf V = 0`, and `L V ≤ 0` where `V < d`, then
almost surely `|X_t| → ∞` on the event that the solution is global. -/
def TransienceTest : Prop :=
  ∀ (ι : Type) [Fintype ι] (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ d : ℝ) (V : EuclideanSpace ℝ ι → ℝ),
    Smooth b → 0 < σ → 0 < d → ContDiff ℝ 2 V → (∀ S, 0 < V S) → (∀ ε > 0, ∃ S, V S < ε) →
    (∀ S, V S < d → generator b (σ ^ 2) V S ≤ 0) →
    ∀ x (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) B X ζ, IsSDE b σ x P B X ζ →
      ∀ᵐ ω ∂P, ζ ω = ∞ → Tendsto (fun t => ‖X t ω‖) atTop atTop

/-- **Assumed** (explosion test). If moreover `L V ≤ -c < 0` where `V < d`, the lifetime is finite
with positive probability from every starting point. -/
def ExplosionTest : Prop :=
  ∀ (ι : Type) [Fintype ι] (b : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (σ d c : ℝ) (V : EuclideanSpace ℝ ι → ℝ),
    Smooth b → 0 < σ → 0 < d → 0 < c → ContDiff ℝ 2 V → (∀ S, 0 < V S) →
    (∀ ε > 0, ∃ S, V S < ε) → (∀ S, V S < d → generator b (σ ^ 2) V S ≤ -c) → MayExplode b σ

/-- **Assumed** (Davis, Putnam, Robinson, Matiyasevich). Every computably enumerable set of natural
numbers is Diophantine. -/
def DPRM : Prop :=
  ∀ H : Set ℕ, REPred (· ∈ H) → ∃ (k : ℕ) (P : MvPolynomial (Fin (k + 1)) ℤ),
    ∀ n, n ∈ H ↔ ∃ m : Fin (k + 1) → ℕ, m 0 = n ∧ MvPolynomial.aeval (fun j => (m j : ℤ)) P = 0

end Outside

/-- The outside theorems used. -/
structure OutsideTheorems : Prop where
  wellPosed : Outside.WellPosed
  nonexplosion : Outside.NonexplosionTest
  harris : Outside.HarrisTheorem
  transience : Outside.TransienceTest
  explosion : Outside.ExplosionTest
  dprm : Outside.DPRM

namespace Statement

/-- **Theorem 1.** For every computably enumerable set `H` of natural numbers there are polynomial fields
`b₀, b₁` with rational coefficients in the same dimension such that the origin is globally
asymptotically stable for both, the `b₀`-diffusion never explodes, and for all `n ≥ 1` and all `σ`
with `|σ - 1/n| ≤ 1/(1000 n²)`: if `n ∉ H` both diffusions are exponentially ergodic; if `n ∈ H` the
`b₀`-diffusion escapes to infinity almost surely from every point, and the `b₁`-diffusion explodes
in finite time with positive probability from every point. -/
def windows : Prop :=
  ∀ H : Set ℕ, REPred (· ∈ H) →
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (b₀ b₁ : ι → MvPolynomial ι ℚ),
      GAS (field b₀) ∧ GAS (field b₁) ∧ (∀ σ, Nonexplosive (field b₀) σ) ∧
      ∀ (n : ℕ) (σ : ℝ), 1 ≤ n → |σ - 1 / n| ≤ 1 / (1000 * (n : ℝ) ^ 2) →
        (n ∉ H → ExpErgodic (field b₀) σ ∧ ExpErgodic (field b₁) σ) ∧
        (n ∈ H → Escapes (field b₀) σ ∧ MayExplode (field b₁) σ)

/-- **Theorem 2.** There are fixed polynomial fields `b₀, b₁` with rational coefficients, both
with a globally asymptotically stable origin, such that at each noise intensity `1/n` exactly one of the
two alternatives holds, and no algorithm decides from `n` which one. -/
def undecidable : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (b₀ b₁ : ι → MvPolynomial ι ℚ),
    GAS (field b₀) ∧ GAS (field b₁) ∧ (∀ σ, Nonexplosive (field b₀) σ) ∧
    (∀ n : ℕ, Xor' (ExpErgodic (field b₀) (1 / (n + 1))) (Escapes (field b₀) (1 / (n + 1)))) ∧
    (∀ n : ℕ, Xor' (ExpErgodic (field b₁) (1 / (n + 1))) (MayExplode (field b₁) (1 / (n + 1)))) ∧
    (¬ ComputablePred fun n : ℕ => ExpErgodic (field b₀) (1 / (n + 1))) ∧
    (¬ ComputablePred fun n : ℕ => Escapes (field b₀) (1 / (n + 1))) ∧
    (¬ ComputablePred fun n : ℕ => ExpErgodic (field b₁) (1 / (n + 1))) ∧
    (¬ ComputablePred fun n : ℕ => MayExplode (field b₁) (1 / (n + 1)))

end Statement

end NoiseWindows
