import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Independence.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Computability.Halting
import Mathlib.Computability.PartrecCode

/-! # The statement

This file imports only Mathlib. It contains all definitions, the four theorems from the literature that are
assumed (`BernardElKharroubi`, `TaylorWilliams`, `DupuisWilliams`, `BaeumerKresin`), and the full claim `Frozen`. -/

namespace Orthant
open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

variable {d : ℕ}

/-! ## Reflection in the orthant -/

/-- `Z` starts at `z`, has drift `θ` and noise `B`, and is reflected with regulators `Y`:
`Z(t) = z + θ t + B(t) + R Y(t) ≥ 0`, and `Y_i` grows only while `Z_i = 0`. -/
structure Reflects (θ : Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (B Z Y : ℝ≥0 → Fin d → ℝ) : Prop where
  eq : ∀ t, Z t = z + (t : ℝ) • θ + B t + R.mulVec (Y t)
  nonneg : ∀ t i, 0 ≤ Z t i
  contZ : Continuous Z
  contY : Continuous Y
  zero : Y 0 = 0
  mono : Monotone Y
  flat : ∀ i s t, s ≤ t → (∀ u, s ≤ u → u ≤ t → 0 < Z u i) → Y t i = Y s i

/-- A fluid path is a solution without noise. -/
def Fluid (θ : Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (Z Y : ℝ≥0 → Fin d → ℝ) : Prop :=
  Reflects θ R z 0 Z Y

/-- Global stability: every fluid path from every starting point tends to `0`. -/
def Stable (θ : Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ z Z Y, Fluid θ R z Z Y → Tendsto Z atTop (𝓝 0)

/-- `R` has diagonal `1` and is completely `S`: for each nonempty `J` there is `x > 0` on `J` with `R_JJ x > 0`. -/
def Adm (R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ i, R i i = 1) ∧ ∀ J : Finset (Fin d), J.Nonempty →
    ∃ x : Fin d → ℝ, (∀ i ∈ J, 0 < x i) ∧ ∀ i ∈ J, 0 < ∑ j ∈ J, R i j * x j

/-- `B` is a Brownian motion with covariance `Γ` for the filtration `ℱ`. The law of an increment is given by the laws
of its linear functionals. Continuity of the paths is part of `Reflects`. -/
structure IsBM {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (Γ : Matrix (Fin d) (Fin d) ℝ) (B : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  zero : ∀ᵐ ω ∂P, B 0 ω = 0
  adapted : ∀ t, Measurable[ℱ t] (B t)
  indep : ∀ s t, s ≤ t → Indep (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) (ℱ s) P
  law : ∀ s t : ℝ≥0, s ≤ t → ∀ v : Fin d → ℝ,
    P.map (fun ω => ∑ i, v i * (B t ω i - B s ω i)) = gaussianReal 0 (Real.toNNReal ((t - s) * ∑ i, ∑ j, v i * Γ i j * v j))

/-- `Z` is a semimartingale reflecting Brownian motion with data `(θ, Γ, R)` from `z`. -/
structure SRBM {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (θ : Fin d → ℝ)
    (Γ R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) (B Z Y : ℝ≥0 → Ω → Fin d → ℝ) : Prop where
  bm : IsBM P ℱ Γ B
  adZ : ∀ t, Measurable[ℱ t] (Z t)
  adY : ∀ t, Measurable[ℱ t] (Y t)
  path : ∀ᵐ ω ∂P, Reflects θ R z (fun t => B t ω) (fun t => Z t ω) (fun t => Y t ω)

/-- The first time in `U`. It is `∞` if there is none. -/
noncomputable def hit (Z : ℝ≥0 → Fin d → ℝ) (U : Set (Fin d → ℝ)) : ℝ≥0∞ := ⨅ t : ℝ≥0, ⨅ _ : Z t ∈ U, (t : ℝ≥0∞)

/-- Positive recurrence: from every starting point the mean time to reach each open neighborhood of `0` is finite. -/
def PosRec (θ : Fin d → ℝ) (Γ R : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 ‹_›)
    (z : Fin d → ℝ) (B Z Y : ℝ≥0 → Ω → Fin d → ℝ), SRBM P ℱ θ Γ R z B Z Y →
    ∀ U : Set (Fin d → ℝ), IsOpen U → 0 ∈ U → ∫⁻ ω, hit (fun t => Z t ω) U ∂P < ∞

/-! ## Turing machines -/

/-- (number of states, number of symbols, table). The entry of `(q, a)` has index `q * sy + a`.
An entry is `none` (halt) or (new state, new symbol, move), where the moves `0, 1, 2` mean `-1, 0, 1`.
The symbol `0` is the blank. -/
abbrev TM := ℕ × ℕ × List (Option (ℕ × ℕ × Fin 3))

namespace TM
def st (T : TM) : ℕ := T.1
def sy (T : TM) : ℕ := T.2.1
def ent (T : TM) (i : ℕ) : Option (ℕ × ℕ × Fin 3) := (T.2.2[i]?).join

/-- At least two states and two symbols, and no entry leaves the ranges. -/
structure Ok (T : TM) : Prop where
  st2 : 2 ≤ T.st
  sy2 : 2 ≤ T.sy
  ent_lt : ∀ i q a μ, T.ent i = some (q, a, μ) → q < T.st ∧ a < T.sy

/-- One step from `(state, tape)`, with the head on cell `0`: write, move the tape, change the state. -/
def Step (T : TM) (c c' : ℕ × (ℤ → ℕ)) : Prop :=
  ∃ q a, ∃ μ : Fin 3, T.ent (c.1 * T.sy + c.2 0) = some (q, a, μ) ∧ c'.1 = q ∧
    ∀ k : ℤ, c'.2 k = Function.update c.2 0 a (k + ((μ : ℕ) - 1))

/-- Configurations of the machine. -/
def IsCfg (T : TM) (c : ℕ × (ℤ → ℕ)) : Prop := c.1 < T.st ∧ ∀ k, c.2 k < T.sy

/-- An infinite run. -/
def Run (T : TM) (c : ℕ → ℕ × (ℤ → ℕ)) : Prop := T.IsCfg (c 0) ∧ ∀ n, T.Step (c n) (c (n + 1))

/-- Every run, from every state and every tape, is finite. -/
def Mortal (T : TM) : Prop := ∀ c, ¬ T.Run c

/-- There is an infinite run from a tape with finitely many nonblank cells. -/
def Escapes (T : TM) : Prop := ∃ c, T.Run c ∧ {k | (c 0).2 k ≠ 0}.Finite
end TM

/-- The program `c` halts on input `0`. -/
def Halts (c : Nat.Partrec.Code) : Prop := (c.eval 0).Dom

/-! ## The theorems from the literature that are assumed -/

/-- Bernard and El Kharroubi 1991: a fluid path exists from every starting point. -/
def BernardElKharroubi : Prop := ∀ (d : ℕ) (θ : Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ), Adm R →
  ∀ z, (∀ i, 0 ≤ z i) → ∃ Z Y, Fluid θ R z Z Y

/-- Taylor and Williams 1993: an SRBM exists from every starting point. -/
def TaylorWilliams : Prop := ∀ (d : ℕ) (θ : Fin d → ℝ) (Γ R : Matrix (Fin d) (Fin d) ℝ), Adm R → Γ.PosDef →
  ∀ z, (∀ i, 0 ≤ z i) → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (ℱ : Filtration ℝ≥0 ‹_›) (B Z Y : ℝ≥0 → Ω → Fin d → ℝ), SRBM P ℱ θ Γ R z B Z Y

/-- Dupuis and Williams 1994: global stability of the fluid paths implies positive recurrence. -/
def DupuisWilliams : Prop := ∀ (d : ℕ) (θ : Fin d → ℝ) (Γ R : Matrix (Fin d) (Fin d) ℝ), Adm R → Γ.PosDef →
  Stable θ R → PosRec θ Γ R

/-- Baeumer and Kresin 2026, Proposition 3.2: a computable map from programs to Turing machines. The machine is mortal
if the program halts, and has an infinite run from a finite configuration if it does not. -/
def BaeumerKresin : Prop := ∃ T : Nat.Partrec.Code → TM, Computable T ∧
  ∀ c, (T c).Ok ∧ (Halts c → (T c).Mortal) ∧ (¬ Halts c → (T c).Escapes)

/-! ## The claim -/

/-- `(a, b, c)` stands for the rational number `(a - b) / (c + 1)`. Every rational number has such a code. -/
abbrev QCode := ℕ × ℕ × ℕ
def QCode.val (x : QCode) : ℚ := ((x.1 : ℚ) - x.2.1) / (x.2.2 + 1)

/-- A list of codes gives `θ` (the first `d` entries) and `R` (the next `d²` entries, row by row). -/
def thetaOf (d : ℕ) (L : List QCode) : Fin d → ℝ := fun i => ((L.getD i (0, 0, 0)).val : ℝ)
def matOf (d : ℕ) (L : List QCode) : Matrix (Fin d) (Fin d) ℝ := fun i j => ((L.getD (d + d * i + j) (0, 0, 0)).val : ℝ)

/-- The algorithm `f` answers the question `Q` for all rational `(θ, R)` with `R` completely `S`.
It may do anything, also run forever, on other inputs. -/
def Decides (d : ℕ) (Q : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ → Prop) (f : List QCode →. Bool) : Prop :=
  Partrec f ∧ ∀ L, Adm (matOf d L) → ∃ b ∈ f L, b = true ↔ Q (thetaOf d L) (matOf d L)

/-- Stability from one given starting point: every fluid path from `z` tends to `0`. -/
def StableFrom (θ : Fin d → ℝ) (R : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : Prop :=
  ∀ Z Y, Fluid θ R z Z Y → Tendsto Z atTop (𝓝 0)

/-- The algorithm `f` decides stability from a given starting point. Its input is a list that codes `(θ, R)`, with `R`
completely `S`, and a list whose first `d` entries code a starting point `z ≥ 0`. -/
def DecidesFrom (d : ℕ) (f : List QCode × List QCode →. Bool) : Prop :=
  Partrec f ∧ ∀ L z, Adm (matOf d L) → (∀ i, 0 ≤ thetaOf d z i) →
    ∃ b ∈ f (L, z), b = true ↔ StableFrom (thetaOf d L) (matOf d L) (thetaOf d z)

/-- Theorem 1.1. -/
def Main (d : ℕ) : Prop :=
  (¬ ∃ f, Decides d Stable f) ∧
  (∀ Γ : Matrix (Fin d) (Fin d) ℝ, Γ.PosDef → ¬ ∃ f, Decides d (fun θ R => PosRec θ Γ R) f) ∧
  ¬ ∃ f, DecidesFrom d f

/-- Theorem 1.2. -/
def Reduction (d : ℕ) : Prop :=
  ∃ D : Nat.Partrec.Code → List QCode, Computable D ∧ ∀ c, Adm (matOf d (D c)) ∧
    (Halts c → ∃ K : ℝ, ∀ z Z Y, Fluid (thetaOf d (D c)) (matOf d (D c)) z Z Y → ∀ t : ℝ≥0, K * ‖z‖ ≤ t → Z t = 0) ∧
    (¬ Halts c → ∃ z : Fin d → ℚ,
      (∃ Z Y, Fluid (thetaOf d (D c)) (matOf d (D c)) (fun i => z i) Z Y) ∧
      (∀ Z Y, Fluid (thetaOf d (D c)) (matOf d (D c)) (fun i => z i) Z Y → Tendsto (fun t => ‖Z t‖) atTop atTop) ∧
      ∀ Γ : Matrix (Fin d) (Fin d) ℝ, Γ.PosDef → ∃ ϱ : ℝ, 0 < ϱ ∧
        ∀ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P) (ℱ : Filtration ℝ≥0 ‹_›)
          (B Z Y : ℝ≥0 → Ω → Fin d → ℝ),
          SRBM P ℱ (thetaOf d (D c)) Γ (matOf d (D c)) (fun i => ϱ * z i) B Z Y →
          ∃ E, MeasurableSet E ∧ 0 < P E ∧
            ∀ ω ∈ E, (∀ t, 1 ≤ ‖Z t ω‖) ∧ Tendsto (fun t => ‖Z t ω‖) atTop atTop)

/-- The full claim. -/
def Frozen : Prop := BernardElKharroubi → TaylorWilliams → DupuisWilliams → BaeumerKresin →
  ∀ d, 1040 ≤ d → Main d ∧ Reduction d

end Orthant
