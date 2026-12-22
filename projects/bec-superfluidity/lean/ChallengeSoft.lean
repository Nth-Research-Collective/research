import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Frozen statement of the flow inequality with soft and hard-core sites.
This file imports no solution. Sectors of fixed particle number are finite. Traces over the
whole occupation space are sums over the sectors. -/

noncomputable section

open scoped BigOperators Matrix Matrix.Norms.Operator

namespace ChallengeSoft

variable {X : Type} [Fintype X] [DecidableEq X]

/-- Occupation numbers. A hard-core site holds at most one particle. -/
def Config (hard : X → Bool) : Type := {n : X → ℕ // ∀ x, hard x = true → n x ≤ 1}

instance (hard : X → Bool) : DecidableEq (Config hard) := fun p q => decidable_of_iff _ Subtype.ext_iff.symm

variable {hard : X → Bool}

def number (n : Config hard) : ℕ := ∑ x, n.1 x

/-- One copy with `N` particles, and two copies with `M` particles in total. -/
abbrev Sector (hard : X → Bool) (N : ℕ) : Type := {n : Config hard // number n = N}
abbrev Sector₂ (hard : X → Bool) (M : ℕ) : Type :=
  {p : Config hard × Config hard // number p.1 + number p.2 = M}

theorem le_number (n : Config hard) (x : X) : n.1 x ≤ number n :=
  Finset.single_le_sum (f := n.1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)

instance (N : ℕ) : Fintype (Sector hard N) :=
  Fintype.ofInjective (fun (n : Sector hard N) (x : X) =>
    (⟨n.1.1 x, Nat.lt_succ_of_le ((le_number n.1 x).trans n.2.le)⟩ : Fin (N + 1))) (by
      intro p q h
      apply Subtype.ext
      apply Subtype.ext
      funext x
      exact congrArg Fin.val (congrFun h x))

instance (M : ℕ) : Fintype (Sector₂ hard M) :=
  Fintype.ofInjective (fun (p : Sector₂ hard M) =>
    ((fun x => ⟨p.1.1.1 x, Nat.lt_succ_of_le ((le_number p.1.1 x).trans
        ((Nat.le_add_right _ _).trans p.2.le))⟩ : X → Fin (M + 1)),
     (fun x => ⟨p.1.2.1 x, Nat.lt_succ_of_le ((le_number p.1.2 x).trans
        ((Nat.le_add_left _ _).trans p.2.le))⟩ : X → Fin (M + 1)))) (by
      intro p q h
      have h₁ := (Prod.ext_iff.mp h).1
      have h₂ := (Prod.ext_iff.mp h).2
      apply Subtype.ext
      apply Prod.ext <;> apply Subtype.ext <;> funext x
      · exact congrArg Fin.val (congrFun h₁ x)
      · exact congrArg Fin.val (congrFun h₂ x))

/-- The matrix element `⟨p, b_x q⟩`. -/
def ann (x : X) (p q : Config hard) : ℂ :=
  if q.1 = p.1 + Pi.single x 1 then (Real.sqrt (q.1 x) : ℂ) else 0

/-- The matrix element `⟨p, b_x† q⟩`. -/
def cre (x : X) (p q : Config hard) : ℂ := ann x q p

/-- The matrix element `⟨p, b_x† b_y q⟩`. The sum has at most one nonzero term. -/
def hop (x y : X) (p q : Config hard) : ℂ := ∑' r, cre x p r * ann y r q

/-- Repulsion and site energies. The repulsion vanishes on a hard-core site. -/
def energy (U v : X → ℝ) (n : Config hard) : ℝ :=
  ∑ x, (U x / 2 * ((n.1 x : ℝ) * ((n.1 x : ℝ) - 1)) + v x * (n.1 x : ℝ))

def ham (w : X → X → ℝ) (U v : X → ℝ) (a : X → X → ℝ) (s : ℝ) (p q : Config hard) : ℂ :=
  -(∑ x, ∑ y, ((w x y : ℂ) * Complex.exp (Complex.I * (s * a x y : ℝ))) * hop x y p q) +
    if p = q then (energy U v p : ℂ) else 0

def block (T : Config hard → Config hard → ℂ) (N : ℕ) : Matrix (Sector hard N) (Sector hard N) ℂ :=
  fun p q => T p.1 q.1

def heat (T : Config hard → Config hard → ℂ) (β : ℝ) (N : ℕ) :
    Matrix (Sector hard N) (Sector hard N) ℂ := NormedSpace.exp ((-β : ℂ) • block T N)

/-- The partition trace. -/
def partition (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (a : X → X → ℝ) (β s : ℝ) : ℝ :=
  ∑' N, (Matrix.trace (heat (hard := hard) (ham w U v a s) β N)).re

def curvature (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (a : X → X → ℝ) (β : ℝ) : ℝ :=
  deriv (deriv fun s => -(1 / β) * Real.log (partition hard w U v a β s)) 0

/-- One-copy correlation `⟨b_x† b_y⟩` at zero phase. -/
def corr (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ) (x y : X) : ℝ :=
  (∑' N, (Matrix.trace (heat (hard := hard) (ham w U v (fun _ _ => 0) 0) β N *
    block (hop x y) N)).re) / partition hard w U v (fun _ _ => 0) β 0

/-- `⟨b_x† b_y + b_y b_x†⟩ / 2`. -/
def symmCorr (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ) (x y : X) : ℝ :=
  if x = y then (if hard x = true then 1 / 2 else corr hard w U v β x x + 1 / 2)
  else corr hard w U v β x y

/-! ### Two copies -/

abbrev Entry₂ (hard : X → Bool) : Type := Config hard × Config hard → Config hard × Config hard → ℂ

def block₂ (T : Entry₂ hard) (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  fun p q => T p.1 q.1

def double (T : Config hard → Config hard → ℂ) : Entry₂ hard := fun p q =>
  T p.1 q.1 * (if p.2 = q.2 then 1 else 0) + (if p.1 = q.1 then 1 else 0) * T p.2 q.2

/-- `m_u = b_{1u}† b_{2u} + b_{2u}† b_{1u}`. -/
def exchange (u : X) : Entry₂ hard := fun p q =>
  cre u p.1 q.1 * ann u p.2 q.2 + ann u p.1 q.1 * cre u p.2 q.2

def heat₂ (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ) (M : ℕ) :
    Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  NormedSpace.exp ((-β : ℂ) • block₂ (double (ham w U v (fun _ _ => 0) 0)) M)

def antiComm {n : Type} [Fintype n] (S T : Matrix n n ℂ) : Matrix n n ℂ := S * T + T * S

def anchorOp (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ) (j : X → X → X → ℝ) (x y : X)
    (M : ℕ) : Matrix (Sector₂ hard M) (Sector₂ hard M) ℂ :=
  ∑ u, ((j u x y / (w x y * symmCorr hard w U v β x u * symmCorr hard w U v β y u) : ℝ) : ℂ) •
    block₂ (exchange u) M

/-- One sector of the trace for the midpoint cost of the bond `(x, y)`. -/
def costTerm (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ) (j : X → X → X → ℝ) (x y : X)
    (M : ℕ) : ℝ :=
  (Matrix.trace (heat₂ hard w U v β M * ((1 / 4 : ℂ) • antiComm (anchorOp hard w U v β j x y M)
    (antiComm (anchorOp hard w U v β j x y M) (block₂ (double (hop x y)) M))))).re

def flowCost (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ) (j : X → X → X → ℝ) : ℝ :=
  ∑ x, ∑ y, w x y * ((∑' M, costTerm hard w U v β j x y M) /
    ∑' M, (Matrix.trace (heat₂ hard w U v β M)).re)

def IsAntisymm (a : X → X → ℝ) : Prop := ∀ x y, a y x = -a x y

/-- The series and derivatives in the definitions exist, so no totalized value is used. -/
def WellPosed (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ) (a : X → X → ℝ)
    (j : X → X → X → ℝ) : Prop :=
  (∀ s, Summable fun N => (Matrix.trace (heat (hard := hard) (ham w U v a s) β N)).re) ∧
  (∀ s, 0 < partition hard w U v a β s) ∧
  Differentiable ℝ (partition hard w U v a β) ∧
  DifferentiableAt ℝ (deriv (partition hard w U v a β)) 0 ∧
  (∀ x y, Summable fun N => (Matrix.trace (heat (hard := hard) (ham w U v (fun _ _ => 0) 0) β N *
    block (hop x y) N)).re) ∧
  (∀ x y, x ≠ y → 0 < corr hard w U v β x y) ∧
  (Summable fun M => (Matrix.trace (heat₂ hard w U v β M)).re) ∧
  (∀ x y, Summable fun M => costTerm hard w U v β j x y M)

/-- Proposition 3.1 for a finite connected graph with soft and hard-core sites. -/
def folding : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ),
    0 < β → (∀ x, 0 < U x) →
    (∀ x y, 0 ≤ w x y) → (∀ x y, w x y = w y x) → (∀ x, w x x = 0) →
    (∀ x y, Relation.ReflTransGen (fun a b => 0 < w a b) x y) →
    ∀ (a : X → X → ℝ) (j : X → X → X → ℝ),
      IsAntisymm a → (∀ u, IsAntisymm (j u)) →
      (∀ u x y, w x y = 0 → j u x y = 0) → (∀ u x, ∑ y, j u x y = 0) →
      WellPosed hard w U v β a j ∧
      curvature hard w U v a β * flowCost hard w U v β j ≥
        2 * (∑ u, ∑ x, ∑ y, a x y * j u x y) ^ 2

end ChallengeSoft

#check ChallengeSoft.folding
#print axioms ChallengeSoft.folding
