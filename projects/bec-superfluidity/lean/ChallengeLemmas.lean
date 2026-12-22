import ChallengeLimit

/-! The two lemmas of Section 4, stated for soft and hard-core sites. -/

noncomputable section

open scoped BigOperators Matrix ENNReal
open Challenge (Torus)
open ChallengeSoft ChallengeLimit

namespace ChallengeLemmas

/-- `⟨b_x† b_y n_u⟩`. -/
def corrNumber {X : Type} [Fintype X] [DecidableEq X] (hard : X → Bool) (w : X → X → ℝ)
    (U v : X → ℝ) (β : ℝ) (x y u : X) : ℝ :=
  (∑' N, (Matrix.trace (heat (hard := hard) (ham w U v (fun _ _ => 0) 0) β N *
    block (fun p q => hop x y p q * (q.1 u : ℂ)) N)).re) / partition hard w U v (fun _ _ => 0) β 0

/-- Coordinate monotonicity. `G` is even in each coordinate, and it does not increase as one
coordinate goes from `0` to half the side. At `β = ∞` it is the cooled correlation. -/
def monotonicity : Prop :=
  ∀ (d L : ℕ) (t : ℝ) (U : ℝ≥0∞) (μ : ℝ) (β : ℝ≥0∞), 0 < t → 0 < U → 0 < β →
    ∀ (i : Fin (d + 1)) (r : Torus d L),
      green t U μ β (Function.update r i (-r i)) = green t U μ β r ∧
      ∀ j k : ℕ, j ≤ k → k ≤ (L + 3) / 2 →
        green t U μ β (Function.update r i (k : ZMod (L + 3))) ≤
          green t U μ β (Function.update r i (j : ZMod (L + 3)))

/-- The product inequality on a finite graph, and its second form at a hard-core site. -/
def product : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ) (β : ℝ),
    0 < β → (∀ x, 0 < U x) →
    (∀ x y, 0 ≤ w x y) → (∀ x y, w x y = w y x) → (∀ x, w x x = 0) →
    ∀ x y u : X, x ≠ y → x ≠ u → y ≠ u →
      (Summable fun N => (Matrix.trace (heat (hard := hard) (ham w U v (fun _ _ => 0) 0) β N *
        block (fun p q => hop x y p q * (q.1 u : ℂ)) N)).re) ∧
      corr hard w U v β x u * corr hard w U v β u y ≤
        corrNumber hard w U v β x y u + corr hard w U v β u u * corr hard w U v β x y ∧
      (hard u = true →
        corr hard w U v β x u * corr hard w U v β u y ≤ corr hard w U v β x y)

end ChallengeLemmas

#check ChallengeLemmas.monotonicity
#check ChallengeLemmas.product
#print axioms ChallengeLemmas.product
