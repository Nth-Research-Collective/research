import ChallengeLemmas

/-! Statements of Lemma 4.2 at zero temperature and of Theorem 1 with the definitions of
Theorem 2. This file imports no solution. -/

noncomputable section

open scoped BigOperators Matrix ENNReal Topology
open Filter
open ChallengeSoft ChallengeLimit

namespace ChallengeCooled

/-- Lemma 4.2 at `β = ∞`. The expectations have limits on cooling, and the limits satisfy the
product inequality and, at a hard-core site `u`, its second form. -/
def productCooled : Prop :=
  ∀ (X : Type) [Fintype X] [DecidableEq X] (hard : X → Bool) (w : X → X → ℝ) (U v : X → ℝ),
    (∀ x, 0 < U x) →
    (∀ x y, 0 ≤ w x y) → (∀ x y, w x y = w y x) → (∀ x, w x x = 0) →
    ∀ x y u : X, x ≠ y → x ≠ u → y ≠ u →
      ∃ (G : X → X → ℝ) (n : ℝ),
        (∀ a b, Tendsto (fun β => corr hard w U v β a b) atTop (𝓝 (G a b))) ∧
        Tendsto (fun β => ChallengeLemmas.corrNumber hard w U v β x y u) atTop (𝓝 n) ∧
        G x u * G u y ≤ n + G u u * G x y ∧
        (hard u = true → G x u * G u y ≤ G x y)

/-- Theorem 1 for `0 < β ≤ ∞`, stated with the correlation, condensate density and stiffness of
`ChallengeLimit` at `U = ∞`. -/
def hardCoreUnified : Prop :=
  ∀ (d L : ℕ) (t μ : ℝ) (β : ℝ≥0∞), 0 < t → 0 < β →
    1 / ((L : ℝ) + 3) < condensate d L t ∞ μ β →
    (Challenge.bound L (condensate d L t ∞ μ β) : EReal) ≤ minStiffness d L t ∞ μ β

end ChallengeCooled

#check ChallengeCooled.productCooled
#check ChallengeCooled.hardCoreUnified
