import Challenge
import NonintegerTails
import TailBounds
import CriticalLawStableExist
import Summation
import HalfLoadBridge
import CriticalMoments

open Filter MeasureTheory
open scoped Topology

namespace Solution

open FossHalfLoad

universe u

/-- Complete proof of `Challenge.frozen.{u}` assembled from the verified modules:
    - noninteger loads (`NonintegerTails.nonintegerTails_proved`),
    - side conditions (`TailBounds.challenge_side_conditions`),
    - existence of the critical law (`CriticalLawStableExist.exists_criticalLaw_all`),
    - integer loads across all five regimes (`Summation.integerTails_proved`),
    - half-loaded two-server specialization including Foss's `3 c^2 x^(-2) log x` law
      (`HalfLoadBridge.halfLoadTails_of_integerTails` and `CriticalMoments.criticalMoment_gaussian_one_two`). -/
theorem answer : Challenge.frozen.{u} := by
  intro Ω _ μ _ s ρ α A B hρ hρs hα hQ F hF D
  refine ⟨fun hnonint => nonintegerTails_proved hρ hρs hα hQ hF hnonint, ?_⟩
  intro k hρk hlight variance time
  subst hρk
  have hk : 0 < k := by exact_mod_cast hρ
  have hks : k < s := by exact_mod_cast hρs
  refine ⟨challenge_side_conditions hk hα hQ hF hlight,
    exists_criticalLaw_all hα, fun ν hC => ?_⟩
  have hint := integerTails_proved hk hks hα hQ hF hlight hC
  refine ⟨hint, fun hs2 hk1 => ?_⟩
  subst hs2; subst hk1
  have hQ1 : QueueInput μ A B 1 := by simpa using hQ
  have htime_eq : critTime μ A B α 1 = T α (tail μ (B 0)) (V μ (A 0) (B 0) 1) := by
    unfold critTime; simp only [Nat.cast_one]
  have hint1 : integerTails 2 1 α ν (tail μ (B 0))
      (T α (tail μ (B 0)) (V μ (A 0) (B 0) 1)) (waitTail μ 2 A B) := htime_eq ▸ hint
  have hhalf := halfLoadTails_of_integerTails hα hQ1 hlight
    (fun hα2 => criticalMoment_gaussian_one_two (by linarith) hC) hint1
  dsimp only [F, D, time, variance]
  simpa only [Nat.cast_one] using hhalf

#print axioms answer

end Solution
