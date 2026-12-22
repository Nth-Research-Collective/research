import SixRatWitness
import SixInteger
import Mathlib.Algebra.Order.Archimedean.Basic

namespace SixRatHard

open Challenge SixChallenge SixCouple

theorem exists_small_weight (ε : ℚ) (hε : 0 < ε) : ∃ k : ℕ, weight (k : ℤ) < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (show (2 : ℚ)⁻¹ < 1 by norm_num)
  exact ⟨k, by simpa [weight, zpow_neg, zpow_natCast, inv_pow] using hk⟩

theorem small_cost (D : BinaryCRA.OpDFA) (z : ℕ) (h : ¬ Bounded (SixCompile.compile D z))
    (ε : ℚ) (hε : 0 < ε) : ∃ w : List Bool, costRat (SixCompile.compile D z) w < ε := by
  obtain ⟨k, hk⟩ := exists_small_weight ε hε
  let E := RegexDFA.prefixDFA D (2 ^ z) (Nat.two_pow_pos z)
  have hm : ∃ m, SixTrials.LegalLength (SixParse.language E) m ∧ 2 * k + 4 ≤ m := by
    by_contra! hab
    apply h
    apply (SixInteger.bounded_iff D z).2
    exact ⟨2 * k + 4, fun m hl => (hab m hl).le⟩
  obtain ⟨m, hm, hm'⟩ := hm
  obtain ⟨w, hw⟩ := SixRatWitness.below E m k hm' hm
  refine ⟨w, ?_⟩
  rw [SixCompile.compile_eq, SixRows.cost_rat]
  exact hw.trans hk

theorem isolated_iff_bounded (D : BinaryCRA.OpDFA) (z : ℕ) :
    Isolated (SixCompile.compile D z) ↔ Bounded (SixCompile.compile D z) := by
  refine ⟨?_, isolated_of_bounded D z⟩
  rintro ⟨ε, hε, hb⟩
  by_contra h
  obtain ⟨w, hw⟩ := small_cost D z h ε hε
  exact (not_lt_of_ge (hb w)) hw

theorem numeratorOne_iff_isolated {r : ℕ} (A : Code r) : NumeratorOne A ↔ Isolated A := by
  constructor
  · rintro ⟨d, hd, hw⟩
    have hd' : (0 : ℚ) < d := by exact_mod_cast hd
    refine ⟨1 / (d : ℚ), div_pos (by norm_num) hd', fun w => ?_⟩
    exact (div_le_iff₀ hd').2 (by rw [mul_comm]; exact hw w)
  · rintro ⟨ε, hε, hw⟩
    obtain ⟨d, hd⟩ := exists_nat_gt (1 / ε)
    have hpos : (0 : ℚ) < d := (div_pos one_pos hε).trans hd
    refine ⟨d, by exact_mod_cast hpos, fun w => ?_⟩
    exact ((div_lt_iff₀ hε).1 hd).le.trans (mul_le_mul_of_nonneg_left (hw w) hpos.le)

theorem hardness (T : SixSource.Test) (hT : Computable T) :
    ∃ compile : ℕ → Code 6, Computable compile ∧ ∀ z,
      Admissible (compile z) ∧
      (Isolated (compile z) ↔ ∃ a : ℕ, ∀ b : ℕ, T (z, a, b) = true) ∧
      (NumeratorOne (compile z) ↔ ∃ a : ℕ, ∀ b : ℕ, T (z, a, b) = true) := by
  obtain ⟨D, hD⟩ := SixSpectrum.dfa_spectrum hT
  refine ⟨SixCompile.compile D, SixCompile.computable_compile D, fun z => ?_⟩
  have hiff : Isolated (SixCompile.compile D z) ↔ ∃ a : ℕ, ∀ b : ℕ, T (z, a, b) = true := by
    rw [isolated_iff_bounded, SixInteger.bounded_iff, ← SixSource.eligible_bounded_iff T z]
    constructor
    · rintro ⟨M, hM⟩
      refine ⟨M, fun n hn => ?_⟩
      have hp (i : ℕ) : i ≤ (2 : ℕ) ^ i := by
        induction i with
        | zero => decide
        | succ i ih => have h := Nat.two_pow_pos i; rw [pow_succ]; omega
      exact (hp n).trans (hM (2 ^ n) ((hD z _).mpr ⟨n, hn, rfl⟩))
    · rintro ⟨M, hM⟩
      refine ⟨2 ^ M, fun m hm => ?_⟩
      obtain ⟨n, hn, rfl⟩ := (hD z m).mp hm
      exact Nat.pow_le_pow_right (by decide) (hM n hn)
  exact ⟨SixCompile.compile_admissible D z, hiff, (numeratorOne_iff_isolated _).trans hiff⟩

theorem positive_control : ∃ A : Code 6, Admissible A ∧ Isolated A ∧ NumeratorOne A := by
  obtain ⟨compile, _, h⟩ := hardness (fun _ => true) (Computable.const true)
  exact ⟨compile 0, (h 0).1, (h 0).2.1.mpr ⟨0, fun _ => rfl⟩, (h 0).2.2.mpr ⟨0, fun _ => rfl⟩⟩

theorem negative_control : ∃ A : Code 6, Admissible A ∧ ¬ Isolated A ∧ ¬ NumeratorOne A := by
  obtain ⟨compile, _, h⟩ := hardness (fun _ => false) (Computable.const false)
  refine ⟨compile 0, (h 0).1, ?_, ?_⟩
  · intro hi
    obtain ⟨_, hb⟩ := (h 0).2.1.mp hi
    exact Bool.noConfusion (hb 0)
  · intro hi
    obtain ⟨_, hb⟩ := (h 0).2.2.mp hi
    exact Bool.noConfusion (hb 0)

end SixRatHard

#print axioms SixRatHard.small_cost
#print axioms SixRatHard.isolated_iff_bounded
#print axioms SixRatHard.numeratorOne_iff_isolated
#print axioms SixRatHard.hardness
#print axioms SixRatHard.positive_control
#print axioms SixRatHard.negative_control
