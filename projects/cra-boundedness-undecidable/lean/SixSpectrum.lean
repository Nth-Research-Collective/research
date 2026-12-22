import SixTrials
import SixTrialSource
import RegexDFA

namespace SixSpectrum

open Counter SixTrials

theorem legal_length_iff (p : Frag Bool) (m : ℕ) :
    LegalLength p.matches' m ↔
      Runs (p * SixTrialSource.drain m) (pairStore 0 0) (pairStore 0 0) := by
  have hz : pairStore 0 0 = fun _ => 0 := by funext b; cases b <;> rfl
  rw [hz]
  simp only [LegalLength, Runs, SixTrialSource.drain, RegularExpression.matches'_mul,
    Language.mem_mul, RegexDFA.mem_atom_pow_matches', RegularExpression.matches'_char]
  constructor
  · rintro ⟨w, hw, hr⟩
    refine ⟨w ++ (List.replicate m (.dec false) ++ [.zero false]), ?_, ?_⟩
    · exact ⟨w, hw, _, ⟨_, rfl, _, Set.mem_singleton _, rfl⟩, rfl⟩
    · simpa only [List.append_assoc] using hr
  · rintro ⟨_, ⟨w, hw, _, ⟨_, rfl, u, hu, rfl⟩, rfl⟩, hr⟩
    have he : u = [.zero false] := hu
    subst u
    exact ⟨w, hw, by simpa only [List.append_assoc] using hr⟩

theorem legal_length_source (p : Frag Bool) (z m : ℕ) :
    LegalLength ((atom (.inc false) ^ (2 ^ z) * p).matches') m ↔
      SixTrialSource.legalDrain p z m := legal_length_iff _ _

/-- One fixed base DFA works for every instance. Only its loading prefix
    changes. This statement concerns legal drain lengths, not CRA costs. -/
theorem dfa_spectrum {T : SixSource.Test} (hT : Computable T) :
    ∃ D : BinaryCRA.OpDFA, ∀ z m,
      LegalLength {w | (RegexDFA.prefixDFA D (2 ^ z) (by positivity)).accepts w} m ↔
        ∃ n, SixSource.eligible T z n ∧ m = 2 ^ n := by
  obtain ⟨p, hp⟩ := SixTrialSource.legal_drain_spectrum hT
  obtain ⟨D, hD⟩ := RegexDFA.exists_opDFA p
  refine ⟨D, fun z m => ?_⟩
  have hEq : {w | (RegexDFA.prefixDFA D (2 ^ z) (by positivity)).accepts w} =
      (atom (.inc false) ^ (2 ^ z) * p).matches' := by
    ext w
    exact RegexDFA.prefixDFA_accepts_iff D p hD _ _ w
  rw [hEq, legal_length_source, hp]

end SixSpectrum

#print axioms SixSpectrum.dfa_spectrum
