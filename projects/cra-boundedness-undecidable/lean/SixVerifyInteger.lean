import SixChallenge
import SixInteger

example : SixChallenge.frozen := @SixInteger.answer

private def acceptsAll : BinaryCRA.OpDFA := ⟨1, by decide, fun q _ => q, fun _ => true⟩

theorem admissible_with_positive_output :
    ∃ A : Challenge.Code 6, Challenge.Admissible A ∧
      ∃ w : List Bool, 0 < Challenge.cost A w := by
  let D := RegexDFA.prefixDFA acceptsAll (2 ^ 0) (Nat.two_pow_pos 0)
  have hl : SixTrials.LegalLength (SixParse.language D) 1 := by
    refine ⟨[.inc false], ?_, ?_⟩
    · change D.accepts [.inc false]
      rfl
    · change some (Function.update (Function.update (fun _ : Bool => (0 : ℕ)) false 1) false 0) = _
      congr 1
      funext j
      cases j <;> rfl
  obtain ⟨w, hw⟩ := SixAmplify.above D 1 0 (by decide) hl
  refine ⟨SixCompile.compile acceptsAll 0, SixCompile.compile_admissible _ _, w, ?_⟩
  rw [SixCompile.compile_eq, SixRows.cost_int]
  exact hw

#print axioms SixInteger.answer
#print axioms admissible_with_positive_output
