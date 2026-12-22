import SixChallenge
import SixVerifyInteger
import SixRatUpper

example : SixChallenge.frozen := @SixInteger.answer
example : SixChallenge.frozenRat := @SixRatUpper.answer

private def halfReset : Challenge.Code 1 :=
  [((0, [.inr [(0, 1)]]), (0, [.inl 0]), .inr [(0, 0)])]

theorem exact_comparison_controls :
    Challenge.Admissible halfReset ∧
    SixDyadic.cost halfReset [false, false] = (8, 2) ∧
    SixDyadic.cost halfReset [false, true] = (8, 8) ∧
    SixRatUpper.compare halfReset 3 [false, false] = false ∧
    SixRatUpper.compare halfReset 4 [false, false] = true ∧
    SixRatUpper.compare halfReset 1 [false, true] = true ∧
    SixRatUpper.matrix (([] : Challenge.Code 1), 1, Encodable.encode [true]) = false := by
  unfold Challenge.Admissible
  decide

#print axioms SixInteger.answer
#print axioms SixRatUpper.answer
#print axioms SixRatHard.positive_control
#print axioms SixRatHard.negative_control
#print axioms exact_comparison_controls
