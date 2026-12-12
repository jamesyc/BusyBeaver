module
import Turing.Calibration.Interpretation.Certificates

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Turing.Calibration

private def selectionOnly : FilterTheoryConfig where
  selection := filterSentenceFor chosenOp .J .D
  equations := []

example {φ : ArithmeticSentence} (h : graphTheoryFor selectionOnly ⊢ translatedSentence φ) :
    arithmeticTheoryFor selectionOnly ⊢ φ :=
  arithmeticTheoryFor_admits selectionOnly h
