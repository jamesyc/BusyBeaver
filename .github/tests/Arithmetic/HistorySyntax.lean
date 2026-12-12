module
import Turing.Arithmetic.Model.BinaryHistory.Complexity

open Turing.Arithmetic.Model Turing.Arithmetic.Model.BinaryHistory Turing.Machine.Binary.Terminal

example {n : Nat} [NeZero n] (m : TM n) : IsSigmaOne (sigma1Halts m) :=
  sigma1Halts_isSigmaOne m
