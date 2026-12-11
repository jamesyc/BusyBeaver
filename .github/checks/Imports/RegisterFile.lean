module
import Turing.Search.Compiler.RegisterFile

open Turing.Compiler

example : storeOf (count := 12) ([] : List Nat) 0 = 0 := by decide
example : storeOf (count := 12) [5] 0 = 5 ∧ storeOf (count := 12) [5] 1 = 0 ∧ storeOf (count := 12) [5] 11 = 0 := by decide
example : storeOf (count := 12) (List.range' 1 11) 10 = 1 ∧ storeOf (count := 12) (List.range' 1 11) 11 = 0 := by decide
example : storeOf (count := 12) (List.range' 1 12) 0 = 12 ∧ storeOf (count := 12) (List.range' 1 12) 11 = 1 := by decide
