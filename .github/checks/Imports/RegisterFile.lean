module
import Turing.Search.Compiler.RegisterFile

open Turing.Compiler

example : storeOf ([] : List Nat) 0 = 0 := by decide
example : storeOf [5] 0 = 5 ∧ storeOf [5] 1 = 0 ∧ storeOf [5] 11 = 0 := by decide
example : storeOf (List.range' 1 11) 10 = 1 ∧ storeOf (List.range' 1 11) 11 = 0 := by decide
example : storeOf (List.range' 1 12) 0 = 12 ∧ storeOf (List.range' 1 12) 11 = 1 := by decide
