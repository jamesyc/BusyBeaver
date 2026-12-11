module
import Turing.RegisterMachine.Observable

open Turing.RegisterMachine.Observable

private def dec : Program Nat
  | 0 => some (.dec 3 1 2)
  | _ => some .halt

example : successors dec dec (0, 0) = some [(1, 1), (2, 2)] := by decide

example (store : Store) : Halts dec 0 store := by
  by_cases zero : store 3 = 0
  · exact .zero rfl zero (.stop rfl)
  · exact .pos rfl zero (.stop rfl)
