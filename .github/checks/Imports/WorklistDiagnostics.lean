module
import Turing.Verification.Worklist

open Turing.Verification.Worklist

private def star : Nat → Option (List Nat)
  | 0 => some [1, 2, 3]
  | _ => some []

example : inspect star 1 0 = .exhausted [0] [1, 2, 3] 1 := rfl
example : resume star 3 (inspect star 1 0) = .closed [3, 2, 1, 0] 4 := by decide
example : inspect (fun _ : Nat => none) 1 4 = .missingRow 4 [] [] 1 := rfl
example : inspect (fun x : Nat => some [x]) 1 0 = .exhausted [0] [0] 1 := by decide
example : inspect (fun x : Nat => some [x]) 2 0 = .closed [0] 2 := by decide

example : (resume star 3 (inspect star 1 0)).processed = 4 := by decide
