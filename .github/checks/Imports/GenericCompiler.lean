module
import Turing.Search.Compiler.RegisterArithmetic
import Turing.Search.Compiler.Factorization
import Turing.Search.Compiler.Allocation

open Turing (Store)

open Turing.Compiler

private def booleanLoop : Program Bool := Source.whileDecrementing true (Source.inc false)
private def highRegister : Program (Fin 13) := Source.inc 12

example (s : Store Nat Bool) : Executes (Source.clear true) s .normal (s.set true 0) :=
  Source.run_clear true s

example (s : Store Nat (Fin 13)) : Executes highRegister s .normal (s.set 12 (s 12 + 1)) :=
  Source.run_inc 12 s

example : sameProgram (normalize (.seq highRegister (Source.inc 0)))
    (normalize (.seq (Source.inc 0) highRegister)) = true := by decide

example : (Source.ifZeroElseDecrement (Reg := Bool) true Source.halt).needs = (0, 0) := rfl
