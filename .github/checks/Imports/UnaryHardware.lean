module
import Turing.RegisterMachine.Tape.UnaryHardware

set_option warningAsError true in
assert_not_imported Cryptids.Zf173.Core.TuringMachine

open Turing.RegisterMachine.UnaryProtocol

example (hw : Hardware 2 1) (rows : Rows (Fin 2)) (valid : hw.checkRows rows = true) :
    rows hw.copy1 false = ⟨true, .right, some hw.delTest⟩ :=
  (hw.checked_of_checkRows valid).copy1Off
