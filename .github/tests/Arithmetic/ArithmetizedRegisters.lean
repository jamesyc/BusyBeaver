module
import Turing.ClassicalProof.Arithmetic.Internal.ModelBridge
import Turing.RegisterMachine.Basic

set_option warningAsError true in
assert_not_imported Cryptids.Semantics.PA.Zf173.PAMBridge Cryptids.Zf173.Core.RMDefs

open FirstOrder Turing.ClassicalProof.Arithmetic Turing.Arithmetic.Model

example (r : Fin 2) (z n : Fin 3) :
    (.decNZ r z n : Turing.RegisterMachine.Instruction (Fin 2) (Fin 3)) = Turing.RegisterMachine.Instruction.decNZ r z n := rfl

example (program : Turing.RegisterMachine.Program (Fin 2) (Fin 3)) : Turing.RegisterMachine.Program (Fin 2) (Fin 3) := program

example {M : Type} [PAStructure M] [PAModel M] : PAM M ⊨ PA :=
  Turing.ClassicalProof.Arithmetic.Internal.pam_models_PA
