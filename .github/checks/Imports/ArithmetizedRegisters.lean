module
import Turing.ClassicalProof.Arithmetic.Internal.ModelBridge
import Turing.RegisterMachine.UnarySemantics

set_option warningAsError true in
assert_not_imported Cryptids.Semantics.PA.Zf173.PAMBridge Cryptids.Zf173.Core.RMDefs

open FirstOrder Turing.ClassicalProof.Arithmetic Turing.ModelMachine.Sigma1
open Turing.ModelMachine.VMCorrectness (RMInstr RMProg)

example (r : Fin 2) (z n : Fin 3) :
    (.decNZ r z n : RMInstr 2 3) = Turing.RegisterMachine.Instruction.decNZ r z n := rfl

example (program : Turing.RegisterMachine.Program (Fin 2) (Fin 3)) : RMProg 2 3 := program

example {M : Type} [PAStructure M] [PAModel M] : PAM M ⊨ PA :=
  Turing.ClassicalProof.Arithmetic.Internal.pam_models_PA
