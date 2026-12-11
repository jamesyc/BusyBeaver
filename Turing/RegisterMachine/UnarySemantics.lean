module
public import Turing.RegisterMachine.Basic

/-! Finite register names and control labels for arithmetized programs. -/

@[expose] public section

namespace Turing.ModelMachine.VMCorrectness

abbrev RMInstr (registers labels : Nat) :=
  Turing.RegisterMachine.Instruction (Fin registers) (Fin labels)

abbrev RMProg (registers labels : Nat) :=
  Turing.RegisterMachine.Program (Fin registers) (Fin labels)

end Turing.ModelMachine.VMCorrectness
