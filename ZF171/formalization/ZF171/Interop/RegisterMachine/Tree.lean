module

public import Turing.RegisterMachine.Tree
public import TuringCryptids.RegisterMachine

/-! Adapt native tree resolution to the register types used by the arithmetic
and machine interpretation libraries. -/

@[expose] public section

namespace ZF171.Interop.RegisterMachine

open Turing.RegisterMachine (ProgramTree)
open ZfcIndependentTm.VMCorrectness

def treeProgram {R : Nat} (root : ProgramTree R) : RMProg R root.size :=
  TuringCryptids.RegisterMachine.encodeProgram (root.programWithFallback id (fun _ => .halt))

end ZF171.Interop.RegisterMachine
