module

public import Turing.RegisterMachine.Tree
public import TuringCryptids.RegisterMachine

/-! Adapt native tree resolution to the register types used by the arithmetic
and machine interpretation libraries. -/

@[expose] public section

namespace ZF171.Interop.RegisterMachine

open Turing.RegisterMachine (DAGTree)
open ZfcIndependentTm.VMCorrectness

def treeProgram {R : Nat} (root : DAGTree R) : RMProg R root.size :=
  TuringCryptids.RegisterMachine.encodeProgram (root.program id)

end ZF171.Interop.RegisterMachine
