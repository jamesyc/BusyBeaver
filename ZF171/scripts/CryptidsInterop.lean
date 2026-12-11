module
import Turing.RegisterMachine.Tree
import TuringCryptids.RegisterMachine

set_option warningAsError true in
assert_not_imported ZfThirdParty.Tree

open ZfcIndependentTm.VMCorrectness
open Turing.RegisterMachine (DAGTree)
open TuringCryptids.RegisterMachine

-- The native tree resolves on its own. Only the final program crosses the bridge.
example (tree : DAGTree 1) (start : RMState 1 tree.size) :
    RMHalts (encodeProgram (tree.program id)) start ↔
      Turing.RegisterMachine.Halts (tree.program id) (state start) := by
  simpa only [program_encodeProgram] using halts_iff (encodeProgram (tree.program id)) start
