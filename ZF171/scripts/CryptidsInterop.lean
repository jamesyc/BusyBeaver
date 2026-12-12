module
import Turing.RegisterMachine.Tree
import TuringCryptids.RegisterMachine

set_option warningAsError true in
assert_not_imported ZfThirdParty.Tree

open ZfcIndependentTm.VMCorrectness
open Turing.RegisterMachine (ProgramTree)
open TuringCryptids.RegisterMachine

-- The native tree resolves on its own. Only the final program crosses the bridge.
example (tree : ProgramTree 1) (start : RMState 1 tree.size) :
    RMHalts (encodeProgram (tree.programWithFallback id (fun _ => .halt))) start ↔
      Turing.PartialRun.Halts
        (Turing.RegisterMachine.step (tree.programWithFallback id (fun _ => .halt))) (state start) := by
  simpa only [program_encodeProgram] using halts_iff (encodeProgram (tree.programWithFallback id (fun _ => .halt))) start
