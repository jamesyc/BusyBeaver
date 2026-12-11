/- Adapted from Cryptids Zf173 CEnumSimArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the vendor licenses.
-/
module
public import Turing.RegisterMachine.ModelArithmetic
public import Berkeley_279.Search.TreeResolution
public import Turing.Calculus.CGB2.RegisterLayout

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open Turing.Calculus.CGB2
open FirstOrder FirstOrder.Language
open Turing.RegisterMachine (ProgramTree DAGPrim)
open Turing.Arithmetic.Model
open Turing.ModelMachine.VMCorrectness (RMProg)
open Berkeley_279.Search.TreeData

abbrev arithmeticProgram : RMProg registerCount registerDAG.size := registerDAG.programWithFallback id (fun _ => .halt)

end Berkeley_279.Search.ArithmeticTree
