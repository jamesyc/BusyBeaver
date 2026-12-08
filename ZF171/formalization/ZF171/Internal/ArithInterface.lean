/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.ArithInterface
public import ZF171.VM.TreeData

@[expose] public section

namespace ZfcIndependentTm.Sigma1

open ZF171.VM.TreeData

open FirstOrder.Language
open ZfcIndependentTm.VMCorrectness

/-- Initial canonical `ArithRMState` of `logicalRegisterProgram` inside `A`. -/
def arithRecordCanonicalState (A : Type) [L_arith.Structure A] :
    ArithRMState A registerCount registerProgramSize :=
  ArithRMState.ofNat A ⟨21, fun r => if r.val = 0 then 2 else 0⟩

end ZfcIndependentTm.Sigma1
