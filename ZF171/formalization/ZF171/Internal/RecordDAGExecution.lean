/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZF171.VM.TreeResolution
public import Turing.Calculus.CGB2.RegisterLayout

public import ZF171.Verification.Canonical
public import ZF171.Interop.RegisterMachine.ArithTransfer
public import ZF171.Interop.RegisterMachine.DAG.ArithExecution

/-! Specialization of DAG arithmetic execution to the checked ZF171 program. -/

@[expose] public section

namespace ZfcIndependentTm.Sigma1
open Turing.Calculus.CGB2

open Turing.RegisterMachine (ProgramTree)
open ZF171.VM.TreeData
open ZF171.Interop.RegisterMachine (treeProgram)

open FirstOrder FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.VMCorrectness
open ZF171.Verification
open ZF171.Interop.RegisterMachine ZF171.Interop.RegisterMachine.DAG

export ZF171.Interop.RegisterMachine (
  updateRegA iterSndA pa_definableFun1_iterSndA pa_definableFun1_unpackFinA
  pa_packFinA_unpackFinA_iff pa_iterSndA_packFinA pa_exists_encodeRMState_iff pa_definable1_exists_encodeRMState
  pa_definable2_arithRMStepCode ArithRMReachesExistsCode pa_definable2_arithRMReachesExists)

section RegHelpers

abbrev mkRegsA (A : Type) (np t w a d h s1 s2 pl : A) : Fin registerCount → A :=
  Turing.Calculus.CGB2.RegisterLayout.registers np t w a d h s1 s2 pl

end RegHelpers

private theorem recordLogicalProg_cast (pc : Fin registerDAG.size) :
    logicalRegisterProgram (pc.cast registerDAG_size) = treeProgram registerDAG pc := by
  have h : (pc.cast registerDAG_size).cast registerDAG_size.symm = pc := by
    ext; rfl
  exact congrArg (treeProgram registerDAG) h

abbrev SubExecA (A : Type) [L_arith.Structure A] := ZF171.Interop.RegisterMachine.DAG.SubExecA A registerDAG

abbrev subExecA_inc {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_inc A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_decZero {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_decZero A _ registerCount registerDAG
    registerDAG_wellFormed registerDAG_depths

abbrev subExecA_decSucc {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_decSucc A _ registerCount registerDAG
    registerDAG_wellFormed registerDAG_depths

abbrev subExecA_clrDec {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_clrDec A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_breakTo {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_breakTo A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_continueTo {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_continueTo A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_incContinue {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_incContinue A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_incBreak {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_incBreak A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_halt {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_halt A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_nodeLeftHalt {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeLeftHalt A _ registerCount registerDAG

abbrev subExecA_nodeLeftBrk1 {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeLeftBrk1 A _ registerCount registerDAG

abbrev subExecA_nodeLeftBrkSucc {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeLeftBrkSucc A _ registerCount registerDAG

abbrev subExecA_nodeLeftCont {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeLeftCont A _ registerCount registerDAG

abbrev subExecA_nodeSeqHalt {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeSeqHalt A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_nodeSeqNorm {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeSeqNorm A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_nodeSeqBrk {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeSeqBrk A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_nodeSeqContEsc {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeSeqContEsc A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_nodeSeqContLoop {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeSeqContLoop A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_decCont1_zero {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_decCont1_zero A _ registerCount registerDAG
    registerDAG_wellFormed (registerDAG_instruction id)

abbrev subExecA_decCont1_succ {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_decCont1_succ A _ registerCount registerDAG
    registerDAG_wellFormed (registerDAG_instruction id)

abbrev subExecA_nodeSeqContBrk1 {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeSeqContBrk1 A _ registerCount registerDAG registerDAG_wellFormed

abbrev subExecA_nodeSeqContBrkEsc {A : Type} [L_arith.Structure A] :=
  @ZF171.Interop.RegisterMachine.DAG.subExecA_nodeSeqContBrkEsc A _ registerCount registerDAG registerDAG_wellFormed

section

variable {A : Type} [L_arith.Structure A]

theorem arithRMHalts_recordLogicalProg_of_treeProg
    {s₀ : ArithRMState A registerCount registerDAG.size}
    (h : ArithRMHalts A (treeProgram registerDAG) s₀) :
    ArithRMHalts A logicalRegisterProgram ⟨s₀.pc.cast registerDAG_size, s₀.regs⟩ := by
  refine arithRMHalts_castProg registerDAG_size (treeProgram registerDAG) logicalRegisterProgram
    (fun pc => ?_) s₀ h
  have h1 : logicalRegisterProgram (pc.cast registerDAG_size) = treeProgram registerDAG pc :=
    recordLogicalProg_cast pc
  rw [h1]
  cases treeProgram registerDAG pc <;> rfl

end

end ZfcIndependentTm.Sigma1
