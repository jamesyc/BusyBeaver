/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZF171.VM.TreeResolution
public import Turing.RegisterMachine.Tree.Execution
public import ZF171.VM.RegisterLayout
public import ZF171.Enumeration.AxiomBlocks
public import Turing.Machine.Simulation
public import Turing.Calculus.CGB2.Enumerator
public import Cryptids.Zf173.Core.TuringMachine
public import Mathlib.Tactic.Set
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Group.Defs

/-!
# Register-machine simulation of the ZF171 proof enumerator

Adapted from the Apache-2.0 Cryptids ZF173 constructive simulation. The fresh
stage writes the current index to the second scratch register. The decoder
therefore executes SHIFT with that index as its unconsumed tail.
-/

@[expose] public section

namespace ConjectureMachines.Zf171

open ZF171.VM.TreeData

open ConjectureMachines
open ZfcIndependentTm
open ZfcIndependentTm.VMCorrectness
open Turing.RegisterMachine (DAGTree DAGPrim)
open Turing
open Turing.Calculus.CGB2

attribute [-simp] Nat.add_eq_left Nat.left_eq_add Nat.add_eq_right Nat.right_eq_add

/-! ## 1. Register Helpers & `RegisterMachine.run` Algebra -/

abbrev mkRegsNat (np t w a d h s1 s2 pl : ℕ) : Fin registerCount → ℕ :=
  ZF171.VM.RegisterLayout.registers np t w a d h s1 s2 pl

private theorem run_succ_left {R P : Nat} (prog : RegisterMachine.Program (Fin R) (Fin P))
    (n : Nat) (s : RegisterMachine.State (Fin R) (Fin P)) :
    RegisterMachine.run prog (n + 1) s =
      (RegisterMachine.step prog s).bind (RegisterMachine.run prog n) :=
  PartialRun.advance_succ_left _ _ _

private def RMReachesPos (s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)) : Prop :=
  ∃ k : ℕ, 0 < k ∧ RegisterMachine.run (registerDAG.program id) k s₁ = some s₂

private theorem rmReachesPos_step {s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h : RegisterMachine.step (registerDAG.program id) s₁ = some s₂) : RMReachesPos s₁ s₂ :=
  ⟨1, Nat.zero_lt_one, by rw [run_succ_left, h]; rfl⟩

private theorem rmReachesPos_trans {s₁ s₂ s₃ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h1 : RMReachesPos s₁ s₂) (h2 : RMReachesPos s₂ s₃) : RMReachesPos s₁ s₃ := by
  rcases h1 with ⟨k₁, hk₁, hr1⟩
  rcases h2 with ⟨k₂, hk₂, hr2⟩
  exact ⟨k₁ + k₂, by omega, PartialRun.advance_join hr1 hr2⟩

private theorem rmHalts_of_reachesPos {s₁ s₂ : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size)}
    (h1 : RMReachesPos s₁ s₂) (h2 : RegisterMachine.Halts (registerDAG.program id) s₂) :
    RegisterMachine.Halts (registerDAG.program id) s₁ := by
  rcases h1 with ⟨k, _, hr⟩
  obtain ⟨m, finish, ran, stop⟩ := h2
  exact ⟨k + m, finish, PartialRun.advance_join hr ran, stop⟩

/-! ## 2. Constructive execution of the register tree -/

private def SubExecNat (u : DAGTree registerCount) (regs₀ : Fin registerCount → ℕ)
    (ex : DAGTree.Exit) (regs₁ : Fin registerCount → ℕ) : Prop :=
  ∀ (pref : List Bool) (k₀ : Fin registerDAG.size),
    DAGTree.subtree registerDAG pref = some u →
    registerDAG.locate pref 0 = some k₀.val →
    match ex with
    | .halt => RegisterMachine.Halts (registerDAG.program id) ⟨k₀, regs₀⟩
    | _ => ∀ tgt : Fin registerDAG.size,
        DAGTree.exitTarget registerDAG pref ex = some tgt →
        RMReachesPos ⟨k₀, regs₀⟩ ⟨tgt, regs₁⟩

private theorem subExecNat_inc (r : Fin registerCount) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.inc r)) regs .norm (RegisterMachine.write regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.program id k₀ = .inc r tgt :=
    DAGTree.program_inc_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

private theorem subExecNat_decZero (r : Fin registerCount) {regs : Fin registerCount → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    DAGTree.program_dec_of_leaf (mapReg := id) registerDAG_wellFormed hloc registerDAG_depths hsub
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hz])

private theorem subExecNat_decSucc {r : Fin registerCount} {regs : Fin registerCount → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) : SubExecNat (.leaf (.dec r)) regs .norm (RegisterMachine.write regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    DAGTree.program_dec_of_leaf (mapReg := id) registerDAG_wellFormed hloc registerDAG_depths hsub
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hsucc])

private theorem subExecNat_clrDec (r : Fin registerCount) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.clrDec r)) regs .norm (RegisterMachine.write regs r 0) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.program id k₀ = .decNZ r tgt k₀ :=
    DAGTree.program_clrDec_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  have hloop : ∀ v : ℕ, ∀ rs : Fin registerCount → ℕ, rs r = v →
      RMReachesPos ⟨k₀, rs⟩ ⟨tgt, RegisterMachine.write rs r 0⟩ := by
    intro v
    induction v with
    | zero =>
      intro rs hrz
      have hupd : RegisterMachine.write rs r 0 = rs := by
        funext i; unfold RegisterMachine.write; split_ifs with hi
        · subst hi; exact hrz.symm
        · rfl
      rw [hupd]
      exact rmReachesPos_step (by simp [RegisterMachine.step, hprog, hrz])
    | succ m ih =>
      intro rs hrsucc
      have h1 : RMReachesPos ⟨k₀, rs⟩ ⟨k₀, RegisterMachine.write rs r m⟩ :=
        rmReachesPos_step (by simp [RegisterMachine.step, hprog, hrsucc])
      have h2 := ih (RegisterMachine.write rs r m) (by simp [RegisterMachine.write])
      have hupd : RegisterMachine.write (RegisterMachine.write rs r m) r 0 = RegisterMachine.write rs r 0 := by
        funext i; unfold RegisterMachine.write; split_ifs <;> rfl
      rw [hupd] at h2
      exact rmReachesPos_trans h1 h2
  exact hloop (regs r) regs rfl

private theorem subExecNat_breakTo (d : ℕ) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.program id k₀ = .jmp tgt :=
    DAGTree.program_breakTo_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

private theorem subExecNat_continueTo (d : ℕ) (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.program id k₀ = .jmp tgt :=
    DAGTree.program_continueTo_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

private theorem subExecNat_incContinue (r : Fin registerCount) (d : ℕ) (regs : Fin registerCount →
    ℕ) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) (RegisterMachine.write regs r (regs r + 1)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : registerDAG.program id k₀ = .inc r tgt :=
    DAGTree.program_incContinue_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub htgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, hprog])

private theorem subExecNat_halt (regs : Fin registerCount → ℕ) :
    SubExecNat (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have hprog : registerDAG.program id k₀ = .halt :=
    DAGTree.program_halt_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub
  exact ⟨0, _, rfl, by simp [RegisterMachine.step, hprog]⟩

private theorem subExecNat_inc_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount → ℕ}
    (hupd : RegisterMachine.write regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.inc r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_inc r regs

private theorem subExecNat_decSucc_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : RegisterMachine.write regs r v = regs₁) :
    SubExecNat (.leaf (.dec r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_decSucc hsucc

private theorem subExecNat_incContinue_eq {r : Fin registerCount} {d : ℕ}
    {regs regs₁ : Fin registerCount → ℕ}
    (hupd : RegisterMachine.write regs r (regs r + 1) = regs₁) :
    SubExecNat (.leaf (.incContinue r d)) regs (.cont d) regs₁ :=
  hupd ▸ subExecNat_incContinue r d regs

private theorem subExecNat_clrDec_eq {r : Fin registerCount} {regs regs₁ : Fin registerCount → ℕ}
    (hupd : RegisterMachine.write regs r 0 = regs₁) :
    SubExecNat (.leaf (.clrDec r)) regs .norm regs₁ :=
  hupd ▸ subExecNat_clrDec r regs

private abbrev natSubtreeReach (a : Fin registerDAG.size) (x : Fin registerCount → Nat)
    (b : Fin registerDAG.size) (y : Fin registerCount → Nat) : Prop :=
  RMReachesPos ⟨a, x⟩ ⟨b, y⟩

private abbrev natSubtreeHalt (pc : Fin registerDAG.size) (regs : Fin registerCount → Nat) : Prop :=
  RegisterMachine.Halts (registerDAG.program id) ⟨pc, regs⟩

private theorem subExecNat_nodeLeftHalt {n : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hl : SubExecNat l regs₀ .halt regs₁) :
    SubExecNat (.node n l r) regs₀ .halt regs₁ :=
  DAGTree.SubtreeExecution.nodeLeftHalt (root := registerDAG) (regs₁ := regs₁)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hl

private theorem subExecNat_nodeLeftBrk1 {n : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hl : SubExecNat l regs₀ (.brk 1) regs₁) :
    SubExecNat (.node n l r) regs₀ .norm regs₁ :=
  DAGTree.SubtreeExecution.nodeLeftBrk1 (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hl

private theorem subExecNat_nodeLeftCont {n d : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ : Fin registerCount → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ (.cont d) regs₁) :
    SubExecNat (.node n l r) regs₀ (.cont d) regs₁ :=
  DAGTree.SubtreeExecution.nodeLeftCont (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    hd hl

private theorem subExecNat_nodeSeqHalt {n : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .halt regs₂) :
    SubExecNat (.node n l r) regs₀ .halt regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqHalt (root := registerDAG) (regs₂ := regs₂)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmHalts_of_reachesPos h1 h2) hl hr

private theorem subExecNat_nodeSeqNorm {n : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ .norm regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqNorm (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

private theorem subExecNat_nodeSeqBrk {n d : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ} (hd : 0 < d)
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.brk d) regs₂) :
    SubExecNat (.node n l r) regs₀ (.brk d) regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqBrk (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hd hl hr

private theorem subExecNat_nodeSeqContEsc {n d : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.cont (d + 1)) regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqContEsc (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

private theorem subExecNat_nodeSeqContLoop {n : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ regs₂ regs₃ : Fin registerCount → ℕ} {ex : DAGTree.Exit}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.cont 1) regs₂)
    (ih : SubExecNat (.node n l r) regs₂ ex regs₃) :
    SubExecNat (.node n l r) regs₀ ex regs₃ :=
  DAGTree.SubtreeExecution.nodeSeqContLoop (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) (fun h1 h2 => rmHalts_of_reachesPos h1 h2) hl hr ih


private theorem subExecNat_decCont1_zero (r : Fin registerCount) {regs : Fin registerCount → ℕ}
    (hz : regs r = 0) : SubExecNat (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    DAGTree.program_decCont1_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub (registerDAG_instruction id k₀)
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hz])

private theorem subExecNat_decCont1_succ {r : Fin registerCount} {regs : Fin registerCount →
    ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) :
      SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) (RegisterMachine.write regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    DAGTree.program_decCont1_of_leaf (mapReg := id) registerDAG_wellFormed hloc hsub (registerDAG_instruction id k₀)
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  exact rmReachesPos_step (by simp [RegisterMachine.step, instruction, hsucc])

private theorem subExecNat_decCont1_succ_eq {r : Fin registerCount}
    {regs regs₁ : Fin registerCount → ℕ} {v : ℕ}
    (hsucc : regs r = v + 1) (hupd : RegisterMachine.write regs r v = regs₁) :
    SubExecNat (.leaf (.decCont1 r)) regs (.cont 1) regs₁ :=
  hupd ▸ subExecNat_decCont1_succ hsucc

private theorem subExecNat_nodeSeqContBrk1 {n : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk 1) regs₂) :
    SubExecNat (.node n l r) regs₀ .norm regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqContBrk1 (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

private theorem subExecNat_nodeSeqContBrkEsc {n d : ℕ} {l r : DAGTree registerCount}
    {regs₀ regs₁ regs₂ : Fin registerCount → ℕ}
    (hl : SubExecNat l regs₀ .norm regs₁) (hr : SubExecNat r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecNat (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqContBrkEsc (root := registerDAG)
    (reaches := natSubtreeReach) (halts := natSubtreeHalt)
    registerDAG_wellFormed (fun h1 h2 => rmReachesPos_trans h1 h2) hl hr

/-! ## 3. Constructive `registerDAG` Block Proofs (`registerNode_3 .. registerNode_146`) on `ℕ` -/

private theorem registerNode_3_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_3 (mkRegsNat np t w a d h 0 s2 pl) .norm (mkRegsNat np t w a d h 0 s2 pl) :=
  subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)

private theorem registerNode_3_succ (np t w a d h v s2 pl : ℕ) :
    SubExecNat registerNode_3 (mkRegsNat np t w a d h (v + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w a d h v s2 pl) := by
  have hdec : SubExecNat registerNode_1 (mkRegsNat np t w a d h (v + 1) s2 pl) .norm
      (mkRegsNat np t w a d h v s2 pl) :=
    subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
  exact subExecNat_nodeSeqContEsc hdec (subExecNat_continueTo 2 _)

private theorem registerNode_5_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_5 (mkRegsNat np t w a d h 0 s2 pl) (.brk 1) (mkRegsNat np t w a d h 0 s2 pl) :=
  subExecNat_nodeSeqBrk (by decide) (registerNode_3_zero np t w a d h s2 pl) (subExecNat_breakTo 1 _)

private theorem registerNode_5_succ (np t w a d h v s2 pl : ℕ) :
    SubExecNat registerNode_5 (mkRegsNat np t w a d h (v + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w a d h v s2 pl) :=
  subExecNat_nodeLeftCont (by decide) (registerNode_3_succ np t w a d h v s2 pl)

private theorem registerNode_6_runs (np t w a d s2 pl : ℕ) (h s1 : ℕ) :
    (h = s1 → SubExecNat registerNode_6 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d 0 0 s2 pl)) ∧
    (h ≠ s1 →
      (∃ h' : ℕ, SubExecNat registerNode_6 (mkRegsNat np t w a d h s1 s2 pl) (.brk 1)
        (mkRegsNat np t w a d h' 0 s2 pl)) ∨
      (∃ s1' : ℕ, 0 < s1' ∧ SubExecNat registerNode_6 (mkRegsNat np t w a d h s1 s2 pl) .norm
        (mkRegsNat np t w a d 0 s1' s2 pl))) := by
  have heq_case : ∀ n : ℕ, SubExecNat registerNode_6 (mkRegsNat np t w a d n n s2 pl) .norm
      (mkRegsNat np t w a d 0 0 s2 pl) := by
    intro n; induction n with
    | zero => exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (mkRegsNat np t w a d (m + 1) (m + 1) s2 pl) .norm
          (mkRegsNat np t w a d m (m + 1) s2 pl) :=
        subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_5 _ _ _ _ _ _ _ _ _ _)
      exact subExecNat_nodeSeqContLoop hdec (registerNode_5_succ np t w a d m m s2 pl) ih
  have hlt_case : ∀ n d1 : ℕ, SubExecNat registerNode_6 (mkRegsNat np t w a d n (n + d1) s2 pl) .norm
      (mkRegsNat np t w a d 0 d1 s2 pl) := by
    intro n d1; induction n with
    | zero =>
      simp only [Nat.zero_add]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by
        decide⟩ rfl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (mkRegsNat np t w a d (m + 1) (m + 1 + d1) s2 pl) .norm
          (mkRegsNat np t w a d m (m + 1 + d1) s2 pl) :=
        subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_5 _ _ _ _ _ _ _ _ _ _)
      have h5 : SubExecNat registerNode_5 (mkRegsNat np t w a d m (m + 1 + d1) s2 pl) (.cont 1)
          (mkRegsNat np t w a d m (m + d1) s2 pl) := by
        rw [show m + 1 + d1 = m + d1 + 1 by omega]
        exact registerNode_5_succ np t w a d m (m + d1) s2 pl
      exact subExecNat_nodeSeqContLoop hdec h5 ih
  have hgt_case : ∀ n d1 : ℕ,
    SubExecNat registerNode_6 (mkRegsNat np t w a d (n + (d1 + 1)) n s2 pl) (.brk 1)
      (mkRegsNat np t w a d d1 0 s2 pl) := by
    intro n d1; induction n with
    | zero =>
      simp only [Nat.zero_add]
      have hdec : SubExecNat registerNode_0 (mkRegsNat np t w a d (d1 + 1) 0 s2 pl) .norm
          (mkRegsNat np t w a d d1 0 s2 pl) :=
        subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_5 _ _ _ _ _ _ _ _ _ _)
      exact subExecNat_nodeSeqBrk (by decide) hdec (registerNode_5_zero np t w a d d1 s2 pl)
    | succ m ih =>
      have hdec : SubExecNat registerNode_0 (mkRegsNat np t w a d (m + 1 + (d1 + 1)) (m + 1) s2 pl) .norm
          (mkRegsNat np t w a d (m + (d1 + 1)) (m + 1) s2 pl) := by
        rw [show m + 1 + (d1 + 1) = (m + (d1 + 1)) + 1 by omega]
        exact subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_5 _ _ _ _ _ _ _ _ _ _)
      exact subExecNat_nodeSeqContLoop hdec (registerNode_5_succ np t w a d (m + (d1 + 1)) m s2 pl) ih
  constructor
  · rintro rfl; exact heq_case h
  · intro hne
    by_cases hlt : h < s1
    · refine Or.inr ⟨s1 - h, by omega, ?_⟩
      simpa [show h + (s1 - h) = s1 by omega] using hlt_case h (s1 - h)
    · refine Or.inl ⟨h - s1 - 1, ?_⟩
      simpa [show s1 + (h - s1 - 1 + 1) = h by omega] using hgt_case s1 (h - s1 - 1)

private theorem registerNode_9_runs (np t w a d s1 s2 pl : ℕ) (h : ℕ) :
    SubExecNat registerNode_9 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d 0 s1 s2 pl) := by
  induction h with
  | zero => exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_0 (mkRegsNat np t w a d (m + 1) s1 s2 pl) .norm
        (mkRegsNat np t w a d m s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_5 _ _ _ _ _ _ _ _ _ _)
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_continueTo 1 _) ih

private theorem registerNode_10_runs (np t w a d s2 pl : ℕ) (h s1 : ℕ) :
    SubExecNat registerNode_10 (mkRegsNat np t w a d h s1 s2 pl) (.brk 1)
      (mkRegsNat np t w a d 0 0 s2 pl) := by
  induction s1 generalizing h with
  | zero =>
    exact subExecNat_nodeSeqBrk (by decide) (registerNode_9_runs np t w a d 0 s2 pl h)
      (registerNode_5_zero np t w a d 0 s2 pl)
  | succ m ih =>
    exact subExecNat_nodeSeqContLoop (registerNode_9_runs np t w a d (m + 1) s2 pl h)
      (registerNode_5_succ np t w a d 0 m s2 pl) (ih 0)

private theorem registerNode_11_runs (np t w a d h s1 s2 pl : ℕ) :
    (h = s1 → SubExecNat registerNode_11 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d 0 0 s2 pl)) ∧
    (h ≠ s1 → SubExecNat registerNode_11 (mkRegsNat np t w a d h s1 s2 pl) (.brk 1)
      (mkRegsNat np t w a d 0 0 s2 pl)) := by
  constructor
  · intro heq
    have h6 := (registerNode_6_runs np t w a d s2 pl h s1).1 heq
    exact subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) h6 (subExecNat_decZero ⟨6, by
      decide⟩ rfl))
  · intro hne
    rcases (registerNode_6_runs np t w a d s2 pl h s1).2 hne with ⟨h', h6⟩ | ⟨s1', hs1', h6⟩
    · exact subExecNat_nodeSeqBrk (by decide) (subExecNat_nodeLeftBrk1 h6)
        (registerNode_10_runs np t w a d s2 pl h' 0)
    · cases s1' with
      | zero => cases hs1'
      | succ v' =>
        have hdec : SubExecNat registerNode_1 (mkRegsNat np t w a d 0 (v' + 1) s2 pl) .norm
            (mkRegsNat np t w a d 0 v' s2 pl) :=
          subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
        exact subExecNat_nodeSeqBrk (by decide) (subExecNat_nodeSeqNorm h6 hdec)
          (registerNode_10_runs np t w a d s2 pl 0 v')

private theorem registerNode_19_runs (np t w a d h pl : ℕ) (s1 s2 : ℕ) :
    SubExecNat registerNode_19 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d h (s1 + s2) 0 pl) := by
  induction s2 generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_17 (mkRegsNat np t w a d h s1 (m + 1) pl) .norm
        (mkRegsNat np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_7 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_18 (mkRegsNat np t w a d h s1 m pl) (.cont 1)
        (mkRegsNat np t w a d h (s1 + 1) m pl) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_25_runs (np t a d h s1 pl : ℕ) (w s2 : ℕ) :
    SubExecNat registerNode_25 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t (w + s2) a d h s1 0 pl) := by
  induction s2 generalizing w with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_17 (mkRegsNat np t w a d h s1 (m + 1) pl) .norm
        (mkRegsNat np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_7 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_24 (mkRegsNat np t w a d h s1 m pl) (.cont 1)
        (mkRegsNat np t (w + 1) a d h s1 m pl) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_2 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (w + 1); rw [show w + 1 + m = w + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_28_runs (np t w a d pl : ℕ) (h s1 s2 : ℕ) :
    SubExecNat registerNode_28 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d (h + s1) 0 s2 pl) := by
  induction s1 generalizing h with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_1 (mkRegsNat np t w a d h (m + 1) s2 pl) .norm
        (mkRegsNat np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_27 (mkRegsNat np t w a d h m s2 pl) (.cont 1)
        (mkRegsNat np t w a d (h + 1) m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_5 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (h + 1); rw [show h + 1 + m = h + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_16_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_16 (mkRegsNat np t w a d h 0 s2 pl) .norm
      (mkRegsNat np t w a d h 0 s2 pl) :=
  subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)

private theorem registerNode_16_succ (np t w a d h c s2 pl : ℕ) :
    SubExecNat registerNode_16 (mkRegsNat np t w a d h (c + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w a d h c (s2 + 1) pl) := by
  have hdec : SubExecNat registerNode_1 (mkRegsNat np t w a d h (c + 1) s2 pl) .norm
      (mkRegsNat np t w a d h c s2 pl) :=
    subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
  have hinc : SubExecNat registerNode_15 (mkRegsNat np t w a d h c s2 pl) (.cont 2)
      (mkRegsNat np t w a d h c (s2 + 1) pl) :=
    subExecNat_incContinue_eq (d := 2) (ZF171.VM.RegisterLayout.write_7 _ _ _ _ _ _ _ _ _ _)
  exact subExecNat_nodeSeqContEsc hdec hinc

private theorem registerNode_22_step_zero (np t w a d h s2 pl : ℕ) :
    SubExecNat registerNode_22 (mkRegsNat np t w a d h 0 s2 pl) (.cont 1)
      (mkRegsNat np t w a d h (s2 + 1) 0 pl) := by
  have h19 := registerNode_19_runs np t w a d h pl 0 s2
  rw [Nat.zero_add] at h19
  have h20 : SubExecNat registerNode_20 (mkRegsNat np t w a d h 0 s2 pl) .norm
      (mkRegsNat np t w a d h s2 0 pl) :=
    subExecNat_nodeSeqNorm (registerNode_16_zero np t w a d h s2 pl) h19
  have hinc : SubExecNat registerNode_21 (mkRegsNat np t w a d h s2 0 pl) (.cont 2)
      (mkRegsNat np t w a d h (s2 + 1) 0 pl) :=
    subExecNat_incContinue_eq (d := 2) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
  exact subExecNat_nodeSeqContEsc h20 hinc

private theorem registerNode_22_step_succ (np t w a d h c s2 pl : ℕ) :
    SubExecNat registerNode_22 (mkRegsNat np t w a d h (c + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w a d h c (s2 + 1) pl) :=
  subExecNat_nodeLeftCont (by decide)
    (subExecNat_nodeLeftCont (by decide) (registerNode_16_succ np t w a d h c s2 pl))

private theorem registerNode_23_le (np t a d_r h pl : ℕ) :
    ∀ k c s2 : ℕ, k ≤ c →
      SubExecNat registerNode_23 (mkRegsNat np t k a d_r h c s2 pl) .norm
        (mkRegsNat np t 0 a d_r h (c - k) (s2 + k) pl) := by
  intro k; induction k with
  | zero =>
    intro c s2 _; simp only [Nat.sub_zero,
      Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨2, by decide⟩ rfl)
  | succ m ih =>
    intro c s2 hle
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ c' =>
      have hdec : SubExecNat registerNode_14 (mkRegsNat np t (m + 1) a d_r h (c' + 1) s2 pl) .norm
          (mkRegsNat np t m a d_r h (c' + 1) s2 pl) :=
        subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_2 _ _ _ _ _ _ _ _ _ _)
      have h22 := registerNode_22_step_succ np t m a d_r h c' s2 pl
      have ih' := ih c' (s2 + 1) (by omega)
      rw [show c' - m = c' + 1 - (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
      exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem registerNode_23_step_diag (np t a d_r h pl : ℕ) :
    ∀ c s2 k' r1 r2 : ℕ,
      SubExecNat registerNode_23 (mkRegsNat np t k' a d_r h (c + s2 + 1) 0 pl) .norm
        (mkRegsNat np t 0 a d_r h r1 r2 pl) →
      SubExecNat registerNode_23 (mkRegsNat np t (k' + (c + 1)) a d_r h c s2 pl) .norm
        (mkRegsNat np t 0 a d_r h r1 r2 pl) := by
  intro c; induction c with
  | zero =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_14 (mkRegsNat np t (k' + 1) a d_r h 0 s2 pl) .norm
        (mkRegsNat np t k' a d_r h 0 s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_2 _ _ _ _ _ _ _ _ _ _)
    have h22 := registerNode_22_step_zero np t k' a d_r h s2 pl
    rw [Nat.zero_add] at hnx; exact subExecNat_nodeSeqContLoop hdec h22 hnx
  | succ m ih =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_14 (mkRegsNat np t (k' + (m + 1 + 1)) a d_r h (m + 1) s2 pl) .norm
        (mkRegsNat np t (k' + (m + 1)) a d_r h (m + 1) s2 pl) := by
      rw [show k' + (m + 1 + 1) = (k' + (m + 1)) + 1 by omega]
      exact subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_2 _ _ _ _ _ _ _ _ _ _)
    have h22 := registerNode_22_step_succ np t (k' + (m + 1)) a d_r h m s2 pl
    have ih' :=
      ih (s2 + 1) k' r1 r2 (by rw [show m + (s2 + 1) + 1 = m + 1 + s2 + 1 by omega]; exact hnx)
    exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem registerNode_23_diag (np t a d_r h pl w : ℕ) :
    SubExecNat registerNode_23 (mkRegsNat np t w a d_r h 0 0 pl) .norm
      (mkRegsNat np t 0 a d_r h (cFst w) (cSnd w) pl) := by
  set x := cFst w; set y := cSnd w
  have hw_eq : tri (x + y) + y = w := by
    simpa only [← cPair_as_tri] using cPair_cFst_cSnd w
  have hloop : ∀ rem d : ℕ, d + rem = x + y →
      SubExecNat registerNode_23 (mkRegsNat np t (tri (x + y) - tri d + y) a d_r h d 0 pl) .norm
        (mkRegsNat np t 0 a d_r h x y pl) := by
    intro rem; induction rem with
    | zero =>
      intro d hd
      have hdeq : d = x + y := by omega
      subst hdeq
      have hle23 := registerNode_23_le np t a d_r h pl y (x + y) 0 (by omega)
      simp only [show x + y - y = x by omega, Nat.zero_add] at hle23
      simp only [Nat.sub_self, Nat.zero_add]; exact hle23
    | succ m ih =>
      intro d hd
      have htle : tri (d + 1) ≤ tri (x + y) := tri_mono (by omega)
      have hts : tri (d + 1) = tri d + d + 1 := tri_succ d
      have hk : tri (x + y) - tri d + y = (tri (x + y) - tri (d + 1) + y) + (d + 1) := by omega
      rw [hk]
      exact registerNode_23_step_diag np t a d_r h pl d 0 (tri (x + y) - tri (d + 1) + y) x y
        (ih (d + 1) (by omega))
  have hl := hloop (x + y) 0 (by omega); simp only [tri_zero, Nat.sub_zero, hw_eq] at hl; exact hl

private theorem registerNode_26_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_26 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np t (cSnd w) a d h (cFst w) 0 pl) := by
  have h23 := registerNode_23_diag np t a d h pl w
  have h25 := registerNode_25_runs np t a d h (cFst w) pl 0 (cSnd w)
  rw [Nat.zero_add] at h25
  exact subExecNat_nodeSeqNorm h23 h25

private theorem registerNode_29_runs (np t w a d pl : ℕ) :
    SubExecNat registerNode_29 (mkRegsNat np t w a d 0 0 0 pl) .norm
      (mkRegsNat np t (cSnd w) a d (cFst w) 0 0 pl) := by
  have h26 := registerNode_26_runs np t w a d 0 pl
  have h28 := registerNode_28_runs np t (cSnd w) a d pl 0 (cFst w) 0
  rw [Nat.zero_add] at h28
  exact subExecNat_nodeSeqNorm h26 h28

private theorem registerNode_30_runs (np t w a d h s1 pl : ℕ) :
    (h = s1 → SubExecNat registerNode_30 (mkRegsNat np t w a d h s1 0 pl) .halt
      (mkRegsNat np t w a d 0 0 0 pl)) ∧
    (h ≠ s1 → SubExecNat registerNode_30 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np t (cSnd w) a d (cFst w) 0 0 pl)) := by
  constructor
  · intro heq
    exact subExecNat_nodeLeftHalt (subExecNat_nodeSeqHalt
      ((registerNode_11_runs np t w a d h s1 0 pl).1 heq) (subExecNat_halt _))
  · intro hne
    exact subExecNat_nodeSeqNorm
      (subExecNat_nodeLeftBrk1 ((registerNode_11_runs np t w a d h s1 0 pl).2 hne))
      (registerNode_29_runs np t w a d pl)

private theorem registerNode_36_runs (t w a d h pl : ℕ) (np s1 s2 : ℕ) :
    SubExecNat registerNode_36 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat 0 t w a d h (s1 + np) (s2 + np) pl) := by
  induction np generalizing s1 s2 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨0, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_33 (mkRegsNat (m + 1) t w a d h s1 s2 pl) .norm
        (mkRegsNat m t w a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_0 _ _ _ _ _ _ _ _ _ _)
    have hinc7 : SubExecNat registerNode_34 (mkRegsNat m t w a d h s1 s2 pl) .norm
        (mkRegsNat m t w a d h s1 (s2 + 1) pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_7 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat registerNode_21 (mkRegsNat m t w a d h s1 (s2 + 1) pl) (.cont 2)
        (mkRegsNat m t w a d h (s1 + 1) (s2 + 1) pl) :=
      subExecNat_incContinue_eq (d := 2) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1) (s2 + 1)
    rw [show s1 + 1 + m = s1 + (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc7 hinc6) ih'

private theorem registerNode_39_runs (t w a d h s2 pl : ℕ) (s1 np : ℕ) :
    SubExecNat registerNode_39 (mkRegsNat np t w a d h s1 s2 pl) (.contBrk 1)
      (mkRegsNat (np + s1 + 1) t w a d h 0 s2 pl) := by
  induction s1 generalizing np with
  | zero =>
    have hinc0 : SubExecNat registerNode_37 (mkRegsNat np t w a d h 0 s2 pl) .norm
        (mkRegsNat (np + 1) t w a d h 0 s2 pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_0 _ _ _ _ _ _ _ _ _ _)
    rw [Nat.add_zero]
    exact subExecNat_nodeSeqContBrkEsc hinc0 (subExecNat_decCont1_zero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hinc0 : SubExecNat registerNode_37 (mkRegsNat np t w a d h (m + 1) s2 pl) .norm
        (mkRegsNat (np + 1) t w a d h (m + 1) s2 pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_0 _ _ _ _ _ _ _ _ _ _)
    have hdec6 : SubExecNat registerNode_38 (mkRegsNat (np + 1) t w a d h (m + 1) s2 pl) (.cont 1)
        (mkRegsNat (np + 1) t w a d h m s2 pl) :=
      subExecNat_decCont1_succ_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (np + 1)
    rw [show np + 1 + m + 1 = np + (m + 1) + 1 by omega] at ih'
    exact subExecNat_nodeSeqContLoop hinc0 hdec6 ih'

private theorem registerNode_41_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_41 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat (if pl = 0 then np + 1 else np) t w a d h 0 (if pl = 0 then np else 0) (pl - 1)) :=
        by
  cases pl with
  | zero =>
    simp only [↓reduceIte]
    have h32 : SubExecNat registerNode_32 (mkRegsNat np t w a d h 0 0 0) .norm
        (mkRegsNat np t w a d h 0 0 0) :=
      subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨8, by decide⟩ rfl)
    have h36 := registerNode_36_runs t w a d h 0 np 0 0
    have h39 := registerNode_39_runs t w a d h np 0 np 0
    simp only [Nat.zero_add] at h36 h39
    exact subExecNat_nodeSeqNorm h32 (subExecNat_nodeSeqContBrk1 h36 h39)
  | succ p =>
    simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
    have hdec : SubExecNat registerNode_31 (mkRegsNat np t w a d h 0 0 (p + 1)) .norm
        (mkRegsNat np t w a d h 0 0 p) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_8 _ _ _ _ _ _ _ _ _ _)
    exact subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) hdec (subExecNat_breakTo 1 _))

private theorem registerNode_42_le (np t w a d h : ℕ) :
    ∀ k c s2 : ℕ, k ≤ c →
      SubExecNat registerNode_42 (mkRegsNat np t w a d h c s2 k) .norm
        (mkRegsNat np t w a d h (c - k) (s2 + k) 0) := by
  intro k; induction k with
  | zero =>
    intro c s2 _; simp only [Nat.sub_zero,
      Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨8, by decide⟩ rfl)
  | succ m ih =>
    intro c s2 hle
    cases c with
    | zero => exact False.elim (Nat.not_succ_le_zero m hle)
    | succ c' =>
      have hdec : SubExecNat registerNode_31 (mkRegsNat np t w a d h (c' + 1) s2 (m + 1)) .norm
          (mkRegsNat np t w a d h (c' + 1) s2 m) :=
        subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_8 _ _ _ _ _ _ _ _ _ _)
      have h22 := registerNode_22_step_succ np t w a d h c' s2 m
      have ih' := ih c' (s2 + 1) (by omega)
      rw [show c' - m = c' + 1 - (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
      exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem registerNode_42_step_diag (np t w a d h : ℕ) :
    ∀ c s2 k' r1 r2 : ℕ,
      SubExecNat registerNode_42 (mkRegsNat np t w a d h (c + s2 + 1) 0 k') .norm
        (mkRegsNat np t w a d h r1 r2 0) →
      SubExecNat registerNode_42 (mkRegsNat np t w a d h c s2 (k' + (c + 1))) .norm
        (mkRegsNat np t w a d h r1 r2 0) := by
  intro c; induction c with
  | zero =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_31 (mkRegsNat np t w a d h 0 s2 (k' + 1)) .norm
        (mkRegsNat np t w a d h 0 s2 k') :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_8 _ _ _ _ _ _ _ _ _ _)
    have h22 := registerNode_22_step_zero np t w a d h s2 k'
    rw [Nat.zero_add] at hnx; exact subExecNat_nodeSeqContLoop hdec h22 hnx
  | succ m ih =>
    intro s2 k' r1 r2 hnx
    have hdec : SubExecNat registerNode_31 (mkRegsNat np t w a d h (m + 1) s2 (k' + (m + 1 + 1))) .norm
        (mkRegsNat np t w a d h (m + 1) s2 (k' + (m + 1))) := by
      rw [show k' + (m + 1 + 1) = (k' + (m + 1)) + 1 by omega]
      exact subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_8 _ _ _ _ _ _ _ _ _ _)
    have h22 := registerNode_22_step_succ np t w a d h m s2 (k' + (m + 1))
    have ih' :=
      ih (s2 + 1) k' r1 r2 (by rw [show m + (s2 + 1) + 1 = m + 1 + s2 + 1 by omega]; exact hnx)
    exact subExecNat_nodeSeqContLoop hdec h22 ih'

private theorem registerNode_42_diag (np t w a d h pl : ℕ) :
    SubExecNat registerNode_42 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np t w a d h (cFst pl) (cSnd pl) 0) := by
  set x := cFst pl; set y := cSnd pl
  have hpl_eq : tri (x + y) + y = pl := by
    simpa only [← cPair_as_tri] using cPair_cFst_cSnd pl
  have hloop : ∀ rem d_l : ℕ, d_l + rem = x + y →
      SubExecNat registerNode_42 (mkRegsNat np t w a d h d_l 0 (tri (x + y) - tri d_l + y)) .norm
        (mkRegsNat np t w a d h x y 0) := by
    intro rem; induction rem with
    | zero =>
      intro d_l hd
      have hdeq : d_l = x + y := by omega
      subst hdeq
      have hle42 := registerNode_42_le np t w a d h y (x + y) 0 (by omega)
      simp only [show x + y - y = x by omega, Nat.zero_add] at hle42
      simp only [Nat.sub_self, Nat.zero_add]; exact hle42
    | succ m ih =>
      intro d_l hd
      have htle : tri (d_l + 1) ≤ tri (x + y) := tri_mono (by omega)
      have hts : tri (d_l + 1) = tri d_l + d_l + 1 := tri_succ d_l
      have hk : tri (x + y) - tri d_l + y = (tri (x + y) - tri (d_l + 1) + y) + (d_l + 1) := by
        omega
      rw [hk]
      exact registerNode_42_step_diag np t w a d h d_l 0 (tri (x + y) - tri (d_l + 1) + y) x y
        (ih (d_l + 1) (by omega))
  have hl := hloop (x + y) 0 (by omega); simp only [tri_zero, Nat.sub_zero, hpl_eq] at hl; exact hl

private theorem registerNode_44_runs (np t w a d h s1 : ℕ) (pl s2 : ℕ) :
    SubExecNat registerNode_44 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a d h s1 0 (pl + s2)) := by
  induction s2 generalizing pl with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨7, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_17 (mkRegsNat np t w a d h s1 (m + 1) pl) .norm
        (mkRegsNat np t w a d h s1 m pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_7 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_43 (mkRegsNat np t w a d h s1 m pl) (.cont 1)
        (mkRegsNat np t w a d h s1 m (pl + 1)) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_8 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (pl + 1); rw [show pl + 1 + m = pl + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_45_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_45 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np t w a d h (cFst pl) 0 (cSnd pl)) := by
  have h42 := registerNode_42_diag np t w a d h pl
  have h44 := registerNode_44_runs np t w a d h (cFst pl) 0 (cSnd pl)
  rw [Nat.zero_add] at h44
  exact subExecNat_nodeSeqNorm h42 h44

private theorem registerNode_47_runs (np t w d h s2 pl : ℕ) (a s1 : ℕ) :
    SubExecNat registerNode_47 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w (a + s1) d h 0 s2 pl) := by
  induction s1 generalizing a with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_1 (mkRegsNat np t w a d h (m + 1) s2 pl) .norm
        (mkRegsNat np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_46 (mkRegsNat np t w a d h m s2 pl) (.cont 1)
        (mkRegsNat np t w (a + 1) d h m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (a + 1); rw [show a + 1 + m = a + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_49_runs (np t w d h pl : ℕ) :
    let code := if pl = 0 then cPair 0 np else pl - 1
  let np' := if pl = 0 then np + 1 else np
  SubExecNat registerNode_49 (mkRegsNat np t w 0 d h 0 0 pl) .norm
    (mkRegsNat np' t w (cFst code) d h 0 0 (cSnd code)) := by
  intro code np'
  have h41 := registerNode_41_runs np t w 0 d h pl
  cases pl with
  | zero =>
    simp only [↓reduceIte, Nat.zero_sub] at h41
    have h42 := registerNode_42_le (np + 1) t w 0 d h 0 0 np (Nat.le_refl 0)
    have h44 := registerNode_44_runs (np + 1) t w 0 d h 0 0 np
    have h47 := registerNode_47_runs (np + 1) t w d h 0 np 0 0
    simp only [Nat.zero_sub, Nat.add_zero, Nat.zero_add] at h42 h44 h47
    simp only [code, np', ↓reduceIte, cFst_cPair, cSnd_cPair]
    exact subExecNat_nodeSeqNorm h41
        (subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm h42 h44) h47)
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one] at h41
    have h45 := registerNode_45_runs np t w 0 d h k
    have h47 := registerNode_47_runs np t w d h 0 (cSnd k) 0 (cFst k)
    rw [Nat.zero_add] at h47
    simp only [code, np', Nat.succ_ne_zero, ↓reduceIte, Nat.succ_sub_one]
    exact subExecNat_nodeSeqNorm h41 (subExecNat_nodeSeqNorm h45 h47)

private theorem registerNode_51_runs (np t a d h s2 pl : ℕ) (w s1 : ℕ) :
    SubExecNat registerNode_51 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t 0 a d h (s1 + w) s2 pl) := by
  induction w generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨2, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_14 (mkRegsNat np t (m + 1) a d h s1 s2 pl) .norm
        (mkRegsNat np t m a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_2 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_18 (mkRegsNat np t m a d h s1 s2 pl) (.cont 1)
        (mkRegsNat np t m a d h (s1 + 1) s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_54_runs (np w a d h s2 pl : ℕ) (t s1 : ℕ) :
    SubExecNat registerNode_54 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np 0 w a d h (s1 + t) s2 pl) := by
  induction t generalizing s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨1, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_53 (mkRegsNat np (m + 1) w a d h s1 s2 pl) .norm
        (mkRegsNat np m w a d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_18 (mkRegsNat np m w a d h s1 s2 pl) (.cont 1)
        (mkRegsNat np m w a d h (s1 + 1) s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1); rw [show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_56_step_succ (np t w ar d h c s2 pl : ℕ) :
    SubExecNat registerNode_56 (mkRegsNat np t w ar d h (c + 1) s2 pl) (.cont 1)
      (mkRegsNat np t w ar d h c (s2 + 1) pl) :=
  subExecNat_nodeLeftCont (by decide)
    (subExecNat_nodeLeftCont (by decide) (registerNode_16_succ np t w ar d h c s2 pl))

private theorem registerNode_56_zero_zero (np w ar d h k pl : ℕ) :
    SubExecNat registerNode_56 (mkRegsNat np 0 w ar d h 0 k pl) (.contBrk 1)
      (mkRegsNat np 0 w ar d h 0 k pl) := by
  have h54 := registerNode_54_runs np w ar d h k pl 0 0
  rw [Nat.add_zero] at h54
  have h55 : SubExecNat registerNode_55 (mkRegsNat np 0 w ar d h 0 k pl) .norm
      (mkRegsNat np 0 w ar d h 0 k pl) :=
    subExecNat_nodeSeqNorm (registerNode_16_zero np 0 w ar d h k pl) h54
  exact subExecNat_nodeSeqContBrkEsc h55 (subExecNat_decCont1_zero ⟨6, by decide⟩ rfl)

private theorem registerNode_57_drain (np w ar d h pl : ℕ) :
    ∀ s1 t k r_end,
      SubExecNat registerNode_56 (mkRegsNat np 0 w ar d h (t + s1) (k + s1) pl) (.contBrk 1) r_end →
      SubExecNat registerNode_57 (mkRegsNat np t w ar d h s1 k pl) .norm r_end := by
  intro s1; induction s1 with
  | zero =>
    intro t k r_end h56_end
    simp only [Nat.add_zero] at h56_end
    have hinc1 : SubExecNat registerNode_52 (mkRegsNat np t w ar d h 0 k pl) .norm
        (mkRegsNat np (t + 1) w ar d h 0 k pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
    have h54 := registerNode_54_runs np w ar d h k pl (t + 1) 0
    rw [Nat.zero_add] at h54
    have h55 : SubExecNat registerNode_55 (mkRegsNat np (t + 1) w ar d h 0 k pl) .norm
        (mkRegsNat np 0 w ar d h (t + 1) k pl) :=
      subExecNat_nodeSeqNorm (registerNode_16_zero np (t + 1) w ar d h k pl) h54
    have hdec6 : SubExecNat registerNode_38 (mkRegsNat np 0 w ar d h (t + 1) k pl) (.cont 1)
        (mkRegsNat np 0 w ar d h t k pl) :=
      subExecNat_decCont1_succ_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    exact subExecNat_nodeSeqContBrk1 hinc1 (subExecNat_nodeSeqContLoop h55 hdec6 h56_end)
  | succ m ih =>
    intro t k r_end h56_end
    have hinc1 : SubExecNat registerNode_52 (mkRegsNat np t w ar d h (m + 1) k pl) .norm
        (mkRegsNat np (t + 1) w ar d h (m + 1) k pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
    have h56s := registerNode_56_step_succ np (t + 1) w ar d h m k pl
    have ih' := ih (t + 1) (k + 1) r_end
      (by
        rw [show t + 1 + m = t + (m + 1) by omega,
          show k + 1 + m = k + (m + 1) by omega]; exact h56_end)
    exact subExecNat_nodeSeqContLoop hinc1 h56s ih'

/-- `PAIR_CORE_5` (`registerNode_57`): `(t, s1, s2) → (0, 0, s2 + cPair t s1)`. -/
private theorem registerNode_57_runs (np w ar d h pl : ℕ) (t s1 k : ℕ) :
    SubExecNat registerNode_57 (mkRegsNat np t w ar d h s1 k pl) .norm
      (mkRegsNat np 0 w ar d h 0 (k + cPair t s1) pl) := by
  have hloop : ∀ S t0 s10 k0 : ℕ, t0 + s10 = S →
      SubExecNat registerNode_57 (mkRegsNat np t0 w ar d h s10 k0 pl) .norm
        (mkRegsNat np 0 w ar d h 0 (k0 + cPair t0 s10) pl) := by
    intro S; induction S with
    | zero =>
      intro t0 s10 k0 hsum
      have ht0 : t0 = 0 := by omega
      have hs0 : s10 = 0 := by omega
      subst ht0; subst hs0
      have hcp : k0 + cPair 0 0 = k0 := Nat.add_zero _
      rw [hcp]
      exact registerNode_57_drain np w ar d h pl 0 0 k0 _ (registerNode_56_zero_zero np w ar d h k0 pl)
    | succ m ih =>
      intro t0 s10 k0 hsum
      have hinc1 : SubExecNat registerNode_52 (mkRegsNat np t0 w ar d h s10 k0 pl) .norm
          (mkRegsNat np (t0 + 1) w ar d h s10 k0 pl) :=
        subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
      -- Lift the diagonal drain directly on `registerNode_57` via `registerNode_57_step_diag`, since
      -- `(0, m + 1, k0 + s10)` loops `.cont 1` back to `registerNode_57` rather than breaking.
      have hstep_to_next : ∀ c t_c k_c, t_c + c = m + 1 →
          SubExecNat registerNode_57 (mkRegsNat np 0 w ar d h m (k_c + c + 1) pl) .norm
            (mkRegsNat np 0 w ar d h 0 (k0 + cPair t0 s10) pl) →
          SubExecNat registerNode_57 (mkRegsNat np t_c w ar d h c k_c pl) .norm
            (mkRegsNat np 0 w ar d h 0 (k0 + cPair t0 s10) pl) := by
        intro c; induction c with
        | zero =>
          intro t_c k_c htc hnx
          simp only [Nat.add_zero] at htc hnx
          have hi := subExecNat_inc_eq (r := ⟨1, by decide⟩)
            (ZF171.VM.RegisterLayout.write_1 np t_c w ar d h 0 k_c pl (t_c + 1))
          have h54 := registerNode_54_runs np w ar d h k_c pl (t_c + 1) 0
          rw [Nat.zero_add] at h54
          have h55 : SubExecNat registerNode_55 (mkRegsNat np (t_c + 1) w ar d h 0 k_c pl) .norm
              (mkRegsNat np 0 w ar d h (t_c + 1) k_c pl) :=
            subExecNat_nodeSeqNorm (registerNode_16_zero np (t_c + 1) w ar d h k_c pl) h54
          have hdec6 : SubExecNat registerNode_38 (mkRegsNat np 0 w ar d h (t_c + 1) k_c pl) (.cont 1)
              (mkRegsNat np 0 w ar d h t_c k_c pl) :=
            subExecNat_decCont1_succ_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
          have h56s : SubExecNat registerNode_56 (mkRegsNat np 0 w ar d h t_c k_c pl) (.cont 1)
              (mkRegsNat np 0 w ar d h m (k_c + 1) pl) := by
            rw [htc]; exact registerNode_56_step_succ np 0 w ar d h m k_c pl
          exact subExecNat_nodeSeqContLoop hi (subExecNat_nodeSeqContLoop h55 hdec6 h56s) hnx
        | succ c' ihc =>
          intro t_c k_c htc hnx
          have hi := subExecNat_inc_eq (r := ⟨1, by decide⟩)
            (ZF171.VM.RegisterLayout.write_1 np t_c w ar d h (c' + 1) k_c pl (t_c + 1))
          have h56s := registerNode_56_step_succ np (t_c + 1) w ar d h c' k_c pl
          have ihc' := ihc (t_c + 1) (k_c + 1) (by omega)
            (by rw [show k_c + 1 + c' + 1 = k_c + (c' + 1) + 1 by omega]; exact hnx)
          exact subExecNat_nodeSeqContLoop hi h56s ihc'
      have ih' := ih 0 m (k0 + s10 + 1) (by omega)
      have hcp : k0 + s10 + 1 + cPair 0 m = k0 + cPair t0 s10 := by
        simp only [cPair_as_tri, hsum, Nat.zero_add, tri_succ]
        omega
      rw [hcp] at ih'
      exact hstep_to_next s10 t0 k0 hsum ih'
  exact hloop (t + s1) t s1 k rfl

private theorem registerNode_59_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_59 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np 0 (cPair t w) a d h 0 0 pl) := by
  have h51 := registerNode_51_runs np t a d h 0 pl w 0
  have h57 := registerNode_57_runs np 0 a d h pl t w 0
  have h25 := registerNode_25_runs np 0 a d h 0 pl 0 (cPair t w)
  simp only [Nat.zero_add] at h51 h57 h25
  exact subExecNat_nodeSeqNorm h51 (subExecNat_nodeSeqNorm h57 h25)

private theorem registerNode_61_runs (np w a d pl : ℕ) (t h s1 : ℕ) :
    SubExecNat registerNode_61 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np (t + h) w a d 0 (s1 + h) 0 pl) := by
  induction h generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨5, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_0 (mkRegsNat np t w a d (m + 1) s1 0 pl) .norm
        (mkRegsNat np t w a d m s1 0 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_5 _ _ _ _ _ _ _ _ _ _)
    have hinc1 : SubExecNat registerNode_52 (mkRegsNat np t w a d m s1 0 pl) .norm
        (mkRegsNat np (t + 1) w a d m s1 0 pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat registerNode_21 (mkRegsNat np (t + 1) w a d m s1 0 pl) (.cont 2)
        (mkRegsNat np (t + 1) w a d m (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem registerNode_62_runs (np t w a d h s1 pl : ℕ) :
    SubExecNat registerNode_62 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np (t + h) w a d (s1 + h) 0 0 pl) := by
  have h61 := registerNode_61_runs np w a d pl t h s1
  have h28 := registerNode_28_runs np (t + h) w a d pl 0 (s1 + h) 0
  rw [Nat.zero_add] at h28
  exact subExecNat_nodeSeqNorm h61 h28

private theorem registerNode_63_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_63 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np h (cPair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h62 := registerNode_62_runs np 0 (cPair t w) a d h 0 pl
  simp only [Nat.zero_add] at h62
  exact subExecNat_nodeSeqNorm h59 h62

private theorem registerNode_65_runs (np w a h pl : ℕ) (t d s1 : ℕ) :
    SubExecNat registerNode_65 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np (t + d) w a 0 h (s1 + d) 0 pl) := by
  induction d generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨4, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_64 (mkRegsNat np t w a (m + 1) h s1 0 pl) .norm
        (mkRegsNat np t w a m h s1 0 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_4 _ _ _ _ _ _ _ _ _ _)
    have hinc1 : SubExecNat registerNode_52 (mkRegsNat np t w a m h s1 0 pl) .norm
        (mkRegsNat np (t + 1) w a m h s1 0 pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat registerNode_21 (mkRegsNat np (t + 1) w a m h s1 0 pl) (.cont 2)
        (mkRegsNat np (t + 1) w a m h (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem registerNode_67_runs (np t w a h s2 pl : ℕ) (d s1 : ℕ) :
    SubExecNat registerNode_67 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a (d + s1) h 0 s2 pl) := by
  induction s1 generalizing d with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨6, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_1 (mkRegsNat np t w a d h (m + 1) s2 pl) .norm
        (mkRegsNat np t w a d h m s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_66 (mkRegsNat np t w a d h m s2 pl) (.cont 1)
        (mkRegsNat np t w a (d + 1) h m s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_4 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (d + 1); rw [show d + 1 + m = d + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_69_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_69 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np d (cPair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h65 := registerNode_65_runs np (cPair t w) a h pl 0 d 0
  have h67 := registerNode_67_runs np d (cPair t w) a h 0 pl 0 d
  simp only [Nat.zero_add] at h65 h67
  exact subExecNat_nodeSeqNorm h59 (subExecNat_nodeSeqNorm h65 h67)

private theorem registerNode_71_runs (np w a d h s2 pl : ℕ) (t : ℕ) :
    SubExecNat registerNode_71 (mkRegsNat np t w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 4) w a d h 0 s2 pl) := by
  have hi1 : SubExecNat registerNode_52 (mkRegsNat np t w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 1) w a d h 0 s2 pl) :=
    subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
  have hi2 : SubExecNat registerNode_52 (mkRegsNat np (t + 1) w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 2) w a d h 0 s2 pl) :=
    subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
  have hi3 : SubExecNat registerNode_52 (mkRegsNat np (t + 2) w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 3) w a d h 0 s2 pl) :=
    subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
  have hi4 : SubExecNat registerNode_52 (mkRegsNat np (t + 3) w a d h 0 s2 pl) .norm
      (mkRegsNat np (t + 4) w a d h 0 s2 pl) :=
    subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
  exact subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm hi1 hi2) (subExecNat_nodeSeqNorm hi3 hi4)

private theorem registerNode_73_runs (np w a d h pl : ℕ) (m t : ℕ) :
    SubExecNat registerNode_73 (mkRegsNat np t w a d h 0 m pl) (.contBrk 1)
      (mkRegsNat np (t + 4 * (m + 1)) w a d h 0 0 pl) := by
  induction m generalizing t with
  | zero =>
    have h71 := registerNode_71_runs np w a d h 0 pl t
    exact subExecNat_nodeSeqContBrkEsc h71 (subExecNat_decCont1_zero ⟨7, by decide⟩ rfl)
  | succ m' ih =>
    have h71 := registerNode_71_runs np w a d h (m' + 1) pl t
    have hdec7 : SubExecNat registerNode_72 (mkRegsNat np (t + 4) w a d h 0 (m' + 1) pl) (.cont 1)
        (mkRegsNat np (t + 4) w a d h 0 m' pl) :=
      subExecNat_decCont1_succ_eq rfl (ZF171.VM.RegisterLayout.write_7 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (t + 4)
    rw [show t + 4 + 4 * (m' + 1) = t + 4 * (m' + 1 + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop h71 hdec7 ih'

private theorem registerNode_75_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_75 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np (cI (cFst w) t) (cSnd w) a d h 0 0 pl) := by
  have h26 := registerNode_26_runs np t w a d h pl
  have h57 := registerNode_57_runs np (cSnd w) a d h pl t (cFst w) 0
  have h73 := registerNode_73_runs np (cSnd w) a d h pl (cPair t (cFst w)) 0
  simp only [Nat.zero_add] at h57 h73
  have hci : 4 * (cPair t (cFst w) + 1) = cI (cFst w) t := by unfold cI; omega
  rw [hci] at h73
  exact subExecNat_nodeSeqNorm h26 (subExecNat_nodeSeqContBrk1 h57 h73)

private theorem registerNode_79_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_79 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np t w a d (h + cFst pl) 0 0 (cSnd pl)) :=
  subExecNat_nodeSeqNorm (registerNode_45_runs np t w a d h pl)
    (registerNode_28_runs np t w a d (cSnd pl) h (cFst pl) 0)

private theorem registerNode_86_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_86 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np (cI t (d + cFst pl)) w a (d + cFst pl) h 0 0 (cSnd pl)) := by
  have h45 := registerNode_45_runs np t w a d h pl
  have h67 := registerNode_67_runs np t w a h 0 (cSnd pl) d (cFst pl)
  have h69 := registerNode_69_runs np t w a (d + cFst pl) h (cSnd pl)
  have h76 := registerNode_75_runs np (d + cFst pl) (cPair t w) a (d + cFst pl) h (cSnd pl)
  simp only [cFst_cPair, cSnd_cPair] at h76
  exact subExecNat_nodeSeqNorm (subExecNat_nodeSeqNorm h45 h67) (subExecNat_nodeSeqNorm h69 h76)

private theorem registerNode_81_runs (np w d h pl : ℕ) (t a s1 : ℕ) :
    SubExecNat registerNode_81 (mkRegsNat np t w a d h s1 0 pl) .norm
      (mkRegsNat np (t + a) w 0 d h (s1 + a) 0 pl) := by
  induction a generalizing t s1 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_50 (mkRegsNat np t w (m + 1) d h s1 0 pl) .norm
        (mkRegsNat np t w m d h s1 0 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
    have hinc1 : SubExecNat registerNode_52 (mkRegsNat np t w m d h s1 0 pl) .norm
        (mkRegsNat np (t + 1) w m d h s1 0 pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat registerNode_21 (mkRegsNat np (t + 1) w m d h s1 0 pl) (.cont 2)
        (mkRegsNat np (t + 1) w m d h (s1 + 1) 0 pl) :=
      subExecNat_incContinue_eq (d := 2) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (t + 1) (s1 + 1)
    rw [show t + 1 + m = t + (m + 1) by omega, show s1 + 1 + m = s1 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc1 hinc6) ih'

private theorem registerNode_83_runs (np t w a d h pl : ℕ) :
    SubExecNat registerNode_83 (mkRegsNat np t w a d h 0 0 pl) .norm
      (mkRegsNat np a (cPair t w) a d h 0 0 pl) := by
  have h59 := registerNode_59_runs np t w a d h pl
  have h82 := registerNode_81_runs np (cPair t w) d h pl 0 a 0
  have h47 := registerNode_47_runs np a (cPair t w) d h 0 pl 0 a
  simp only [Nat.zero_add] at h82 h47
  exact subExecNat_nodeSeqNorm h59 (subExecNat_nodeSeqNorm h82 h47)

private theorem registerNode_141_runs (np t w d h pl : ℕ) (a s1 s2 : ℕ) :
    SubExecNat registerNode_141 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w 0 d h (s1 + a) (s2 + a) pl) := by
  induction a generalizing s1 s2 with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_50 (mkRegsNat np t w (m + 1) d h s1 s2 pl) .norm
        (mkRegsNat np t w m d h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
    have hinc7 : SubExecNat registerNode_139 (mkRegsNat np t w m d h s1 s2 pl) .norm
        (mkRegsNat np t w m d h s1 (s2 + 1) pl) :=
      subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_7 _ _ _ _ _ _ _ _ _ _)
    have hinc6 : SubExecNat registerNode_21 (mkRegsNat np t w m d h s1 (s2 + 1) pl) (.cont 2)
        (mkRegsNat np t w m d h (s1 + 1) (s2 + 1) pl) :=
      subExecNat_incContinue_eq (d := 2) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (s1 + 1) (s2 + 1)
    rw [show s1 + 1 + m = s1 + (m + 1) by omega, show s2 + 1 + m = s2 + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec (subExecNat_nodeSeqContEsc hinc7 hinc6) ih'

private theorem registerNode_144_runs (np t w a d h s1 s2 pl : ℕ) :
    SubExecNat registerNode_144 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np (if h = s1 then 0 else t) w a d 0 0 s2 pl) := by
  by_cases heq : h = s1
  · rw [ite_eq_left heq]
    have h11 := (registerNode_11_runs np t w a d h s1 s2 pl).1 heq
    have hclr : SubExecNat registerNode_143 (mkRegsNat np t w a d 0 0 s2 pl) .norm
        (mkRegsNat np 0 w a d 0 0 s2 pl) :=
      subExecNat_clrDec_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
    exact subExecNat_nodeSeqNorm h11 hclr
  · rw [ite_eq_right heq]
    exact subExecNat_nodeLeftBrk1 ((registerNode_11_runs np t w a d h s1 s2 pl).2 heq)

private theorem registerNode_146_runs (np t w a s1 s2 pl : ℕ) (h d : ℕ) :
    SubExecNat registerNode_146 (mkRegsNat np t w a d h s1 s2 pl) .norm
      (mkRegsNat np t w a 0 (h + d) s1 s2 pl) := by
  induction d generalizing h with
  | zero =>
    simp only [Nat.add_zero]; exact subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨4, by decide⟩ rfl)
  | succ m ih =>
    have hdec : SubExecNat registerNode_64 (mkRegsNat np t w a (m + 1) h s1 s2 pl) .norm
        (mkRegsNat np t w a m h s1 s2 pl) :=
      subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_4 _ _ _ _ _ _ _ _ _ _)
    have hinc : SubExecNat registerNode_27 (mkRegsNat np t w a m h s1 s2 pl) (.cont 1)
        (mkRegsNat np t w a m (h + 1) s1 s2 pl) :=
      subExecNat_incContinue_eq (d := 1) (ZF171.VM.RegisterLayout.write_5 _ _ _ _ _ _ _ _ _ _)
    have ih' := ih (h + 1); rw [show h + 1 + m = h + (m + 1) by omega] at ih'
    exact subExecNat_nodeSeqContLoop hdec hinc ih'

private theorem registerNode_148_runs (np t w d h a pl : ℕ) :
    SubExecNat registerNode_148 (mkRegsNat np t w 0 d h a a pl)
      (if a = d then .norm else .brk 1)
      (mkRegsNat np (if a = h then 0 else t) w 0 0 0 0 0 pl) := by
  have h141a := registerNode_144_runs np t w 0 d h a a pl
  have h19 := registerNode_19_runs np (if h = a then 0 else t) w 0 d 0 pl 0 a
  have h143 := registerNode_146_runs np (if h = a then 0 else t) w 0 a 0 pl 0 d
  simp only [Nat.zero_add] at h19 h143
  have h141 : SubExecNat registerNode_145 (mkRegsNat np t w 0 d h a a pl) .norm
      (mkRegsNat np (if h = a then 0 else t) w 0 d 0 a 0 pl) :=
    subExecNat_nodeSeqNorm h141a h19
  have hha : (if h = a then 0 else t) = (if a = h then 0 else t) := by
    by_cases hh : a = h <;> simp [hh, Ne.symm]
  rw [hha] at h141 h143
  have h11 := registerNode_11_runs np (if a = h then 0 else t) w 0 0 d a 0 pl
  by_cases had : a = d
  · rw [ite_eq_left had]
    exact subExecNat_nodeSeqNorm h141 (subExecNat_nodeSeqNorm h143 (h11.1 had.symm))
  · rw [ite_eq_right had]
    exact subExecNat_nodeSeqBrk (by decide) h141
      (subExecNat_nodeSeqBrk (by decide) h143 (h11.2 (Ne.symm had)))

/-! ## 4. Constructive Reflection for `registerNode_167` (`233 AxAtoms`, `decide +kernel`) -/

open ZF171.Enumeration ZF171.Enumeration.AxiomTokens ZF171.Enumeration.AxiomInterpreter

private abbrev AxSymNat := AxState Nat

private def foldStkNat (w0 : ℕ) : List ℕ → ℕ :=
  stackCode cPair w0

private def AxSymNat.toRegs (s : AxSymNat) : Fin registerCount → ℕ :=
  mkRegsNat s.np s.t (foldStkNat s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

private abbrev natAxOps : AxOps Nat :=
  ⟨0, (· + 1), Nat.add, cFst, cSnd, cI⟩

private abbrev axSymStepNormNat := stepNormal natAxOps
private abbrev axSymExecNat := execute natAxOps

private theorem axSymExecNat_append_norm (xs ys : List AxAtom)
    (hng : xs.all (fun a => a != .gate) = true) (hy2 : 2 ≤ ys.length)
    (s s1 : AxSymNat) (res : DAGTree.Exit × AxSymNat)
    (hx : axSymExecNat xs s = some (.norm, s1)) (hy : axSymExecNat ys s1 = some res) :
    axSymExecNat (xs ++ ys) s = some res :=
  execute_append_norm natAxOps xs ys hng hy2 s s1 res hx hy

private theorem axSymExecNat_append_gate (xs : List AxAtom)
    (hxs : xs ≠ []) (hng : xs.all (fun a => a != .gate) = true) (s s1 : AxSymNat)
    (hx : axSymExecNat xs s = some (.norm, s1)) :
    axSymExecNat (xs ++ [.gate]) s = axSymExecNat [.gate] s1 :=
  execute_append_gate natAxOps xs hxs hng s s1 hx

private theorem axSymStepNormNat_runs (a : AxAtom) (s s' : AxSymNat)
    (h : axSymStepNormNat s a = some s') :
    match a with
    | .inc1 => SubExecNat registerNode_52 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .p0 => SubExecNat registerNode_59 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .ph => SubExecNat registerNode_63 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .pd => SubExecNat registerNode_69 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .pa => SubExecNat registerNode_83 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .opI => SubExecNat registerNode_75 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .unpH => SubExecNat registerNode_79 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .a7Head => SubExecNat registerNode_86 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .aToT => SubExecNat registerNode_141 (AxSymNat.toRegs s) .norm (AxSymNat.toRegs s')
    | .gate => True := by
  cases a
  · simp only [stepNormal, Option.some.injEq] at h; subst h
    dsimp only [AxSymNat.toRegs]
    exact subExecNat_inc_eq (ZF171.VM.RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_59_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_63_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_69_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_83_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    cases stk with
    | nil => cases h
    | cons top rest =>
      simp only [Option.some.injEq] at h; subst h
      simpa only [AxSymNat.toRegs, foldStkNat, stackCode, cFst_cPair, cSnd_cPair] using
        registerNode_75_runs np t (cPair top (foldStkNat w0 rest)) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_79_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h; split_ifs at h with hss; rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_86_runs np t (foldStkNat w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases hss : s1 = 0 ∧ s2 = 0
    · rcases hss with ⟨rfl, rfl⟩
      have h' : some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : AxSymNat) = some s' := h
      injection h' with hs; subst hs
      simpa only [AxSymNat.toRegs, Nat.zero_add] using
        registerNode_141_runs np t (foldStkNat w0 stk) d h0 pl a0 0 0
    · have h' : (if s1 = 0 ∧ s2 = 0 then some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : AxSymNat)
          else none) = some s' := h
      rw [ite_eq_right hss] at h'; cases h'
  · cases h

private theorem parseAxAtoms_soundNat (t : DAGTree registerCount) :
    ∀ (xs : List AxAtom) (s s' : AxSymNat) (ex : DAGTree.Exit),
      parseAxAtoms t = some xs → axSymExecNat xs s = some (ex, s') →
      SubExecNat t (AxSymNat.toRegs s) ex (AxSymNat.toRegs s') := by
  intro xs s s' ex parsed ran
  exact parse_sound natAxOps (fun t x e y => SubExecNat t (AxSymNat.toRegs x) e (AxSymNat.toRegs y))
    (fun {atom x y} live step => by
      cases atom <;> first | contradiction | exact axSymStepNormNat_runs _ x y step)
    (fun {initial next exit} gate => by
      rcases initial with ⟨np, t0, stk, w0, sa, d, h0, s1, s2, pl⟩
      simp only [execute] at gate
      by_cases hok : sa = 0 ∧ s1 = s2
      · rw [ite_eq_left hok] at gate
        rcases hok with ⟨rfl, hs⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at gate
        rcases gate with ⟨rfl, rfl⟩
        subst hs
        exact registerNode_148_runs np t0 (foldStkNat w0 stk) d h0 s1 pl
      · rw [ite_eq_right hok] at gate; cases gate)
    subExecNat_nodeSeqNorm (subExecNat_nodeSeqBrk (by decide : 0 < 1)) parsed ran

private theorem cI_add_one (x y : ℕ) : cI x y + 1 = cQ y x := rfl
private theorem cQ_add_one (y x : ℕ) : cQ y x + 1 = cM x y := rfl
private theorem cM_add_one (x y : ℕ) : cM x y + 1 = cE x y := rfl

private theorem true_and_true : (True ∧ True) = True :=
  propext ⟨fun _ => trivial, fun _ => ⟨trivial, trivial⟩⟩
private theorem ite_true_nat {α : Type _} (t f : α) : (if True then t else f) = t := rfl

/-! The axiom instruction sequence is decoded in short straight-line blocks.
Name the register values at each block boundary so checking one block does
not expand the preceding blocks' proof terms. -/
namespace AxiomRun

private structure Inputs where
  np : ℕ
  t : ℕ
  w : ℕ
  a : ℕ
  d : ℕ
  h : ℕ
  pl : ℕ

private def p1 (v : Inputs) := cUnpair v.pl
private def p2 (v : Inputs) := cUnpair (p1 v).2
private def d2 (v : Inputs) := v.d + (p2 v).1
private def h2 (v : Inputs) := v.h + (p1 v).1
private def stk1 (v : Inputs) := [cQ v.d v.h, v.t]
private def stk2 (v : Inputs) := cAxA7 v.a (d2 v) (h2 v) v.d :: (stk1 v)
private def stk3 (v : Inputs) := cAxA2 (d2 v) (h2 v) :: (stk2 v)
private def stk4 (v : Inputs) := cAxA5' v.a (d2 v) (h2 v) :: (stk3 v)
private def stk5 (v : Inputs) := cAxA16 v.a (d2 v) (h2 v) :: (stk4 v)
private def a16l (v : Inputs) := cQ (h2 v) (cI (cI (cQ (h2 v) v.a) cF) (d2 v))
private def vmq (v : Inputs) := cVMQ v.a (d2 v) (h2 v)
private def a3q (v : Inputs) := cQ v.a (cI (cM v.a (h2 v)) (cM v.a (d2 v)))
private def a34p (v : Inputs) := cI (a3q v) (cI (cQ v.a (cI (cM (h2 v) v.a) (cM (d2 v) v.a))) cF)
private def a34q (v : Inputs) := cA34Q v.a (d2 v) (h2 v)
private def hb (v : Inputs) := cHB v.a (h2 v)
private def subq (v : Inputs) := cSubQ v.a (d2 v) (h2 v)
private def hs (v : Inputs) := cHS v.a (d2 v) (h2 v)
private def s0 (v : Inputs) : AxSymNat :=
  ⟨v.np, v.t, [], v.w, v.a, v.d, v.h, 0, 0, v.pl⟩
private def s1 (v : Inputs) : AxSymNat :=
  ⟨v.np, cAxA7 v.a (d2 v) (h2 v) v.d, (stk1 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s2 (v : Inputs) : AxSymNat :=
  ⟨v.np, cAxA2 (d2 v) (h2 v), (stk2 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s3 (v : Inputs) : AxSymNat :=
  ⟨v.np, cAxA5' v.a (d2 v) (h2 v), (stk3 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s4a (v : Inputs) : AxSymNat :=
  ⟨v.np, (a16l v), (stk4 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s4b (v : Inputs) : AxSymNat :=
  ⟨v.np, cAxA16 v.a (d2 v) (h2 v), (stk4 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s5 (v : Inputs) : AxSymNat :=
  ⟨v.np, (vmq v), (stk5 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s6a (v : Inputs) : AxSymNat :=
  ⟨v.np, (a3q v), (vmq v) :: (stk5 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s6b (v : Inputs) : AxSymNat :=
  ⟨v.np, (a34p v), (vmq v) :: (stk5 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s6c (v : Inputs) : AxSymNat :=
  ⟨v.np, (a34q v), (vmq v) :: (stk5 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s7 (v : Inputs) : AxSymNat :=
  ⟨v.np, (hb v), (a34q v) :: (vmq v) :: (stk5 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s8 (v : Inputs) : AxSymNat :=
  ⟨v.np, (subq v), v.a :: (hb v) :: (a34q v) :: (vmq v) :: (stk5 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s9 (v : Inputs) : AxSymNat :=
  ⟨v.np, (hb v), (subq v) :: v.a :: (hb v) :: (a34q v) :: (vmq v) :: (stk5 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s10 (v : Inputs) : AxSymNat :=
  ⟨v.np, (hs v), (hb v) :: (a34q v) :: (vmq v) :: (stk5 v), v.w, v.a, (d2 v), (h2 v), 0, 0, (p2 v).2⟩
private def s11 (v : Inputs) : AxSymNat :=
  ⟨v.np, cAxG v.a (d2 v) (h2 v), (stk5 v), v.w, 0, (d2 v), (h2 v), v.a, v.a, (p2 v).2⟩

private theorem block1 (v : Inputs) : axSymExecNat axTk1 (s0 v) = some (.norm, s1 v) :=
  AxiomBlocks.run1 natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block2 (v : Inputs) : axSymExecNat axTk2 (s1 v) = some (.norm, s2 v) :=
  AxiomBlocks.run2 natAxOps cQ cM cE (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block3 (v : Inputs) : axSymExecNat axTk3 (s2 v) = some (.norm, s3 v) :=
  AxiomBlocks.run3 natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block4a (v : Inputs) : axSymExecNat axTk4a (s3 v) = some (.norm, s4a v) :=
  AxiomBlocks.run4a natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block4b (v : Inputs) : axSymExecNat axTk4b (s4a v) = some (.norm, s4b v) :=
  AxiomBlocks.run4b natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block5 (v : Inputs) : axSymExecNat axTk5 (s4b v) = some (.norm, s5 v) :=
  AxiomBlocks.run5 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block6a (v : Inputs) : axSymExecNat axTk6a (s5 v) = some (.norm, s6a v) :=
  AxiomBlocks.run6a natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block6b (v : Inputs) : axSymExecNat axTk6b (s6a v) = some (.norm, s6b v) :=
  AxiomBlocks.run6b natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block6c (v : Inputs) : axSymExecNat axTk6c (s6b v) = some (.norm, s6c v) :=
  AxiomBlocks.run6c natAxOps cQ cM cE (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block7 (v : Inputs) : axSymExecNat axTk7 (s6c v) = some (.norm, s7 v) :=
  AxiomBlocks.run7 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block8 (v : Inputs) : axSymExecNat axTk8 (s7 v) = some (.norm, s8 v) :=
  AxiomBlocks.run8 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block9 (v : Inputs) : axSymExecNat axTk9 (s8 v) = some (.norm, s9 v) :=
  AxiomBlocks.run7 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _

private theorem block10 (v : Inputs) : axSymExecNat axTk10 (s9 v) = some (.norm, s10 v) :=
  AxiomBlocks.run10 natAxOps cQ (fun _ _ => rfl) _ _ _ _ _ _ _ _ _ _

private theorem block11 (v : Inputs) : axSymExecNat axTk11 (s10 v) = some (.norm, s11 v) :=
  AxiomBlocks.run11 natAxOps cQ cM (fun _ _ => rfl) (fun _ _ => rfl) _ _ _ _ _ _ _ _ _ _ _

/-- Concatenation of all nongate instruction blocks. -/
private theorem body (v : Inputs) : axSymExecNat axTokensBody (s0 v) = some (.norm, s11 v) := by
  have h10_11 := axSymExecNat_append_norm axTk10 axTk11 (by decide) (by decide) (s9 v) (s10 v) (.norm,
    (s11 v)) (block10 v) (block11 v)
  have h9_11  := axSymExecNat_append_norm axTk9 _ (by decide) (by decide) (s8 v) (s9 v) _ (block9 v) h10_11
  have h8_11  := axSymExecNat_append_norm axTk8 _ (by decide) (by decide) (s7 v) (s8 v) _ (block8 v) h9_11
  have h7_11  := axSymExecNat_append_norm axTk7 _ (by decide) (by decide) (s6c v) (s7 v) _ (block7 v) h8_11
  have h6c_11 := axSymExecNat_append_norm axTk6c _ (by decide) (by decide) (s6b v) (s6c v) _ (block6c v) h7_11
  have h6b_11 := axSymExecNat_append_norm axTk6b _ (by decide) (by decide) (s6a v) (s6b v) _ (block6b v) h6c_11
  have h6a_11 := axSymExecNat_append_norm axTk6a _ (by decide) (by decide) (s5 v) (s6a v) _ (block6a v) h6b_11
  have h5_11  := axSymExecNat_append_norm axTk5 _ (by decide) (by decide) (s4b v) (s5 v) _ (block5 v) h6a_11
  have h4b_11 := axSymExecNat_append_norm axTk4b _ (by decide) (by decide) (s4a v) (s4b v) _ (block4b v) h5_11
  have h4a_11 := axSymExecNat_append_norm axTk4a _ (by decide) (by decide) (s3 v) (s4a v) _ (block4a v) h4b_11
  have h3_11  := axSymExecNat_append_norm axTk3 _ (by decide) (by decide) (s2 v) (s3 v) _ (block3 v) h4a_11
  have h2_11  := axSymExecNat_append_norm axTk2 _ (by decide) (by decide) (s1 v) (s2 v) _ (block2 v) h3_11
  have hbody  := axSymExecNat_append_norm axTk1 _ (by decide) (by decide) (s0 v) (s1 v) _ (block1 v) h2_11
  exact hbody

private theorem endToken (v : Inputs) : axSymExecNat axTokensGate (s0 v) =
  some (if v.a = d2 v then .norm else .brk 1,
    ⟨v.np, if v.a = h2 v then 0 else cAxG v.a (d2 v) (h2 v), stk5 v, v.w, 0, 0, 0, 0, 0, (p2 v).2⟩) := by
  rw [axTokensGate, axSymExecNat_append_gate axTokensBody (by decide) (by decide) _ _ (body v)]
  simp only [execute, s11, eq_self, and_self, ite_true]

end AxiomRun

private theorem axSymExecNat_brk_of_ax (np t w a d h pl : ℕ) :
    let p1 := cUnpair pl
    let p2 := cUnpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let stk5 := [cAxA16 a d2 h2, cAxA5' a d2 h2, cAxA2 d2 h2, cAxA7 a d2 h2 d, cQ d h, t]
    let t' := if a = h2 then 0 else cAxG a d2 h2
    axSymExecNat axTokensGate ⟨np, t, [], w, a, d, h, 0, 0, pl⟩ =
      some (if a = d2 then .norm else .brk 1, ⟨np, t', stk5, w, 0, 0, 0, 0, 0, p2.2⟩) := by
  exact AxiomRun.endToken ⟨np, t, w, a, d, h, pl⟩

private theorem registerNode_164_runs (np t w a d h pl : ℕ) :
    let p1 := cUnpair pl
    let p2 := cUnpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let mem' := (cStepCmd (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat registerNode_164 (mkRegsNat np t w a d h 0 0 pl)
      (if a = d2 then .norm else .brk 1)
      (mkRegsNat np (if a = h2 then 0 else cAxG a d2 h2) mem'.w 0 0 0 0 0 p2.2) := by
  have hd := parseAxAtoms_soundNat registerNode_164 axTokensGate _ _ _
    parseAxAtoms_registerNode_164 (axSymExecNat_brk_of_ax np t w a d h pl)
  exact hd

private theorem cStepCmd_mp_pos {x : ℕ} {m : CMem} (he : m.h = cI m.t (m.d + x)) :
    cStepCmd (.mp x) m = some ⟨m.d + x, cPair 0 m.w, m.d + x, 0⟩ := ite_eq_left he

private theorem cStepCmd_mp_neg {x : ℕ} {m : CMem} (he : ¬ m.h = cI m.t (m.d + x)) :
    cStepCmd (.mp x) m = some ⟨0, m.w, m.d + x, 0⟩ := ite_eq_right he

private theorem registerNode_168_runs (np t w d h pl : ℕ) :
    let p := cUnpair pl
    let mem' := (cStepCmd (.mp p.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat registerNode_168 (mkRegsNat np t w 0 d h 0 0 pl) .norm
      (mkRegsNat np mem'.t mem'.w 0 mem'.d mem'.h 0 0 p.2) := by
  intro p mem'
  have h93 := registerNode_86_runs np t w 0 d h pl
  have h53 := registerNode_54_runs np w 0 (d + cFst pl) h 0 (cSnd pl) (cI t (d + cFst pl)) 0
  rw [Nat.zero_add] at h53
  have h11 := registerNode_11_runs np 0 w 0 (d + cFst pl) h (cI t (d + cFst pl)) 0 (cSnd pl)
  by_cases heq : h = cI t (d + cFst pl)
  · have h178 : SubExecNat registerNode_168 (mkRegsNat np t w 0 d h 0 0 pl) .norm
        (mkRegsNat np (d + cFst pl) (cPair 0 w) 0 (d + cFst pl) 0 0 0 (cSnd pl)) :=
      subExecNat_nodeSeqNorm h93 (subExecNat_nodeSeqNorm h53
        (subExecNat_nodeSeqNorm (h11.1 heq) (registerNode_69_runs np 0 w 0 (d + cFst pl) 0 (cSnd pl))))
    have hm : mem' = ⟨d + cFst pl, cPair 0 w, d + cFst pl, 0⟩ :=
      congrArg (fun o : Option CMem => o.getD ⟨0, 0, 0, 0⟩)
        (cStepCmd_mp_pos (m := ⟨t, w, d, h⟩) heq)
    rw [hm]; exact h178
  · have h178 : SubExecNat registerNode_168 (mkRegsNat np t w 0 d h 0 0 pl) .norm
        (mkRegsNat np 0 w 0 (d + cFst pl) 0 0 0 (cSnd pl)) :=
      subExecNat_nodeSeqNorm h93 (subExecNat_nodeSeqNorm h53
        (subExecNat_nodeLeftBrk1 (h11.2 heq)))
    have hm : mem' = ⟨0, w, d + cFst pl, 0⟩ :=
      congrArg (fun o : Option CMem => o.getD ⟨0, 0, 0, 0⟩)
        (cStepCmd_mp_neg (m := ⟨t, w, d, h⟩) heq)
    rw [hm]; exact h178

private theorem registerNode_173_runs (np t w d h pl : ℕ) :
    SubExecNat registerNode_173 (mkRegsNat np t w 0 d h 0 0 pl) .norm
      (mkRegsNat np h w 0 d (t + h) 0 0 pl) := by
  have h53 := registerNode_54_runs np w 0 d h 0 pl t 0
  have h69 := registerNode_62_runs np 0 w 0 d h t pl
  rw [Nat.zero_add] at h53 h69
  exact subExecNat_nodeSeqNorm h53 h69

/-! ## 5. Single-Step Simulation (`cEnumStep` ↔ `registerDAG.program id`) & Main Theorem -/

def storeToRegs (st : CStore) : Fin registerCount → ℕ :=
  mkRegsNat st.np st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 st.pl

private theorem cDecodeStep_shift {code : ℕ} (h : cFst code = 0) :
    cDecodeStep code = (.shift, cSnd code) := by
  change (if cFst code = 0 then (CCmd.shift,
    cSnd code) else if cFst code = 1 then (CCmd.mp (cFst (cSnd code)),
    cSnd (cSnd code)) else (CCmd.ax (cFst code - 2) (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
    cSnd (cSnd (cSnd code)))) = _
  rw [ite_eq_left h]

private theorem cDecodeStep_mp {code : ℕ} (h : cFst code = 1) :
    cDecodeStep code = (.mp (cFst (cSnd code)), cSnd (cSnd code)) := by
  have h0 : ¬ cFst code = 0 := by omega
  change (if cFst code = 0 then (CCmd.shift,
    cSnd code) else if cFst code = 1 then (CCmd.mp (cFst (cSnd code)),
    cSnd (cSnd code)) else (CCmd.ax (cFst code - 2) (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
    cSnd (cSnd (cSnd code)))) = _
  rw [ite_eq_right h0, ite_eq_left h]

private theorem cDecodeStep_ax {code a : ℕ} (h : cFst code = a + 1 + 1) :
    cDecodeStep code = (.ax a (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
      cSnd (cSnd (cSnd code))) := by
  have h0 : ¬ cFst code = 0 := by omega
  have h1 : ¬ cFst code = 1 := by omega
  have hs : a + 1 + 1 - 2 = a := by omega
  change (if cFst code = 0 then (CCmd.shift,
    cSnd code) else if cFst code = 1 then (CCmd.mp (cFst (cSnd code)),
    cSnd (cSnd code)) else (CCmd.ax (cFst code - 2) (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
    cSnd (cSnd (cSnd code)))) = _
  rw [ite_eq_right h0, ite_eq_right h1, h, hs]

private theorem cEnumStep_of_dec_nonAx (st : CStore) (cmd : CCmd) (rest : ℕ)
    (hdec : cDecodeStep (if st.pl = 0 then cPair 0 st.np else st.pl - 1) = (cmd, rest))
    (hnax : ∀ a x y, cmd ≠ .ax a x y) :
    cEnumStep st = Option.map (fun mem' =>
      (⟨if st.pl = 0 then st.np + 1 else st.np, rest, mem'⟩ : CStore)) (cStepCmd cmd st.mem) := by
  unfold cEnumStep cStepPl
  dsimp only
  rw [hdec]
  cases cmd with
  | ax a x y => exact absurd rfl (hnax a x y)
  | shift => dsimp only; cases cStepCmd .shift st.mem <;> rfl
  | mp x => dsimp only; cases cStepCmd (.mp x) st.mem <;> rfl

private theorem cEnumStep_of_dec_ax (st : CStore) (a x y rest : ℕ)
    (hdec : cDecodeStep (if st.pl = 0 then cPair 0 st.np else st.pl - 1) = (.ax a x y, rest)) :
    let mem' := (cStepCmd (.ax a x y) st.mem).getD ⟨0, 0, 0, 0⟩
    cEnumStep st = some (if a = st.mem.d + x then
        ⟨if st.pl = 0 then st.np + 1 else st.np, cSnd rest, ⟨0, mem'.w, cFst rest, 0⟩⟩
      else
        ⟨if st.pl = 0 then st.np + 1 else st.np, rest, mem'⟩) := by
  unfold cEnumStep cStepPl
  dsimp only
  rw [hdec]
  dsimp only [cStepCmd]
  by_cases had : a = st.mem.d + x <;> simp [had]

private theorem cStepCmd_mp_ne_none (x : ℕ) (m : CMem) : cStepCmd (.mp x) m ≠ none := by
  intro hc
  by_cases he : m.h = cI m.t (m.d + x)
  · rw [cStepCmd_mp_pos he] at hc; cases hc
  · rw [cStepCmd_mp_neg he] at hc; cases hc

private theorem cStepCmd_mp_eq (x : ℕ) (m dflt : CMem) :
    cStepCmd (.mp x) m = some ((cStepCmd (.mp x) m).getD dflt) := by
  cases hc : cStepCmd (.mp x) m with
  | none => exact absurd hc (cStepCmd_mp_ne_none x m)
  | some m' => rfl

private theorem cEnumStep_sim_recordProgNat (st : CStore) :
    match cEnumStep st with
    | none => RegisterMachine.Halts (registerDAG.program id) ⟨⟨21, by decide⟩, storeToRegs st⟩
    | some st' =>
      RMReachesPos ⟨⟨21, by decide⟩, storeToRegs st⟩ ⟨⟨21, by decide⟩, storeToRegs st'⟩ := by
  have hsub_31 : DAGTree.subtree registerDAG [false] = some registerNode_30 := rfl
  have hloc_31 : registerDAG.locate [false] 0 = some 0 := rfl
  have htgt_31 : DAGTree.exitTarget registerDAG [false] .norm = some ⟨21, by decide⟩ := by decide +kernel
  have hsub_50 : DAGTree.subtree registerDAG [true, false, false] = some registerNode_49 := rfl
  have hloc_50 : registerDAG.locate [true, false, false] 0 = some 21 := rfl
  have htgt_50 : DAGTree.exitTarget registerDAG [true, false, false] .norm = some ⟨38, by decide⟩ := by
    decide +kernel
  have hsub_181 : DAGTree.subtree registerDAG [true, false, true, false] = some registerNode_172 := rfl
  have hloc_181 : registerDAG.locate [true, false, true, false] 0 = some 38 := rfl
  have htgt_181_norm : DAGTree.exitTarget registerDAG [true, false, true, false] .norm =
      some ⟨2618, by decide⟩ := by decide +kernel
  have htgt_181_cont : DAGTree.exitTarget registerDAG [true, false, true, false] (.cont 1) =
      some ⟨21, by decide⟩ := by decide +kernel
  have hsub_182 : DAGTree.subtree registerDAG [true, false, true, true] = some registerNode_173 := rfl
  have hloc_182 : registerDAG.locate [true, false, true, true] 0 = some 2618 := rfl
  have htgt_182_norm : DAGTree.exitTarget registerDAG [true, false, true, true] .norm =
      some ⟨2625, by decide⟩ := by decide +kernel
  have hsub_36 : DAGTree.subtree registerDAG [true, true] = some registerNode_21 := rfl
  have hloc_36 : registerDAG.locate [true, true] 0 = some 2625 := rfl
  have htgt_36_cont : DAGTree.exitTarget registerDAG [true, true] (.cont 2) =
      some ⟨0, by decide⟩ := by decide +kernel
  set code := if st.pl = 0 then cPair 0 st.np else st.pl - 1
  set np' := if st.pl = 0 then st.np + 1 else st.np
  have hr50 := registerNode_49_runs st.np st.mem.t st.mem.w st.mem.d st.mem.h st.pl
    [true, false, false] ⟨21, by decide⟩ hsub_50 hloc_50 ⟨38, by decide⟩ htgt_50
  cases htag : cFst code with
  | zero =>
    rw [htag] at hr50
    have h181 := subExecNat_nodeLeftBrk1 (r := registerNode_171) (n := 2580)
      (subExecNat_decZero (regs := mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0
        (cSnd code))
        ⟨3, by decide⟩ rfl)
      [true, false, true, false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨2618, by decide⟩ htgt_181_norm
    have h182 := registerNode_173_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (cSnd code)
      [true, false, true, true] ⟨2618, by decide⟩ hsub_182 hloc_182 ⟨2625, by decide⟩ htgt_182_norm
    have h36_sub : SubExecNat registerNode_21
        (mkRegsNat np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 0 0 (cSnd code)) (.cont 2)
        (mkRegsNat np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 0 (cSnd code)) := by
      exact subExecNat_incContinue_eq (d := 2) (ZF171.VM.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have h36 := h36_sub [true, true] ⟨2625, by decide⟩ hsub_36 hloc_36 ⟨0, by decide⟩ htgt_36_cont
    have hra3 := rmReachesPos_trans (rmReachesPos_trans (rmReachesPos_trans hr50 h181) h182) h36
    have h31 := registerNode_30_runs np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 (cSnd code)
    by_cases hsum : st.mem.t + st.mem.h = 1
    · have hc : cEnumStep st = none :=
        (cEnumStep_of_dec_nonAx st _ _ (cDecodeStep_shift htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (show cStepCmd .shift st.mem = none from ite_eq_left hsum))
      rw [hc]
      exact rmHalts_of_reachesPos hra3 (h31.1 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31)
    · have hc : cEnumStep st = some ⟨np', cSnd code, ⟨st.mem.h, cSnd st.mem.w, st.mem.d,
        cFst st.mem.w⟩⟩ :=
        (cEnumStep_of_dec_nonAx st _ _ (cDecodeStep_shift htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (show cStepCmd .shift st.mem =
            some ⟨st.mem.h, cSnd st.mem.w, st.mem.d, cFst st.mem.w⟩ from ite_eq_right hsum))
      rw [hc]
      exact rmReachesPos_trans hra3
        (h31.2 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31 ⟨21, by decide⟩ htgt_31)
  | succ k =>
    cases k with
    | zero =>
      rw [htag] at hr50
      have hdec3a : SubExecNat registerNode_50
          (mkRegsNat np' st.mem.t st.mem.w 1 st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (cSnd code)) := by
        exact subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
      have h173 : SubExecNat registerNode_165
          (mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 (cSnd code)) :=
        subExecNat_nodeLeftBrk1 (subExecNat_decZero ⟨3, by decide⟩ rfl)
      set mem_mp := (cStepCmd (.mp (cFst (cSnd code))) st.mem).getD ⟨0, 0, 0, 0⟩
      have h178 := registerNode_168_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (cSnd code)
      have h181 : SubExecNat registerNode_172
          (mkRegsNat np' st.mem.t st.mem.w 1 st.mem.d st.mem.h 0 0 (cSnd code)) (.cont 1)
          (mkRegsNat np' mem_mp.t mem_mp.w 0 mem_mp.d mem_mp.h 0 0 (cSnd (cSnd code))) :=
        subExecNat_nodeSeqContEsc hdec3a
          (subExecNat_nodeSeqContEsc (subExecNat_nodeSeqNorm h173 h178) (subExecNat_continueTo 3 _))
      have hr181 := h181 [true, false, true,
        false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
      have hmp : cEnumStep st = some ⟨np', cSnd (cSnd code), mem_mp⟩ :=
        (cEnumStep_of_dec_nonAx st _ _ (cDecodeStep_mp htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (cStepCmd_mp_eq (cFst (cSnd code)) st.mem ⟨0, 0, 0, 0⟩))
      rw [hmp]
      exact rmReachesPos_trans hr50 hr181
    | succ a =>
      rw [htag] at hr50
      have hdec3a : SubExecNat registerNode_50
          (mkRegsNat np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) := by
        exact subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
      have hdec3b : SubExecNat registerNode_50
          (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) := by
        exact subExecNat_decSucc_eq rfl (ZF171.VM.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
      set mem_ax := (cStepCmd (.ax a (cFst (cSnd (cSnd code))) (cFst (cSnd code))) st.mem).getD ⟨0,
        0, 0, 0⟩
      set rest := cSnd (cSnd (cSnd code))
      have h174 := registerNode_164_runs np' st.mem.t st.mem.w a st.mem.d st.mem.h (cSnd code)
      have hax_gen :=
        cEnumStep_of_dec_ax st a (cFst (cSnd (cSnd code))) (cFst (cSnd code)) rest
        (cDecodeStep_ax htag)
      by_cases had : a = st.mem.d + cFst (cSnd (cSnd code))
      · have h174' : SubExecNat registerNode_164
            (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' (if a = st.mem.h + cFst (cSnd code) then 0
              else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code)))
              mem_ax.w 0 0 0 0 0 rest) := by
          have hex : (if a = st.mem.d + cFst (cSnd (cSnd code)) then (DAGTree.Exit.norm : DAGTree.Exit)
              else .brk 1) = .norm := ite_eq_left had
          rw [← hex]; exact h174
        have h165 : SubExecNat registerNode_165
            (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' (if a = st.mem.h + cFst (cSnd code) then 0
              else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code)))
              mem_ax.w 0 0 0 0 0 rest) :=
          subExecNat_nodeSeqNorm hdec3b h174'
        set t_mid := if a = st.mem.h + cFst (cSnd code) then 0
          else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code))
        have hmp_ne : ∀ v : ℕ, (0 : ℕ) ≠ cI t_mid v := by intro v; unfold cI; omega
        have h168_raw := registerNode_168_runs np' t_mid mem_ax.w 0 0 rest
        have h168 : SubExecNat registerNode_168
            (mkRegsNat np' t_mid mem_ax.w 0 0 0 0 0 rest) .norm
            (mkRegsNat np' 0 mem_ax.w 0 (cFst rest) 0 0 0 (cSnd rest)) := by
          simpa [cStepCmd, hmp_ne, cUnpair, cFst, cSnd] using h168_raw
        have h179 : SubExecNat registerNode_169
            (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' 0 mem_ax.w 0 (cFst rest) 0 0 0 (cSnd rest)) :=
          subExecNat_nodeSeqNorm h165 h168
        have h181 : SubExecNat registerNode_172
            (mkRegsNat np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (cSnd code)) (.cont 1)
            (mkRegsNat np' 0 mem_ax.w 0 (cFst rest) 0 0 0 (cSnd rest)) :=
          subExecNat_nodeSeqContEsc hdec3a
            (subExecNat_nodeSeqContEsc h179 (subExecNat_continueTo 3 _))
        have hr181 := h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
        have hax : cEnumStep st = some ⟨np', cSnd rest, ⟨0, mem_ax.w, cFst rest, 0⟩⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181
      · have ht_eq : (if a = st.mem.h + cFst (cSnd code) then 0
            else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code))) =
              mem_ax.t := by
          dsimp only [mem_ax, cStepCmd, Option.getD_some]
          by_cases hah : a = st.mem.h + cFst (cSnd code) <;> simp [had, hah]
        have hmd : mem_ax.d = 0 := rfl
        have hmh : mem_ax.h = 0 := rfl
        have h174' : SubExecNat registerNode_164
            (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) (.brk 1)
            (mkRegsNat np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) := by
          have hex : (if a = st.mem.d + cFst (cSnd (cSnd code)) then (DAGTree.Exit.norm : DAGTree.Exit)
              else .brk 1) = .brk 1 := ite_eq_right had
          rw [← ht_eq, hmd, hmh, ← hex]; exact h174
        have h179 : SubExecNat registerNode_169
            (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) :=
          subExecNat_nodeLeftBrk1 (subExecNat_nodeSeqBrk (by decide) hdec3b h174')
        have h181 : SubExecNat registerNode_172
            (mkRegsNat np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (cSnd code)) (.cont 1)
            (mkRegsNat np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) :=
          subExecNat_nodeSeqContEsc hdec3a
            (subExecNat_nodeSeqContEsc h179 (subExecNat_continueTo 3 _))
        have hr181 := h181 [true, false, true,
          false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨21, by decide⟩ htgt_181_cont
        have hax : cEnumStep st = some ⟨np', rest, mem_ax⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181

private theorem terminates_iff_cryptids {S : Type*} {next : S → Option S} {s : S} :
    Turing.Machine.Simulation.Terminates next s ↔ TM.Terminates next s := by
  constructor
  · intro h
    induction h with
    | stop h => exact .halt h
    | advance edge _ tail => exact .step edge tail
  · intro h
    induction h with
    | halt h => exact .stop h
    | step edge _ tail => exact .advance edge tail

private def enumeratorFrame (st : CStore) : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size) :=
  ⟨⟨21, by decide⟩, storeToRegs st⟩

private theorem enumeratorSimulation : Turing.Machine.Simulation.SegmentSimulation
    cEnumStep (RegisterMachine.step (registerDAG.program id)) (fun st s => s = enumeratorFrame st) where
  halt := by
    rintro st _ rfl stopped
    simpa only [stopped, enumeratorFrame] using cEnumStep_sim_recordProgNat st
  advance := by
    rintro st st' _ rfl edge
    have segment := cEnumStep_sim_recordProgNat st
    rw [edge] at segment
    obtain ⟨k, positive, run⟩ := segment
    exact ⟨k, enumeratorFrame st', positive, run, rfl⟩

theorem rmHalts_tree_iff_terminates (st : CStore) :
    RegisterMachine.Halts (registerDAG.program id) ⟨⟨21, by decide⟩, storeToRegs st⟩ ↔
      ZfcIndependentTm.TM.Terminates cEnumStep st :=
  (enumeratorSimulation.halts_iff (s := st) rfl).trans terminates_iff_cryptids

/-- Register-machine semantics from any enumerator store, including the canonical store. -/
theorem logicalHalts_iff_enumerator (st : CStore) :
    RMHalts logicalRegisterProgram
      ⟨(⟨21, by decide⟩ : Fin registerDAG.size).cast registerDAG_size, storeToRegs st⟩ ↔
      Turing.Machine.Simulation.Terminates cEnumStep st := by
  rw [TuringCryptids.RegisterMachine.halts_iff, logicalRegisterProgram,
    TuringCryptids.RegisterMachine.program_encodeProgram]
  exact (enumeratorSimulation.halts_iff (s := st) rfl)

end ConjectureMachines.Zf171
