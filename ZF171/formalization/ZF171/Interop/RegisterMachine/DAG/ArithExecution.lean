/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import ZF171.Interop.RegisterMachine.ArithDefinability
public import Turing.RegisterMachine.Tree.Execution
public import ZF171.Interop.RegisterMachine.Tree
public import Turing.RegisterMachine.Tree.Navigation

/-! Compositional arithmetic execution of resolved DAG programs. -/

@[expose] public section

namespace ZF171.Interop.RegisterMachine.DAG

open _root_.FirstOrder _root_.FirstOrder.Language
open ZfcIndependentTm ZfcIndependentTm.VMCorrectness
open ZfcIndependentTm.Sigma1
open ZF171.Interop.RegisterMachine
open Turing.RegisterMachine (ProgramTree DAGPrim)
open TuringCryptids.RegisterMachine (encodeInstruction encodeProgram)

section DAGTreeArithSim

section SubExecA

variable {A : Type} [L_arith.Structure A]

def SubExecA (A : Type) [L_arith.Structure A] {R : ℕ} (root u : ProgramTree R)
    (regs₀ : Fin R → A) (ex : ProgramTree.Exit) (regs₁ : Fin R → A) : Prop :=
  ∀ (pref : List Bool) (k₀ : Fin root.size),
    ProgramTree.subtree root pref = some u →
    root.locate pref 0 = some k₀.val →
    match ex with
    | .halt => ArithRMHalts A (treeProgram root) ⟨k₀, regs₀⟩
    | _ => ∀ tgt : Fin root.size,
        ProgramTree.exitTarget root pref ex = some tgt →
        ∃ len a b : A,
          ArithRMReaches A (treeProgram root) len a b ⟨k₀, regs₀⟩ ⟨tgt, regs₁⟩

variable {R : ℕ} {root : ProgramTree R}
variable (hWF : root.wellFormed = true)
  (hClosed : ProgramTree.requiredDepths root = (0, 0))
  (resolved : ∀ pc : Fin root.size, root.instruction? id pc.val = some (root.programWithFallback id (fun _ => .halt) pc))
variable (hPA : A ⊨ PA)
include hPA

include hWF in
theorem subExecA_inc (r : Fin R) (regs : Fin R → A) :
    SubExecA A root (.leaf (.inc r)) regs .norm (updateRegA regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : treeProgram root k₀ = .inc r tgt := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction (ProgramTree.program_inc_of_leaf (mapReg := id) hWF hloc hsub htgt)
  have hstep : ArithRMStep A (treeProgram root)
      ⟨k₀, regs⟩ ⟨tgt, updateRegA regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; rfl
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF hClosed in
theorem subExecA_decZero (r : Fin R) {regs : Fin R → A}
    (hz : regs r = zeroA A) :
    SubExecA A root (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_dec_of_leaf (mapReg := id) hWF hloc hClosed hsub
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  have hprog : treeProgram root k₀ = .decNZ r zeroTarget positive := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction instruction
  have hstep : ArithRMStep A (treeProgram root) ⟨k₀, regs⟩ ⟨zeroTarget, regs⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; exact Or.inl ⟨hz, rfl⟩
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF hClosed in
theorem subExecA_decSucc {r : Fin R} {regs : Fin R → A} {v : A}
    (hsucc : regs r = succA A v) :
    SubExecA A root (.leaf (.dec r)) regs .norm (updateRegA regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_dec_of_leaf (mapReg := id) hWF hloc hClosed hsub
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  have hprog : treeProgram root k₀ = .decNZ r zeroTarget positive := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction instruction
  have hstep : ArithRMStep A (treeProgram root)
      ⟨k₀, regs⟩ ⟨positive, updateRegA regs r v⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; exact Or.inr ⟨v, hsucc, rfl⟩
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF in
theorem subExecA_clrDec (r : Fin R) (regs : Fin R → A) :
    SubExecA A root (.leaf (.clrDec r)) regs .norm (updateRegA regs r (zeroA A)) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : treeProgram root k₀ = .decNZ r tgt k₀ := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction (ProgramTree.program_clrDec_of_leaf (mapReg := id) hWF hloc hsub htgt)
  let packUpdZero : A → A := fun rc =>
    packFinA A (updateRegA (unpackFinA A R rc) r (zeroA A))
  have hpackUpdZero_def : DefinableFun1 A packUpdZero := by
    apply pa_definableFun1_packFinA hPA
    intro i
    by_cases hi : i = r
    · simpa [updateRegA, hi] using (DefinableFun1.const (zeroA A) : DefinableFun1 A (fun _ => zeroA A))
    · simpa [updateRegA, hi] using pa_definableFun1_unpackFinA hPA i
  have hP : Definable1 A (fun v => ∀ rc : A,
      iterSndA A R rc = zeroA A →
      unpackFinA A R rc r = v →
      ArithRMReachesExistsCode A (treeProgram root)
        (cPairA A (ofNatA A k₀.val) rc)
        (cPairA A (ofNatA A tgt.val) (packUpdZero rc))) := by
    let fv : A → A := cFstA A
    let frc : A → A := cSndA A
    have hfv : DefinableFun1 A fv := pa_definableFun1_cFst hPA
    have hfrc : DefinableFun1 A frc := pa_definableFun1_cSnd hPA
    have hiter := Definable1.eq_const_right (c := zeroA A)
      ((pa_definableFun1_iterSndA hPA R).comp hfrc)
    have hunp := Definable1.eq_funs ((pa_definableFun1_unpackFinA hPA r).comp hfrc) hfv
    have hs1 : DefinableFun1 A (fun x => cPairA A (ofNatA A k₀.val) (frc x)) :=
      DefinableFun1.app2 (pa_definableFun2_cPair hPA) (DefinableFun1.const _) hfrc
    have hs2 : DefinableFun1 A (fun x => cPairA A (ofNatA A tgt.val) (packUpdZero (frc x))) :=
      DefinableFun1.app2 (pa_definableFun2_cPair hPA) (DefinableFun1.const _) (hpackUpdZero_def.comp hfrc)
    have hreach :=
      Definable1.comp2 (pa_definable2_arithRMReachesExists hPA (treeProgram root)) hs1 hs2
    exact Definable1.equiv (fun _ => Iff.rfl) (Definable1.all (Definable2.of_pair hPA
      (hiter.imp (hunp.imp hreach))))
  have hloop : ∀ (v rc : A), iterSndA A R rc = zeroA A →
      unpackFinA A R rc r = v →
      ArithRMReachesExistsCode A (treeProgram root)
        (cPairA A (ofNatA A k₀.val) rc)
        (cPairA A (ofNatA A tgt.val) (packUpdZero rc)) := by
    refine pa_induction hPA hP ?_ ?_
    · intro rc hrc hrv
      have hpack : rc = packFinA A (unpackFinA A R rc) :=
        (pa_packFinA_unpackFinA_iff hPA rc).mpr hrc
      let rs := unpackFinA A R rc
      have hs0_eq : cPairA A (ofNatA A k₀.val) rc = encodeRMStateA A ⟨k₀, rs⟩ := by
        unfold encodeRMStateA; rw [← hpack]
      have hrs_upd : updateRegA rs r (zeroA A) = rs := by
        funext i
        dsimp only [updateRegA]
        split
        · subst_vars; exact hrv.symm
        · rfl
      have hs1_eq : cPairA A (ofNatA A tgt.val) (packUpdZero rc) =
          encodeRMStateA A ⟨tgt, rs⟩ := by
        simp only [packUpdZero, encodeRMStateA, rs, hrs_upd]
      have hstep : ArithRMStep A (treeProgram root) ⟨k₀, rs⟩ ⟨tgt, rs⟩ := by
        dsimp only [ArithRMStep]; rw [hprog]; exact Or.inl ⟨hrv, rfl⟩
      rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
      exact ⟨⟨k₀, rs⟩, ⟨tgt, rs⟩, ofNatA A 1, a, b, hs0_eq, hs1_eq, hreach⟩
    · intro v' ih rc hrc hrv
      have hpack : rc = packFinA A (unpackFinA A R rc) :=
        (pa_packFinA_unpackFinA_iff hPA rc).mpr hrc
      let rs := unpackFinA A R rc
      let rs' := updateRegA rs r v'
      let rc' := packFinA A rs'
      have hs0_eq : cPairA A (ofNatA A k₀.val) rc = encodeRMStateA A ⟨k₀, rs⟩ := by
        unfold encodeRMStateA; rw [← hpack]
      have hstep : ArithRMStep A (treeProgram root) ⟨k₀, rs⟩ ⟨k₀, rs'⟩ := by
        dsimp only [ArithRMStep]; rw [hprog]; exact Or.inr ⟨v', hrv, rfl⟩
      rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a1, b1, hreach1⟩
      have hrc' : iterSndA A R rc' = zeroA A := pa_iterSndA_packFinA hPA rs'
      have hrv' : unpackFinA A R rc' r = v' := by
        simp [rc', pa_unpackFin_packFin hPA, rs', updateRegA]
      rcases ih rc' hrc' hrv' with ⟨s₁', s₂', len2, a2, b2, hs1', hs2', hreach2⟩
      have hs1'_eq : s₁' = ⟨k₀, rs'⟩ :=
        pa_encodeRMState_inj hPA (hs1'.symm.trans rfl)
      subst hs1'_eq
      have hupd_eq : updateRegA (unpackFinA A R rc') r (zeroA A) =
          updateRegA rs r (zeroA A) := by
        funext i
        simp only [rc', pa_unpackFin_packFin hPA, rs', updateRegA]
        split <;> rfl
      have hs2'_eq : s₂' = ⟨tgt, updateRegA rs r (zeroA A)⟩ := by
        apply pa_encodeRMState_inj hPA
        rw [← hs2', ← hupd_eq]
        rfl
      subst hs2'_eq
      rcases arithRMReaches_trans hPA (treeProgram root) hreach1 hreach2 with ⟨a, b, hreach⟩
      exact ⟨⟨k₀, rs⟩, ⟨tgt, updateRegA rs r (zeroA A)⟩,
        addA A (ofNatA A 1) len2, a, b, hs0_eq, rfl, hreach⟩
  have hmain := hloop (regs r) (packFinA A regs)
    (pa_iterSndA_packFinA hPA regs) (by rw [pa_unpackFin_packFin hPA])
  rcases hmain with ⟨s₁, s₂, len, a, b, h1, h2, hreach⟩
  have hs1_eq : s₁ = ⟨k₀, regs⟩ := pa_encodeRMState_inj hPA (h1.symm.trans rfl)
  have hs2_eq : s₂ = ⟨tgt, updateRegA regs r (zeroA A)⟩ := by
    apply pa_encodeRMState_inj hPA
    rw [← h2]
    simp [packUpdZero, pa_unpackFin_packFin hPA, encodeRMStateA]
  subst hs1_eq; subst hs2_eq
  exact ⟨len, a, b, hreach⟩

include hWF in
theorem subExecA_breakTo (d : ℕ) (regs : Fin R → A) :
    SubExecA A root (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : treeProgram root k₀ = .jmp tgt := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction (ProgramTree.program_breakTo_of_leaf (mapReg := id) hWF hloc hsub htgt)
  have hstep : ArithRMStep A (treeProgram root) ⟨k₀, regs⟩ ⟨tgt, regs⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF in
theorem subExecA_continueTo (d : ℕ) (regs : Fin R → A) :
    SubExecA A root (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : treeProgram root k₀ = .jmp tgt := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction (ProgramTree.program_continueTo_of_leaf (mapReg := id) hWF hloc hsub htgt)
  have hstep : ArithRMStep A (treeProgram root) ⟨k₀, regs⟩ ⟨tgt, regs⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF in
theorem subExecA_incContinue (r : Fin R) (d : ℕ) (regs : Fin R → A) :
    SubExecA A root (.leaf (.incContinue r d)) regs (.cont d)
      (updateRegA regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : treeProgram root k₀ = .inc r tgt := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction (ProgramTree.program_incContinue_of_leaf (mapReg := id) hWF hloc hsub htgt)
  have hstep : ArithRMStep A (treeProgram root)
      ⟨k₀, regs⟩ ⟨tgt, updateRegA regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; rfl
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF in
theorem subExecA_incBreak (r : Fin R) (d : ℕ) (regs : Fin R → A) :
    SubExecA A root (.leaf (.incBreak r d)) regs (.brk d)
      (updateRegA regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have hprog : treeProgram root k₀ = .inc r tgt := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction (ProgramTree.program_incBreak_of_leaf (mapReg := id) hWF hloc hsub htgt)
  have hstep : ArithRMStep A (treeProgram root)
      ⟨k₀, regs⟩ ⟨tgt, updateRegA regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; rfl
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF in
theorem subExecA_halt (regs : Fin R → A) :
    SubExecA A root (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have hprog : treeProgram root k₀ = .halt := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction (ProgramTree.program_halt_of_leaf (mapReg := id) hWF hloc hsub)
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
      (encodeRMStateA A ⟨k₀, regs⟩) with ⟨a, b, _, h0⟩
  exact ⟨zeroA A, a, b, ⟨k₀, regs⟩,
    ⟨h0, fun i hi => absurd hi (pa_not_lt_zero hPA i), h0⟩, hprog⟩

private abbrev arithSubtreeReach (A : Type) [L_arith.Structure A] {R : Nat}
    (root : ProgramTree R) (a : Fin root.size) (x : Fin R → A)
    (b : Fin root.size) (y : Fin R → A) : Prop :=
  ∃ len u v : A, ArithRMReaches A (treeProgram root) len u v ⟨a, x⟩ ⟨b, y⟩

private abbrev arithSubtreeHalt (A : Type) [L_arith.Structure A] {R : Nat}
    (root : ProgramTree R) (pc : Fin root.size) (regs : Fin R → A) : Prop :=
  ArithRMHalts A (treeProgram root) ⟨pc, regs⟩

private theorem arithSubtreeReach_trans {a b c : Fin root.size} {x y z : Fin R → A}
    (h1 : arithSubtreeReach A root a x b y) (h2 : arithSubtreeReach A root b y c z) :
    arithSubtreeReach A root a x c z := by
  rcases h1 with ⟨len1, _, _, h1⟩
  rcases h2 with ⟨len2, _, _, h2⟩
  rcases arithRMReaches_trans hPA (treeProgram root) h1 h2 with ⟨u, v, h⟩
  exact ⟨addA A len1 len2, u, v, h⟩

private theorem arithSubtreeHalt_prepend {a b : Fin root.size} {x y : Fin R → A}
    (h1 : arithSubtreeReach A root a x b y) (h2 : arithSubtreeHalt A root b y) :
    arithSubtreeHalt A root a x := by
  rcases h1 with ⟨len1, _, _, h1⟩
  rcases h2 with ⟨len2, _, _, stop, h2, halted⟩
  rcases arithRMReaches_trans hPA (treeProgram root) h1 h2 with ⟨u, v, h⟩
  exact ⟨addA A len1 len2, u, v, stop, h, halted⟩

omit hPA in
theorem subExecA_nodeLeftHalt {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA A root l regs₀ .halt regs₁) :
    SubExecA A root (.node n l r) regs₀ .halt regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftHalt (root := root) (regs₁ := regs₁)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hl

omit hPA in
theorem subExecA_nodeLeftBrk1 {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA A root l regs₀ (.brk 1) regs₁) :
    SubExecA A root (.node n l r) regs₀ .norm regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftBrk1 (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hl

omit hPA in
theorem subExecA_nodeLeftBrkSucc {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA A root l regs₀ (.brk (d + 2)) regs₁) :
    SubExecA A root (.node n l r) regs₀ (.brk (d + 1)) regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftBrkSucc (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hl

omit hPA in
theorem subExecA_nodeLeftCont {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ : Fin R → A} (hd : 0 < d)
    (hl : SubExecA A root l regs₀ (.cont d) regs₁) :
    SubExecA A root (.node n l r) regs₀ (.cont d) regs₁ :=
  ProgramTree.SubtreeExecution.nodeLeftCont (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hd hl

include hWF in
theorem subExecA_nodeSeqHalt {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA A root l regs₀ .norm regs₁)
    (hr : SubExecA A root r regs₁ .halt regs₂) :
    SubExecA A root (.node n l r) regs₀ .halt regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqHalt (root := root) (regs₂ := regs₂)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hWF (arithSubtreeHalt_prepend (root := root) hPA) hl hr

include hWF in
theorem subExecA_nodeSeqNorm {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA A root l regs₀ .norm regs₁)
    (hr : SubExecA A root r regs₁ .norm regs₂) :
    SubExecA A root (.node n l r) regs₀ .norm regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqNorm (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hWF (arithSubtreeReach_trans (root := root) hPA) hl hr

include hWF in
theorem subExecA_nodeSeqBrk {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A} (hd : 0 < d)
    (hl : SubExecA A root l regs₀ .norm regs₁)
    (hr : SubExecA A root r regs₁ (.brk d) regs₂) :
    SubExecA A root (.node n l r) regs₀ (.brk d) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqBrk (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hWF (arithSubtreeReach_trans (root := root) hPA) hd hl hr

include hWF in
theorem subExecA_nodeSeqContEsc {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA A root l regs₀ .norm regs₁)
    (hr : SubExecA A root r regs₁ (.cont (d + 2)) regs₂) :
    SubExecA A root (.node n l r) regs₀ (.cont (d + 1)) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContEsc (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hWF (arithSubtreeReach_trans (root := root) hPA) hl hr

include hWF in
theorem subExecA_nodeSeqContLoop {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ regs₃ : Fin R → A} {ex : ProgramTree.Exit}
    (hl : SubExecA A root l regs₀ .norm regs₁)
    (hr : SubExecA A root r regs₁ (.cont 1) regs₂)
    (ih : SubExecA A root (.node n l r) regs₂ ex regs₃) :
    SubExecA A root (.node n l r) regs₀ ex regs₃ :=
  ProgramTree.SubtreeExecution.nodeSeqContLoop (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hWF (arithSubtreeReach_trans (root := root) hPA) (arithSubtreeHalt_prepend (root := root) hPA) hl hr ih

include hWF resolved in
theorem subExecA_decCont1_zero (r : Fin R) {regs : Fin R → A}
    (hz : regs r = zeroA A) :
    SubExecA A root (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_decCont1_of_leaf (mapReg := id) hWF hloc hsub (resolved k₀)
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  have hprog : treeProgram root k₀ = .decNZ r zeroTarget positive := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction instruction
  have hstep : ArithRMStep A (treeProgram root) ⟨k₀, regs⟩ ⟨zeroTarget, regs⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; exact Or.inl ⟨hz, rfl⟩
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF resolved in
theorem subExecA_decCont1_succ {r : Fin R} {regs : Fin R → A} {v : A}
    (hsucc : regs r = succA A v) :
    SubExecA A root (.leaf (.decCont1 r)) regs (.cont 1) (updateRegA regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    ProgramTree.program_decCont1_of_leaf (mapReg := id) hWF hloc hsub (resolved k₀)
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  have hprog : treeProgram root k₀ = .decNZ r zeroTarget positive := by
    simpa only [treeProgram, encodeProgram, encodeInstruction, id_eq] using congrArg
      encodeInstruction instruction
  have hstep : ArithRMStep A (treeProgram root) ⟨k₀, regs⟩ ⟨positive, updateRegA regs r v⟩ := by
    dsimp only [ArithRMStep]; rw [hprog]; exact Or.inr ⟨v, hsucc, rfl⟩
  rcases arithRMStep_single_step hPA (treeProgram root) hstep with ⟨a, b, hreach⟩
  exact ⟨ofNatA A 1, a, b, hreach⟩

include hWF in
theorem subExecA_nodeSeqContBrk1 {n : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA A root l regs₀ .norm regs₁)
    (hr : SubExecA A root r regs₁ (.contBrk 1) regs₂) :
    SubExecA A root (.node n l r) regs₀ .norm regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContBrk1 (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hWF (arithSubtreeReach_trans (root := root) hPA) hl hr

include hWF in
theorem subExecA_nodeSeqContBrkEsc {n d : ℕ} {l r : ProgramTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA A root l regs₀ .norm regs₁)
    (hr : SubExecA A root r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecA A root (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ :=
  ProgramTree.SubtreeExecution.nodeSeqContBrkEsc (root := root)
    (reaches := (arithSubtreeReach A root)) (halts := (arithSubtreeHalt A root))
    hWF (arithSubtreeReach_trans (root := root) hPA) hl hr

end SubExecA

end DAGTreeArithSim

end ZF171.Interop.RegisterMachine.DAG
