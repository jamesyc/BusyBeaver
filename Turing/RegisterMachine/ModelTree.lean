/- Adapted from cited upstream arithmetic simulation proofs. See Turing/NOTICE.md.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see Turing/NOTICE.md.
-/
module
public import Turing.RegisterMachine.ModelReachability
public import Turing.RegisterMachine.Tree.Execution
public import Turing.Arithmetic.RegisterDefinability

/-! Arithmetic execution of the program compiled from a structured register DAG. -/

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Turing.RegisterMachine.ModelTree
open FirstOrder FirstOrder.Language
open Turing.RegisterMachine (DAGTree DAGPrim)
open Turing.RegisterMachine.ModelReachability
open Turing.ModelMachine.Sigma1
open Turing.ModelMachine.VMCorrectness (RMInstr RMProg)

section SubExecA

variable {R : Nat}
variable {A : Type} [L_arith.Structure A]

/-- Coded execution of any occurrence of a subtree in a compiled register DAG.
A control-flow exit reaches the resolved instruction with the specified registers.
A halt exit asserts model-coded halting from the entry state. -/
def SubExecA (root : DAGTree R) (A : Type) [L_arith.Structure A] (u : DAGTree R)
    (regs₀ : Fin R → A) (ex : DAGTree.Exit) (regs₁ : Fin R → A) : Prop :=
  ∀ (pref : List Bool) (k₀ : Fin root.size),
    DAGTree.subtree root pref = some u →
    root.locate pref 0 = some k₀.val →
    match ex with
    | .halt => ArithRMHalts A (root.program id) ⟨k₀, regs₀⟩
    | _ => ∀ tgt : Fin root.size,
        DAGTree.exitTarget root pref ex = some tgt →
        ∃ len a b : A,
          ArithRMReaches A (root.program id) len a b ⟨k₀, regs₀⟩ ⟨tgt, regs₁⟩

variable {root : DAGTree R} (hPA : A ⊨ PA)
    {wellFormed : root.wellFormed = true} {depths : root.requiredDepths = (0, 0)}
    {resolved : ∀ pc : Fin root.size, root.instruction? id pc.val = some (root.program id pc)}
include hPA

include wellFormed in
theorem subExecA_inc (r : Fin R) (regs : Fin R → A) :
    SubExecA root A (.leaf (.inc r)) regs .norm (write regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := DAGTree.program_inc_of_leaf
    (mapReg := id) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨tgt, write regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    rfl
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed depths in
theorem subExecA_decZero (r : Fin R) {regs : Fin R → A}
    (hz : regs r = zeroA A) :
    SubExecA root A (.leaf (.dec r)) regs (.brk 1) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    DAGTree.program_dec_of_leaf (mapReg := id) wellFormed hloc depths hsub
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨zeroTarget, regs⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    exact Or.inl ⟨hz, rfl⟩
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed depths in
theorem subExecA_decSucc {r : Fin R} {regs : Fin R → A} {v : A}
    (hsucc : regs r = succA A v) :
    SubExecA root A (.leaf (.dec r)) regs .norm (write regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    DAGTree.program_dec_of_leaf (mapReg := id) wellFormed hloc depths hsub
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨positive, write regs r v⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    exact Or.inr ⟨v, hsucc, rfl⟩
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_clrDec (r : Fin R) (regs : Fin R → A) :
    SubExecA root A (.leaf (.clrDec r)) regs .norm (write regs r (zeroA A)) := by
  intro pref k₀ hsub hloc tgtFin htgt
  have instruction := DAGTree.program_clrDec_of_leaf
    (mapReg := id) wellFormed hloc hsub htgt
  have hprog : (root.program id) k₀ = .decNZ r tgtFin k₀ := by
    simpa only [id_eq] using instruction
  let packUpdZero : A → A := fun rc =>
    packFinA A (write (unpackFinA A R rc) r (zeroA A))
  have hpackUpdZero_def : DefinableFun1 A packUpdZero :=
    Turing.Arithmetic.RegisterDefinability.pack hPA
      (Turing.Arithmetic.RegisterDefinability.update r
        (pa_definableFun1_unpackFinA hPA) (DefinableFun1.const _))
  have hP : Definable1 A (fun v => ∀ rc : A,
      iterSndA A R rc = zeroA A →
      unpackFinA A R rc r = v →
      ArithRMReachesExistsCode A (root.program id)
        (cPairA A (ofNatA A k₀.val) rc)
        (cPairA A (ofNatA A tgtFin.val) (packUpdZero rc))) := by
    let fv : A → A := cFstA A
    let frc : A → A := cSndA A
    have hfv : DefinableFun1 A fv := pa_definableFun1_cFst hPA
    have hfrc : DefinableFun1 A frc := pa_definableFun1_cSnd hPA
    have hiter := Definable1.eq_const_right (c := zeroA A)
      ((pa_definableFun1_iterSndA hPA R).comp hfrc)
    have hunp := Definable1.eq_funs ((pa_definableFun1_unpackFinA hPA r).comp hfrc) hfv
    have hs1 : DefinableFun1 A (fun x => cPairA A (ofNatA A k₀.val) (frc x)) :=
      pa_definableFun1_cPairA_f hPA (DefinableFun1.const _) hfrc
    have hs2 : DefinableFun1 A (fun x => cPairA A (ofNatA A tgtFin.val) (packUpdZero (frc x))) :=
      pa_definableFun1_cPairA_f hPA (DefinableFun1.const _) (hpackUpdZero_def.comp hfrc)
    have hreach :=
      Definable1.comp2 (pa_definable2_arithRMReachesExists hPA (root.program id)) hs1 hs2
    exact Definable1.equiv (fun _ => Iff.rfl) (Definable1.all (Definable2.of_pair hPA
      (hiter.imp (hunp.imp hreach))))
  have hloop : ∀ (v rc : A), iterSndA A R rc = zeroA A →
      unpackFinA A R rc r = v →
      ArithRMReachesExistsCode A (root.program id)
        (cPairA A (ofNatA A k₀.val) rc)
        (cPairA A (ofNatA A tgtFin.val) (packUpdZero rc)) := by
    refine pa_induction hPA hP ?_ ?_
    · intro rc hrc hrv
      have hpack : rc = packFinA A (unpackFinA A R rc) :=
        (pa_packFinA_unpackFinA_iff hPA rc).mpr hrc
      let rs := unpackFinA A R rc
      have hs0_eq : cPairA A (ofNatA A k₀.val) rc = encodeRMStateA A ⟨k₀, rs⟩ := by
        unfold encodeRMStateA; rw [← hpack]
      have hrs_upd : write rs r (zeroA A) = rs := by
        funext i
        dsimp only [write]
        split
        · subst_vars; exact hrv.symm
        · rfl
      have hs1_eq : cPairA A (ofNatA A tgtFin.val) (packUpdZero rc) =
          encodeRMStateA A ⟨tgtFin, rs⟩ := by
        simp only [packUpdZero, encodeRMStateA, rs, hrs_upd]
      have hstep : ArithRMStep A (root.program id) ⟨k₀, rs⟩ ⟨tgtFin, rs⟩ := by
        dsimp only [ArithRMStep]; rw [hprog]; exact Or.inl ⟨hrv, rfl⟩
      rcases arithRMStep_single_step hPA (root.program id) hstep with ⟨a, b, hreach⟩
      exact ⟨⟨k₀, rs⟩, ⟨tgtFin, rs⟩, ofNatA A 1, a, b, hs0_eq, hs1_eq, hreach⟩
    · intro v' ih rc hrc hrv
      have hpack : rc = packFinA A (unpackFinA A R rc) :=
        (pa_packFinA_unpackFinA_iff hPA rc).mpr hrc
      let rs := unpackFinA A R rc
      let rs' := write rs r v'
      let rc' := packFinA A rs'
      have hs0_eq : cPairA A (ofNatA A k₀.val) rc = encodeRMStateA A ⟨k₀, rs⟩ := by
        unfold encodeRMStateA; rw [← hpack]
      have hstep : ArithRMStep A (root.program id) ⟨k₀, rs⟩ ⟨k₀, rs'⟩ := by
        dsimp only [ArithRMStep]; rw [hprog]; exact Or.inr ⟨v', hrv, rfl⟩
      rcases arithRMStep_single_step hPA (root.program id) hstep with ⟨a1, b1, hreach1⟩
      have hrc' : iterSndA A R rc' = zeroA A := pa_iterSndA_packFinA hPA rs'
      have hrv' : unpackFinA A R rc' r = v' := by
        simp [rc', pa_unpackFin_packFin hPA, rs', write]
      rcases ih rc' hrc' hrv' with ⟨s₁', s₂', len2, a2, b2, hs1', hs2', hreach2⟩
      have hs1'_eq : s₁' = ⟨k₀, rs'⟩ :=
        pa_encodeRMState_inj hPA (hs1'.symm.trans rfl)
      subst hs1'_eq
      have hupd_eq : write (unpackFinA A R rc') r (zeroA A) =
          write rs r (zeroA A) := by
        funext i
        simp only [rc', pa_unpackFin_packFin hPA, rs', write]
        split <;> rfl
      have hs2'_eq : s₂' = ⟨tgtFin, write rs r (zeroA A)⟩ := by
        apply pa_encodeRMState_inj hPA
        rw [← hs2', ← hupd_eq]
        rfl
      subst hs2'_eq
      rcases arithRMReaches_trans hPA (root.program id) hreach1 hreach2 with ⟨a, b, hreach⟩
      exact ⟨⟨k₀, rs⟩, ⟨tgtFin, write rs r (zeroA A)⟩,
        addA A (ofNatA A 1) len2, a, b, hs0_eq, rfl, hreach⟩
  have hmain := hloop (regs r) (packFinA A regs)
    (pa_iterSndA_packFinA hPA regs) (by rw [pa_unpackFin_packFin hPA])
  rcases hmain with ⟨s₁, s₂, len, a, b, h1, h2, hreach⟩
  have hs1_eq : s₁ = ⟨k₀, regs⟩ := pa_encodeRMState_inj hPA (h1.symm.trans rfl)
  have hs2_eq : s₂ = ⟨tgtFin, write regs r (zeroA A)⟩ := by
    apply pa_encodeRMState_inj hPA
    rw [← h2]
    simp [packUpdZero, pa_unpackFin_packFin hPA, encodeRMStateA]
  subst hs1_eq; subst hs2_eq
  exact ⟨len, a, b, hreach⟩

include wellFormed in
theorem subExecA_breakTo (d : ℕ) (regs : Fin R → A) :
    SubExecA root A (.leaf (.breakTo d)) regs (.brk d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := DAGTree.program_breakTo_of_leaf
    (mapReg := id) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨tgt, regs⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_continueTo (d : ℕ) (regs : Fin R → A) :
    SubExecA root A (.leaf (.continueTo d)) regs (.cont d) regs := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := DAGTree.program_continueTo_of_leaf
    (mapReg := id) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨tgt, regs⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_incContinue (r : Fin R) (d : ℕ) (regs : Fin R → A) :
    SubExecA root A (.leaf (.incContinue r d)) regs (.cont d)
      (write regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := DAGTree.program_incContinue_of_leaf
    (mapReg := id) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨tgt, write regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    rfl
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_incBreak (r : Fin R) (d : ℕ) (regs : Fin R → A) :
    SubExecA root A (.leaf (.incBreak r d)) regs (.brk d)
      (write regs r (succA A (regs r))) := by
  intro pref k₀ hsub hloc tgt htgt
  have instruction := DAGTree.program_incBreak_of_leaf
    (mapReg := id) wellFormed hloc hsub htgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨tgt, write regs r (succA A (regs r))⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    rfl
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_halt (regs : Fin R → A) :
    SubExecA root A (.leaf .halt) regs .halt regs := by
  intro pref k₀ hsub hloc
  have instruction := DAGTree.program_halt_of_leaf
    (mapReg := id) wellFormed hloc hsub
  have hprog : (root.program id) k₀ = .halt := by
    exact instruction
  rcases pa_beta_extend hPA (zeroA A) (zeroA A) (zeroA A)
      (encodeRMStateA A ⟨k₀, regs⟩) with ⟨a, b, _, h0⟩
  exact ⟨zeroA A, a, b, ⟨k₀, regs⟩,
    ⟨h0, fun i hi => absurd hi (pa_not_lt_zero hPA i), h0⟩, hprog⟩

/- The same tree composition laws serve standard and nonstandard arithmetic.
Only transitivity of the supplied run relation and prepending a halting run
are model-specific. -/
omit hPA in
private abbrev subtreeReach (a : Fin root.size) (x : Fin R → A)
    (b : Fin root.size) (y : Fin R → A) : Prop :=
  ∃ len c d : A, ArithRMReaches A (root.program id) len c d ⟨a, x⟩ ⟨b, y⟩

omit hPA in
private abbrev subtreeHalt (pc : Fin root.size) (regs : Fin R → A) : Prop :=
  ArithRMHalts A (root.program id) ⟨pc, regs⟩

private theorem subtreeReach_trans {a b c : Fin root.size}
    {x y z : Fin R → A} (h1 : subtreeReach (root := root) a x b y)
    (h2 : subtreeReach (root := root) b y c z) : subtreeReach (root := root) a x c z := by
  obtain ⟨n, a1, b1, h1⟩ := h1
  obtain ⟨m, a2, b2, h2⟩ := h2
  obtain ⟨a3, b3, h3⟩ := arithRMReaches_trans hPA (root.program id) h1 h2
  exact ⟨addA A n m, a3, b3, h3⟩

private theorem subtreeHalt_prepend {a b : Fin root.size}
    {x y : Fin R → A} (h1 : subtreeReach (root := root) a x b y)
    (h2 : subtreeHalt (root := root) b y) : subtreeHalt (root := root) a x := by
  obtain ⟨n, a1, b1, h1⟩ := h1
  obtain ⟨m, a2, b2, finish, h2, stop⟩ := h2
  obtain ⟨a3, b3, h3⟩ := arithRMReaches_trans hPA (root.program id) h1 h2
  exact ⟨addA A n m, a3, b3, finish, h3, stop⟩

omit hPA in
theorem subExecA_nodeLeftHalt {n : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA root A l regs₀ .halt regs₁) :
    SubExecA root A (.node n l r) regs₀ .halt regs₁ :=
  DAGTree.SubtreeExecution.nodeLeftHalt (regs₁ := regs₁)
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    hl

omit hPA in
theorem subExecA_nodeLeftBrk1 {n : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA root A l regs₀ (.brk 1) regs₁) :
    SubExecA root A (.node n l r) regs₀ .norm regs₁ :=
  DAGTree.SubtreeExecution.nodeLeftBrk1
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    hl

omit hPA in
theorem subExecA_nodeLeftBrkSucc {n d : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ : Fin R → A}
    (hl : SubExecA root A l regs₀ (.brk (d + 2)) regs₁) :
    SubExecA root A (.node n l r) regs₀ (.brk (d + 1)) regs₁ :=
  DAGTree.SubtreeExecution.nodeLeftBrkSucc
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    hl

omit hPA in
theorem subExecA_nodeLeftCont {n d : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ : Fin R → A} (hd : 0 < d)
    (hl : SubExecA root A l regs₀ (.cont d) regs₁) :
    SubExecA root A (.node n l r) regs₀ (.cont d) regs₁ :=
  DAGTree.SubtreeExecution.nodeLeftCont
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    hd hl

include wellFormed in
theorem subExecA_nodeSeqHalt {n : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root A l regs₀ .norm regs₁)
    (hr : SubExecA root A r regs₁ .halt regs₂) :
    SubExecA root A (.node n l r) regs₀ .halt regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqHalt (regs₂ := regs₂)
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    wellFormed (subtreeHalt_prepend (root := root) hPA) hl hr

include wellFormed in
theorem subExecA_nodeSeqNorm {n : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root A l regs₀ .norm regs₁)
    (hr : SubExecA root A r regs₁ .norm regs₂) :
    SubExecA root A (.node n l r) regs₀ .norm regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqNorm
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    wellFormed (subtreeReach_trans (root := root) hPA) hl hr

include wellFormed in
theorem subExecA_nodeSeqBrk {n d : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ regs₂ : Fin R → A} (hd : 0 < d)
    (hl : SubExecA root A l regs₀ .norm regs₁)
    (hr : SubExecA root A r regs₁ (.brk d) regs₂) :
    SubExecA root A (.node n l r) regs₀ (.brk d) regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqBrk
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    wellFormed (subtreeReach_trans (root := root) hPA) hd hl hr

include wellFormed in
theorem subExecA_nodeSeqContEsc {n d : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root A l regs₀ .norm regs₁)
    (hr : SubExecA root A r regs₁ (.cont (d + 2)) regs₂) :
    SubExecA root A (.node n l r) regs₀ (.cont (d + 1)) regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqContEsc
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    wellFormed (subtreeReach_trans (root := root) hPA) hl hr

include wellFormed in
theorem subExecA_nodeSeqContLoop {n : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ regs₂ regs₃ : Fin R → A} {ex : DAGTree.Exit}
    (hl : SubExecA root A l regs₀ .norm regs₁)
    (hr : SubExecA root A r regs₁ (.cont 1) regs₂)
    (ih : SubExecA root A (.node n l r) regs₂ ex regs₃) :
    SubExecA root A (.node n l r) regs₀ ex regs₃ :=
  DAGTree.SubtreeExecution.nodeSeqContLoop
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    wellFormed (subtreeReach_trans (root := root) hPA) (subtreeHalt_prepend (root := root) hPA) hl hr ih

include wellFormed resolved in
theorem subExecA_decCont1_zero (r : Fin R) {regs : Fin R → A}
    (hz : regs r = zeroA A) :
    SubExecA root A (.leaf (.decCont1 r)) regs (.contBrk 2) regs := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    DAGTree.program_decCont1_of_leaf (mapReg := id) wellFormed hloc hsub (resolved k₀)
  have destination := Option.some.inj (atZero.symm.trans htgt)
  subst tgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨zeroTarget, regs⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    exact Or.inl ⟨hz, rfl⟩
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed resolved in
theorem subExecA_decCont1_succ {r : Fin R} {regs : Fin R → A} {v : A}
    (hsucc : regs r = succA A v) :
    SubExecA root A (.leaf (.decCont1 r)) regs (.cont 1) (write regs r v) := by
  intro pref k₀ hsub hloc tgt htgt
  obtain ⟨zeroTarget, positive, atZero, atPositive, instruction⟩ :=
    DAGTree.program_decCont1_of_leaf (mapReg := id) wellFormed hloc hsub (resolved k₀)
  have destination := Option.some.inj (atPositive.symm.trans htgt)
  subst tgt
  have hstep : ArithRMStep A (root.program id) ⟨k₀, regs⟩ ⟨positive, write regs r v⟩ := by
    dsimp only [ArithRMStep]
    rw [instruction]
    exact Or.inr ⟨v, hsucc, rfl⟩
  obtain ⟨a, b, reach⟩ := arithRMStep_single_step hPA (root.program id) hstep
  exact ⟨ofNatA A 1, a, b, reach⟩

include wellFormed in
theorem subExecA_nodeSeqContBrk1 {n : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root A l regs₀ .norm regs₁)
    (hr : SubExecA root A r regs₁ (.contBrk 1) regs₂) :
    SubExecA root A (.node n l r) regs₀ .norm regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqContBrk1
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    wellFormed (subtreeReach_trans (root := root) hPA) hl hr

include wellFormed in
theorem subExecA_nodeSeqContBrkEsc {n d : ℕ} {l r : DAGTree R}
    {regs₀ regs₁ regs₂ : Fin R → A}
    (hl : SubExecA root A l regs₀ .norm regs₁)
    (hr : SubExecA root A r regs₁ (.contBrk (d + 2)) regs₂) :
    SubExecA root A (.node n l r) regs₀ (.contBrk (d + 1)) regs₂ :=
  DAGTree.SubtreeExecution.nodeSeqContBrkEsc
    (root := root) (reaches := subtreeReach (root := root)) (halts := subtreeHalt (root := root))
    wellFormed (subtreeReach_trans (root := root) hPA) hl hr


end SubExecA

end Turing.RegisterMachine.ModelTree
