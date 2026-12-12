/-
Copyright (c) 2026 Google LLC. All rights reserved.
Adapted under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module

public import ZF171.Internal.RecordDAGArithmetic
public import ZF171.Enumeration.AxiomTokens
public import Turing.Calculus.CGB2.AxiomProgram.Blocks

/-! Symbolic replay of the enumerator axiom table. -/

@[expose] public section

namespace ZF171.Internal
open Turing.Arithmetic.Model Turing.RegisterMachine.ModelReachability Turing.FirstOrder
open Turing.Calculus.CGB2

open Turing.RegisterMachine (ProgramTree)
open ZF171.VM.TreeData

open FirstOrder FirstOrder.Language

open ZF171.Enumeration ZF171.Enumeration.AxiomTokens Turing.Calculus.CGB2.AxiomProgram

section AxSymArith

private abbrev AxSymA (A : Type) := AxState A

private noncomputable def AxSymA.toRegs {A : Type} [L_arith.Structure A] (s : AxSymA A) :
    Fin registerCount → A :=
  ZF171.VM.registers s.np s.t ((List.foldr (pairC A)) s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

private noncomputable abbrev modelAxOps (A : Type) [L_arith.Structure A] : AxOps A :=
  ⟨zeroA A, (fun x => addA A x (ofNatA A 1)), addA A, fstC A, sndC A, cISwA A⟩

private noncomputable abbrev axSymStepNormA {A : Type} [L_arith.Structure A] :=
  @stepNormal A (Classical.decEq A) (modelAxOps A)

private noncomputable abbrev axSymExecA {A : Type} [L_arith.Structure A] :=
  @execute A (Classical.decEq A) (modelAxOps A)

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

omit hPA in
private theorem axSymExecA_append_norm (xs ys : List AxAtom)
    (hng : xs.all (fun a => a != .gate) = true)
    (s s1 : AxSymA A) (res : ProgramTree.Exit × AxSymA A)
    (hx : axSymExecA xs s = some (.norm, s1)) (hy : axSymExecA ys s1 = some res) :
    axSymExecA (xs ++ ys) s = some res := by
  dsimp only [axSymExecA] at hx hy ⊢
  rw [@execute_append A (Classical.decEq A) (modelAxOps A) xs ys hng, hx]
  exact hy

omit hPA in
private theorem axSymExecA_append_gate (xs : List AxAtom)
    (hng : xs.all (fun a => a != .gate) = true) (s s1 : AxSymA A)
    (hx : axSymExecA xs s = some (.norm, s1)) :
    axSymExecA (xs ++ [.gate]) s = axSymExecA [.gate] s1 := by
  dsimp only [axSymExecA] at hx ⊢
  rw [@execute_append A (Classical.decEq A) (modelAxOps A) xs [.gate] hng, hx, Option.bind_some]

private theorem axSymStepNormA_runs (a : AxAtom) (s s' : AxSymA A)
    (h : axSymStepNormA s a = some s') :
    match a with
    | .inc1 => SubExecA A registerNode_52 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .p0 => SubExecA A registerNode_59 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .ph => SubExecA A registerNode_63 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .pd => SubExecA A registerNode_69 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .pa => SubExecA A registerNode_83 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .opI => SubExecA A registerNode_75 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .unpH => SubExecA A registerNode_79 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .a7Head => SubExecA A registerNode_86 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .aToT => SubExecA A registerNode_141 (AxSymA.toRegs s) .norm (AxSymA.toRegs s')
    | .gate => True := by
  cases a
  · simp only [stepNormal, Option.some.injEq] at h; subst h
    dsimp only [AxSymA.toRegs]
    dsimp only [ZF171.VM.registers]
    rw [show addA A s.t (ofNatA A 1) = succA A s.t from by
          rw [show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero],
        ← (Turing.Calculus.CGB2.Registers.assembleTotal_set ZF171.VM.registerPlacement ZF171.VM.registerPlacement_covers .top ⟨s.np, s.t, ((List.foldr (pairC A)) s.w0 s.stk), s.a, s.d, s.h, s.s1, s.s2, s.pl⟩ (succA A s.t))]
    exact subExecA_inc hPA ⟨1, by decide⟩ _
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_59_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_63_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_69_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_83_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    cases stk with
    | nil => cases h
    | cons top rest =>
      simp only [Option.some.injEq] at h; subst h
      simpa only [AxSymA.toRegs, List.foldr_cons, List.foldr_nil, pa_fstC_pairC hPA, pa_sndC_pairC hPA] using
        registerNode_75_runsA hPA np t (pairC A top ((List.foldr (pairC A)) w0 rest)) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_79_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with hss
    rcases hss with ⟨rfl, rfl⟩
    simp only [Option.some.injEq] at h; subst h
    exact registerNode_86_runsA hPA np t ((List.foldr (pairC A)) w0 stk) a0 d h0 pl
  · rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases hss : s1 = zeroA A ∧ s2 = zeroA A
    · have h0_eq : some (AxState.mk np t stk w0 (zeroA A) d h0 a0 a0 pl) = some s' :=
        Eq.trans (ite_eq_left hss).symm h
      rcases Option.some.inj h0_eq with rfl
      rcases hss with ⟨rfl, rfl⟩
      simpa only [AxSymA.toRegs, pa_zero_add hPA] using
        registerNode_141_runsA hPA np t ((List.foldr (pairC A)) w0 stk) d h0 pl a0 (zeroA A) (zeroA A)
    · exact absurd (Eq.trans (ite_eq_right hss).symm h) (by simp)
  · cases h

private theorem parseAxAtoms_soundA (t : Turing.RegisterMachine.ProgramTree registerCount) :
    ∀ (xs : List AxAtom) (s s' : AxSymA A) (ex : ProgramTree.Exit),
      parseAxAtoms t = some xs →
      axSymExecA xs s = some (ex, s') →
      SubExecA A t (AxSymA.toRegs s) ex (AxSymA.toRegs s') := by
  intro xs s s' ex parsed ran
  exact @parse_sound A (Classical.decEq A) (modelAxOps A) _ atomTree
    (fun t x e y => SubExecA A t (AxSymA.toRegs x) e (AxSymA.toRegs y))
    (fun {atom x y} live step => by
      cases atom <;> first | contradiction | exact axSymStepNormA_runs hPA _ x y step)
    (fun {initial next exit} gate => by
      rcases initial with ⟨np, t0, stk, w0, sa, d, h0, s1, s2, pl⟩
      simp only [execute] at gate
      by_cases hok : sa = zeroA A ∧ s1 = s2
      · rw [ite_eq_left hok] at gate
        rcases hok with ⟨rfl, hs⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at gate
        rcases gate with ⟨rfl, rfl⟩
        subst hs
        simpa only [atomTree, AxSymA.toRegs] using
          registerNode_148_runsA hPA np t0 ((List.foldr (pairC A)) w0 stk) d h0 s1 pl
      · rw [ite_eq_right hok] at gate; cases gate)
    (subExecA_nodeSeqNorm hPA) (subExecA_nodeSeqBrk hPA (by decide : 0 < 1)) t xs s s' ex parsed ran

private theorem pa_cIA_add_one (x y : A) : addA A (cISwA A x y) (ofNatA A 1) = cQSwA A y x := by
  simp only [cISwA, cQSwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_cQA_add_one (y x : A) : addA A (cQSwA A y x) (ofNatA A 1) = cMSwA A x y := by
  simp only [cQSwA, cMSwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_cMA_add_one (x y : A) : addA A (cMSwA A x y) (ofNatA A 1) = cESwA A x y := by
  simp only [cMSwA, cESwA, pa_add_assoc hPA, pa_ofNat_add hPA]

private theorem pa_zero_add_two_cFA : addA A (addA A (zeroA A) (ofNatA A 1)) (ofNatA A 1) = cFA A :=
  by
  rw [pa_zero_add hPA, pa_ofNat_add hPA]; rfl

private theorem axTk1_exec (np t w a d h pl : A) (stk0 : List A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    axSymExecA axTk1 ⟨np, t, stk0, w, a, d, h, zeroA A, zeroA A, pl⟩ =
      some (.norm, ⟨np, cAxA7SwA A a d2 h2 d, cQSwA A d h :: t :: stk0, w, a, d2, h2,
        zeroA A, zeroA A, p2.2⟩) := by
  exact @Blocks.run1 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np t w a d h pl stk0

private theorem axTk2_exec (np t w a d2 h2 p22 : A) (stk1 : List A) :
    axSymExecA axTk2 ⟨np, t, stk1, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cAxA2SwA A d2 h2, t :: stk1, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [cAxA2SwA, modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run2 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A) (cESwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA) (pa_cMA_add_one hPA)
    np t w a d2 h2 p22 stk1

private theorem axTk3_exec (np t w a d2 h2 p22 : A) (stk2 : List A) :
    axSymExecA axTk3 ⟨np, t, stk2, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cAxA5'SwA A a d2 h2, t :: stk2, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  exact @Blocks.run3 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np t w a d2 h2 p22 stk2

private theorem axTk4a_exec (np t w a d2 h2 p22 : A) (stk3 : List A) :
    axSymExecA axTk4a ⟨np, t, stk3, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A h2 (cISwA A (cISwA A (cQSwA A h2 a) (cFA A)) d2), t :: stk3,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run4a A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np t w a d2 h2 p22 stk3

private theorem axTk4b_exec (np a16l w a d2 h2 p22 : A) (stk4 : List A) :
    axSymExecA axTk4b ⟨np, a16l, stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cISwA A a16l (cISwA A (cISwA A (cQSwA A h2 d2) (cFA A)) a), stk4,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run4b A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np a16l w a d2 h2 p22 stk4

private theorem axTk5_exec (np t w a d2 h2 p22 : A) (stk4 : List A) :
    axSymExecA axTk5 ⟨np, t, stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cVMQSwA A a d2 h2, t :: stk4, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  exact @Blocks.run5 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np t w a d2 h2 p22 stk4

private theorem axTk6a_exec (np t w a d2 h2 p22 : A) (stk5 : List A) :
    axSymExecA axTk6a ⟨np, t, stk5, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A a (cISwA A (cMSwA A a h2) (cMSwA A a d2)), t :: stk5,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  exact @Blocks.run6a A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np t w a d2 h2 p22 stk5

private theorem axTk6b_exec (np a3q w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk6b ⟨np, a3q, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm,
        ⟨np, cISwA A a3q (cISwA A (cQSwA A a (cISwA A (cMSwA A h2 a) (cMSwA A d2 a))) (cFA A)),
        stk6,
        w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run6b A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np a3q w a d2 h2 p22 stk6

private theorem axTk6c_exec (np a34p w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk6c ⟨np, a34p, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cISwA A a34p (cESwA A d2 h2), stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩) :=
        by
  exact @Blocks.run6c A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A) (cESwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA) (pa_cMA_add_one hPA)
    np a34p w a d2 h2 p22 stk6

private theorem axTk7_exec (np t w a d2 h2 p22 : A) (stk6 : List A) :
    axSymExecA axTk7 ⟨np, t, stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cHBSwA A a h2, t :: stk6, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [cHBSwA, modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run7 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np t w a d2 h2 p22 stk6

private theorem axTk8_exec (np t w a d2 h2 p22 : A) (stk7 : List A) :
    axSymExecA axTk8 ⟨np, t, stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cSubQSwA A a d2 h2, a :: t :: stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩) :=
        by
  exact @Blocks.run8 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np t w a d2 h2 p22 stk7

private theorem axTk10_exec (np hb subq w a d2 h2 p22 : A) (stk7 : List A) :
    axSymExecA axTk10 ⟨np, hb, subq :: a :: stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np, cQSwA A d2 (cISwA A a (cISwA A (cQSwA A d2 (cISwA A subq hb)) (cFA A))),
        stk7, w, a, d2, h2, zeroA A, zeroA A, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run10 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A)
    (pa_cIA_add_one hPA)
    np hb w a d2 h2 p22 subq a stk7

private theorem axTk11_exec (np hs hb a34q vmq w a d2 h2 p22 : A) (stk5 : List A) :
    axSymExecA axTk11 ⟨np, hs, hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p22⟩ =
      some (.norm, ⟨np,
        cISwA A (cISwA A vmq (cISwA A a34q (cQSwA A a (cISwA A hb (cISwA A (cQSwA A h2 (cISwA A hs
          (cMSwA A a h2))) (cFA A)))))) (cFA A),
        stk5, w, zeroA A, d2, h2, a, a, p22⟩) := by
  simpa only [modelAxOps, pa_zero_add_two_cFA hPA] using
    @Blocks.run11 A (Classical.decEq A) (modelAxOps A)
    (cQSwA A) (cMSwA A)
    (pa_cIA_add_one hPA) (pa_cQA_add_one hPA)
    np hs w a d2 h2 p22 hb a34q vmq stk5

open Classical in
private theorem axSymExecA_brk_of_ax (np t w a d h pl : A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    let stk5 := [cAxA16SwA A a d2 h2, cAxA5'SwA A a d2 h2, cAxA2SwA A d2 h2,
      cAxA7SwA A a d2 h2 d, cQSwA A d h, t]
    let t' := if a = h2 then zeroA A else cAxGSwA A a d2 h2
    axSymExecA axTokensGate ⟨np, t, [], w, a, d, h, zeroA A, zeroA A, pl⟩ =
      some (if a = d2 then .norm else .brk 1, ⟨np, t', stk5, w, zeroA A, zeroA A, zeroA A, zeroA A,
        zeroA A, p2.2⟩) := by
  dsimp only
  set p1 := unpairC A pl
  set p2 := unpairC A p1.2
  set d2 := addA A d p2.1
  set h2 := addA A h p1.1
  let stk1 : List A := [cQSwA A d h, t]
  let stk2 : List A := cAxA7SwA A a d2 h2 d :: stk1
  let stk3 : List A := cAxA2SwA A d2 h2 :: stk2
  let stk4 : List A := cAxA5'SwA A a d2 h2 :: stk3
  let stk5 : List A := cAxA16SwA A a d2 h2 :: stk4
  let a16l := cQSwA A h2 (cISwA A (cISwA A (cQSwA A h2 a) (cFA A)) d2)
  let vmq  := cVMQSwA A a d2 h2
  let a3q  := cQSwA A a (cISwA A (cMSwA A a h2) (cMSwA A a d2))
  let a34p := cISwA A a3q (cISwA A (cQSwA A a (cISwA A (cMSwA A h2 a) (cMSwA A d2 a))) (cFA A))
  let a34q := cA34QSwA A a d2 h2
  let hb   := cHBSwA A a h2
  let subq := cSubQSwA A a d2 h2
  let hs   := cHSSwA A a d2 h2
  let s0  : AxSymA A := ⟨np, t, [], w, a, d, h, zeroA A, zeroA A, pl⟩
  let s1  : AxSymA A := ⟨np, cAxA7SwA A a d2 h2 d, stk1, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s2  : AxSymA A := ⟨np, cAxA2SwA A d2 h2, stk2, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s3  : AxSymA A := ⟨np, cAxA5'SwA A a d2 h2, stk3, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s4a : AxSymA A := ⟨np, a16l, stk4, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s4b : AxSymA A := ⟨np, cAxA16SwA A a d2 h2, stk4, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s5  : AxSymA A := ⟨np, vmq, stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s6a : AxSymA A := ⟨np, a3q, vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s6b : AxSymA A := ⟨np, a34p, vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s6c : AxSymA A := ⟨np, a34q, vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s7  : AxSymA A := ⟨np, hb, a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s8  : AxSymA A := ⟨np, subq, a :: hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A,
    p2.2⟩
  let s9  : AxSymA A := ⟨np, hb, subq :: a :: hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A,
    zeroA A, p2.2⟩
  let s10 : AxSymA A := ⟨np, hs, hb :: a34q :: vmq :: stk5, w, a, d2, h2, zeroA A, zeroA A, p2.2⟩
  let s11 : AxSymA A := ⟨np, cAxGSwA A a d2 h2, stk5, w, zeroA A, d2, h2, a, a, p2.2⟩
  have h1  : axSymExecA axTk1  s0  = some (.norm, s1)  := axTk1_exec hPA np t w a d h pl []
  have h2_ : axSymExecA axTk2  s1  = some (.norm, s2)  :=
    axTk2_exec hPA np (cAxA7SwA A a d2 h2 d) w a d2 h2 p2.2 stk1
  have h3  : axSymExecA axTk3  s2  = some (.norm, s3)  :=
    axTk3_exec hPA np (cAxA2SwA A d2 h2) w a d2 h2 p2.2 stk2
  have h4a : axSymExecA axTk4a s3  = some (.norm, s4a) :=
    axTk4a_exec hPA np (cAxA5'SwA A a d2 h2) w a d2 h2 p2.2 stk3
  have h4b : axSymExecA axTk4b s4a = some (.norm, s4b) :=
    axTk4b_exec hPA np a16l w a d2 h2 p2.2 stk4
  have h5  : axSymExecA axTk5  s4b = some (.norm, s5)  :=
    axTk5_exec hPA np (cAxA16SwA A a d2 h2) w a d2 h2 p2.2 stk4
  have h6a : axSymExecA axTk6a s5  = some (.norm, s6a) := axTk6a_exec hPA np vmq w a d2 h2 p2.2 stk5
  have h6b : axSymExecA axTk6b s6a = some (.norm, s6b) :=
    axTk6b_exec hPA np a3q w a d2 h2 p2.2 (vmq :: stk5)
  have h6c : axSymExecA axTk6c s6b = some (.norm, s6c) :=
    axTk6c_exec hPA np a34p w a d2 h2 p2.2 (vmq :: stk5)
  have h7  : axSymExecA axTk7  s6c = some (.norm, s7)  :=
    axTk7_exec hPA np a34q w a d2 h2 p2.2 (vmq :: stk5)
  have h8  : axSymExecA axTk8  s7  = some (.norm, s8)  :=
    axTk8_exec hPA np hb w a d2 h2 p2.2 (a34q :: vmq :: stk5)
  have h9  : axSymExecA axTk9  s8  = some (.norm, s9)  :=
    axTk7_exec hPA np subq w a d2 h2 p2.2 (a :: hb :: a34q :: vmq :: stk5)
  have h10 : axSymExecA axTk10 s9  = some (.norm, s10) :=
    axTk10_exec hPA np hb subq w a d2 h2 p2.2 (hb :: a34q :: vmq :: stk5)
  have h11 : axSymExecA axTk11 s10 = some (.norm, s11) :=
    axTk11_exec hPA np hs hb a34q vmq w a d2 h2 p2.2 stk5
  have h10_11 := axSymExecA_append_norm axTk10 axTk11 (by decide) s9 s10 (.norm,
    s11) h10 h11
  have h9_11  := axSymExecA_append_norm axTk9 _ (by decide) s8 s9 _ h9 h10_11
  have h8_11  := axSymExecA_append_norm axTk8 _ (by decide) s7 s8 _ h8 h9_11
  have h7_11  := axSymExecA_append_norm axTk7 _ (by decide) s6c s7 _ h7 h8_11
  have h6c_11 := axSymExecA_append_norm axTk6c _ (by decide) s6b s6c _ h6c h7_11
  have h6b_11 := axSymExecA_append_norm axTk6b _ (by decide) s6a s6b _ h6b h6c_11
  have h6a_11 := axSymExecA_append_norm axTk6a _ (by decide) s5 s6a _ h6a h6b_11
  have h5_11  := axSymExecA_append_norm axTk5 _ (by decide) s4b s5 _ h5 h6a_11
  have h4b_11 := axSymExecA_append_norm axTk4b _ (by decide) s4a s4b _ h4b h5_11
  have h4a_11 := axSymExecA_append_norm axTk4a _ (by decide) s3 s4a _ h4a h4b_11
  have h3_11  := axSymExecA_append_norm axTk3 _ (by decide) s2 s3 _ h3 h4a_11
  have h2_11  := axSymExecA_append_norm axTk2 _ (by decide) s1 s2 _ h2_ h3_11
  have hbody  := axSymExecA_append_norm axTk1 _ (by decide) s0 s1 _ h1 h2_11
  change axSymExecA axTokensBody s0 = some (.norm, s11) at hbody
  rw [axTokensGate, axSymExecA_append_gate axTokensBody (by decide) _ _ hbody]
  simp only [execute, s11, stk5, stk4, stk3, stk2, stk1, eq_self, and_self, ite_true]

open Classical in
theorem registerNode_164_runsA (np t w a d h pl : A) :
    let p1 := unpairC A pl
    let p2 := unpairC A p1.2
    let d2 := addA A d p2.1
    let h2 := addA A h p1.1
    let mem' := (stepCommand (arithmeticOperations A) ⟨[]⟩ (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨zeroA A, zeroA A, zeroA A,
      zeroA A⟩
    SubExecA A registerNode_164 (ZF171.VM.registers np t w a d h (zeroA A) (zeroA A) pl)
      (if a = d2 then .norm else .brk 1)
      (ZF171.VM.registers np (if a = h2 then zeroA A else cAxGSwA A a d2 h2) mem'.w (zeroA A)
        (zeroA A) (zeroA A) (zeroA A) (zeroA A) p2.2) := by
  have hex := axSymExecA_brk_of_ax hPA np t w a d h pl
  have hd := parseAxAtoms_soundA hPA registerNode_164 axTokensGate _ _ _
    parseAxAtoms_registerNode_164 hex
  simpa [AxSymA.toRegs, List.foldr_cons, List.foldr_nil, stepCommand, arithmeticOperations, axOutput] using hd

theorem registerNode_168_runsA (np t w d h pl : A) :
    let p := unpairC A pl
    let mem' := (stepCommand (arithmeticOperations A) ⟨[]⟩ (.mp p.1) ⟨t, w, d, h⟩).getD ⟨zeroA A, zeroA A, zeroA A, zeroA A⟩
    SubExecA A registerNode_168 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np mem'.t mem'.w (zeroA A) mem'.d mem'.h (zeroA A) (zeroA A) p.2) := by
  set x := fstC A pl
  set pl' := sndC A pl
  have h93 := registerNode_86_runsA hPA np t w (zeroA A) d h pl
  have h53 := registerNode_54_runsA hPA np w (zeroA A) (addA A d x) h (zeroA A) pl'
    (cISwA A t (addA A d x)) (zeroA A)
  rw [pa_zero_add hPA] at h53
  have h11 := registerNode_11_runsA hPA np (zeroA A) w (zeroA A) (addA A d x) h
    (cISwA A t (addA A d x)) (zeroA A) pl'
  by_cases heq : h = cISwA A t (addA A d x)
  · have h11' := h11.1 heq
    have h176 : SubExecA A registerNode_166
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) h (cISwA A t (addA A d x))
          (zeroA A) pl') .norm
        (ZF171.VM.registers np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h11' (registerNode_69_runsA hPA np (zeroA A) w (zeroA A) (addA A d x)
        (zeroA A) pl')
    have h177 : SubExecA A registerNode_167
        (ZF171.VM.registers np (cISwA A t (addA A d x)) w (zeroA A) (addA A d x) h (zeroA A)
          (zeroA A) pl') .norm
        (ZF171.VM.registers np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h53 h176
    have h178 : SubExecA A registerNode_168 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
        (ZF171.VM.registers np (addA A d x) (pairC A (zeroA A) w) (zeroA A) (addA A d x)
          (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h93 h177
    dsimp only [x, pl', fstC, sndC] at heq
    dsimp only [stepCommand, arithmeticOperations, fstC, sndC]
    rw [ite_eq_left heq]
    exact h178
  · have h11' := h11.2 heq
    have h176 : SubExecA A registerNode_166
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) h (cISwA A t (addA A d x))
          (zeroA A) pl') .norm
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeLeftBrk1 h11'
    have h177 : SubExecA A registerNode_167
        (ZF171.VM.registers np (cISwA A t (addA A d x)) w (zeroA A) (addA A d x) h (zeroA A)
          (zeroA A) pl') .norm
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h53 h176
    have h178 : SubExecA A registerNode_168 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
        (ZF171.VM.registers np (zeroA A) w (zeroA A) (addA A d x) (zeroA A) (zeroA A) (zeroA A) pl') :=
      subExecA_nodeSeqNorm hPA h93 h177
    dsimp only [x, pl', fstC, sndC] at heq
    dsimp only [stepCommand, arithmeticOperations, fstC, sndC]
    rw [ite_eq_right heq]
    exact h178

theorem registerNode_173_runsA (np t w d h pl : A) :
    SubExecA A registerNode_173 (ZF171.VM.registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (ZF171.VM.registers np h w (zeroA A) d (addA A t h) (zeroA A) (zeroA A) pl) := by
  have h53 := registerNode_54_runsA hPA np w (zeroA A) d h (zeroA A) pl t (zeroA A)
  have h69 := registerNode_62_runsA hPA np (zeroA A) w (zeroA A) d h t pl
  rw [pa_zero_add hPA] at h53 h69
  exact subExecA_nodeSeqNorm hPA h53 h69

end AxSymArith

end ZF171.Internal
