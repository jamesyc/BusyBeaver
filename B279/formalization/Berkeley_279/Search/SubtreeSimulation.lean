/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Berkeley_279.Search.Arithmetic
public import Berkeley_279.Search.AxiomTokens
public import Turing.Calculus.CGB2.AxiomProgram.Nat
public import Turing.Calculus.CGB2.Enumerator

/-! Constructive AX and command simulation. Primitive tree execution and
arithmetic macros are imported through separate proof interfaces. -/

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Berkeley_279.Search
open TreeData Turing
open Turing.RegisterMachine (ProgramTree DAGPrim)
open Turing.Calculus.CGB2

/-! ## Physical realization of the symbolic AX interpreter -/

open Berkeley_279.Search Berkeley_279.Search.AxiomTokens Turing.Calculus.CGB2.AxiomProgram

def AxSymNat.toRegs (s : AxSymNat) : Fin registerCount → ℕ :=
  mkRegsNat s.np s.t (foldStkNat s.w0 s.stk) s.a s.d s.h s.s1 s.s2 s.pl

theorem axSymStepNormNat_runs (a : AxAtom) (s s' : AxSymNat)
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
  case inc1 =>
    simp only [stepNormal, Option.some.injEq] at h
    subst s'
    dsimp only [AxSymNat.toRegs]
    exact subExecNat_inc_eq (RegisterLayout.write_1 _ _ _ _ _ _ _ _ _ _)
  case gate => cases h
  case aToT =>
    rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    by_cases scratch : s1 = 0 ∧ s2 = 0
    · rcases scratch with ⟨rfl, rfl⟩
      have step : some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : AxSymNat) = some s' := h
      injection step with eq
      subst s'
      simpa only [AxSymNat.toRegs, Nat.zero_add] using
        registerNode_141_runs np t (foldStkNat w0 stk) d h0 pl a0 0 0
    · have step : (if s1 = 0 ∧ s2 = 0 then
          some (⟨np, t, stk, w0, 0, d, h0, a0, a0, pl⟩ : AxSymNat) else none) = some s' := h
      rw [ite_eq_right scratch] at step
      cases step
  all_goals
    rcases s with ⟨np, t, stk, w0, a0, d, h0, s1, s2, pl⟩
    simp only [stepNormal] at h
    split_ifs at h with scratch
    rcases scratch with ⟨rfl, rfl⟩
    first
    | (simp only [Option.some.injEq] at h; subst s'
       first
       | exact registerNode_59_runs np t (foldStkNat w0 stk) a0 d h0 pl
       | exact registerNode_63_runs np t (foldStkNat w0 stk) a0 d h0 pl
       | exact registerNode_69_runs np t (foldStkNat w0 stk) a0 d h0 pl
       | exact registerNode_83_runs np t (foldStkNat w0 stk) a0 d h0 pl
       | exact registerNode_79_runs np t (foldStkNat w0 stk) a0 d h0 pl
       | exact registerNode_86_runs np t (foldStkNat w0 stk) a0 d h0 pl)
    | (cases stk with
       | nil => cases h
       | cons top rest =>
         simp only [Option.some.injEq] at h
         subst s'
         simpa only [AxSymNat.toRegs, foldStkNat, stackCode, cFst_cPair, cSnd_cPair] using
           registerNode_75_runs np t (cPair top (foldStkNat w0 rest)) a0 d h0 pl)

theorem parseAxAtoms_soundNat (t : ProgramTree registerCount) :
    ∀ (xs : List AxAtom) (s s' : AxSymNat) (ex : ProgramTree.Exit),
      parseAxAtoms t = some xs → axSymExecNat xs s = some (ex, s') →
      SubExecNat t (AxSymNat.toRegs s) ex (AxSymNat.toRegs s') := by
  intro xs s s' ex parsed ran
  exact parse_sound natAxOps atomTree (fun t x e y => SubExecNat t (AxSymNat.toRegs x) e (AxSymNat.toRegs y))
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

theorem registerNode_164_runs (np t w a d h pl : ℕ) :
    let p1 := cUnpair pl
    let p2 := cUnpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let mem' := (cStepCmd (.ax a p2.1 p1.1) ⟨t, w, d, h⟩).getD ⟨0, 0, 0, 0⟩
    SubExecNat registerNode_164 (mkRegsNat np t w a d h 0 0 pl)
      (if a = d2 then .norm else .brk 1)
      (mkRegsNat np (if a = h2 then 0 else cAxG a d2 h2) mem'.w 0 0 0 0 0 p2.2) := by
  have hd := parseAxAtoms_soundNat registerNode_164 axTokensGate _ _ _
    parseAxAtoms_registerNode_164 (execute_ax_word np t w a d h pl)
  exact hd

theorem cStepCmd_mp_pos {x : ℕ} {m : CMem} (he : m.h = cI m.t (m.d + x)) :
    cStepCmd (.mp x) m = some ⟨m.d + x, cPair 0 m.w, m.d + x, 0⟩ := ite_eq_left he

theorem cStepCmd_mp_neg {x : ℕ} {m : CMem} (he : ¬ m.h = cI m.t (m.d + x)) :
    cStepCmd (.mp x) m = some ⟨0, m.w, m.d + x, 0⟩ := ite_eq_right he

theorem registerNode_168_runs (np t w d h pl : ℕ) :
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

theorem registerNode_173_runs (np t w d h pl : ℕ) :
    SubExecNat registerNode_173 (mkRegsNat np t w 0 d h 0 0 pl) .norm
      (mkRegsNat np h w 0 d (t + h) 0 0 pl) := by
  have h53 := registerNode_54_runs np w 0 d h 0 pl t 0
  have h69 := registerNode_62_runs np 0 w 0 d h t pl
  rw [Nat.zero_add] at h53 h69
  exact subExecNat_nodeSeqNorm h53 h69


end Berkeley_279.Search
