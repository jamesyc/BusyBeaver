/- Adapted from the Apache-2.0 ZF171 register-enumerator simulation.
The AX branch now executes the exact Berkeley literal prefix before the inherited AX subtree.
-/
module
public import Berkeley_279.Search.EmitterSimulation
@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

namespace Berkeley_279.Search
open Turing Turing.RegisterMachine
open Turing.Calculus.CGB2
open TreeData

abbrev modifiedStepCmd := Turing.Calculus.CGB2.BeforeAX.stepCmd Source.extraAxioms
abbrev modifiedEnumStep := Turing.Calculus.CGB2.BeforeAX.enumStep Source.extraAxioms
abbrev modifiedAX := ProgramTree.normalizeNop Native.Decoder.node271

theorem modifiedAX_runs (np t w a d h pl : Nat) :
    let p1 := cUnpair pl
    let p2 := cUnpair p1.2
    let d2 := d + p2.1
    let h2 := h + p1.1
    let mem' := (modifiedStepCmd (.ax a p2.1 p1.1) ⟨t,w,d,h⟩).getD ⟨0,0,0,0⟩
    SubExecNat modifiedAX (mkRegsNat np t w a d h 0 0 pl)
      (if a = d2 then .norm else .brk 1)
      (mkRegsNat np (if a = h2 then 0 else cAxG a d2 h2) mem'.w 0 0 0 0 0 p2.2) := by
  intro p1 p2 d2 h2 mem'
  have first := Emitter.prefix_runs np t w a d h pl
  have second := registerNode_164_runs np Source.axiom4.code
    (cPair Source.axiom3.code (cPair Source.axiom2.code (cPair Source.axiom1.code (cPair t w))))
    a d h pl
  change SubExecNat (.node 7212 Emitter.tree registerNode_164) _ _ _
  by_cases matchD : a = d2
  · rw [ite_eq_left matchD]
    have second' := second
    dsimp only at second'
    rw [ite_eq_left matchD] at second'
    exact subExecNat_nodeSeqNorm first second'
  · rw [ite_eq_right matchD]
    have second' := second
    dsimp only at second'
    rw [ite_eq_right matchD] at second'
    exact subExecNat_nodeSeqBrk (by decide) first second'

/-! ## 5. Single-Step Simulation (`modifiedEnumStep` ↔ `registerDAG.programWithFallback id (fun _ => .halt)`) & Main Theorem -/

def storeToRegs (st : CStore) : Fin registerCount → ℕ :=
  mkRegsNat st.np st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0 st.pl

theorem cDecodeStep_shift {code : ℕ} (h : cFst code = 0) :
    cDecodeStep code = (.shift, cSnd code) := by
  change (if cFst code = 0 then (CCmd.shift,
    cSnd code) else if cFst code = 1 then (CCmd.mp (cFst (cSnd code)),
    cSnd (cSnd code)) else (CCmd.ax (cFst code - 2) (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
    cSnd (cSnd (cSnd code)))) = _
  rw [ite_eq_left h]

theorem cDecodeStep_mp {code : ℕ} (h : cFst code = 1) :
    cDecodeStep code = (.mp (cFst (cSnd code)), cSnd (cSnd code)) := by
  have h0 : ¬ cFst code = 0 := by omega
  change (if cFst code = 0 then (CCmd.shift,
    cSnd code) else if cFst code = 1 then (CCmd.mp (cFst (cSnd code)),
    cSnd (cSnd code)) else (CCmd.ax (cFst code - 2) (cFst (cSnd (cSnd code))) (cFst (cSnd code)),
    cSnd (cSnd (cSnd code)))) = _
  rw [ite_eq_right h0, ite_eq_left h]

theorem cDecodeStep_ax {code a : ℕ} (h : cFst code = a + 1 + 1) :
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

theorem modifiedEnumStep_of_dec_nonAx (st : CStore) (cmd : CCmd) (rest : ℕ)
    (hdec : cDecodeStep (if st.pl = 0 then cPair 0 st.np else st.pl - 1) = (cmd, rest))
    (hnax : ∀ a x y, cmd ≠ .ax a x y) :
    modifiedEnumStep st = Option.map (fun mem' =>
      (⟨if st.pl = 0 then st.np + 1 else st.np, rest, mem'⟩ : CStore)) (cStepCmd cmd st.mem) := by
  unfold modifiedEnumStep Turing.Calculus.CGB2.BeforeAX.enumStep Turing.Calculus.CGB2.BeforeAX.stepPl
  dsimp only
  rw [hdec]
  cases cmd with
  | ax a x y => exact absurd rfl (hnax a x y)
  | shift => dsimp only [Turing.Calculus.CGB2.BeforeAX.stepCmd]; cases cStepCmd .shift st.mem <;> rfl
  | mp x => dsimp only [Turing.Calculus.CGB2.BeforeAX.stepCmd]; cases cStepCmd (.mp x) st.mem <;> rfl

theorem modifiedEnumStep_of_dec_ax (st : CStore) (a x y rest : ℕ)
    (hdec : cDecodeStep (if st.pl = 0 then cPair 0 st.np else st.pl - 1) = (.ax a x y, rest)) :
    let mem' := (modifiedStepCmd (.ax a x y) st.mem).getD ⟨0, 0, 0, 0⟩
    modifiedEnumStep st = some (if a = st.mem.d + x then
        ⟨if st.pl = 0 then st.np + 1 else st.np, cSnd rest, ⟨0, mem'.w, cFst rest, 0⟩⟩
      else
        ⟨if st.pl = 0 then st.np + 1 else st.np, rest, mem'⟩) := by
  unfold modifiedEnumStep Turing.Calculus.CGB2.BeforeAX.enumStep Turing.Calculus.CGB2.BeforeAX.stepPl
  dsimp only
  rw [hdec]
  dsimp only [modifiedStepCmd, Turing.Calculus.CGB2.BeforeAX.stepCmd, Turing.Calculus.CGB2.BeforeAX.prepend, cStepCmd]
  by_cases had : a = st.mem.d + x <;> simp [had]

theorem cStepCmd_mp_ne_none (x : ℕ) (m : CMem) : cStepCmd (.mp x) m ≠ none := by
  intro hc
  by_cases he : m.h = cI m.t (m.d + x)
  · rw [cStepCmd_mp_pos he] at hc; cases hc
  · rw [cStepCmd_mp_neg he] at hc; cases hc

theorem cStepCmd_mp_eq (x : ℕ) (m dflt : CMem) :
    cStepCmd (.mp x) m = some ((cStepCmd (.mp x) m).getD dflt) := by
  cases hc : cStepCmd (.mp x) m with
  | none => exact absurd hc (cStepCmd_mp_ne_none x m)
  | some m' => rfl

theorem modifiedEnumStep_sim_recordProgNat (st : CStore) :
    match modifiedEnumStep st with
    | none => RegisterMachine.Halts (registerDAG.programWithFallback id (fun _ => .halt)) ⟨⟨21, by decide⟩, storeToRegs st⟩
    | some st' =>
      RMReachesPos ⟨⟨21, by decide⟩, storeToRegs st⟩ ⟨⟨21, by decide⟩, storeToRegs st'⟩ := by
  have hsub_31 : ProgramTree.subtree registerDAG [false] = some registerNode_30 := rfl
  have hloc_31 : registerDAG.locate [false] 0 = some 0 := rfl
  have htgt_31 : ProgramTree.exitTarget registerDAG [false] .norm = some ⟨21, by decide⟩ := by decide +kernel
  have hsub_50 : ProgramTree.subtree registerDAG [true, false, false] = some registerNode_49 := rfl
  have hloc_50 : registerDAG.locate [true, false, false] 0 = some 21 := rfl
  have htgt_50 : ProgramTree.exitTarget registerDAG [true, false, false] .norm = some ⟨38, by decide⟩ := by
    decide +kernel
  have hsub_181 : ProgramTree.subtree registerDAG [true, false, true, false] = some registerNode_172 := rfl
  have hloc_181 : registerDAG.locate [true, false, true, false] 0 = some 38 := rfl
  have htgt_181_norm : ProgramTree.exitTarget registerDAG [true, false, true, false] .norm =
      some ⟨7324, by decide⟩ := by decide +kernel
  have htgt_181_cont : ProgramTree.exitTarget registerDAG [true, false, true, false] (.cont 1) =
      some ⟨21, by decide⟩ := by decide +kernel
  have hsub_182 : ProgramTree.subtree registerDAG [true, false, true, true] = some registerNode_173 := rfl
  have hloc_182 : registerDAG.locate [true, false, true, true] 0 = some 7324 := rfl
  have htgt_182_norm : ProgramTree.exitTarget registerDAG [true, false, true, true] .norm =
      some ⟨7331, by decide⟩ := by decide +kernel
  have hsub_36 : ProgramTree.subtree registerDAG [true, true] = some registerNode_21 := rfl
  have hloc_36 : registerDAG.locate [true, true] 0 = some 7331 := rfl
  have htgt_36_cont : ProgramTree.exitTarget registerDAG [true, true] (.cont 2) =
      some ⟨0, by decide⟩ := by decide +kernel
  set code := if st.pl = 0 then cPair 0 st.np else st.pl - 1
  set np' := if st.pl = 0 then st.np + 1 else st.np
  have hr50 := registerNode_49_runs st.np st.mem.t st.mem.w st.mem.d st.mem.h st.pl
    [true, false, false] ⟨21, by decide⟩ hsub_50 hloc_50 ⟨38, by decide⟩ htgt_50
  cases htag : cFst code with
  | zero =>
    rw [htag] at hr50
    have h181 := subExecNat_nodeLeftBrk1 (r := registerNode_171) (n := 7286)
      (subExecNat_decZero (regs := mkRegsNat np' st.mem.t st.mem.w 0 st.mem.d st.mem.h 0 0
        (cSnd code))
        ⟨3, by decide⟩ rfl)
      [true, false, true, false] ⟨38, by decide⟩ hsub_181 hloc_181 ⟨7324, by decide⟩ htgt_181_norm
    have h182 := registerNode_173_runs np' st.mem.t st.mem.w st.mem.d st.mem.h (cSnd code)
      [true, false, true, true] ⟨7324, by decide⟩ hsub_182 hloc_182 ⟨7331, by decide⟩ htgt_182_norm
    have h36_sub : SubExecNat registerNode_21
        (mkRegsNat np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 0 0 (cSnd code)) (.cont 2)
        (mkRegsNat np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 0 (cSnd code)) := by
      exact subExecNat_incContinue_eq (d := 2) (Turing.Calculus.CGB2.RegisterLayout.write_6 _ _ _ _ _ _ _ _ _ _)
    have h36 := h36_sub [true, true] ⟨7331, by decide⟩ hsub_36 hloc_36 ⟨0, by decide⟩ htgt_36_cont
    have hra3 := rmReachesPos_trans (rmReachesPos_trans (rmReachesPos_trans hr50 h181) h182) h36
    have h31 := registerNode_30_runs np' st.mem.h st.mem.w 0 st.mem.d (st.mem.t + st.mem.h) 1 (cSnd code)
    by_cases hsum : st.mem.t + st.mem.h = 1
    · have hc : modifiedEnumStep st = none :=
        (modifiedEnumStep_of_dec_nonAx st _ _ (cDecodeStep_shift htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (show cStepCmd .shift st.mem = none from ite_eq_left hsum))
      rw [hc]
      exact rmHalts_of_reachesPos hra3 (h31.1 hsum [false] ⟨0, by decide⟩ hsub_31 hloc_31)
    · have hc : modifiedEnumStep st = some ⟨np', cSnd code, ⟨st.mem.h, cSnd st.mem.w, st.mem.d,
        cFst st.mem.w⟩⟩ :=
        (modifiedEnumStep_of_dec_nonAx st _ _ (cDecodeStep_shift htag) (fun _ _ _ h => by cases h)).trans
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
        exact subExecNat_decSucc_eq rfl (Turing.Calculus.CGB2.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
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
      have hmp : modifiedEnumStep st = some ⟨np', cSnd (cSnd code), mem_mp⟩ :=
        (modifiedEnumStep_of_dec_nonAx st _ _ (cDecodeStep_mp htag) (fun _ _ _ h => by cases h)).trans
          (congrArg (Option.map _) (cStepCmd_mp_eq (cFst (cSnd code)) st.mem ⟨0, 0, 0, 0⟩))
      rw [hmp]
      exact rmReachesPos_trans hr50 hr181
    | succ a =>
      rw [htag] at hr50
      have hdec3a : SubExecNat registerNode_50
          (mkRegsNat np' st.mem.t st.mem.w (a + 2) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) := by
        exact subExecNat_decSucc_eq rfl (Turing.Calculus.CGB2.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
      have hdec3b : SubExecNat registerNode_50
          (mkRegsNat np' st.mem.t st.mem.w (a + 1) st.mem.d st.mem.h 0 0 (cSnd code)) .norm
          (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) := by
        exact subExecNat_decSucc_eq rfl (Turing.Calculus.CGB2.RegisterLayout.write_3 _ _ _ _ _ _ _ _ _ _)
      set mem_ax := (modifiedStepCmd (.ax a (cFst (cSnd (cSnd code))) (cFst (cSnd code))) st.mem).getD ⟨0,
        0, 0, 0⟩
      set rest := cSnd (cSnd (cSnd code))
      have h174 := modifiedAX_runs np' st.mem.t st.mem.w a st.mem.d st.mem.h (cSnd code)
      have hax_gen :=
        modifiedEnumStep_of_dec_ax st a (cFst (cSnd (cSnd code))) (cFst (cSnd code)) rest
        (cDecodeStep_ax htag)
      by_cases had : a = st.mem.d + cFst (cSnd (cSnd code))
      · have h174' : SubExecNat modifiedAX
            (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) .norm
            (mkRegsNat np' (if a = st.mem.h + cFst (cSnd code) then 0
              else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code)))
              mem_ax.w 0 0 0 0 0 rest) := by
          have hex : (if a = st.mem.d + cFst (cSnd (cSnd code)) then (ProgramTree.Exit.norm : ProgramTree.Exit)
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
        have hax : modifiedEnumStep st = some ⟨np', cSnd rest, ⟨0, mem_ax.w, cFst rest, 0⟩⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181
      · have ht_eq : (if a = st.mem.h + cFst (cSnd code) then 0
            else cAxG a (st.mem.d + cFst (cSnd (cSnd code))) (st.mem.h + cFst (cSnd code))) =
              mem_ax.t := by
          dsimp only [mem_ax, modifiedStepCmd, Turing.Calculus.CGB2.BeforeAX.stepCmd, Turing.Calculus.CGB2.BeforeAX.prepend, cStepCmd, Option.getD_some]
          by_cases hah : a = st.mem.h + cFst (cSnd code) <;> simp [had, hah]
        have hmd : mem_ax.d = 0 := rfl
        have hmh : mem_ax.h = 0 := rfl
        have h174' : SubExecNat modifiedAX
            (mkRegsNat np' st.mem.t st.mem.w a st.mem.d st.mem.h 0 0 (cSnd code)) (.brk 1)
            (mkRegsNat np' mem_ax.t mem_ax.w 0 mem_ax.d mem_ax.h 0 0 rest) := by
          have hex : (if a = st.mem.d + cFst (cSnd (cSnd code)) then (ProgramTree.Exit.norm : ProgramTree.Exit)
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
        have hax : modifiedEnumStep st = some ⟨np', rest, mem_ax⟩ := by
          simpa [had, np', mem_ax] using hax_gen
        rw [hax]
        exact rmReachesPos_trans hr50 hr181


def enumeratorFrame (st : CStore) : RegisterMachine.State (Fin registerCount) (Fin registerDAG.size) :=
  ⟨⟨21, by decide⟩, storeToRegs st⟩

theorem enumeratorSimulation : Turing.Machine.Simulation.SegmentSimulation
    modifiedEnumStep (RegisterMachine.step (registerDAG.programWithFallback id (fun _ => .halt)))
    (fun st s => s = enumeratorFrame st) where
  halt := by
    rintro st _ rfl stopped
    simpa only [stopped, enumeratorFrame] using modifiedEnumStep_sim_recordProgNat st
  advance := by
    rintro st st' _ rfl edge
    have segment := modifiedEnumStep_sim_recordProgNat st
    rw [edge] at segment
    obtain ⟨k, positive, run⟩ := segment
    exact ⟨k, enumeratorFrame st', positive, run, rfl⟩

theorem logicalHalts_iff_enumerator (st : CStore) :
    RegisterMachine.Halts (registerDAG.programWithFallback id (fun _ => .halt)) (enumeratorFrame st) ↔
      Turing.Machine.Simulation.Terminates modifiedEnumStep st :=
  (enumeratorSimulation.halts_iff (s := st) rfl).trans
    (Turing.Machine.Simulation.Terminates.iff_halts _ _).symm

end Berkeley_279.Search
