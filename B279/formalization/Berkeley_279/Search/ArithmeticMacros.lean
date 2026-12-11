/- Adapted from Cryptids Zf173 CEnumSimArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the vendor licenses.
-/
module
public import Berkeley_279.Search.ArithmeticDecode
public import Turing.ClassicalProof.Arithmetic.CertificateVerification

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open Turing.Calculus.CGB2.RegisterLayout (registers)
open Turing.Calculus.CGB2
open FirstOrder FirstOrder.Language
open Turing.RegisterMachine (ProgramTree DAGPrim)
open Turing.RegisterMachine.ModelReachability
open Turing.RegisterMachine.ModelTree
open Turing.Arithmetic.Model
open Berkeley_279.Search.TreeData

section RecordDAGA
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem dagNd_51_runsA (np t a d h s2 pl : A) :
    ∀ w s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_51 (registers np t w a d h s1 s2 pl) .norm
      (registers np t (zeroA A) a d h (addA A s1 w) s2 pl) := by
  intro w s1
  convert subExecA_transfer hPA ⟨2, by decide⟩ ⟨6, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_2, RegisterLayout.write_6, RegisterLayout.registers]

theorem dagNd_54_runsA (np w a d h s2 pl : A) :
    ∀ t s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_54 (registers np t w a d h s1 s2 pl) .norm
      (registers np (zeroA A) w a d h (addA A s1 t) s2 pl) := by
  intro t s1
  convert subExecA_transfer hPA ⟨1, by decide⟩ ⟨6, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_1, RegisterLayout.write_6, RegisterLayout.registers]

theorem dagNd_56_step_succA (np t w ar d h c s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_56 (registers np t w ar d h (succA A c) s2 pl) (.cont 1)
      (registers np t w ar d h c (succA A s2) pl) :=
  subExecA_nodeLeftCont (root := registerDAG) (by decide)
    (subExecA_nodeLeftCont (root := registerDAG) (by decide) (dagNd_16_succA hPA np t w ar d h c s2 pl))

theorem dagNd_56_zero_zeroA (np w ar d h k pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_56 (registers np (zeroA A) w ar d h (zeroA A) k pl) (.contBrk 1)
      (registers np (zeroA A) w ar d h (zeroA A) k pl) := by
  have h54 := dagNd_54_runsA hPA np w ar d h k pl (zeroA A) (zeroA A)
  rw [(basicLaws_of_model hPA).add_zero] at h54
  have h55 : SubExecA registerDAG (fun _ => .halt) A registerNode_55 (registers np (zeroA A) w ar d h (zeroA A) k pl) .norm
      (registers np (zeroA A) w ar d h (zeroA A) k pl) :=
    subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (dagNd_16_zeroA hPA np (zeroA A) w ar d h k pl) h54
  exact subExecA_nodeSeqContBrkEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h55 (subExecA_decCont1_zero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA ⟨6, by decide⟩ rfl)

theorem dagNd_57_step_diag_reachesA (np w ar d h pl m r_s2 : A)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some registerNode_57)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (_htgt : ProgramTree.exitTarget registerDAG pref .norm = some tgt) :
    ∀ c t_c k_c : A, addA A t_c c = succA A m →
      SubReachesRegsA A k₀ tgt
        (registers np (zeroA A) w ar d h m (succA A (addA A k_c c)) pl)
        (registers np (zeroA A) w ar d h (zeroA A) r_s2 pl) →
      SubReachesRegsA A k₀ tgt
        (registers np t_c w ar d h c k_c pl)
        (registers np (zeroA A) w ar d h (zeroA A) r_s2 pl) := by
  intro c t_c k_c hsum hnext
  have hP : Definable1 A (fun c => ∀ t_c k_c : A, addA A t_c c = succA A m →
      SubReachesRegsA A k₀ tgt
        (registers np (zeroA A) w ar d h m (succA A (addA A k_c c)) pl)
        (registers np (zeroA A) w ar d h (zeroA A) r_s2 pl) →
      SubReachesRegsA A k₀ tgt
        (registers np t_c w ar d h c k_c pl)
        (registers np (zeroA A) w ar d h (zeroA A) r_s2 pl)) := by
    refine pa_definable1_all2' hPA ?_
    let fc : A → A := cFstA A
    let ft : A → A := fun u => cFstA A (cSndA A u)
    let fk : A → A := fun u => cSndA A (cSndA A u)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hft : DefinableFun1 A ft := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfk : DefinableFun1 A fk := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have heq : Definable1 A (fun u => addA A (ft u) (fc u) = succA A m) :=
      Definable1.eq_const_right (pa_definableFun1_add_f hft hfc)
    have hr1 := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const m) (DefinableFun1.succ.comp (pa_definableFun1_add_f hfk hfc))
      (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const r_s2) (DefinableFun1.const pl)
    have hr2 := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) hft (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      hfc hfk (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const r_s2) (DefinableFun1.const pl)
    exact heq.imp (hr1.imp hr2)
  refine (pa_induction hPA hP ?_ ?_) c t_c k_c hsum hnext
  · intro t' k' htc hnx
    rw [(basicLaws_of_model hPA).add_zero] at htc hnx
    have hinc1 : SubExecA registerDAG (fun _ => .halt) A registerNode_52 (registers np t' w ar d h (zeroA A) k' pl) .norm
        (registers np (succA A t') w ar d h (zeroA A) k' pl) := by
      rw [← RegisterLayout.write_1 np t' w ar d h (zeroA A) k' pl (succA A t')]
      exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
    have h54 := dagNd_54_runsA hPA np w ar d h k' pl (succA A t') (zeroA A)
    rw [pa_zero_add hPA] at h54
    have h55 : SubExecA registerDAG (fun _ => .halt) A registerNode_55 (registers np (succA A t') w ar d h (zeroA A) k' pl) .norm
        (registers np (zeroA A) w ar d h (succA A t') k' pl) :=
      subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (dagNd_16_zeroA hPA np (succA A t') w ar d h k' pl) h54
    have hdec6 : SubExecA registerDAG (fun _ => .halt) A registerNode_38 (registers np (zeroA A) w ar d h (succA A t') k' pl) (.cont 1)
        (registers np (zeroA A) w ar d h t' k' pl) := by
      rw [← RegisterLayout.write_6 np (zeroA A) w ar d h (succA A t') k' pl t']
      exact subExecA_decCont1_succ (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA rfl
    have h56s : SubExecA registerDAG (fun _ => .halt) A registerNode_56 (registers np (zeroA A) w ar d h t' k' pl) (.cont 1)
        (registers np (zeroA A) w ar d h m (succA A k') pl) := by
      rw [htc]
      exact dagNd_56_step_succA hPA np (zeroA A) w ar d h m k' pl
    have h56_full :
      SubExecA registerDAG (fun _ => .halt) A registerNode_56 (registers np (succA A t') w ar d h (zeroA A) k' pl) (.cont 1)
        (registers np (zeroA A) w ar d h m (succA A k') pl) :=
      subExecA_nodeSeqContLoop (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h55 hdec6 h56s
    have hloop := subReachesRegsA_nodeLoop hPA hinc1 h56_full hsub hloc
    exact subReachesRegsA_trans hPA hloop hnx
  · intro c' ihc t' k' htc hnx
    have hinc1 : SubExecA registerDAG (fun _ => .halt) A registerNode_52 (registers np t' w ar d h (succA A c') k' pl) .norm
        (registers np (succA A t') w ar d h (succA A c') k' pl) := by
      rw [← RegisterLayout.write_1 np t' w ar d h (succA A c') k' pl (succA A t')]
      exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
    have h56s := dagNd_56_step_succA hPA np (succA A t') w ar d h c' k' pl
    have hloop := subReachesRegsA_nodeLoop hPA hinc1 h56s hsub hloc
    have htc' : addA A (succA A t') c' = succA A m := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact htc
    have hnx' : SubReachesRegsA A k₀ tgt
        (registers np (zeroA A) w ar d h m (succA A (addA A (succA A k') c')) pl)
        (registers np (zeroA A) w ar d h (zeroA A) r_s2 pl) := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hnx
    exact subReachesRegsA_trans hPA hloop (ihc (succA A t')
      (succA A k') htc' hnx')

/-- `PAIR_CORE_5` (`registerNode_57`) inside `A ⊨ PA`: `(t, s1, k) → (0, 0, k + pairC A t s1)`. -/
theorem dagNd_57_runsA (np w ar d h pl : A) :
    ∀ t s1 k : A, SubExecA registerDAG (fun _ => .halt) A registerNode_57 (registers np t w ar d h s1 k pl) .norm
      (registers np (zeroA A) w ar d h (zeroA A) (addA A k (pairC A t s1)) pl) := by
  intro t s1 k pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun S => ∀ t0 s10 k0 : A, addA A t0 s10 = S →
      SubReachesRegsA A k₀ tgt
        (registers np t0 w ar d h s10 k0 pl)
        (registers np (zeroA A) w ar d h (zeroA A) (addA A k0 (pairC A t0 s10)) pl)) := by
    refine pa_definable1_all3' hPA ?_
    let fS : A → A := cFstA A
    let ft : A → A := fun u => cFstA A (cSndA A u)
    let fs1 : A → A := fun u => cFstA A (cSndA A (cSndA A u))
    let fk : A → A := fun u => cSndA A (cSndA A (cSndA A u))
    have hS : DefinableFun1 A fS := pa_definableFun1_cFst hPA
    have hft : DefinableFun1 A ft := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfs1 : DefinableFun1 A fs1 :=
      (pa_definableFun1_cFst hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have hfk : DefinableFun1 A fk :=
      (pa_definableFun1_cSnd hPA).comp ((pa_definableFun1_cSnd hPA).comp
        (pa_definableFun1_cSnd hPA))
    have heq : Definable1 A (fun u => addA A (ft u) (fs1 u) = fS u) :=
      Definable1.eq_funs (pa_definableFun1_add_f hft hfs1) hS
    have hpc : DefinableFun1 A (fun u => pairC A (ft u) (fs1 u)) :=
      pa_definableFun1_cPairA_f' hPA hfs1 hft
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) hft (DefinableFun1.const w) (DefinableFun1.const ar)
      (DefinableFun1.const d) (DefinableFun1.const h) hfs1 hfk (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const (zeroA A)) (DefinableFun1.const w)
      (DefinableFun1.const ar) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (pa_definableFun1_add_f hfk hpc) (DefinableFun1.const pl)
    exact heq.imp hr
  refine (pa_induction hPA hP ?_ ?_) (addA A t s1) t s1 k rfl
  · intro t0 s10 k0 h0
    rcases (pa_add_eq_zero_iff hPA).mp h0 with ⟨rfl, rfl⟩
    have hinc1 : SubExecA registerDAG (fun _ => .halt) A registerNode_52 (registers np (zeroA A) w ar d h (zeroA A) k0 pl) .norm
        (registers np (ofNatA A 1) w ar d h (zeroA A) k0 pl) := by
      rw [← RegisterLayout.write_1 np (zeroA A) w ar d h (zeroA A) k0 pl (ofNatA A 1)]
      exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
    have h54 := dagNd_54_runsA hPA np w ar d h k0 pl (ofNatA A 1) (zeroA A)
    rw [pa_zero_add hPA] at h54
    have h55 : SubExecA registerDAG (fun _ => .halt) A registerNode_55 (registers np (ofNatA A 1) w ar d h (zeroA A) k0 pl) .norm
        (registers np (zeroA A) w ar d h (ofNatA A 1) k0 pl) :=
      subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (dagNd_16_zeroA hPA np (ofNatA A 1) w ar d h k0 pl) h54
    have hdec6 : SubExecA registerDAG (fun _ => .halt) A registerNode_38 (registers np (zeroA A) w ar d h (ofNatA A 1) k0 pl) (.cont 1)
        (registers np (zeroA A) w ar d h (zeroA A) k0 pl) := by
      rw [← RegisterLayout.write_6 np (zeroA A) w ar d h (ofNatA A 1) k0 pl (zeroA A)]
      exact subExecA_decCont1_succ (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA rfl
    have hcp0 : pairC A (zeroA A) (zeroA A) = zeroA A := by
      change cPairA A (zeroA A) (zeroA A) = zeroA A
      simp [cPairA, (basicLaws_of_model hPA).add_zero, pa_tri_zero hPA]
    rw [hcp0, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrk1 (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hinc1
        (subExecA_nodeSeqContLoop (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h55 hdec6 (dagNd_56_zero_zeroA hPA np w ar d h k0 pl)))
      hsub hloc htgt
  · intro m ih t0 s10 k0 hsum
    have ih' := ih (zeroA A) m (succA A (addA A k0 s10)) (pa_zero_add hPA m)
    have hcp_eq : addA A (succA A (addA A k0 s10)) (pairC A (zeroA A) m) =
        addA A k0 (pairC A t0 s10) := by
      change addA A (succA A (addA A k0 s10)) (addA A (triA A (addA A m (zeroA A))) m) =
        addA A k0 (addA A (triA A (addA A s10 t0)) s10)
      rw [(basicLaws_of_model hPA).add_zero, pa_add_comm hPA s10 t0, hsum, pa_tri_succ hPA]
      calc addA A (succA A (addA A k0 s10)) (addA A (triA A m) m)
          = succA A (addA A (addA A k0 s10) (addA A (triA A m) m)) := pa_succ_add hPA _ _
        _ = addA A (addA A k0 s10) (succA A (addA A (triA A m) m)) := ((basicLaws_of_model hPA).add_succ _ _).symm
        _ = addA A (addA A k0 s10) (addA A (triA A m) (succA A m)) := by rw [← (basicLaws_of_model hPA).add_succ]
        _ = addA A k0 (addA A s10 (addA A (triA A m) (succA A m))) := pa_add_assoc hPA _ _ _
        _ = addA A k0 (addA A (addA A (triA A m) (succA A m)) s10) := by
            rw [pa_add_comm hPA s10 _]
    rw [hcp_eq] at ih'
    exact dagNd_57_step_diag_reachesA hPA np w ar d h pl m (addA A k0 (pairC A t0 s10))
      hsub hloc htgt s10 t0 k0 hsum ih'

theorem dagNd_59_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_59 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h51 := dagNd_51_runsA hPA np t a d h (zeroA A) pl w (zeroA A)
  have h57 := dagNd_57_runsA hPA np (zeroA A) a d h pl t w (zeroA A)
  have h25 := dagNd_25_runsA hPA np (zeroA A) a d h (zeroA A) pl (zeroA A) (pairC A t w)
  simp only [pa_zero_add hPA] at h51 h57 h25
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h51 (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h57 h25)

theorem dagNd_61_runsA (np w a d pl : A) :
    ∀ t h s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_61 (registers np t w a d h s1 (zeroA A) pl) .norm
      (registers np (addA A t h) w a d (zeroA A) (addA A s1 h) (zeroA A) pl) := by
  intro t h s1
  convert subExecA_copyTwo hPA ⟨5, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (registers np t w a d h s1 (zeroA A) pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_5, RegisterLayout.write_1, RegisterLayout.write_6, RegisterLayout.registers]

theorem dagNd_62_runsA (np t w a d h s1 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_62 (registers np t w a d h s1 (zeroA A) pl) .norm
      (registers np (addA A t h) w a d (addA A s1 h) (zeroA A) (zeroA A) pl) := by
  have h68 := dagNd_61_runsA hPA np w a d pl t h s1
  have h29 := dagNd_28_runsA hPA np (addA A t h) w a d pl (zeroA A) (addA A s1 h) (zeroA A)
  rw [pa_zero_add hPA] at h29
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h68 h29

theorem dagNd_63_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_63 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np h (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := dagNd_59_runsA hPA np t w a d h pl
  have h69 := dagNd_62_runsA hPA np (zeroA A) (pairC A t w) a d h (zeroA A) pl
  simp only [pa_zero_add hPA] at h69
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h65 h69

-- `registerNode_65 .. registerNode_172`: `d`/`a`/`opI`/`unpH`/`a7Head`/`aToT`/`gate` blocks
theorem dagNd_65_runsA (np w a h pl : A) :
    ∀ t d s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_65 (registers np t w a d h s1 (zeroA A) pl) .norm
      (registers np (addA A t d) w a (zeroA A) h (addA A s1 d) (zeroA A) pl) := by
  intro t d s1
  convert subExecA_copyTwo hPA ⟨4, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (registers np t w a d h s1 (zeroA A) pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_4, RegisterLayout.write_1, RegisterLayout.write_6, RegisterLayout.registers]

theorem dagNd_67_runsA (np t w a h s2 pl : A) :
    ∀ d s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_67 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a (addA A d s1) h (zeroA A) s2 pl) := by
  intro d s1
  convert subExecA_transfer hPA ⟨6, by decide⟩ ⟨4, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_6, RegisterLayout.write_4, RegisterLayout.registers]

theorem dagNd_69_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_69 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np d (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := dagNd_59_runsA hPA np t w a d h pl
  have h72 := dagNd_65_runsA hPA np (pairC A t w) a h pl (zeroA A) d (zeroA A)
  have h74 := dagNd_67_runsA hPA np (addA A (zeroA A) d) (pairC A t w) a h (zeroA A) pl
    (zeroA A) (addA A (zeroA A) d)
  simp only [pa_zero_add hPA] at h72 h74
  have h75 :
    SubExecA registerDAG (fun _ => .halt) A registerNode_68 (registers np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) .norm
      (registers np d (pairC A t w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h72 h74
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h65 h75

theorem dagNd_71_runsA (np w a d h s2 pl : A) (t : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_71 (registers np t w a d h (zeroA A) s2 pl) .norm
      (registers np (addA A t (ofNatA A 4)) w a d h (zeroA A) s2 pl) := by
  have hi1 : SubExecA registerDAG (fun _ => .halt) A registerNode_52 (registers np t w a d h (zeroA A) s2 pl) .norm
      (registers np (succA A t) w a d h (zeroA A) s2 pl) := by
    rw [← RegisterLayout.write_1 np t w a d h (zeroA A) s2 pl (succA A t)]
    exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
  have hi2 : SubExecA registerDAG (fun _ => .halt) A registerNode_52 (registers np (succA A t) w a d h (zeroA A) s2 pl) .norm
      (registers np (succA A (succA A t)) w a d h (zeroA A) s2 pl) := by
    rw [← RegisterLayout.write_1 np (succA A t) w a d h (zeroA A) s2 pl (succA A (succA A t))]
    exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
  have hi3 : SubExecA registerDAG (fun _ => .halt) A registerNode_52 (registers np (succA A (succA A t)) w a d h (zeroA A) s2 pl) .norm
      (registers np (succA A (succA A (succA A t))) w a d h (zeroA A) s2 pl) := by
    rw [← RegisterLayout.write_1 np (succA A (succA A t)) w a d h (zeroA A) s2 pl
      (succA A (succA A (succA A t)))]
    exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
  have hi4 :
    SubExecA registerDAG (fun _ => .halt) A registerNode_52 (registers np (succA A (succA A (succA A t))) w a d h (zeroA A) s2 pl) .norm
      (registers np (addA A t (ofNatA A 4)) w a d h (zeroA A) s2 pl) := by
    have hs4 : succA A (succA A (succA A (succA A t))) = addA A t (ofNatA A 4) := by
      rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, (basicLaws_of_model hPA).add_succ,
        show ofNatA A 3 = succA A (ofNatA A 2) from rfl, (basicLaws_of_model hPA).add_succ,
        show ofNatA A 2 = succA A (ofNatA A 1) from rfl, (basicLaws_of_model hPA).add_succ,
        show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
    rw [← hs4, ← RegisterLayout.write_1 np (succA A (succA A (succA A t))) w a d h (zeroA A) s2 pl
      (succA A (succA A (succA A (succA A t))))]
    exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hi1 hi2)
    (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hi3 hi4)

theorem dagNd_73_runsA (np w a d h pl : A) :
    ∀ m t : A, SubExecA registerDAG (fun _ => .halt) A registerNode_73 (registers np t w a d h (zeroA A) m pl) (.contBrk 1)
      (registers np (addA A t (mulA A (ofNatA A 4) (succA A m))) w a d h (zeroA A) (zeroA A) pl) :=
        by
  intro m t pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun m => ∀ t : A, SubReachesRegsA A k₀ tgt
      (registers np t w a d h (zeroA A) m pl)
      (registers np (addA A t (mulA A (ofNatA A 4) (succA A m))) w a d h (zeroA A) (zeroA A) pl)) :=
        by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (pa_definableFun1_cSnd hPA) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (pa_definableFun1_cFst hPA) (DefinableFun1.const pl)
      (DefinableFun1.const np)
      (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA)
        (pa_definableFun1_mul_f (DefinableFun1.const (ofNatA A 4))
          (DefinableFun1.succ.comp (pa_definableFun1_cFst hPA))))
      (DefinableFun1.const w) (DefinableFun1.const a) (DefinableFun1.const d)
      (DefinableFun1.const h) (DefinableFun1.const (zeroA A)) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) m t
  · intro t'
    have hm1 : mulA A (ofNatA A 4) (succA A (zeroA A)) = ofNatA A 4 := by
      rw [(basicLaws_of_model hPA).mul_succ, (basicLaws_of_model hPA).mul_zero, pa_zero_add hPA]
    rw [hm1]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrkEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (dagNd_71_runsA hPA np w a d h (zeroA A) pl t')
        (subExecA_decCont1_zero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA ⟨7, by decide⟩ rfl))
      hsub hloc htgt
  · intro m' ih t'
    have h71 := dagNd_71_runsA hPA np w a d h (succA A m') pl t'
    have hdec7 :
      SubExecA registerDAG (fun _ => .halt) A registerNode_72 (registers np (addA A t' (ofNatA A 4)) w a d h (zeroA A) (succA A m') pl)
      (.cont 1)
        (registers np (addA A t' (ofNatA A 4)) w a d h (zeroA A) m' pl) := by
      rw [← RegisterLayout.write_7 np (addA A t' (ofNatA A 4)) w a d h (zeroA A) (succA A m') pl m']
      exact subExecA_decCont1_succ (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA rfl
    have hloop := subReachesRegsA_nodeLoop hPA h71 hdec7 hsub hloc
    have ih' := ih (addA A t' (ofNatA A 4))
    have hmul4 : addA A (addA A t' (ofNatA A 4)) (mulA A (ofNatA A 4) (succA A m')) =
        addA A t' (mulA A (ofNatA A 4) (succA A (succA A m'))) := by
      rw [(basicLaws_of_model hPA).mul_succ (ofNatA A 4) (succA A m'), pa_add_assoc hPA,
        pa_add_comm hPA (ofNatA A 4) (mulA A (ofNatA A 4) (succA A m'))]
    rw [hmul4] at ih'
    exact subReachesRegsA_trans hPA hloop ih'

theorem dagNd_75_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_75 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np (cISwA A (fstC A w) t) (sndC A w) a d h (zeroA A) (zeroA A) pl) := by
  have h26 := dagNd_26_runsA hPA np t w a d h pl
  have h57 := dagNd_57_runsA hPA np (sndC A w) a d h pl t (fstC A w) (zeroA A)
  have h73 := dagNd_73_runsA hPA np (sndC A w) a d h pl (pairC A t (fstC A w)) (zeroA A)
  simp only [pa_zero_add hPA] at h57 h73
  have hci : mulA A (ofNatA A 4) (succA A (pairC A t (fstC A w))) = cISwA A (fstC A w) t :=
    (basicLaws_of_model hPA).mul_succ (ofNatA A 4) (pairC A t (fstC A w))
  rw [hci] at h73
  have h74 : SubExecA registerDAG (fun _ => .halt) A registerNode_74 (registers np t (sndC A w) a d h (fstC A w) (zeroA A) pl) .norm
      (registers np (cISwA A (fstC A w) t) (sndC A w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqContBrk1 (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h57 h73
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h26 h74

theorem dagNd_79_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_79 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np t w a d (addA A h (fstC A pl)) (zeroA A) (zeroA A) (sndC A pl)) :=
  subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (dagNd_45_runsA hPA np t w a d h pl)
    (dagNd_28_runsA hPA np t w a d (sndC A pl) h (fstC A pl) (zeroA A))

theorem dagNd_86_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_86 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np (cISwA A t (addA A d (fstC A pl))) w a (addA A d (fstC A pl)) h
        (zeroA A) (zeroA A) (sndC A pl)) := by
  have h45 := dagNd_45_runsA hPA np t w a d h pl
  have h67 := dagNd_67_runsA hPA np t w a h (zeroA A) (sndC A pl) d (fstC A pl)
  have h87 : SubExecA registerDAG (fun _ => .halt) A registerNode_85
      (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np t w a (addA A d (fstC A pl)) h (zeroA A) (zeroA A) (sndC A pl)) :=
    subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h45 h67
  have h69 := dagNd_69_runsA hPA np t w a (addA A d (fstC A pl)) h (sndC A pl)
  have h76 := dagNd_75_runsA hPA np (addA A d (fstC A pl)) (pairC A t w) a
    (addA A d (fstC A pl)) h (sndC A pl)
  rw [pa_fstC_pairC hPA, pa_sndC_pairC hPA] at h76
  have h85 : SubExecA registerDAG (fun _ => .halt) A registerNode_76
      (registers np t w a (addA A d (fstC A pl)) h (zeroA A) (zeroA A) (sndC A pl)) .norm
      (registers np (cISwA A t (addA A d (fstC A pl))) w a (addA A d (fstC A pl)) h
        (zeroA A) (zeroA A) (sndC A pl)) :=
    subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h69 h76
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h87 h85

theorem dagNd_81_runsA (np w d h pl : A) :
    ∀ t a s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_81 (registers np t w a d h s1 (zeroA A) pl) .norm
      (registers np (addA A t a) w (zeroA A) d h (addA A s1 a) (zeroA A) pl) := by
  intro t a s1
  convert subExecA_copyTwo hPA ⟨3, by decide⟩ ⟨1, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (registers np t w a d h s1 (zeroA A) pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_3, RegisterLayout.write_1, RegisterLayout.write_6, RegisterLayout.registers]

theorem dagNd_83_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_83 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np a (pairC A t w) a d h (zeroA A) (zeroA A) pl) := by
  have h65 := dagNd_59_runsA hPA np t w a d h pl
  have h87 := dagNd_81_runsA hPA np (pairC A t w) d h pl (zeroA A) a (zeroA A)
  have h48 := dagNd_47_runsA hPA np (addA A (zeroA A) a) (pairC A t w) d h (zeroA A) pl
    (zeroA A) (addA A (zeroA A) a)
  simp only [pa_zero_add hPA] at h87 h48
  have h88 :
    SubExecA registerDAG (fun _ => .halt) A registerNode_82 (registers np (zeroA A) (pairC A t w) a d h (zeroA A) (zeroA A) pl) .norm
      (registers np a (pairC A t w) a d h (zeroA A) (zeroA A) pl) :=
    subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h87 h48
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h65 h88

theorem dagNd_141_runsA (np t w d h pl : A) :
    ∀ a s1 s2 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_141 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w (zeroA A) d h (addA A s1 a) (addA A s2 a) pl) := by
  intro a s1 s2
  convert subExecA_copyTwo hPA ⟨3, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_3, RegisterLayout.write_7, RegisterLayout.write_6, RegisterLayout.registers]

open Classical in
theorem dagNd_144_runsA (np t w a d h s1 s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_144 (registers np t w a d h s1 s2 pl) .norm
      (registers np (if h = s1 then zeroA A else t) w a d (zeroA A) (zeroA A) s2 pl) := by
  by_cases heq : h = s1
  · rw [ite_eq_left heq]
    have h11 := (dagNd_11_runsA hPA np t w a d h s1 s2 pl).1 heq
    have hclr : SubExecA registerDAG (fun _ => .halt) A registerNode_143 (registers np t w a d (zeroA A) (zeroA A) s2 pl) .norm
        (registers np (zeroA A) w a d (zeroA A) (zeroA A) s2 pl) := by
      rw [← RegisterLayout.write_1 np t w a d (zeroA A) (zeroA A) s2 pl (zeroA A)]
      exact subExecA_clrDec (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨1, by decide⟩ _
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h11 hclr
  · rw [ite_eq_right heq]
    exact subExecA_nodeLeftBrk1 (root := registerDAG) ((dagNd_11_runsA hPA np t w a d h s1 s2 pl).2 heq)

theorem dagNd_146_runsA (np t w a s1 s2 pl : A) :
    ∀ h d : A, SubExecA registerDAG (fun _ => .halt) A registerNode_146 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a (zeroA A) (addA A h d) s1 s2 pl) := by
  intro h d
  convert subExecA_transfer hPA ⟨4, by decide⟩ ⟨5, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_4, RegisterLayout.write_5, RegisterLayout.registers]

open Classical in
theorem dagNd_148_runsA (np t w d h a pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_148 (registers np t w (zeroA A) d h a a pl)
      (if a = d then .norm else .brk 1)
      (registers np (if a = h then zeroA A else t) w (zeroA A) (zeroA A)
        (zeroA A) (zeroA A) (zeroA A) pl) := by
  have h141a := dagNd_144_runsA hPA np t w (zeroA A) d h a a pl
  have h19 := dagNd_19_runsA hPA np (if h = a then zeroA A else t) w (zeroA A) d (zeroA A) pl
    (zeroA A) (zeroA A) a
  have h143 := dagNd_146_runsA hPA np (if h = a then zeroA A else t) w (zeroA A)
    (addA A (zeroA A) a) (zeroA A) pl (zeroA A) d
  simp only [pa_zero_add hPA] at h19 h143
  have h141 : SubExecA registerDAG (fun _ => .halt) A registerNode_145
      (registers np t w (zeroA A) d h a a pl) .norm
      (registers np (if h = a then zeroA A else t) w (zeroA A) d (zeroA A) a (zeroA A) pl) :=
    subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h141a h19
  have hha : (if h = a then zeroA A else t) = (if a = h then zeroA A else t) := by
    by_cases hh : a = h <;> simp [hh, Ne.symm]
  rw [hha] at h141 h143
  have h11 :=
    dagNd_11_runsA hPA np (if a = h then zeroA A else t) w (zeroA A) (zeroA A) d a (zeroA A) pl
  by_cases had : a = d
  · rw [ite_eq_left had]
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h141 (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h143 (h11.1 had.symm))
  · rw [ite_eq_right had]
    exact subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) h141
      (subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) h143 (h11.2 (Ne.symm had)))

end RecordDAGA

end Berkeley_279.Search.ArithmeticTree
