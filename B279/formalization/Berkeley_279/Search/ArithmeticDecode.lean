/- Adapted from Cryptids Zf173 CEnumSimArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the vendor licenses.
-/
module
public import Berkeley_279.Search.ArithmeticCopy

@[expose] public section
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Berkeley_279.Search.ArithmeticTree
open Turing.Calculus.CGB2.RegisterLayout (registers)
open Turing.Calculus.CGB2
open FirstOrder FirstOrder.Language
open Turing.RegisterMachine (ProgramTree DAGPrim)
open Turing.RegisterMachine.ModelTree
open Turing.Arithmetic.Model
open Berkeley_279.Search.TreeData

section RecordDAGA
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pa_definable1_all3' {P : A → A → A → A → Prop}
    (hP : Definable1 A (fun u =>
      P (cFstA A u) (cFstA A (cSndA A u))
        (cFstA A (cSndA A (cSndA A u))) (cSndA A (cSndA A (cSndA A u))))) :
    Definable1 A (fun m => ∀ x y z : A, P m x y z) := by
  have h1 : Definable1 A (fun m => ∀ p : A,
      P m (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))) :=
    pa_definable1_all' hPA hP
  refine Definable1.equiv (fun m => ?_) h1
  constructor
  · intro h p
    exact h (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))
  · intro h x y z
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using h (cPairA A x (cPairA A y z))

omit hPA in
theorem pa_definableFun1_mul_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => mulA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.mul hf hg

-- `registerNode_36 .. registerNode_50`: pop/fetch next proof-word code from `(np, pl)` to `(a, pl')`
theorem dagNd_36_runsA (t w a d h pl : A) :
    ∀ np s1 s2 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_36 (registers np t w a d h s1 s2 pl) .norm
      (registers (zeroA A) t w a d h (addA A s1 np) (addA A s2 np) pl) := by
  intro np s1 s2
  convert subExecA_copyTwo hPA ⟨0, by decide⟩ ⟨7, by decide⟩ ⟨6, by decide⟩
      (by decide) (by decide) (by decide) (registers np t w a d h s1 s2 pl) using 1
  · rfl
  · simp only [RegisterLayout.write_0, RegisterLayout.write_7, RegisterLayout.write_6, RegisterLayout.registers]

theorem dagNd_39_runsA (t w a d h s2 pl : A) :
    ∀ np s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_39 (registers np t w a d h s1 s2 pl) (.contBrk 1)
      (registers (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl) := by
  intro np s1 pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ np : A, SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl)
      (registers (succA A (addA A np s1)) t w a d h (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (pa_definableFun1_cSnd hPA) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (pa_definableFun1_cFst hPA) (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.succ.comp (pa_definableFun1_add_f (pa_definableFun1_cSnd hPA)
        (pa_definableFun1_cFst hPA)))
      (DefinableFun1.const t) (DefinableFun1.const w) (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s1 np
  · intro np'
    rw [(basicLaws_of_model hPA).add_zero]
    have hinc0 : SubExecA registerDAG (fun _ => .halt) A registerNode_37 (registers np' t w a d h (zeroA A) s2 pl) .norm
        (registers (succA A np') t w a d h (zeroA A) s2 pl) := by
      rw [← RegisterLayout.write_0 np' t w a d h (zeroA A) s2 pl (succA A np')]
      exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨0, by decide⟩ _
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqContBrkEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hinc0 (subExecA_decCont1_zero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA ⟨6, by decide⟩ rfl))
      hsub hloc htgt
  · intro m ih np'
    have hinc0 : SubExecA registerDAG (fun _ => .halt) A registerNode_37 (registers np' t w a d h (succA A m) s2 pl) .norm
        (registers (succA A np') t w a d h (succA A m) s2 pl) := by
      rw [← RegisterLayout.write_0 np' t w a d h (succA A m) s2 pl (succA A np')]
      exact subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨0, by decide⟩ _
    have hdec6 : SubExecA registerDAG (fun _ => .halt) A registerNode_38 (registers (succA A np') t w a d h (succA A m) s2 pl) (.cont 1)
        (registers (succA A np') t w a d h m s2 pl) := by
      rw [← RegisterLayout.write_6 (succA A np') t w a d h (succA A m) s2 pl m]
      exact subExecA_decCont1_succ (root := registerDAG) (wellFormed := registerDAG_wellFormed) (resolved := registerDAG_instruction id) hPA rfl
    have ih' := ih (succA A np')
    rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at ih'
    exact subReachesRegsA_trans hPA
      (subReachesRegsA_nodeLoop hPA hinc0 hdec6 hsub hloc) ih'

open Classical in
theorem dagNd_41_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_41 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers (if pl = zeroA A then succA A np else np) t w a d h (zeroA A) (if pl = zeroA A then np else zeroA A)
        (if pl = zeroA A then zeroA A else subA A pl (ofNatA A 1))) := by
  rcases pa_cases hPA pl with rfl | ⟨p, rfl⟩
  · simp only [↓reduceIte]
    have h32 : SubExecA registerDAG (fun _ => .halt) A registerNode_32 (registers np t w a d h (zeroA A) (zeroA A) (zeroA A)) .norm
        (registers np t w a d h (zeroA A) (zeroA A) (zeroA A)) :=
      subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨8, by decide⟩ rfl)
    have h36 := dagNd_36_runsA hPA t w a d h (zeroA A) np (zeroA A) (zeroA A)
    simp only [pa_zero_add hPA] at h36
    have h39 := dagNd_39_runsA hPA t w a d h np (zeroA A) (zeroA A) np
    simp only [pa_zero_add hPA] at h39
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h32 (subExecA_nodeSeqContBrk1 (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h36 h39)
  · have hsub_one : subA A (succA A p) (ofNatA A 1) = p := by
      apply pa_sub_eq_of_add_eq hPA
      rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_comm hPA (succA A (zeroA A)) p,
        (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
    simp only [(basicLaws_of_model hPA).succ_ne_zero p, ↓reduceIte, hsub_one]
    have hdec : SubExecA registerDAG (fun _ => .halt) A registerNode_31 (registers np t w a d h (zeroA A) (zeroA A) (succA A p)) .norm
        (registers np t w a d h (zeroA A) (zeroA A) p) := by
      rw [← RegisterLayout.write_8 np t w a d h (zeroA A) (zeroA A) (succA A p) p]
      exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
    exact subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) hdec
      (subExecA_breakTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 1 _))

theorem dagNd_42_zeroA (np t w a d h s1 s2 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_42 (registers np t w a d h s1 s2 (zeroA A)) .norm
      (registers np t w a d h s1 s2 (zeroA A)) :=
  subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨8, by decide⟩ rfl)

theorem dagNd_42_step_succA (np t w a d h c s2 k r1 r2 : A)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some registerNode_42)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (_htgt : ProgramTree.exitTarget registerDAG pref .norm = some tgt)
    (ih : SubReachesRegsA A k₀ tgt
      (registers np t w a d h c (succA A s2) k)
      (registers np t w a d h r1 r2 (zeroA A))) :
    SubReachesRegsA A k₀ tgt
      (registers np t w a d h (succA A c) s2 (succA A k))
      (registers np t w a d h r1 r2 (zeroA A)) := by
  have hdec8 : SubExecA registerDAG (fun _ => .halt) A registerNode_31 (registers np t w a d h (succA A c) s2 (succA A k)) .norm
      (registers np t w a d h (succA A c) s2 k) := by
    rw [← RegisterLayout.write_8 np t w a d h (succA A c) s2 (succA A k) k]
    exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
  have h22 := dagNd_22_step_succA hPA np t w a d h c s2 k
  exact subReachesRegsA_trans hPA
    (subReachesRegsA_nodeLoop hPA hdec8 h22 hsub hloc) ih

theorem dagNd_42_leA (np t w a d h : A) :
    ∀ k c s2 : A, leA A k c →
      SubExecA registerDAG (fun _ => .halt) A registerNode_42 (registers np t w a d h c s2 k) .norm
        (registers np t w a d h (subA A c k) (addA A s2 k) (zeroA A)) := by
  intro k c s2 hk pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun k => ∀ cs : A, leA A k (cFstA A cs) →
      SubReachesRegsA A k₀ tgt
        (registers np t w a d h (cFstA A cs) (cSndA A cs) k)
        (registers np t w a d h (subA A (cFstA A cs) k) (addA A (cSndA A cs) k) (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    have hfk : DefinableFun1 A (fun u => cFstA A u) := pa_definableFun1_cFst hPA
    have hfc : DefinableFun1 A (fun u => cFstA A (cSndA A u)) :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfs2 : DefinableFun1 A (fun u => cSndA A (cSndA A u)) :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    exact (Definable1.le_funs hfk hfc).imp
      (pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h) hfc hfs2 hfk
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (pa_definableFun1_sub_f hPA hfc hfk) (pa_definableFun1_add_f hfs2 hfk)
        (DefinableFun1.const (zeroA A)))
  have hmain := (pa_induction hPA hP ?_ ?_) k (cPairA A c s2)
  · have hk' : leA A k (cFstA A (cPairA A c s2)) := by
      simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hk
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hmain hk'
  · intro cs _
    rw [pa_sub_zero hPA, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (dagNd_42_zeroA hPA np t w a d h (cFstA A cs) (cSndA A cs)) hsub hloc htgt
  · intro m ih cs hm
    rcases pa_cases hPA (cFstA A cs) with hcz | ⟨c', hc'⟩
    · exfalso
      rw [hcz] at hm
      exact (basicLaws_of_model hPA).succ_ne_zero m (pa_le_antisymm hPA hm (pa_zero_le hPA _))
    · have hm' : leA A m c' := by
        rcases hm with ⟨d', hd'⟩
        exact ⟨d', (basicLaws_of_model hPA).succ_inj (by rw [← pa_succ_add hPA, hd', hc'])⟩
      have ih' := ih (cPairA A c' (succA A (cSndA A cs)))
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
      have ih'' := ih' hm'
      have hc_eq : registers np t w a d h (succA A c') (cSndA A cs) (succA A m) =
          registers np t w a d h (cFstA A cs) (cSndA A cs) (succA A m) := by rw [hc']
      rw [← hc_eq]
      refine dagNd_42_step_succA hPA np t w a d h c' (cSndA A cs) m
        (subA A (cFstA A cs) (succA A m)) (addA A (cSndA A cs) (succA A m))
        hsub hloc htgt ?_
      have hsub_eq : subA A (cFstA A cs) (succA A m) = subA A c' m := by
        rw [hc']
        have hs1 : addA A (succA A m) (subA A c' m) = succA A c' := by
          rw [pa_succ_add hPA, pa_add_sub_of_le hm']
        exact pa_sub_eq_of_add_eq hPA hs1
      have hadd_eq : addA A (succA A (cSndA A cs)) m = addA A (cSndA A cs) (succA A m) := by
        rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
      rw [hsub_eq, ← hadd_eq]
      exact ih''

theorem dagNd_42_step_diag_reachesA (np t w a d h : A)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some registerNode_42)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (htgt : ProgramTree.exitTarget registerDAG pref .norm = some tgt) :
    ∀ c s2 k' r1 r2 : A,
      SubReachesRegsA A k₀ tgt
        (registers np t w a d h (addA A (addA A c s2) (ofNatA A 1)) (zeroA A) k')
        (registers np t w a d h r1 r2 (zeroA A)) →
      SubReachesRegsA A k₀ tgt
        (registers np t w a d h c s2 (addA A k' (addA A c (ofNatA A 1))))
        (registers np t w a d h r1 r2 (zeroA A)) := by
  intro c s2 k' r1 r2 hnext'
  have hP : Definable1 A (fun c => ∀ u : A,
      SubReachesRegsA A k₀ tgt
        (registers np t w a d h (addA A (addA A c (cFstA A u)) (ofNatA A 1)) (zeroA A) (cSndA A u))
        (registers np t w a d h r1 r2 (zeroA A)) →
      SubReachesRegsA A k₀ tgt
        (registers np t w a d h c (cFstA A u) (addA A (cSndA A u) (addA A c (ofNatA A 1))))
        (registers np t w a d h r1 r2 (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    let fc : A → A := cFstA A
    let fs2 : A → A := fun z => cFstA A (cSndA A z)
    let fk' : A → A := fun z => cSndA A (cSndA A z)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hfs2 : DefinableFun1 A fs2 :=
      (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
    have hfk' : DefinableFun1 A fk' :=
      (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
    have h1 : Definable1 A (fun z => SubReachesRegsA A k₀ tgt
        (registers np t w a d h
          (addA A (addA A (fc z) (fs2 z)) (ofNatA A 1)) (zeroA A) (fk' z))
        (registers np t w a d h r1 r2 (zeroA A))) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (pa_definableFun1_add_f (pa_definableFun1_add_f hfc hfs2) (DefinableFun1.const
          (ofNatA A 1)))
        (DefinableFun1.const (zeroA A)) hfk'
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const (zeroA A))
    have h2 : Definable1 A (fun z => SubReachesRegsA A k₀ tgt
        (registers np t w a d h (fc z) (fs2 z)
          (addA A (fk' z) (addA A (fc z) (ofNatA A 1))))
        (registers np t w a d h r1 r2 (zeroA A))) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        hfc hfs2 (pa_definableFun1_add_f hfk' (pa_definableFun1_add_f hfc (DefinableFun1.const
          (ofNatA A 1))))
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
        (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const (zeroA A))
    exact h1.imp h2
  have hrun := (pa_induction hPA hP ?_ ?_) c (cPairA A s2 k')
  · have hnext'' : SubReachesRegsA A k₀ tgt
        (registers np t w a d h (addA A (addA A c (cFstA A (cPairA A s2 k'))) (ofNatA A 1))
          (zeroA A) (cSndA A (cPairA A s2 k')))
        (registers np t w a d h r1 r2 (zeroA A)) := by
      simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hnext'
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using hrun hnext''
  · intro u hu
    have h01 : addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1)) = succA A (cSndA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]
    have h02 : addA A (addA A (zeroA A) (cFstA A u)) (ofNatA A 1) = succA A (cFstA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]
    rw [h01]
    rw [h02] at hu
    have hdec8 :
      SubExecA registerDAG (fun _ => .halt) A registerNode_31 (registers np t w a d h (zeroA A) (cFstA A u) (succA A (cSndA A u))) .norm
        (registers np t w a d h (zeroA A) (cFstA A u) (cSndA A u)) := by
      rw [← RegisterLayout.write_8 np t w a d h (zeroA A) (cFstA A u) (succA A (cSndA A u))
        (cSndA A u)]
      exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
    have h23 := dagNd_22_step_zeroA hPA np t w a d h (cFstA A u) (cSndA A u)
    exact subReachesRegsA_trans hPA
      (subReachesRegsA_nodeLoop hPA hdec8 h23 hsub hloc) hu
  · intro m ih u hm_next
    have hk_eq : addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1)) =
        succA A (addA A (cSndA A u) (addA A m (ofNatA A 1))) := by
      rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
    have hsum_eq : addA A (addA A (succA A m) (cFstA A u)) (ofNatA A 1) =
        addA A (addA A m (succA A (cFstA A u))) (ofNatA A 1) := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]
    rw [hk_eq]
    rw [hsum_eq] at hm_next
    refine dagNd_42_step_succA hPA np t w a d h m (cFstA A u)
      (addA A (cSndA A u) (addA A m (ofNatA A 1))) r1 r2 hsub hloc htgt ?_
    have ih' := ih (cPairA A (succA A (cFstA A u)) (cSndA A u))
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
    exact ih' hm_next

theorem dagNd_42_diagA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_42 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np t w a d h (fstC A pl) (sndC A pl) (zeroA A)) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  let x := fstC A pl
  let y := sndC A pl
  have hpl_eq : pl = pairC A x y := (pa_pairC_unpairC hPA pl).symm
  have hxy : addA A (triA A (addA A x y)) y = pl := by
    rw [hpl_eq, pairC, cPairA, pa_add_comm hPA y x]
  have hP : Definable1 A (fun rem => ∀ d_loop : A,
      addA A d_loop rem = addA A x y →
      SubReachesRegsA A k₀ tgt
        (registers np t w a d h d_loop (zeroA A)
          (addA A (subA A (triA A (addA A x y)) (triA A d_loop)) y))
        (registers np t w a d h x y (zeroA A))) := by
    refine pa_definable1_all' hPA ?_
    let fd : A → A := cSndA A
    let frem : A → A := cFstA A
    have hfd : DefinableFun1 A fd := pa_definableFun1_cSnd hPA
    have hfrem : DefinableFun1 A frem := pa_definableFun1_cFst hPA
    have heq : Definable1 A (fun u => addA A (fd u) (frem u) = addA A x y) :=
      Definable1.eq_const_right (pa_definableFun1_add_f hfd hfrem)
    have hpl_fun :
      DefinableFun1 A (fun u => addA A (subA A (triA A (addA A x y)) (triA A (fd u))) y) :=
      pa_definableFun1_add_f (pa_definableFun1_sub_f hPA (DefinableFun1.const _)
        (pa_definableFun1_tri_f hPA hfd)) (DefinableFun1.const y)
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      hfd (DefinableFun1.const (zeroA A)) hpl_fun
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
      (DefinableFun1.const a) (DefinableFun1.const d) (DefinableFun1.const h)
      (DefinableFun1.const x) (DefinableFun1.const y) (DefinableFun1.const (zeroA A))
    exact heq.imp hr
  have hmain := (pa_induction hPA hP ?_ ?_) (addA A x y) (zeroA A) (pa_zero_add hPA _)
  · simpa [pa_tri_zero hPA, pa_sub_zero hPA, hxy] using hmain
  · intro d_loop hd
    rw [(basicLaws_of_model hPA).add_zero] at hd
    rw [hd, pa_sub_eq_of_add_eq hPA ((basicLaws_of_model hPA).add_zero (triA A (addA A x y))), pa_zero_add hPA]
    have hle : leA A y (addA A x y) := ⟨x, by rw [pa_add_comm hPA]⟩
    have h43le := dagNd_42_leA hPA np t w a d h y (addA A x y) (zeroA A) hle
    have hsub_xy : subA A (addA A x y) y = x := pa_sub_eq_of_add_eq hPA (pa_add_comm hPA y x)
    rw [hsub_xy, pa_zero_add hPA] at h43le
    exact subReachesRegsA_of_subExecA hPA h43le hsub hloc htgt
  · intro m ih d_loop hd
    have hd_succ : addA A (succA A d_loop) m = addA A x y := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hd
    have hle_succ : leA A (succA A d_loop) (addA A x y) := ⟨m, hd_succ⟩
    have htri_le : leA A (triA A (succA A d_loop)) (triA A (addA A x y)) := pa_tri_mono hPA hle_succ
    let rem := subA A (triA A (addA A x y)) (triA A (succA A d_loop))
    have htri_sum : addA A (triA A (succA A d_loop)) rem = triA A (addA A x y) :=
      pa_add_sub_of_le htri_le
    have hsub_d : subA A (triA A (addA A x y)) (triA A d_loop) = addA A (succA A d_loop) rem := by
      apply pa_sub_eq_of_add_eq hPA
      rw [← htri_sum, pa_tri_succ hPA, pa_add_assoc hPA]
    have hk_eq : addA A (subA A (triA A (addA A x y)) (triA A d_loop)) y =
        addA A (addA A rem y) (addA A d_loop (ofNatA A 1)) := by
      have hsuc : succA A d_loop = addA A d_loop (ofNatA A 1) := by
        rw [show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
      rw [hsub_d, hsuc, pa_add_assoc hPA,
        pa_add_comm hPA (addA A d_loop (ofNatA A 1)) (addA A rem y)]
    have hih : SubReachesRegsA A k₀ tgt
        (registers np t w a d h (addA A (addA A d_loop (zeroA A)) (ofNatA A 1)) (zeroA A)
          (addA A rem y))
        (registers np t w a d h x y (zeroA A)) := by
      have hs1 : addA A (addA A d_loop (zeroA A)) (ofNatA A 1) = succA A d_loop := by
        rw [(basicLaws_of_model hPA).add_zero, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
          (basicLaws_of_model hPA).add_zero]
      rw [hs1]
      exact ih (succA A d_loop) hd_succ
    rw [hk_eq]
    exact dagNd_42_step_diag_reachesA hPA np t w a d h hsub hloc htgt d_loop (zeroA A)
      (addA A rem y) x y hih

theorem dagNd_44_runsA (np t w a d h s1 : A) :
    ∀ pl s2 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_44 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d h s1 (zeroA A) (addA A pl s2)) := by
  intro pl s2
  convert subExecA_transfer hPA ⟨7, by decide⟩ ⟨8, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1
  · rfl
  · simp only [RegisterLayout.write_7, RegisterLayout.write_8, RegisterLayout.registers]

theorem dagNd_45_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_45 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np t w a d h (fstC A pl) (zeroA A) (sndC A pl)) := by
  have h43 := dagNd_42_diagA hPA np t w a d h pl
  have h45 := dagNd_44_runsA hPA np t w a d h (fstC A pl) (zeroA A) (sndC A pl)
  rw [pa_zero_add hPA] at h45
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h43 h45

theorem dagNd_47_runsA (np t w d h s2 pl : A) :
    ∀ a s1 : A, SubExecA registerDAG (fun _ => .halt) A registerNode_47 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w (addA A a s1) d h (zeroA A) s2 pl) := by
  intro a s1
  convert subExecA_transfer hPA ⟨6, by decide⟩ ⟨3, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1
  · rfl
  · simp only [RegisterLayout.write_6, RegisterLayout.write_3, RegisterLayout.registers]

open Classical in
theorem dagNd_49_runsA (np t w d h pl : A) :
    let code := if pl = zeroA A then pairC A (zeroA A) np else subA A pl (ofNatA A 1)
    let np' := if pl = zeroA A then succA A np else np
    SubExecA registerDAG (fun _ => .halt) A registerNode_49 (registers np t w (zeroA A) d h (zeroA A) (zeroA A) pl) .norm
      (registers np' t w (fstC A code) d h (zeroA A) (zeroA A) (sndC A code)) := by
  intro code np'
  have decodedLength := dagNd_41_runsA hPA np t w (zeroA A) d h pl
  by_cases empty : pl = zeroA A
  · subst pl
    simp only [↓reduceIte] at decodedLength
    have zeroLeft := dagNd_42_zeroA hPA (succA A np) t w (zeroA A) d h (zeroA A) np
    have transfer := dagNd_44_runsA hPA (succA A np) t w (zeroA A) d h (zeroA A) (zeroA A) np
    have intoAccumulator := dagNd_47_runsA hPA (succA A np) t w d h (zeroA A) np (zeroA A) (zeroA A)
    rw [pa_zero_add hPA] at transfer
    rw [(basicLaws_of_model hPA).add_zero] at intoAccumulator
    simp only [code, np', ↓reduceIte, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA decodedLength
      (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA zeroLeft transfer) intoAccumulator)
  · simp only [empty, ↓reduceIte] at decodedLength
    let raw := subA A pl (ofNatA A 1)
    have unpair := dagNd_45_runsA hPA np t w (zeroA A) d h raw
    have intoAccumulator := dagNd_47_runsA hPA np t w d h (zeroA A) (sndC A raw) (zeroA A) (fstC A raw)
    rw [pa_zero_add hPA] at intoAccumulator
    simp only [code, np', empty, ↓reduceIte]
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA decodedLength (subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA unpair intoAccumulator)


end RecordDAGA

end Berkeley_279.Search.ArithmeticTree
