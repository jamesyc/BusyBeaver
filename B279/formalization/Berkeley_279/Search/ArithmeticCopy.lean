/- Adapted from Cryptids Zf173 CEnumSimArith at the pinned vendor revision.
Copyright (c) 2026 Google LLC. Released under Apache 2.0; see the vendor licenses.
-/
module
public import Berkeley_279.Search.ArithmeticRegisters
public import Turing.RegisterMachine.ModelTree
public import Turing.Arithmetic.RegisterDefinability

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

omit hPA in
noncomputable def mkRegsCodeA (A : Type) [L_arith.Structure A] (np t w a d h s1 s2 pl : A) : A :=
  cPairA A np (cPairA A t (cPairA A w (cPairA A a (cPairA A d (cPairA A h
    (cPairA A s1 (cPairA A s2 (cPairA A pl (zeroA A)))))))))

omit hPA in
theorem packFinA_mkRegsA (np t w a d h s1 s2 pl : A) :
    packFinA A (registers np t w a d h s1 s2 pl) = mkRegsCodeA A np t w a d h s1 s2 pl := by
  simp [packFinA, RegisterLayout.registers, mkRegsCodeA]

omit hPA in
def SubReachesRegsA (A : Type) [L_arith.Structure A] (k₀ tgt : Fin registerDAG.size)
    (r₀ r₁ : Fin registerCount → A) : Prop :=
  ArithRMReachesExistsCode A (arithmeticProgram)
    (cPairA A (ofNatA A k₀.val) (packFinA A r₀))
    (cPairA A (ofNatA A tgt.val) (packFinA A r₁))

theorem subReachesRegsA_iff {k₀ tgt : Fin registerDAG.size} {r₀ r₁ : Fin registerCount → A} :
    SubReachesRegsA A k₀ tgt r₀ r₁ ↔
      ∃ len a b : A, ArithRMReaches A (arithmeticProgram) len a b ⟨k₀, r₀⟩ ⟨tgt, r₁⟩ := by
  constructor
  · rintro ⟨s₁, s₂, len, a, b, h1, h2, hreach⟩
    have hs1 : s₁ = ⟨k₀, r₀⟩ := pa_encodeRMState_inj hPA h1.symm
    have hs2 : s₂ = ⟨tgt, r₁⟩ := pa_encodeRMState_inj hPA h2.symm
    subst hs1; subst hs2
    exact ⟨len, a, b, hreach⟩
  · rintro ⟨len, a, b, hreach⟩
    exact ⟨⟨k₀, r₀⟩, ⟨tgt, r₁⟩, len, a, b, rfl, rfl, hreach⟩

theorem subReachesRegsA_trans {k₀ k₁ k₂ : Fin registerDAG.size} {r₀ r₁ r₂ : Fin registerCount → A}
    (h1 : SubReachesRegsA A k₀ k₁ r₀ r₁) (h2 : SubReachesRegsA A k₁ k₂ r₁ r₂) :
    SubReachesRegsA A k₀ k₂ r₀ r₂ := by
  rcases (subReachesRegsA_iff hPA).mp h1 with ⟨len1, a1, b1, hr1⟩
  rcases (subReachesRegsA_iff hPA).mp h2 with ⟨len2, a2, b2, hr2⟩
  rcases arithRMReaches_trans hPA (arithmeticProgram) hr1 hr2 with ⟨a, b, hr⟩
  exact (subReachesRegsA_iff hPA).mpr ⟨addA A len1 len2, a, b, hr⟩

theorem subReachesRegsA_of_subExecA {u : ProgramTree registerCount} {ex : ProgramTree.Exit}
    {r₀ r₁ : Fin registerCount → A} (hsub_ex : SubExecA registerDAG (fun _ => .halt) A u r₀ ex r₁)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some u)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (htgt : ProgramTree.exitTarget registerDAG pref ex = some tgt) :
    SubReachesRegsA A k₀ tgt r₀ r₁ := by
  cases ex with
  | halt => simp [ProgramTree.exitTarget] at htgt
  | norm => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | brk _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | cont _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)
  | contBrk _ => exact (subReachesRegsA_iff hPA).mpr (hsub_ex pref k₀ hsub hloc tgt htgt)

/-- One complete loop iteration returns to the enclosing node's entry.
The arithmetic invariant can therefore be proved independently of tree locations. -/
theorem subReachesRegsA_nodeLoop {n : ℕ} {l r : ProgramTree registerCount}
    {r₀ r₁ r₂ : Fin registerCount → A}
    (hl : SubExecA registerDAG (fun _ => .halt) A l r₀ .norm r₁) (hr : SubExecA registerDAG (fun _ => .halt) A r r₁ (.cont 1) r₂)
    {pref : List Bool} {k₀ : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some (.node n l r))
    (hloc : registerDAG.locate pref 0 = some k₀.val) :
    SubReachesRegsA A k₀ k₀ r₀ r₂ := by
  rcases ProgramTree.exitTarget_norm_append_false registerDAG_wellFormed pref hsub k₀ hloc with
    ⟨rPC, hrLoc, _, hrTgt⟩
  exact subReachesRegsA_trans hPA
    (subReachesRegsA_of_subExecA hPA hl
      (ProgramTree.subtree_append_node registerDAG l r n pref hsub).1
      (ProgramTree.locate_subtree_node registerDAG l r n pref 0 k₀.val hsub hloc).1 hrTgt)
    (subReachesRegsA_of_subExecA hPA hr
      (ProgramTree.subtree_append_node registerDAG l r n pref hsub).2 hrLoc
      (ProgramTree.exitTarget_cont_one_append_true registerDAG pref k₀ hloc))

/-- Reachability is definable for arbitrary finite register families. -/
theorem pa_definable1_subReachesRegsA_of_coords (k₀ tgt : Fin registerDAG.size)
    {r₀ r₁ : A → Fin registerCount → A}
    (h₀ : ∀ i, DefinableFun1 A (fun x => r₀ x i))
    (h₁ : ∀ i, DefinableFun1 A (fun x => r₁ x i)) :
    Definable1 A (fun x => SubReachesRegsA A k₀ tgt (r₀ x) (r₁ x)) :=
  Definable1.comp2 (pa_definable2_arithRMReachesExists hPA arithmeticProgram)
    (DefinableFun1.app2 (pa_definableFun2_cPair hPA) (.const _)
      (Turing.Arithmetic.RegisterDefinability.pack hPA h₀))
    (DefinableFun1.app2 (pa_definableFun2_cPair hPA) (.const _)
      (Turing.Arithmetic.RegisterDefinability.pack hPA h₁))

theorem pa_definableFun1_cPairA_f' {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cPairA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf hg

theorem pa_definable1_subReachesRegsA (k₀ tgt : Fin registerDAG.size)
    {f0 f1 f2 f3 f4 f5 f6 f7 f8 g0 g1 g2 g3 g4 g5 g6 g7 g8 : A → A}
    (hf0 : DefinableFun1 A f0) (hf1 : DefinableFun1 A f1) (hf2 : DefinableFun1 A f2)
    (hf3 : DefinableFun1 A f3) (hf4 : DefinableFun1 A f4) (hf5 : DefinableFun1 A f5)
    (hf6 : DefinableFun1 A f6) (hf7 : DefinableFun1 A f7) (hf8 : DefinableFun1 A f8)
    (hg0 : DefinableFun1 A g0) (hg1 : DefinableFun1 A g1) (hg2 : DefinableFun1 A g2)
    (hg3 : DefinableFun1 A g3) (hg4 : DefinableFun1 A g4) (hg5 : DefinableFun1 A g5)
    (hg6 : DefinableFun1 A g6) (hg7 : DefinableFun1 A g7) (hg8 : DefinableFun1 A g8) :
    Definable1 A (fun x => SubReachesRegsA A k₀ tgt
      (registers (f0 x) (f1 x) (f2 x) (f3 x) (f4 x) (f5 x) (f6 x) (f7 x) (f8 x))
      (registers (g0 x) (g1 x) (g2 x) (g3 x) (g4 x) (g5 x) (g6 x) (g7 x) (g8 x))) := by
  apply pa_definable1_subReachesRegsA_of_coords hPA
  all_goals
    intro i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩
    | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ => assumption

omit hPA in
theorem pa_definableFun1_add_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => addA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.add hf hg

theorem pa_definableFun1_sub_f {f g : A → A}
    (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => subA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_sub hPA) hf hg

theorem pa_definableFun1_tri_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => triA A (f x)) :=
  (pa_definableFun1_tri hPA).comp hf

theorem pa_definableFun1_cFstA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cFstA A (f x)) :=
  (pa_definableFun1_cFst hPA).comp hf

theorem pa_definableFun1_cSndA_f {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cSndA A (f x)) :=
  (pa_definableFun1_cSnd hPA).comp hf

theorem pa_sub_zero (x : A) : subA A x (zeroA A) = x :=
  pa_sub_eq_of_add_eq hPA (pa_zero_add hPA x)

theorem pa_lt_of_lt_of_le {x y z : A} (h1 : ltA A x y) (h2 : leA A y z) : ltA A x z := by
  rcases h1 with ⟨a, rfl⟩
  rcases h2 with ⟨b, rfl⟩
  exact ⟨addA A a b, by rw [pa_add_assoc hPA, pa_succ_add hPA]⟩

theorem pa_definable1_all' {P : A → A → Prop}
    (hP : Definable1 A (fun u => P (cFstA A u) (cSndA A u))) :
    Definable1 A (fun x => ∀ y : A, P x y) :=
  Definable1.all (Definable2.of_pair hPA hP)

-- `registerNode_3 .. registerNode_11`: equality test `h = s1`
theorem pa_definable1_all2' {P : A → A → A → Prop}
    (hP : Definable1 A (fun u => P (cFstA A u) (cFstA A (cSndA A u)) (cSndA A (cSndA A u)))) :
    Definable1 A (fun m => ∀ x y : A, P m x y) := by
  have h1 : Definable1 A (fun m => ∀ p : A, P m (cFstA A p) (cSndA A p)) :=
    pa_definable1_all' hPA hP
  refine Definable1.equiv (fun m => ?_) h1
  constructor
  · intro h p
    exact h (cFstA A p) (cSndA A p)
  · intro h x y
    simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA] using h (cPairA A x y)

/-- Transfer a counter into any distinct accumulator. The proof is uniform in
register placement and uses PA induction, so it also covers nonstandard values. -/
theorem subExecA_transfer (src dst : Fin registerCount) (different : src ≠ dst)
    (regs : Fin registerCount → A) :
    SubExecA registerDAG (fun _ => .halt) A (.node 2 (.leaf (.dec src)) (.leaf (.incContinue dst 1))) regs .norm
      (Turing.Store.set (Turing.Store.set regs src (zeroA A)) dst (addA A (regs dst) (regs src))) := by
  let state := fun n a => Turing.Store.set (Turing.Store.set regs src n) dst a
  have defined {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
      ∀ i, DefinableFun1 A (fun x => state (f x) (g x) i) :=
    Turing.Arithmetic.RegisterDefinability.update dst
      (Turing.Arithmetic.RegisterDefinability.update src (fun i => .const (regs i)) hf) hg
  have start : state (regs src) (regs dst) = regs := by
    clear hPA defined
    funext i
    by_cases hs : i = src <;> by_cases hd : i = dst <;> simp_all only [state, Turing.Store.set, ite_true, ite_false, ne_eq, not_false_eq_true]
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have invariant : Definable1 A (fun n => ∀ a,
      SubReachesRegsA A k₀ tgt (state n a) (state (zeroA A) (addA A a n))) :=
    pa_definable1_all' hPA (pa_definable1_subReachesRegsA_of_coords hPA k₀ tgt
      (defined (pa_definableFun1_cFst hPA) (pa_definableFun1_cSnd hPA))
      (defined (.const _) (pa_definableFun1_add_f
        (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA))))
  have run : ∀ n a, SubReachesRegsA A k₀ tgt
      (state n a) (state (zeroA A) (addA A a n)) := by
    refine pa_induction hPA invariant ?_ ?_
    · intro a
      rw [(basicLaws_of_model hPA).add_zero]
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA src
          (by simp [state, Turing.Store.set, different]))) hsub hloc htgt
    · intro n ih a
      have dec : SubExecA registerDAG (fun _ => .halt) A (.leaf (.dec src)) (state (succA A n) a) .norm
          (state n a) := by
        convert subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA (r := src) (regs := state (succA A n) a)
          (v := n) (by simp [state, Turing.Store.set, different]) using 1
        clear hPA defined start invariant ih hsub hloc htgt
        funext i
        by_cases hs : i = src <;> by_cases hd : i = dst <;> simp_all only [state, Turing.Store.set, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true]
      have inc : SubExecA registerDAG (fun _ => .halt) A (.leaf (.incContinue dst 1)) (state n a) (.cont 1)
          (state n (succA A a)) := by
        convert subExecA_incContinue (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA dst 1 (state n a) using 1
        funext i
        by_cases hi : i = dst <;> simp [state, Turing.Store.set, hi]
      have next := ih (succA A a)
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at next
      exact subReachesRegsA_trans hPA (subReachesRegsA_nodeLoop hPA dec inc hsub hloc) next
  simpa only [start] using run (regs src) (regs dst)

/-- Duplicate a counter into two distinct accumulators. Only the three selected
registers vary; the invariant and finite trace construction are shared. -/
theorem subExecA_copyTwo (src dst₁ dst₂ : Fin registerCount)
    (h₁ : src ≠ dst₁) (h₂ : src ≠ dst₂) (h₃ : dst₁ ≠ dst₂)
    (regs : Fin registerCount → A) :
    SubExecA registerDAG (fun _ => .halt) A (.node 3 (.leaf (.dec src))
      (.node 2 (.leaf (.inc dst₁)) (.leaf (.incContinue dst₂ 2)))) regs .norm
      (Turing.Store.set (Turing.Store.set (Turing.Store.set regs src (zeroA A))
        dst₁ (addA A (regs dst₁) (regs src))) dst₂ (addA A (regs dst₂) (regs src))) := by
  let state := fun n a b => Turing.Store.set (Turing.Store.set (Turing.Store.set regs src n) dst₁ a) dst₂ b
  have defined {f g h : A → A} (hf : DefinableFun1 A f)
      (hg : DefinableFun1 A g) (hh : DefinableFun1 A h) :
      ∀ i, DefinableFun1 A (fun x => state (f x) (g x) (h x) i) :=
    Turing.Arithmetic.RegisterDefinability.update dst₂
      (Turing.Arithmetic.RegisterDefinability.update dst₁
        (Turing.Arithmetic.RegisterDefinability.update src (fun i => .const (regs i)) hf) hg) hh
  have start : state (regs src) (regs dst₁) (regs dst₂) = regs := by
    clear hPA defined
    funext i
    by_cases hs : i = src <;> by_cases ha : i = dst₁ <;> by_cases hb : i = dst₂ <;>
      simp_all only [state, Turing.Store.set, ite_true, ite_false, ne_eq, not_false_eq_true]
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have first := (pa_definableFun1_cFst hPA).comp (pa_definableFun1_cSnd hPA)
  have second := (pa_definableFun1_cSnd hPA).comp (pa_definableFun1_cSnd hPA)
  have invariant : Definable1 A (fun n => ∀ a b,
      SubReachesRegsA A k₀ tgt (state n a b)
        (state (zeroA A) (addA A a n) (addA A b n))) :=
    pa_definable1_all2' hPA (pa_definable1_subReachesRegsA_of_coords hPA k₀ tgt
      (defined (pa_definableFun1_cFst hPA) first second)
      (defined (.const _) (pa_definableFun1_add_f first (pa_definableFun1_cFst hPA))
        (pa_definableFun1_add_f second (pa_definableFun1_cFst hPA))))
  have run : ∀ n a b, SubReachesRegsA A k₀ tgt (state n a b)
      (state (zeroA A) (addA A a n) (addA A b n)) := by
    refine pa_induction hPA invariant ?_ ?_
    · intro a b
      rw [(basicLaws_of_model hPA).add_zero, (basicLaws_of_model hPA).add_zero]
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA src
          (by simp [state, Turing.Store.set, h₁, h₂]))) hsub hloc htgt
    · intro n ih a b
      have dec : SubExecA registerDAG (fun _ => .halt) A (.leaf (.dec src)) (state (succA A n) a b) .norm
          (state n a b) := by
        convert subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA (r := src) (regs := state (succA A n) a b)
          (v := n) (by simp [state, Turing.Store.set, h₁, h₂]) using 1
        clear hPA defined start invariant ih hsub hloc htgt first second
        funext i
        by_cases hs : i = src <;> by_cases ha : i = dst₁ <;> by_cases hb : i = dst₂ <;>
          simp_all only [state, Turing.Store.set, ite_true, ite_false, ne_eq, not_true_eq_false, not_false_eq_true]
      have inc₁ : SubExecA registerDAG (fun _ => .halt) A (.leaf (.inc dst₁)) (state n a b) .norm
          (state n (succA A a) b) := by
        convert subExecA_inc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA dst₁ (state n a b) using 1
        clear hPA defined start invariant ih hsub hloc htgt first second dec
        funext i
        by_cases hi : i = dst₁
        · subst i
          simp only [state, Turing.Store.set, ite_eq_right h₃, ite_true]
        · simp only [state, Turing.Store.set, ite_eq_right hi]
      have inc₂ : SubExecA registerDAG (fun _ => .halt) A (.leaf (.incContinue dst₂ 2)) (state n (succA A a) b) (.cont 2)
          (state n (succA A a) (succA A b)) := by
        convert subExecA_incContinue (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA dst₂ 2 (state n (succA A a) b) using 1
        funext i
        by_cases hi : i = dst₂ <;> simp [state, Turing.Store.set, hi]
      have next := ih (succA A a) (succA A b)
      simp only [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ] at next
      exact subReachesRegsA_trans hPA
        (subReachesRegsA_nodeLoop hPA dec (subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA inc₁ inc₂) hsub hloc) next
  simpa only [start] using run (regs src) (regs dst₁) (regs dst₂)

theorem dagNd_3_zeroA (np t w a d h s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_3 (registers np t w a d h (zeroA A) s2 pl) .norm
      (registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨6, by decide⟩ rfl)

theorem dagNd_3_succA (np t w a d h v s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_3 (registers np t w a d h (succA A v) s2 pl) (.cont 1)
      (registers np t w a d h v s2 pl) := by
  have hdec : SubExecA registerDAG (fun _ => .halt) A registerNode_1 (registers np t w a d h (succA A v) s2 pl) .norm
      (registers np t w a d h v s2 pl) := by
    rw [← RegisterLayout.write_6 np t w a d h (succA A v) s2 pl v]
    exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
  exact subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hdec (subExecA_continueTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 2 _)

theorem dagNd_5_zeroA (np t w a d h s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_5 (registers np t w a d h (zeroA A) s2 pl) (.brk 1)
      (registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) (dagNd_3_zeroA hPA np t w a d h s2 pl)
    (subExecA_breakTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 1 _)

theorem dagNd_5_succA (np t w a d h v s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_5 (registers np t w a d h (succA A v) s2 pl) (.cont 1)
      (registers np t w a d h v s2 pl) :=
  subExecA_nodeLeftCont (root := registerDAG) (by decide) (dagNd_3_succA hPA np t w a d h v s2 pl)

theorem dagNd_6_runsA (np t w a d s2 pl : A) :
    ∀ h s1 : A,
      (h = s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d h s1 s2 pl) .norm
        (registers np t w a d (zeroA A) (zeroA A) s2 pl)) ∧
      (h ≠ s1 →
        (∃ h' : A, SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d h s1 s2 pl) (.brk 1)
          (registers np t w a d h' (zeroA A) s2 pl)) ∨
        (∃ s1' : A, ltA A (zeroA A) s1' ∧
          SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d h s1 s2 pl) .norm
            (registers np t w a d (zeroA A) s1' s2 pl))) := by
  intro h s1
  have hle_case : ∀ n d1 : A,
      SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d n (addA A n d1) s2 pl) .norm
        (registers np t w a d (zeroA A) d1 s2 pl) := by
    intro n d1 pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : Definable1 A (fun n => SubReachesRegsA A k₀ tgt
        (registers np t w a d n (addA A n d1) s2 pl)
        (registers np t w a d (zeroA A) d1 s2 pl)) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) DefinableFun1.id
        (pa_definableFun1_add_f DefinableFun1.id (DefinableFun1.const d1))
        (DefinableFun1.const s2) (DefinableFun1.const pl)
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const d1)
        (DefinableFun1.const s2) (DefinableFun1.const pl)
    refine (pa_induction hPA hP ?_ ?_) n
    · rw [pa_zero_add hPA]
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
    · intro m ih
      have hsucc_eq : addA A (succA A m) d1 = succA A (addA A m d1) := pa_succ_add hPA m d1
      have hdec5 :
        SubExecA registerDAG (fun _ => .halt) A registerNode_0 (registers np t w a d (succA A m) (addA A (succA A m) d1) s2 pl) .norm
          (registers np t w a d m (addA A (succA A m) d1) s2 pl) := by
        rw [← RegisterLayout.write_5 np t w a d (succA A m) (addA A (succA A m) d1) s2 pl m]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      have h5 : SubExecA registerDAG (fun _ => .halt) A registerNode_5 (registers np t w a d m (addA A (succA A m) d1) s2 pl) (.cont 1)
          (registers np t w a d m (addA A m d1) s2 pl) := by
        rw [hsucc_eq]
        exact dagNd_5_succA hPA np t w a d m (addA A m d1) s2 pl
      have hloop := subReachesRegsA_nodeLoop hPA hdec5 h5 hsub hloc
      exact subReachesRegsA_trans hPA hloop ih
  have hgt_case : ∀ n d1 : A,
      SubExecA registerDAG (fun _ => .halt) A registerNode_6 (registers np t w a d (addA A n (succA A d1)) n s2 pl) (.brk 1)
        (registers np t w a d d1 (zeroA A) s2 pl) := by
    intro n d1 pref k₀ hsub hloc tgt htgt
    rw [← subReachesRegsA_iff hPA]
    have hP : Definable1 A (fun n => SubReachesRegsA A k₀ tgt
        (registers np t w a d (addA A n (succA A d1)) n s2 pl)
        (registers np t w a d d1 (zeroA A) s2 pl)) :=
      pa_definable1_subReachesRegsA hPA k₀ tgt
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d)
        (pa_definableFun1_add_f DefinableFun1.id (DefinableFun1.const (succA A d1)))
        DefinableFun1.id (DefinableFun1.const s2) (DefinableFun1.const pl)
        (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
          (DefinableFun1.const a)
        (DefinableFun1.const d) (DefinableFun1.const d1) (DefinableFun1.const (zeroA A))
        (DefinableFun1.const s2) (DefinableFun1.const pl)
    refine (pa_induction hPA hP ?_ ?_) n
    · rw [pa_zero_add hPA]
      have hdec5 : SubExecA registerDAG (fun _ => .halt) A registerNode_0 (registers np t w a d (succA A d1) (zeroA A) s2 pl) .norm
          (registers np t w a d d1 (zeroA A) s2 pl) := by
        rw [← RegisterLayout.write_5 np t w a d (succA A d1) (zeroA A) s2 pl d1]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      exact subReachesRegsA_of_subExecA hPA
        (subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) hdec5 (dagNd_5_zeroA hPA np t w a d d1 s2 pl))
        hsub hloc htgt
    · intro m ih
      have hsucc_eq : addA A (succA A m) (succA A d1) = succA A (addA A m (succA A d1)) :=
        pa_succ_add hPA m (succA A d1)
      have hdec5 : SubExecA registerDAG (fun _ => .halt) A registerNode_0
          (registers np t w a d (addA A (succA A m) (succA A d1)) (succA A m) s2 pl) .norm
          (registers np t w a d (addA A m (succA A d1)) (succA A m) s2 pl) := by
        rw [hsucc_eq,
          ← RegisterLayout.write_5 np t w a d (succA A (addA A m (succA A d1))) (succA A m) s2 pl
          (addA A m (succA A d1))]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      have h5 := dagNd_5_succA hPA np t w a d (addA A m (succA A d1)) m s2 pl
      have hloop := subReachesRegsA_nodeLoop hPA hdec5 h5 hsub hloc
      exact subReachesRegsA_trans hPA hloop ih
  constructor
  · rintro rfl
    simpa only [(basicLaws_of_model hPA).add_zero] using hle_case h (zeroA A)
  · intro hne
    rcases pa_lt_trichotomy hPA h s1 with hlt | heq | hgt
    · rcases hlt with ⟨d1, hd1⟩
      have hd1_pos : ltA A (zeroA A) (succA A d1) := (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA d1)
      refine Or.inr ⟨succA A d1, hd1_pos, ?_⟩
      rw [← hd1]; exact hle_case h (succA A d1)
    · exact absurd heq hne
    · rcases hgt with ⟨d1, hd1⟩
      refine Or.inl ⟨d1, ?_⟩
      rw [← hd1]; exact hgt_case s1 d1

theorem dagNd_9_runsA (np t w a d s1 s2 pl : A) (h : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_9 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d (zeroA A) s1 s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun h => SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl) (registers np t w a d (zeroA A) s1 s2 pl)) :=
    pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) DefinableFun1.id (DefinableFun1.const s1)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const s1)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) h
  · exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨5, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih
    have hdec5 : SubExecA registerDAG (fun _ => .halt) A registerNode_0 (registers np t w a d (succA A m) s1 s2 pl) .norm
        (registers np t w a d m s1 s2 pl) := by
      rw [← RegisterLayout.write_5 np t w a d (succA A m) s1 s2 pl m]
      exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
    have hloop := subReachesRegsA_nodeLoop hPA hdec5
      (subExecA_continueTo (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA 1 (registers np t w a d m s1 s2 pl)) hsub hloc
    exact subReachesRegsA_trans hPA hloop ih

theorem dagNd_10_runsA (np t w a d s2 pl : A) (h s1 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_10 (registers np t w a d h s1 s2 pl) (.brk 1)
      (registers np t w a d (zeroA A) (zeroA A) s2 pl) := by
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun s1 => ∀ h : A, SubReachesRegsA A k₀ tgt
      (registers np t w a d h s1 s2 pl) (registers np t w a d (zeroA A) (zeroA A) s2 pl)) := by
    refine pa_definable1_all' hPA ?_
    exact pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (pa_definableFun1_cSnd hPA) (pa_definableFun1_cFst hPA)
      (DefinableFun1.const s2) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const w)
        (DefinableFun1.const a)
      (DefinableFun1.const d) (DefinableFun1.const (zeroA A)) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const s2) (DefinableFun1.const pl)
  refine (pa_induction hPA hP ?_ ?_) s1 h
  · intro h_curr
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) (dagNd_9_runsA hPA np t w a d (zeroA A) s2 pl h_curr)
        (dagNd_5_zeroA hPA np t w a d (zeroA A) s2 pl))
      hsub hloc htgt
  · intro m ih h_curr
    have hloop := subReachesRegsA_nodeLoop hPA
      (dagNd_9_runsA hPA np t w a d (succA A m) s2 pl h_curr)
      (dagNd_5_succA hPA np t w a d (zeroA A) m s2 pl) hsub hloc
    exact subReachesRegsA_trans hPA hloop (ih (zeroA A))

theorem dagNd_11_runsA (np t w a d h s1 s2 pl : A) :
    (h = s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_11 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d (zeroA A) (zeroA A) s2 pl)) ∧
    (h ≠ s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_11 (registers np t w a d h s1 s2 pl) (.brk 1)
      (registers np t w a d (zeroA A) (zeroA A) s2 pl)) := by
  constructor
  · intro heq
    have h6 := (dagNd_6_runsA hPA np t w a d s2 pl h s1).1 heq
    have h7 : SubExecA registerDAG (fun _ => .halt) A registerNode_7 (registers np t w a d h s1 s2 pl) (.brk 1)
        (registers np t w a d (zeroA A) (zeroA A) s2 pl) :=
      subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) h6 (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨6, by decide⟩ rfl)
    exact subExecA_nodeLeftBrk1 (root := registerDAG) h7
  · intro hne
    rcases (dagNd_6_runsA hPA np t w a d s2 pl h s1).2 hne with ⟨h', h6⟩ | ⟨s1', hs1', h6⟩
    · have h7 : SubExecA registerDAG (fun _ => .halt) A registerNode_7 (registers np t w a d h s1 s2 pl) .norm
          (registers np t w a d h' (zeroA A) s2 pl) :=
        subExecA_nodeLeftBrk1 (root := registerDAG) h6
      exact subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) h7 (dagNd_10_runsA hPA np t w a d s2 pl h'
        (zeroA A))
    · rcases pa_cases hPA s1' with hzs | ⟨v', rfl⟩
      · exact absurd hzs (fun hz => pa_lt_irrefl hPA _ (hz ▸ hs1'))
      · have hdec6 : SubExecA registerDAG (fun _ => .halt) A registerNode_1 (registers np t w a d (zeroA A) (succA A v') s2 pl) .norm
            (registers np t w a d (zeroA A) v' s2 pl) := by
          rw [← RegisterLayout.write_6 np t w a d (zeroA A) (succA A v') s2 pl v']
          exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
        have h7 : SubExecA registerDAG (fun _ => .halt) A registerNode_7 (registers np t w a d h s1 s2 pl) .norm
            (registers np t w a d (zeroA A) v' s2 pl) :=
          subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h6 hdec6
        exact subExecA_nodeSeqBrk (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA (by decide) h7 (dagNd_10_runsA hPA np t w a d s2 pl
          (zeroA A) v')

-- Helper: move/copy loops `registerNode_19`, `registerNode_26`, `registerNode_29`
theorem dagNd_19_runsA (np t w a d h pl : A) (_k s1 s2 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_19 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d h (addA A s1 s2) (zeroA A) pl) := by
  convert subExecA_transfer hPA ⟨7, by decide⟩ ⟨6, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_7, RegisterLayout.write_6, RegisterLayout.registers]

theorem dagNd_25_runsA (np t a d h s1 pl : A) (w s2 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_25 (registers np t w a d h s1 s2 pl) .norm
      (registers np t (addA A w s2) a d h s1 (zeroA A) pl) := by
  convert subExecA_transfer hPA ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_7, RegisterLayout.write_2, RegisterLayout.registers]

theorem dagNd_28_runsA (np t w a d pl : A) (h s1 s2 : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_28 (registers np t w a d h s1 s2 pl) .norm
      (registers np t w a d (addA A h s1) (zeroA A) s2 pl) := by
  convert subExecA_transfer hPA ⟨6, by decide⟩ ⟨5, by decide⟩ (by decide)
      (registers np t w a d h s1 s2 pl) using 1 <;>
    first | rfl | simp only [RegisterLayout.write_6, RegisterLayout.write_5, RegisterLayout.registers]

theorem dagNd_16_zeroA (np t w a d h s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_16 (registers np t w a d h (zeroA A) s2 pl) .norm
      (registers np t w a d h (zeroA A) s2 pl) :=
  subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨6, by decide⟩ rfl)

theorem dagNd_16_succA (np t w a d h c s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_16 (registers np t w a d h (succA A c) s2 pl) (.cont 1)
      (registers np t w a d h c (succA A s2) pl) := by
  have hdec6 : SubExecA registerDAG (fun _ => .halt) A registerNode_1 (registers np t w a d h (succA A c) s2 pl) .norm
      (registers np t w a d h c s2 pl) := by
    rw [← RegisterLayout.write_6 np t w a d h (succA A c) s2 pl c]
    exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
  have hinc7 : SubExecA registerDAG (fun _ => .halt) A registerNode_15 (registers np t w a d h c s2 pl) (.cont 2)
      (registers np t w a d h c (succA A s2) pl) := by
    rw [← RegisterLayout.write_7 np t w a d h c s2 pl (succA A s2)]
    exact subExecA_incContinue (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨7, by decide⟩ 2 _
  exact subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA hdec6 hinc7

theorem dagNd_22_step_zeroA (np t w a d h s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_22 (registers np t w a d h (zeroA A) s2 pl) (.cont 1)
      (registers np t w a d h (succA A s2) (zeroA A) pl) := by
  have h16 := dagNd_16_zeroA hPA np t w a d h s2 pl
  have h19 := dagNd_19_runsA hPA np t w a d h pl (zeroA A) (zeroA A) s2
  rw [pa_zero_add hPA] at h19
  have h20 : SubExecA registerDAG (fun _ => .halt) A registerNode_20 (registers np t w a d h (zeroA A) s2 pl) .norm
      (registers np t w a d h s2 (zeroA A) pl) :=
    subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h16 h19
  have hinc6 : SubExecA registerDAG (fun _ => .halt) A registerNode_21 (registers np t w a d h s2 (zeroA A) pl) (.cont 2)
      (registers np t w a d h (succA A s2) (zeroA A) pl) := by
    rw [← RegisterLayout.write_6 np t w a d h s2 (zeroA A) pl (succA A s2)]
    exact subExecA_incContinue (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA ⟨6, by decide⟩ 2 _
  exact subExecA_nodeSeqContEsc (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h20 hinc6

theorem dagNd_22_step_succA (np t w a d h c s2 pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_22 (registers np t w a d h (succA A c) s2 pl) (.cont 1)
      (registers np t w a d h c (succA A s2) pl) :=
  subExecA_nodeLeftCont (root := registerDAG) (by decide)
    (subExecA_nodeLeftCont (root := registerDAG) (by decide) (dagNd_16_succA hPA np t w a d h c s2 pl))

theorem dagNd_23_leA (np t a d_r h pl : A) :
    ∀ k c s2 : A, leA A k c →
      SubExecA registerDAG (fun _ => .halt) A registerNode_23 (registers np t k a d_r h c s2 pl) .norm
        (registers np t (zeroA A) a d_r h (subA A c k) (addA A s2 k) pl) := by
  intro k c s2 hle pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun k => ∀ cs : A, leA A k (cFstA A cs) → SubReachesRegsA A k₀ tgt
      (registers np t k a d_r h (cFstA A cs) (cSndA A cs) pl)
      (registers np t (zeroA A) a d_r h (subA A (cFstA A cs) k) (addA A (cSndA A cs) k) pl)) := by
    let fk : A → A := cFstA A
    let fcs : A → A := cSndA A
    let fc : A → A := fun u => cFstA A (fcs u)
    let fs2 : A → A := fun u => cSndA A (fcs u)
    have hfk : DefinableFun1 A fk := pa_definableFun1_cFst hPA
    have hfcs : DefinableFun1 A fcs := pa_definableFun1_cSnd hPA
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFstA_f hPA hfcs
    have hfs2 : DefinableFun1 A fs2 := pa_definableFun1_cSndA_f hPA hfcs
    have hle_def : Definable1 A (fun u => leA A (fk u) (fc u)) := Definable1.le_funs hfk hfc
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) hfk (DefinableFun1.const a)
      (DefinableFun1.const d_r) (DefinableFun1.const h) hfc hfs2 (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
        (DefinableFun1.const a)
      (DefinableFun1.const d_r) (DefinableFun1.const h)
      (pa_definableFun1_sub_f hPA hfc hfk) (pa_definableFun1_add_f hfs2 hfk)
        (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (hle_def.imp hr)
  have hmain := (pa_induction hPA hP ?_ ?_) k (cPairA A c s2)
  · simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hmain
    exact hmain hle
  · intro cs _
    rw [pa_sub_zero hPA, (basicLaws_of_model hPA).add_zero]
    exact subReachesRegsA_of_subExecA hPA
      (subExecA_nodeLeftBrk1 (root := registerDAG) (subExecA_decZero (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA ⟨2, by decide⟩ rfl)) hsub hloc htgt
  · intro m ih cs hle'
    have hpos : ltA A (zeroA A) (succA A m) := (pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA m)
    have hlt_c : ltA A (zeroA A) (cFstA A cs) := pa_lt_of_lt_of_le hPA hpos hle'
    rcases pa_cases hPA (cFstA A cs) with hzc | ⟨c'', hc''⟩
    · rw [hzc] at hlt_c; exact absurd hlt_c (pa_not_lt_zero hPA _)
    · have hle'' : leA A m c'' := by
        rcases hle' with ⟨d', hd'⟩
        exact ⟨d', (basicLaws_of_model hPA).succ_inj (by rw [← pa_succ_add hPA, hd', hc''])⟩
      have hdec2 :
        SubExecA registerDAG (fun _ => .halt) A registerNode_14 (registers np t (succA A m) a d_r h (cFstA A cs) (cSndA A cs) pl) .norm
          (registers np t m a d_r h (cFstA A cs) (cSndA A cs) pl) := by
        rw [← RegisterLayout.write_2 np t (succA A m) a d_r h (cFstA A cs) (cSndA A cs) pl m]
        exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
      have h23 :
        SubExecA registerDAG (fun _ => .halt) A registerNode_22 (registers np t m a d_r h (cFstA A cs) (cSndA A cs) pl) (.cont 1)
          (registers np t m a d_r h c'' (succA A (cSndA A cs)) pl) := by
        rw [hc'']
        exact dagNd_22_step_succA hPA np t m a d_r h c'' (cSndA A cs) pl
      have hloop := subReachesRegsA_nodeLoop hPA hdec2 h23 hsub hloc
      have ih' := ih (cPairA A c'' (succA A (cSndA A cs))) (by
        simpa [cFstA, cSndA, pa_cUnpair_cPair hPA] using hle'')
      simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
      have hsub_eq : subA A (cFstA A cs) (succA A m) = subA A c'' m := by
        rw [hc'']
        have hs1 : addA A (succA A m) (subA A c'' m) = succA A c'' := by
          rw [pa_succ_add hPA, pa_add_sub_of_le hle'']
        exact pa_sub_eq_of_add_eq hPA hs1
      have hadd_eq : addA A (succA A (cSndA A cs)) m = addA A (cSndA A cs) (succA A m) := by
        rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
      rw [hsub_eq, ← hadd_eq]
      exact subReachesRegsA_trans hPA hloop ih'

theorem dagNd_23_step_diag_reachesA (np t a d_r h pl : A)
    {pref : List Bool} {k₀ tgt : Fin registerDAG.size}
    (hsub : ProgramTree.subtree registerDAG pref = some registerNode_23)
    (hloc : registerDAG.locate pref 0 = some k₀.val)
    (_htgt : ProgramTree.exitTarget registerDAG pref .norm = some tgt) :
    ∀ c s2 k' r1 r2 : A,
      SubReachesRegsA A k₀ tgt
        (registers np t k' a d_r h (addA A (addA A c s2) (ofNatA A 1)) (zeroA A) pl)
        (registers np t (zeroA A) a d_r h r1 r2 pl) →
      SubReachesRegsA A k₀ tgt
        (registers np t (addA A k' (addA A c (ofNatA A 1))) a d_r h c s2 pl)
        (registers np t (zeroA A) a d_r h r1 r2 pl) := by
  intro c s2 k' r1 r2 hnext'
  have hP : Definable1 A (fun c => ∀ u : A,
      SubReachesRegsA A k₀ tgt
        (registers np t (cSndA A u) a d_r h (addA A (addA A c (cFstA A u)) (ofNatA A 1))
          (zeroA A) pl)
        (registers np t (zeroA A) a d_r h r1 r2 pl) →
      SubReachesRegsA A k₀ tgt
        (registers np t (addA A (cSndA A u) (addA A c (ofNatA A 1))) a d_r h c (cFstA A u) pl)
        (registers np t (zeroA A) a d_r h r1 r2 pl)) := by
    let fc : A → A := cFstA A
    let fu : A → A := cSndA A
    let fs2 : A → A := fun x => cFstA A (fu x)
    let fk' : A → A := fun x => cSndA A (fu x)
    have hfc : DefinableFun1 A fc := pa_definableFun1_cFst hPA
    have hfu : DefinableFun1 A fu := pa_definableFun1_cSnd hPA
    have hfs2 : DefinableFun1 A fs2 := pa_definableFun1_cFstA_f hPA hfu
    have hfk' : DefinableFun1 A fk' := pa_definableFun1_cSndA_f hPA hfu
    have h_next := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t) hfk'
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (pa_definableFun1_add_f (pa_definableFun1_add_f hfc hfs2) (DefinableFun1.const (ofNatA A 1)))
      (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const pl)
    have h_cur := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t)
      (pa_definableFun1_add_f hfk' (pa_definableFun1_add_f hfc (DefinableFun1.const (ofNatA A 1))))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      hfc hfs2 (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const r1) (DefinableFun1.const r2) (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (h_next.imp h_cur)
  have hmain := (pa_induction hPA hP ?_ ?_) c (cPairA A s2 k')
  · simp only [cFstA, cSndA, pa_cUnpair_cPair hPA] at hmain
    exact hmain hnext'
  · intro u hnx
    have hadd_eq : addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1)) = succA A (cSndA A u) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]
    have hdec2 : SubExecA registerDAG (fun _ => .halt) A registerNode_14
        (registers np t (addA A (cSndA A u) (addA A (zeroA A) (ofNatA A 1))) a d_r h (zeroA A)
          (cFstA A u) pl) .norm
        (registers np t (cSndA A u) a d_r h (zeroA A) (cFstA A u) pl) := by
      rw [hadd_eq,
        ← RegisterLayout.write_2 np t (succA A (cSndA A u)) a d_r h (zeroA A) (cFstA A u) pl
        (cSndA A u)]
      exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
    have h23 := dagNd_22_step_zeroA hPA np t (cSndA A u) a d_r h (cFstA A u) pl
    have hsuc_eq : succA A (cFstA A u) = addA A (addA A (zeroA A) (cFstA A u)) (ofNatA A 1) := by
      rw [pa_zero_add hPA, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
        (basicLaws_of_model hPA).add_zero]
    rw [hsuc_eq] at h23
    have hloop := subReachesRegsA_nodeLoop hPA hdec2 h23 hsub hloc
    exact subReachesRegsA_trans hPA hloop hnx
  · intro m ih u hnx
    have hadd_eq : addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1)) =
        succA A (addA A (cSndA A u) (addA A m (ofNatA A 1))) := by
      rw [pa_succ_add hPA, (basicLaws_of_model hPA).add_succ]
    have hdec2 : SubExecA registerDAG (fun _ => .halt) A registerNode_14
        (registers np t (addA A (cSndA A u) (addA A (succA A m) (ofNatA A 1))) a d_r h (succA A m)
          (cFstA A u) pl) .norm
        (registers np t (addA A (cSndA A u) (addA A m (ofNatA A 1))) a d_r h (succA A m)
          (cFstA A u) pl) := by
      rw [hadd_eq,
        ← RegisterLayout.write_2 np t (succA A (addA A (cSndA A u) (addA A m (ofNatA A 1))))
        a d_r h (succA A m) (cFstA A u) pl (addA A (cSndA A u) (addA A m (ofNatA A 1)))]
      exact subExecA_decSucc (root := registerDAG) (wellFormed := registerDAG_wellFormed) (depths := registerDAG_depths) hPA rfl
    have h23 :=
      dagNd_22_step_succA hPA np t (addA A (cSndA A u) (addA A m (ofNatA A 1))) a d_r h m
      (cFstA A u) pl
    have hloop := subReachesRegsA_nodeLoop hPA hdec2 h23 hsub hloc
    let u' := cPairA A (succA A (cFstA A u)) (cSndA A u)
    have hcs' : addA A m (succA A (cFstA A u)) = addA A (succA A m) (cFstA A u) := by
      rw [(basicLaws_of_model hPA).add_succ, pa_succ_add hPA]
    have ih' := ih u' (by
      simp only [u', cFstA, cSndA, pa_cUnpair_cPair hPA] at hnx hcs' ⊢
      rw [hcs']
      exact hnx)
    simp only [u', cFstA, cSndA, pa_cUnpair_cPair hPA] at ih'
    exact subReachesRegsA_trans hPA hloop ih'

theorem dagNd_23_diagA (np t a d_r h pl : A) (w : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_23 (registers np t w a d_r h (zeroA A) (zeroA A) pl) .norm
      (registers np t (zeroA A) a d_r h (fstC A w) (sndC A w) pl) := by
  let x := fstC A w
  let y := sndC A w
  have hw_eq : w = pairC A x y := (pa_pairC_unpairC hPA w).symm
  have hxy : addA A (triA A (addA A x y)) y = w := by
    rw [hw_eq, pairC, cPairA, pa_add_comm hPA y x]
  intro pref k₀ hsub hloc tgt htgt
  rw [← subReachesRegsA_iff hPA]
  have hP : Definable1 A (fun t_rem => ∀ d : A, addA A d t_rem = addA A x y →
      SubReachesRegsA A k₀ tgt
        (registers np t (addA A (subA A (triA A (addA A x y)) (triA A d)) y) a d_r h d (zeroA A) pl)
        (registers np t (zeroA A) a d_r h x y pl)) := by
    let ft : A → A := cFstA A
    let fd : A → A := cSndA A
    have hft : DefinableFun1 A ft := pa_definableFun1_cFst hPA
    have hfd : DefinableFun1 A fd := pa_definableFun1_cSnd hPA
    have heq := Definable1.eq_const_right (c := addA A x y) (pa_definableFun1_add_f hfd hft)
    have hr := pa_definable1_subReachesRegsA hPA k₀ tgt
      (DefinableFun1.const np) (DefinableFun1.const t)
      (pa_definableFun1_add_f
        (pa_definableFun1_sub_f hPA (DefinableFun1.const (triA A (addA A x y)))
          (pa_definableFun1_tri_f hPA hfd))
        (DefinableFun1.const y))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      hfd (DefinableFun1.const (zeroA A)) (DefinableFun1.const pl)
      (DefinableFun1.const np) (DefinableFun1.const t) (DefinableFun1.const (zeroA A))
      (DefinableFun1.const a) (DefinableFun1.const d_r) (DefinableFun1.const h)
      (DefinableFun1.const x) (DefinableFun1.const y) (DefinableFun1.const pl)
    exact pa_definable1_all' hPA (heq.imp hr)
  have hmain := (pa_induction hPA hP ?_ ?_) (addA A x y) (zeroA A) (pa_zero_add hPA _)
  · simpa [pa_tri_zero hPA, pa_sub_zero hPA, hxy] using hmain
  · intro d hd
    rw [(basicLaws_of_model hPA).add_zero] at hd
    rw [hd, pa_sub_eq_of_add_eq hPA ((basicLaws_of_model hPA).add_zero (triA A (addA A x y))), pa_zero_add hPA]
    have hle : leA A y (addA A x y) := ⟨x, by rw [pa_add_comm hPA]⟩
    have h24le := dagNd_23_leA hPA np t a d_r h pl y (addA A x y) (zeroA A) hle
    have hsub_xy : subA A (addA A x y) y = x := pa_sub_eq_of_add_eq hPA (pa_add_comm hPA y x)
    rw [hsub_xy, pa_zero_add hPA] at h24le
    exact subReachesRegsA_of_subExecA hPA h24le hsub hloc htgt
  · intro m ih d hd
    have hd_succ : addA A (succA A d) m = addA A x y := by
      rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ]; exact hd
    have hle_succ : leA A (succA A d) (addA A x y) := ⟨m, hd_succ⟩
    have htri_le : leA A (triA A (succA A d)) (triA A (addA A x y)) := pa_tri_mono hPA hle_succ
    let rem := subA A (triA A (addA A x y)) (triA A (succA A d))
    have htri_sum : addA A (triA A (succA A d)) rem = triA A (addA A x y) :=
      pa_add_sub_of_le htri_le
    have hsub_d : subA A (triA A (addA A x y)) (triA A d) = addA A (succA A d) rem := by
      apply pa_sub_eq_of_add_eq hPA
      rw [← htri_sum, pa_tri_succ hPA, pa_add_assoc hPA]
    have hk_eq : addA A (subA A (triA A (addA A x y)) (triA A d)) y =
        addA A (addA A rem y) (addA A d (ofNatA A 1)) := by
      have hsuc : succA A d = addA A d (ofNatA A 1) := by
        rw [show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
      rw [hsub_d, hsuc, pa_add_assoc hPA, pa_add_comm hPA (addA A d (ofNatA A 1)) (addA A rem y)]
    have hih : SubReachesRegsA A k₀ tgt
        (registers np t (addA A rem y) a d_r h (addA A (addA A d (zeroA A)) (ofNatA A 1))
          (zeroA A) pl)
        (registers np t (zeroA A) a d_r h x y pl) := by
      have hs1 : addA A (addA A d (zeroA A)) (ofNatA A 1) = succA A d := by
        rw [(basicLaws_of_model hPA).add_zero, show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ,
          (basicLaws_of_model hPA).add_zero]
      rw [hs1]
      exact ih (succA A d) hd_succ
    rw [hk_eq]
    exact dagNd_23_step_diag_reachesA hPA np t a d_r h pl hsub hloc htgt d (zeroA A)
      (addA A rem y) x y hih

theorem dagNd_26_runsA (np t w a d h pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_26 (registers np t w a d h (zeroA A) (zeroA A) pl) .norm
      (registers np t (sndC A w) a d h (fstC A w) (zeroA A) pl) := by
  have h24 := dagNd_23_diagA hPA np t a d h pl w
  have h26 := dagNd_25_runsA hPA np t a d h (fstC A w) pl (zeroA A) (sndC A w)
  rw [pa_zero_add hPA] at h26
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h24 h26

theorem dagNd_29_runsA (np t w a d pl : A) :
    SubExecA registerDAG (fun _ => .halt) A registerNode_29 (registers np t w a d (zeroA A) (zeroA A) (zeroA A) pl) .norm
      (registers np t (sndC A w) a d (fstC A w) (zeroA A) (zeroA A) pl) := by
  have h27 := dagNd_26_runsA hPA np t w a d (zeroA A) pl
  have h29 := dagNd_28_runsA hPA np t (sndC A w) a d pl (zeroA A) (fstC A w) (zeroA A)
  rw [pa_zero_add hPA] at h29
  exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA h27 h29

theorem dagNd_30_runsA (np t w a d h s1 pl : A) :
    (h = s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_30 (registers np t w a d h s1 (zeroA A) pl) .halt
      (registers np t w a d (zeroA A) (zeroA A) (zeroA A) pl)) ∧
    (h ≠ s1 → SubExecA registerDAG (fun _ => .halt) A registerNode_30 (registers np t w a d h s1 (zeroA A) pl) .norm
      (registers np t (sndC A w) a d (fstC A w) (zeroA A) (zeroA A) pl)) := by
  constructor
  · intro heq
    exact subExecA_nodeLeftHalt (root := registerDAG) (subExecA_nodeSeqHalt (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA
      ((dagNd_11_runsA hPA np t w a d h s1 (zeroA A) pl).1 heq) (subExecA_halt (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA _))
  · intro hne
    exact subExecA_nodeSeqNorm (root := registerDAG) (wellFormed := registerDAG_wellFormed) hPA
      (subExecA_nodeLeftBrk1 (root := registerDAG) ((dagNd_11_runsA hPA np t w a d h s1 (zeroA A) pl).2 hne))
      (dagNd_29_runsA hPA np t w a d pl)


end RecordDAGA

end Berkeley_279.Search.ArithmeticTree
