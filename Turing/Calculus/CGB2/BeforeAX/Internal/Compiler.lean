module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Words
public import Turing.Calculus.CGB2.BeforeAX.Internal.Definability
public import Turing.Calculus.CGB2.Proof.Renaming
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1
open Turing.Calculus.CGB2.Proof
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {E : ExtraAxioms A}
include hPA

/-- A compiled prefix preserves both successful and halting continuations. -/
def Continues (E : ExtraAxioms A) (tail word : A) (start next : CMemA A) : Prop :=
  ∀ finish, TailOutcome E tail next finish → TailOutcome E word start finish

theorem all_defined {R : A → A → Prop}
    (defined : Definable1 A (fun z => R (cFstA A z) (cSndA A z))) :
    Definable1 A (fun x => ∀ y, R x y) :=
  Definable1.all (Definable2.of_pair hPA defined)

theorem continuation_defined {ftail fword : A → A} {start next : A → CMemA A}
    (ht : DefinableFun1 A ftail) (hw : DefinableFun1 A fword)
    (hs : DefinableFun1 A (fun x => encodeCMemA A (start x)))
    (hn : DefinableFun1 A (fun x => encodeCMemA A (next x))) :
    Definable1 A (fun x => Continues E (ftail x) (fword x) (start x) (next x)) := by
  have fst := pa_definableFun1_cFst hPA
  have snd := pa_definableFun1_cSnd hPA
  have stopped := (tailExecNone_defined hPA E ht hn).imp (tailExecNone_defined hPA E hw hs)
  have successBody := ((tailExecSome_defined hPA E (ht.comp fst) (hn.comp fst) snd).or
    (tailExecNone_defined hPA E (ht.comp fst) (hn.comp fst))).imp
    ((tailExecSome_defined hPA E (hw.comp fst) (hs.comp fst) snd).or
    (tailExecNone_defined hPA E (hw.comp fst) (hs.comp fst)))
  have succeeds := all_defined hPA (R := fun x z =>
    TailRunsTo E (ftail x) (next x) (decodeCMemA A z) →
    TailRunsTo E (fword x) (start x) (decodeCMemA A z))
    (by simpa only [TailRunsTo, pa_decodeCMemA_encode hPA] using successBody)
  apply Definable1.equiv (fun x => ?_) (stopped.and succeeds)
  simp only [pa_decodeCMemA_encode hPA]
  change (∀ finish, TailOutcome E (ftail x) (next x) finish → TailOutcome E (fword x) (start x) finish) ↔
    (TailExecNone E (ftail x) (next x) → TailExecNone E (fword x) (start x)) ∧
    ∀ z, TailRunsTo E (ftail x) (next x) (decodeCMemA A z) → TailRunsTo E (fword x) (start x) (decodeCMemA A z)
  constructor
  · intro run
    exact ⟨run none, fun z => run (some (decodeCMemA A z))⟩
  · rintro ⟨stopped, success⟩ finish
    cases finish with
    | none => exact stopped
    | some final => simpa only [TailOutcome, pa_decodeCMemA_encode hPA] using success (encodeCMemA A final)

/-- Pop an internally finite stack segment. -/
def Drops (E : ExtraAxioms A) (k : A) : Prop :=
  ∀ tail, ∃ word, ∀ W' W t h, IsStackExt A k W' W →
    ∃ h', Continues E tail word ⟨t, W', zeroA A, h⟩ ⟨t, W, zeroA A, h'⟩

/-- Compilation is uniform in the continuation and the pre-existing stack.
Only the number of newly retained stack cells is fixed by the proof. -/
def Compiles (E : ExtraAxioms A) (formula : A) : Prop :=
  ∃ k, ∀ tail, ∃ word, ∀ W, ∃ out h,
    IsStackExt A k out W ∧
    Continues E tail word ⟨zeroA A, W, zeroA A, zeroA A⟩ ⟨formula, out, zeroA A, h⟩

theorem memory_defined {ft fw fd fh : A → A}
    (ht : DefinableFun1 A ft) (hw : DefinableFun1 A fw)
    (hd : DefinableFun1 A fd) (hh : DefinableFun1 A fh) :
    DefinableFun1 A (fun x => encodeCMemA A ⟨ft x, fw x, fd x, fh x⟩) :=
  pair_defined hPA ht (pair_defined hPA hw (pair_defined hPA hd hh))

macro "compiler_definition" h:term : tactic => `(tactic|
  repeat' first
  | assumption
  | exact DefinableFun1.id
  | exact DefinableFun1.const _
  | apply continuation_defined $h
  | apply pa_definable1_isStackExt $h
  | apply all_defined $h
  | apply pa_definable1_ex $h
  | apply Definable1.and
  | apply Definable1.imp
  | apply memory_defined $h
  | apply pair_defined $h
  | apply fst_defined $h
  | apply snd_defined $h)

theorem drops_defined : Definable1 A (Drops E) := by
  unfold Drops
  compiler_definition hPA

theorem compiles_defined : Definable1 A (Compiles E) := by
  unfold Compiles
  compiler_definition hPA

theorem drops (k : A) : Drops E k := by
  apply pa_induction hPA (drops_defined hPA)
  · intro tail
    refine ⟨tail, fun W' W t h ext => ?_⟩
    obtain ⟨c, d, first, _, last⟩ := ext
    have same : W' = W := first.symm.trans last
    subst same
    exact ⟨h, fun _ continuation => continuation⟩
  · intro k ih tail
    obtain ⟨word, run⟩ := ih (popWord tail)
    refine ⟨word, fun W' W t h ext => ?_⟩
    obtain ⟨c, d, first, steps, last⟩ := ext
    let middle := betaA A c d k
    have below : ltA A k (succA A k) := ⟨zeroA A, by rw [pa_add_succ hPA, pa_add_zero hPA]⟩
    have initial : IsStackExt A k W' middle :=
      ⟨c, d, first, fun i hi => steps i (pa_lt_trans hPA hi below), rfl⟩
    have endStack : W = sndC A middle := by rw [← last, steps k below]
    obtain ⟨middleH, prefixRun⟩ := run W' middle t h initial
    refine ⟨fstC A middle, fun finish continuation => prefixRun finish ?_⟩
    have popped := popWord_runs hPA (d := zeroA A) (h := middleH) continuation
    rw [endStack, pa_pairC_unpairC hPA] at popped
    exact popped

theorem retrieve (k tail : A) : ∃ word, ∀ W' x W t h,
    IsStackExt A k W' (pairC A x W) →
    Continues E tail word ⟨t, W', zeroA A, h⟩ ⟨t, W, zeroA A, x⟩ := by
  obtain ⟨word, run⟩ := drops (E := E) hPA k (popWord tail)
  refine ⟨word, fun W' x W t h ext => ?_⟩
  obtain ⟨h', next⟩ := run W' (pairC A x W) t h ext
  exact fun finish continuation => next finish (popWord_runs hPA continuation)

theorem compiles_zero : Compiles E (zeroA A) :=
  ⟨zeroA A, fun tail => ⟨tail, fun W => ⟨W, zeroA A, pa_isStackExt_zero hPA W, fun _ run => run⟩⟩⟩

theorem compiles_selected (a d h u : A) (below : leA A u d) (n : ℕ)
    (formula register : A) (leftovers : List A)
    (select : ∀ W, shiftMemoryRep n (emitted E a d h u W) =
      ⟨formula, leftovers.foldr (pairC A) W, zeroA A, register⟩) : Compiles E formula := by
  refine ⟨ofNatA A leftovers.length, fun tail => ?_⟩
  obtain ⟨word, run⟩ := emit_runs (E := E) hPA a d h u below (cWordShiftRepA A n tail)
  refine ⟨word, fun W => ⟨leftovers.foldr (pairC A) W, register, stack_extension hPA leftovers W, ?_⟩⟩
  intro finish continuation
  apply run W finish
  apply shifts_runs hPA n
  simpa only [select W] using continuation

theorem compiles_a16 (a d h : A) : Compiles E (cAxA16SwA A a d h) := by
  apply compiles_selected hPA a d h (zeroA A) (pa_zero_le hPA d) 2 _ (cAxA5'SwA A a d h)
    [cAxA2SwA A d h, cAxA7SwA A a d h (zeroA A), cQSwA A (zeroA A) (zeroA A),
     E.fourth, E.third, E.second, E.first, zeroA A]
  intro W
  simp only [shiftMemoryRep, shiftMemory, emitted, List.foldr_cons, List.foldr_nil,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem compiles_a5 (a d h : A) : Compiles E (cAxA5'SwA A a d h) := by
  apply compiles_selected hPA a d h (zeroA A) (pa_zero_le hPA d) 3 _ (cAxA2SwA A d h)
    [cAxA7SwA A a d h (zeroA A), cQSwA A (zeroA A) (zeroA A), E.fourth, E.third, E.second, E.first, zeroA A]
  intro W
  simp only [shiftMemoryRep, shiftMemory, emitted, List.foldr_cons, List.foldr_nil,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem compiles_a2 (d h : A) : Compiles E (cAxA2SwA A d h) := by
  apply compiles_selected hPA (zeroA A) d h (zeroA A) (pa_zero_le hPA d) 4 _
    (cAxA7SwA A (zeroA A) d h (zeroA A))
    [cQSwA A (zeroA A) (zeroA A), E.fourth, E.third, E.second, E.first, zeroA A]
  intro W
  simp only [shiftMemoryRep, shiftMemory, emitted, List.foldr_cons, List.foldr_nil,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem compiles_a7 (a d h u : A) (below : leA A u d) : Compiles E (cAxA7SwA A a d h u) := by
  apply compiles_selected hPA a d h u below 5 _ (cQSwA A u (zeroA A))
    [E.fourth, E.third, E.second, E.first, zeroA A]
  intro W
  simp only [shiftMemoryRep, shiftMemory, emitted, List.foldr_cons, List.foldr_nil,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem compiles_gate (a d h : A) (ad : a ≠ d) (ah : a ≠ h) : Compiles E (cAxGSwA A a d h) := by
  apply compiles_selected hPA a d h (zeroA A) (pa_zero_le hPA d) 0 _ (zeroA A)
    [cAxA16SwA A a d h, cAxA5'SwA A a d h, cAxA2SwA A d h, cAxA7SwA A a d h (zeroA A),
     cQSwA A (zeroA A) (zeroA A), E.fourth, E.third, E.second, E.first, zeroA A]
  intro W
  dsimp only [shiftMemoryRep, emitted]
  rw [ite_eq_left (show a ≠ d ∧ a ≠ h from ⟨ad, ah⟩)]

theorem compiles_first : Compiles E E.first := by
  apply compiles_selected hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A)
    (pa_le_refl hPA _) 10 _ (zeroA A) []
  intro W
  simp only [shiftMemoryRep, shiftMemory, emitted, List.foldr_cons, List.foldr_nil,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem compiles_second : Compiles E E.second := by
  apply compiles_selected hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A)
    (pa_le_refl hPA _) 9 _ E.first [zeroA A]
  intro W
  simp only [shiftMemoryRep, shiftMemory, emitted, List.foldr_cons, List.foldr_nil,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem compiles_third : Compiles E E.third := by
  apply compiles_selected hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A)
    (pa_le_refl hPA _) 8 _ E.second [E.first, zeroA A]
  intro W
  simp only [shiftMemoryRep, shiftMemory, emitted, List.foldr_cons, List.foldr_nil,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem compiles_fourth : Compiles E E.fourth := by
  apply compiles_selected hPA (zeroA A) (zeroA A) (zeroA A) (zeroA A)
    (pa_le_refl hPA _) 7 _ E.third [E.second, E.first, zeroA A]
  intro W
  simp only [shiftMemoryRep, shiftMemory, emitted, List.foldr_cons, List.foldr_nil,
    pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem compiles_mp (reset : E.first ≠ cISwA A E.second (zeroA A)) {a b : A}
    (implication : Compiles E (cISwA A a b)) (antecedent : Compiles E a) : Compiles E b := by
  obtain ⟨k1, compile1⟩ := implication
  obtain ⟨k2, compile2⟩ := antecedent
  refine ⟨k1, fun tail => ?_⟩
  let endWord := cConsCmdA A (.mp b) (pushWord (cWordShiftRepA A 2 tail))
  obtain ⟨getWord, getRun⟩ := retrieve (E := E) hPA k2 endWord
  obtain ⟨word2, run2⟩ := compile2 getWord
  obtain ⟨word1, run1⟩ := compile1 (pushWord word2)
  refine ⟨word1, fun W => ?_⟩
  obtain ⟨W1, h1, ext1, next1⟩ := run1 W
  obtain ⟨W2, h2, ext2, next2⟩ := run2 (pairC A (cISwA A a b) W1)
  refine ⟨W1, zeroA A, ext1, fun finish continuation => next1 finish ?_⟩
  apply pushWord_runs hPA reset
  apply next2 finish
  apply getRun W2 (cISwA A a b) W1 a h2 ext2 finish
  have cleared := resetWord_runs hPA reset (d := b) continuation
  simpa only [endWord, pa_zero_add hPA] using
    outcome_mp_eq hPA (t := a) (d := zeroA A) (x := b) (w := W1)
      (by simpa only [pa_zero_add hPA] using cleared)

theorem compiles_gen (reset : E.first ≠ cISwA A E.second (zeroA A))
    (d : A) {p : A} (proof : Compiles E p) : Compiles E (cQSwA A d p) := by
  classical
  let axVar := if d = zeroA A then ofNatA A 1 else zeroA A
  have distinct : axVar ≠ d := by
    dsimp only [axVar]
    split_ifs with same
    · rw [same]
      exact pa_succ_ne_zero hPA (zeroA A)
    · exact Ne.symm same
  obtain ⟨k, compile⟩ := proof
  refine ⟨k, fun tail => ?_⟩
  let clean := popWord (popWord (popWord (popWord tail)))
  let afterAX := cWordShiftRepA A 6 clean
  let afterPush := cConsCmdA A (.mp d)
    (cConsCmdA A .shift (cConsCmdA A (.ax axVar (zeroA A) (zeroA A)) afterAX))
  obtain ⟨word, run⟩ := compile (pushWord afterPush)
  refine ⟨word, fun W => ?_⟩
  obtain ⟨out, h, ext, next⟩ := run W
  refine ⟨out, zeroA A, ext, fun finish continuation => next finish ?_⟩
  apply pushWord_runs hPA reset
  apply outcome_mp_ne hPA (t := zeroA A) (d := zeroA A) (h := zeroA A) (x := d)
    (zero_ne_imp hPA _ _)
  rw [pa_zero_add hPA]
  apply outcome_shift hPA
  apply tail_ax hPA (by simpa only [pa_add_zero hPA] using distinct)
  simp only [pa_add_zero hPA, List.foldr_cons, List.foldr_nil]
  dsimp only [afterAX, cWordShiftRepA]
  iterate 6 apply outcome_shift hPA
  dsimp only [clean]
  iterate 4 apply popWord_runs hPA
  exact continuation

theorem compiles_proof (reset : E.first ≠ cISwA A E.second (zeroA A))
    {p : A} (proof : CProofA A p) : Compiles E (swA A hPA p) :=
  cProof_eliminate_sw hPA (compiles_defined hPA) {
    zero := compiles_zero hPA
    a16 := compiles_a16 hPA
    a5 := compiles_a5 hPA
    a2 := compiles_a2 hPA
    a7 := compiles_a7 hPA
    gate := compiles_gate hPA
    mp := compiles_mp hPA reset
    gen := compiles_gen hPA reset } proof

theorem compiles_discharge (reset : E.first ≠ cISwA A E.second (zeroA A))
    (premises : List A) {conclusion : A}
    (axioms : ∀ p ∈ premises, Compiles E p)
    (proof : Compiles E (premises.foldr (cISwA A) conclusion)) : Compiles E conclusion := by
  induction premises with
  | nil => exact proof
  | cons p ps ih =>
    exact ih (fun q hq => axioms q (List.mem_cons_of_mem p hq))
      (compiles_mp hPA reset proof (axioms p (List.mem_cons_self)))

/-- A compiled contradiction yields one model-valued word which halts from
every initial memory. This is the interface needed by fair enumeration. -/
theorem halting_word (reset : E.first ≠ cISwA A E.second (zeroA A))
    (proof : Compiles E (ofNatA A 1)) : ∃ word, ∀ m, TailExecNone E word m := by
  obtain ⟨k, compile⟩ := proof
  let haltTail := pushWord (cWordShiftRepA A 2 (zeroA A))
  have haltAfter (out h : A) : TailOutcome E haltTail ⟨ofNatA A 1, out, zeroA A, h⟩ none := by
    apply pushWord_runs hPA reset
    apply outcome_shift hPA
    apply tail_none_stop hPA
    simp [stepPl, pa_cDecodeStepA_wrapCmd hPA, stepCmd, cStepCmdA, pa_zero_add hPA]
  obtain ⟨word, run⟩ := compile haltTail
  refine ⟨pushWord word, fun m => ?_⟩
  obtain ⟨out, h, _, next⟩ := run (pairC A m.t m.w)
  exact pushWord_runs hPA reset (finish := none) (next none (haltAfter out h))

theorem proof_halting_word (reset : E.first ≠ cISwA A E.second (zeroA A))
    (proof : CProofA A (ofNatA A 1)) : ∃ word, ∀ m, TailExecNone E word m :=
  halting_word hPA reset (by simpa only [pa_swA_one hPA] using compiles_proof hPA reset proof)

end Turing.Calculus.CGB2.BeforeAX.Internal
