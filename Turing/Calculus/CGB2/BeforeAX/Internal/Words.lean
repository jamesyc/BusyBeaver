module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Traces
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1
open Turing.Calculus.CGB2.Proof
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {E : ExtraAxioms A}
include hPA

open Classical in
theorem tail_ax {a x y t w d h tail : A} {finish : Option (CMemA A)}
    (different : a ≠ addA A d x)
    (rest : TailOutcome E tail
      ⟨if a ≠ addA A d x ∧ a ≠ addA A h y then cAxGSwA A a (addA A d x) (addA A h y) else zeroA A,
       [cAxA16SwA A a (addA A d x) (addA A h y), cAxA5'SwA A a (addA A d x) (addA A h y),
        cAxA2SwA A (addA A d x) (addA A h y), cAxA7SwA A a (addA A d x) (addA A h y) d,
        cQSwA A d h, E.fourth, E.third, E.second, E.first, t].foldr (pairC A) w,
       zeroA A, zeroA A⟩ finish) :
    TailOutcome E (cConsCmdA A (.ax a x y) tail) ⟨t, w, d, h⟩ finish := by
  apply outcome_cmd hPA (rest := rest)
  · intro a' x' y' same
    cases same
    exact different
  · simp only [stepCmd, prepend, cStepCmdA, List.foldr_cons, List.foldr_nil]
    rfl

theorem zero_ne_add_one (d : A) : zeroA A ≠ addA A d (ofNatA A 1) := by
  rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_add_succ hPA, pa_add_zero hPA]
  exact (pa_succ_ne_zero hPA d).symm

/-- Save the current formula and clear the three working registers. -/
noncomputable def pushWord (tail : A) : A :=
  cConsCmdA A (.ax (zeroA A) (ofNatA A 1) (zeroA A))
    (cWordShiftRepA A 9 (cConsCmdA A (.mp (zeroA A)) tail))

/-- Remove one stack cell, preserving the current formula. -/
noncomputable def popWord (tail : A) : A :=
  cConsCmdA A (.ax (zeroA A) (ofNatA A 1) (zeroA A)) (cWordShiftRepA A 11 tail)

theorem pushWord_runs (reset : E.first ≠ cISwA A E.second (zeroA A))
    {t w d h tail : A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail ⟨zeroA A, pairC A t w, zeroA A, zeroA A⟩ finish) :
    TailOutcome E (pushWord tail) ⟨t, w, d, h⟩ finish := by
  unfold pushWord cWordShiftRepA
  apply tail_ax hPA (zero_ne_add_one hPA d)
  simp only [List.foldr_cons, List.foldr_nil]
  iterate 9 apply outcome_shift hPA
  apply outcome_mp_ne hPA
  · simpa only [pa_add_zero hPA] using reset
  · simpa only [pa_add_zero hPA] using rest

theorem popWord_runs {t x w d h tail : A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail ⟨t, w, zeroA A, x⟩ finish) :
    TailOutcome E (popWord tail) ⟨t, pairC A x w, d, h⟩ finish := by
  unfold popWord cWordShiftRepA
  apply tail_ax hPA (zero_ne_add_one hPA d)
  simp only [List.foldr_cons, List.foldr_nil]
  iterate 11 apply outcome_shift hPA
  exact rest

theorem resetWord_runs (reset : E.first ≠ cISwA A E.second (zeroA A))
    {t w d tail : A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail ⟨t, w, zeroA A, zeroA A⟩ finish) :
    TailOutcome E (pushWord (cWordShiftRepA A 2 tail)) ⟨t, pairC A (zeroA A) w, d, zeroA A⟩ finish := by
  apply pushWord_runs hPA reset
  exact outcome_shift hPA (outcome_shift hPA rest)

noncomputable def shiftMemory (m : CMemA A) : CMemA A :=
  ⟨m.h, sndC A m.w, m.d, fstC A m.w⟩

noncomputable def shiftMemoryRep : ℕ → CMemA A → CMemA A
  | 0, m => m
  | n + 1, m => shiftMemoryRep n (shiftMemory m)

theorem shifts_runs (n : ℕ) {tail : A} {m : CMemA A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail (shiftMemoryRep n m) finish) :
    TailOutcome E (cWordShiftRepA A n tail) m finish := by
  induction n generalizing m with
  | zero => exact rest
  | succ n ih =>
    have next := ih rest
    cases m with
    | mk t w d h =>
      have result := outcome_shift hPA (t := t) next
      simpa only [cWordShiftRepA, pa_pairC_unpairC hPA] using result

open Classical in
noncomputable def axOutput (E : ExtraAxioms A) (a x y : A) (m : CMemA A) : CMemA A :=
  ⟨if a ≠ addA A m.d x ∧ a ≠ addA A m.h y then cAxGSwA A a (addA A m.d x) (addA A m.h y) else zeroA A,
   [cAxA16SwA A a (addA A m.d x) (addA A m.h y), cAxA5'SwA A a (addA A m.d x) (addA A m.h y),
    cAxA2SwA A (addA A m.d x) (addA A m.h y), cAxA7SwA A a (addA A m.d x) (addA A m.h y) m.d,
    cQSwA A m.d m.h, E.fourth, E.third, E.second, E.first, m.t].foldr (pairC A) m.w,
   zeroA A, zeroA A⟩

open Classical in
theorem tail_ax_padded {a x y tail : A} {m : CMemA A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail (axOutput E a x y m) finish) :
    TailOutcome E (cConsCmdA A (.ax a x y)
      (if a = addA A m.d x then pairC A (zeroA A) tail else tail)) m finish := by
  apply outcome_cons hPA (rest := rest)
  by_cases same : a = addA A m.d x
  · simp [stepPl, pa_cDecodeStepA_wrapCmd hPA, stepCmd, prepend, cStepCmdA,
      parsedOutput, same, axOutput, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
  · simp [stepPl, pa_cDecodeStepA_wrapCmd hPA, stepCmd, prepend, cStepCmdA,
      parsedOutput, same, axOutput]

theorem zero_ne_imp (a b : A) : zeroA A ≠ cISwA A a b := by
  intro same
  unfold cISwA at same
  rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, pa_add_succ hPA] at same
  exact pa_succ_ne_zero hPA _ same.symm

open Classical in
noncomputable def emitted (E : ExtraAxioms A) (a d h u W : A) : CMemA A :=
  ⟨if a ≠ d ∧ a ≠ h then cAxGSwA A a d h else zeroA A,
   [cAxA16SwA A a d h, cAxA5'SwA A a d h, cAxA2SwA A d h, cAxA7SwA A a d h u,
    cQSwA A u (zeroA A), E.fourth, E.third, E.second, E.first, zeroA A].foldr (pairC A) W,
   zeroA A, zeroA A⟩

/-- AX parameters are set arithmetically; padding handles its state dependent
parser fallthrough without placing a restriction on the chosen axiom. -/
theorem emit_runs (a d h u : A) (below : leA A u d) (tail : A) :
    ∃ word, ∀ W finish,
      TailOutcome E tail (emitted E a d h u W) finish →
      TailOutcome E word ⟨zeroA A, W, zeroA A, zeroA A⟩ finish := by
  classical
  obtain ⟨delta, sum⟩ := below
  refine ⟨cConsCmdA A (.mp u) (cConsCmdA A (.ax a delta h)
    (if a = addA A u delta then pairC A (zeroA A) tail else tail)), ?_⟩
  intro W finish rest
  have after : TailOutcome E tail (axOutput E a delta h ⟨zeroA A, W, u, zeroA A⟩) finish := by
    simpa only [axOutput, emitted, sum, pa_zero_add hPA] using rest
  have ax := tail_ax_padded hPA after
  apply outcome_mp_ne hPA (t := zeroA A) (w := W) (d := zeroA A) (h := zeroA A) (x := u)
    (zero_ne_imp hPA _ _)
  simpa only [pa_zero_add hPA] using ax

theorem stack_extension (xs : List A) (W : A) :
    IsStackExt A (ofNatA A xs.length) (xs.foldr (pairC A) W) W := by
  induction xs with
  | nil => exact pa_isStackExt_zero hPA W
  | cons x xs ih => exact pa_isStackExt_cons hPA x ih

end Turing.Calculus.CGB2.BeforeAX.Internal
