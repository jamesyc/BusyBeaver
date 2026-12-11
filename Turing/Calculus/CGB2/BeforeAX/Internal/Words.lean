module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Traces
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.Arithmetic.Model
open Turing.Calculus.CGB2.Proof
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {E : ExtraAxioms A}
include hPA

open Classical in
theorem tail_ax {a x y t w d h tail : A} {finish : Option (CMemA A)}
    (different : a ≠ addA A d x)
    (rest : TailOutcome E tail
      ⟨if a ≠ addA A d x ∧ a ≠ addA A h y then cAxGSwA A a (addA A d x) (addA A h y) else zeroA A,
       ([cAxA16SwA A a (addA A d x) (addA A h y), cAxA5'SwA A a (addA A d x) (addA A h y),
        cAxA2SwA A (addA A d x) (addA A h y), cAxA7SwA A a (addA A d x) (addA A h y) d,
        cQSwA A d h] ++ E.entries ++ [t]).foldr (pairC A) w,
       zeroA A, zeroA A⟩ finish) :
    TailOutcome E (cConsCmdA A (.ax a x y) tail) ⟨t, w, d, h⟩ finish := by
  apply outcome_cmd hPA (rest := rest)
  · intro a' x' y' same
    cases same
    exact different
  · simp only [stepCmd, cStepCmdA, List.foldr_append, List.foldr_cons, List.foldr_nil, prepend_pair]
    rfl

theorem zero_ne_add_one (d : A) : zeroA A ≠ addA A d (ofNatA A 1) := by
  rw [show ofNatA A 1 = succA A (zeroA A) from rfl, (basicLaws_of_model hPA).add_succ, (basicLaws_of_model hPA).add_zero]
  exact ((basicLaws_of_model hPA).succ_ne_zero d).symm

/-- A prefix-specific executable reset. Its single semantic obligation
saves the old top and clears the working registers for every continuation. -/
structure Reset (E : ExtraAxioms A) where
  push : A → A
  runs {t w d h tail : A} {finish : Option (CMemA A)} :
    TailOutcome E tail ⟨zeroA A, pairC A t w, zeroA A, zeroA A⟩ finish →
      TailOutcome E (push tail) ⟨t, w, d, h⟩ finish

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

theorem shiftMemoryRep_prefix (xs : List A) (t h x y w d : A) :
    shiftMemoryRep (xs.length + 2)
      ⟨t, (xs ++ [x, y]).foldr (pairC A) w, d, h⟩ = ⟨x, w, d, y⟩ := by
  induction xs generalizing t h with
  | nil => simp [shiftMemoryRep, shiftMemory, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
  | cons p ps ih =>
    simpa only [List.length_cons, Nat.add_right_comm, List.cons_append,
      List.foldr_cons, shiftMemoryRep, shiftMemory, pa_fstC_pairC hPA, pa_sndC_pairC hPA] using ih h p

/-- A finite prefix whose last two entries fail the MP0 comparison has a
uniform reset, with the number of shifts determined by its length. -/
noncomputable def Reset.ofSuffix (initial : List A) (antecedent hypothesis : A)
    (entries : E.entries = initial ++ [antecedent, hypothesis])
    (noncollision : hypothesis ≠ cISwA A antecedent (zeroA A)) : Reset E where
  push tail := cConsCmdA A (.ax (zeroA A) (ofNatA A 1) (zeroA A))
    (cWordShiftRepA A (E.entries.length + 5) (cConsCmdA A (.mp (zeroA A)) tail))
  runs := by
    classical
    intro t w d h tail finish rest
    apply tail_ax hPA (zero_ne_add_one hPA d)
    let xs := [cAxA16SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)),
      cAxA5'SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)),
      cAxA2SwA A (addA A d (ofNatA A 1)) (addA A h (zeroA A)),
      cAxA7SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)) d,
      cQSwA A d h] ++ initial
    have cleared : TailOutcome E (cConsCmdA A (.mp (zeroA A)) tail)
        ⟨antecedent, pairC A t w, zeroA A, hypothesis⟩ finish := by
      apply outcome_mp_ne hPA
      · simpa only [(basicLaws_of_model hPA).add_zero] using noncollision
      · simpa only [(basicLaws_of_model hPA).add_zero] using rest
    have shifted := shifts_runs (E := E) hPA (xs.length + 2)
      (m := ⟨if zeroA A ≠ addA A d (ofNatA A 1) ∧ zeroA A ≠ addA A h (zeroA A)
        then cAxGSwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)) else zeroA A,
        (xs ++ [antecedent, hypothesis]).foldr (pairC A) (pairC A t w), zeroA A, zeroA A⟩)
      (by rw [shiftMemoryRep_prefix hPA]; exact cleared)
    simpa [xs, entries, List.foldr_append, Nat.add_comm,
      Nat.add_left_comm, Nat.add_assoc] using shifted

/-- Remove one cell using a shift count computed from the prefix length. -/
noncomputable def popWord (E : ExtraAxioms A) (tail : A) : A :=
  cConsCmdA A (.ax (zeroA A) (ofNatA A 1) (zeroA A))
    (cWordShiftRepA A (E.entries.length + 7) tail)

theorem popWord_runs {t x w d h tail : A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail ⟨t, w, zeroA A, x⟩ finish) :
    TailOutcome E (popWord E tail) ⟨t, pairC A x w, d, h⟩ finish := by
  classical
  unfold popWord
  apply tail_ax hPA (zero_ne_add_one hPA d)
  apply shifts_runs hPA
  have shifted := shiftMemoryRep_prefix hPA
    ([cAxA16SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)),
      cAxA5'SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)),
      cAxA2SwA A (addA A d (ofNatA A 1)) (addA A h (zeroA A)),
      cAxA7SwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)) d,
      cQSwA A d h] ++ E.entries)
    (if zeroA A ≠ addA A d (ofNatA A 1) ∧ zeroA A ≠ addA A h (zeroA A)
      then cAxGSwA A (zeroA A) (addA A d (ofNatA A 1)) (addA A h (zeroA A)) else zeroA A)
    (zeroA A) t x w (zeroA A)
  simp only [List.foldr_append, List.foldr_cons, List.foldr_nil,
    List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
    Nat.add_comm, Nat.add_assoc] at shifted
  simpa only [List.foldr_append, List.foldr_cons, List.foldr_nil, shifted] using rest

theorem resetWord_runs (reset : Reset E)
    {t w d tail : A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail ⟨t, w, zeroA A, zeroA A⟩ finish) :
    TailOutcome E (reset.push (cWordShiftRepA A 2 tail))
      ⟨t, pairC A (zeroA A) w, d, zeroA A⟩ finish := by
  apply reset.runs
  exact outcome_shift hPA (outcome_shift hPA rest)

open Classical in
noncomputable def axOutput (E : ExtraAxioms A) (a x y : A) (m : CMemA A) : CMemA A :=
  ⟨if a ≠ addA A m.d x ∧ a ≠ addA A m.h y then cAxGSwA A a (addA A m.d x) (addA A m.h y) else zeroA A,
   ([cAxA16SwA A a (addA A m.d x) (addA A m.h y), cAxA5'SwA A a (addA A m.d x) (addA A m.h y),
    cAxA2SwA A (addA A m.d x) (addA A m.h y), cAxA7SwA A a (addA A m.d x) (addA A m.h y) m.d,
    cQSwA A m.d m.h] ++ E.entries ++ [m.t]).foldr (pairC A) m.w,
   zeroA A, zeroA A⟩

open Classical in
theorem tail_ax_padded {a x y tail : A} {m : CMemA A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail (axOutput E a x y m) finish) :
    TailOutcome E (cConsCmdA A (.ax a x y)
      (if a = addA A m.d x then pairC A (zeroA A) tail else tail)) m finish := by
  apply outcome_cons hPA (rest := rest)
  by_cases same : a = addA A m.d x
  · simp [stepPl, pa_cDecodeStepA_wrapCmd hPA, stepCmd, cStepCmdA, ExtraAxioms.pair_prepend,
      parsedOutput, same, axOutput, prepend, pa_fstC_pairC hPA, pa_sndC_pairC hPA]
  · simp [stepPl, pa_cDecodeStepA_wrapCmd hPA, stepCmd, cStepCmdA, ExtraAxioms.pair_prepend,
      parsedOutput, same, axOutput, prepend]

theorem zero_ne_imp (a b : A) : zeroA A ≠ cISwA A a b := by
  intro same
  unfold cISwA at same
  rw [show ofNatA A 4 = succA A (ofNatA A 3) from rfl, (basicLaws_of_model hPA).add_succ] at same
  exact (basicLaws_of_model hPA).succ_ne_zero _ same.symm

open Classical in
noncomputable def emitted (E : ExtraAxioms A) (a d h u W : A) : CMemA A :=
  ⟨if a ≠ d ∧ a ≠ h then cAxGSwA A a d h else zeroA A,
   ([cAxA16SwA A a d h, cAxA5'SwA A a d h, cAxA2SwA A d h, cAxA7SwA A a d h u,
    cQSwA A u (zeroA A)] ++ E.entries ++ [zeroA A]).foldr (pairC A) W,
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

theorem stack_tail_extension (xs : List A) (W : A) :
    IsStackExt A (ofNatA A xs.length)
      (sndC A ((xs ++ [zeroA A]).foldr (pairC A) W)) W := by
  cases xs with
  | nil => simpa [pa_sndC_pairC hPA, pa_ofNat_zero] using pa_isStackExt_zero hPA W
  | cons p ps =>
    have ext := stack_extension hPA (ps ++ [zeroA A]) W
    rw [List.length_append] at ext
    simpa only [List.cons_append, List.foldr_cons, pa_sndC_pairC hPA,
      List.length_cons, List.length_nil] using ext

end Turing.Calculus.CGB2.BeforeAX.Internal
