module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Arithmetic
public import Turing.Arithmetic.BetaTraces
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {E : ExtraAxioms A}
include hPA

theorem tail_refl (tail mem : A) : ∃ a b, TailReaches E (zeroA A) a b tail mem tail mem :=
  Turing.Arithmetic.BetaTraces.refl hPA (cPairA A tail mem)

theorem tail_trans {n a b k c d s m t u v w : A}
    (first : TailReaches E n a b s m t u) (second : TailReaches E k c d t u v w) :
    ∃ e f, TailReaches E (addA A n k) e f s m v w := Turing.Arithmetic.BetaTraces.trans hPA first second

theorem tail_some_zero (m : CMemA A) : TailExecSome E (zeroA A) m m := by
  obtain ⟨a, b, trace⟩ := tail_refl (E := E) hPA (zeroA A) (encodeCMemA A m)
  exact ⟨zeroA A, a, b, trace⟩

theorem tail_step {w tail : A} {m out : CMemA A} (step : stepPl E w m = some (tail, out)) :
    ∃ a b, TailReaches E (ofNatA A 1) a b (succA A w) (encodeCMemA A m) tail (encodeCMemA A out) := by
  apply Turing.Arithmetic.BetaTraces.single hPA
  refine ⟨w, by simp only [cFstA, pa_cUnpair_cPair hPA], ?_⟩
  simpa only [cFstA, cSndA, pa_cUnpair_cPair hPA, pa_decodeCMemA_encode hPA] using step

theorem tail_some_cons {w tail : A} {start mid finish : CMemA A}
    (step : stepPl E w start = some (tail, mid)) (rest : TailExecSome E tail mid finish) :
    TailExecSome E (succA A w) start finish := by
  obtain ⟨a, b, first⟩ := tail_step hPA step
  obtain ⟨n, c, d, second⟩ := rest
  obtain ⟨e, f, together⟩ := tail_trans hPA first second
  exact ⟨addA A (ofNatA A 1) n, e, f, together⟩

theorem tail_none_stop {w : A} {start : CMemA A} (step : stepPl E w start = none) :
    TailExecNone E (succA A w) start := by
  obtain ⟨a, b, trace⟩ := tail_refl (E := E) hPA (succA A w) (encodeCMemA A start)
  exact ⟨zeroA A, a, b, w, encodeCMemA A start, trace, by simpa only [pa_decodeCMemA_encode hPA] using step⟩

theorem tail_none_cons {w tail : A} {start mid : CMemA A}
    (step : stepPl E w start = some (tail, mid)) (rest : TailExecNone E tail mid) :
    TailExecNone E (succA A w) start := by
  obtain ⟨a, b, first⟩ := tail_step hPA step
  obtain ⟨n, c, d, lastWord, lastMem, second, stopped⟩ := rest
  obtain ⟨e, f, together⟩ := tail_trans hPA first second
  exact ⟨addA A (ofNatA A 1) n, e, f, lastWord, lastMem, together, stopped⟩

theorem tail_zero (m : CMemA A) : TailRunsTo E (zeroA A) m m := Or.inl (tail_some_zero hPA m)

theorem tail_cons {w tail : A} {start mid finish : CMemA A}
    (step : stepPl E w start = some (tail, mid)) (rest : TailRunsTo E tail mid finish) :
    TailRunsTo E (succA A w) start finish :=
  rest.elim (fun h => Or.inl (tail_some_cons hPA step h)) (fun h => Or.inr (tail_none_cons hPA step h))

theorem tail_cmd {cmd : CCmdA A} {tail : A} {start mid finish : CMemA A}
    (noFallthrough : ∀ a x y, cmd = .ax a x y → a ≠ addA A start.d x)
    (step : stepCmd E cmd start = some mid) (rest : TailRunsTo E tail mid finish) :
    TailRunsTo E (cConsCmdA A cmd tail) start finish := by
  apply tail_cons hPA (rest := rest)
  simp only [stepPl, pa_cDecodeStepA_wrapCmd hPA, step, Option.map_some]
  cases cmd with
  | shift | mp => rfl
  | ax a x y => simp only [parsedOutput, noFallthrough a x y rfl, ite_false]

theorem tail_shift {t x w d h tail : A} {finish : CMemA A}
    (rest : TailRunsTo E tail ⟨h, w, d, x⟩ finish) :
    TailRunsTo E (cConsCmdA A .shift tail) ⟨t, pairC A x w, d, h⟩ finish := by
  classical
  by_cases stopped : addA A t h = ofNatA A 1
  · apply Or.inr
    apply tail_none_stop hPA
    simp [stepPl, pa_cDecodeStepA_wrapCmd hPA, stepCmd, cStepCmdA, stopped]
  · apply tail_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
    simp [stepCmd, cStepCmdA, stopped, pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem tail_mp_eq {t w d x tail : A} {finish : CMemA A}
    (rest : TailRunsTo E tail ⟨addA A d x, pairC A (zeroA A) w, addA A d x, zeroA A⟩ finish) :
    TailRunsTo E (cConsCmdA A (.mp x) tail) ⟨t, w, d, cISwA A t (addA A d x)⟩ finish := by
  apply tail_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
  simp [stepCmd, cStepCmdA]

theorem tail_mp_ne {t w d h x tail : A} {finish : CMemA A}
    (different : h ≠ cISwA A t (addA A d x))
    (rest : TailRunsTo E tail ⟨zeroA A, w, addA A d x, zeroA A⟩ finish) :
    TailRunsTo E (cConsCmdA A (.mp x) tail) ⟨t, w, d, h⟩ finish := by
  apply tail_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
  simp [stepCmd, cStepCmdA, different]

/-- A continuation may request either a final memory or actual halting. The
halting case is retained separately, so compilation cannot lose it in a
disjunction with successful termination. -/
def TailOutcome (E : ExtraAxioms A) (tail : A) (start : CMemA A) : Option (CMemA A) → Prop
  | none => TailExecNone E tail start
  | some finish => TailRunsTo E tail start finish

omit hPA in
theorem outcome_halt {tail : A} {start : CMemA A} {finish : Option (CMemA A)}
    (stopped : TailExecNone E tail start) : TailOutcome E tail start finish := by
  cases finish with
  | none => exact stopped
  | some => exact Or.inr stopped

theorem outcome_cons {w tail : A} {start mid : CMemA A} {finish : Option (CMemA A)}
    (step : stepPl E w start = some (tail, mid)) (rest : TailOutcome E tail mid finish) :
    TailOutcome E (succA A w) start finish := by
  cases finish with
  | none => exact tail_none_cons hPA step rest
  | some => exact tail_cons hPA step rest

theorem outcome_cmd {cmd : CCmdA A} {tail : A} {start mid : CMemA A} {finish : Option (CMemA A)}
    (noFallthrough : ∀ a x y, cmd = .ax a x y → a ≠ addA A start.d x)
    (step : stepCmd E cmd start = some mid) (rest : TailOutcome E tail mid finish) :
    TailOutcome E (cConsCmdA A cmd tail) start finish := by
  apply outcome_cons hPA (rest := rest)
  simp only [stepPl, pa_cDecodeStepA_wrapCmd hPA, step, Option.map_some]
  cases cmd with
  | shift | mp => rfl
  | ax a x y => simp only [parsedOutput, noFallthrough a x y rfl, ite_false]

theorem outcome_shift {t x w d h tail : A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail ⟨h, w, d, x⟩ finish) :
    TailOutcome E (cConsCmdA A .shift tail) ⟨t, pairC A x w, d, h⟩ finish := by
  classical
  by_cases stopped : addA A t h = ofNatA A 1
  · apply outcome_halt
    apply tail_none_stop hPA
    simp [stepPl, pa_cDecodeStepA_wrapCmd hPA, stepCmd, cStepCmdA, stopped]
  · apply outcome_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
    simp [stepCmd, cStepCmdA, stopped, pa_fstC_pairC hPA, pa_sndC_pairC hPA]

theorem outcome_mp_eq {t w d x tail : A} {finish : Option (CMemA A)}
    (rest : TailOutcome E tail ⟨addA A d x, pairC A (zeroA A) w, addA A d x, zeroA A⟩ finish) :
    TailOutcome E (cConsCmdA A (.mp x) tail) ⟨t, w, d, cISwA A t (addA A d x)⟩ finish := by
  apply outcome_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
  simp [stepCmd, cStepCmdA]

theorem outcome_mp_ne {t w d h x tail : A} {finish : Option (CMemA A)}
    (different : h ≠ cISwA A t (addA A d x))
    (rest : TailOutcome E tail ⟨zeroA A, w, addA A d x, zeroA A⟩ finish) :
    TailOutcome E (cConsCmdA A (.mp x) tail) ⟨t, w, d, h⟩ finish := by
  apply outcome_cmd hPA (fun _ _ _ impossible => by cases impossible) (rest := rest)
  simp [stepCmd, cStepCmdA, different]

end Turing.Calculus.CGB2.BeforeAX.Internal
