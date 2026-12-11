module
public import Turing.Calculus.CGB2.Proof.Elimination
public import Turing.Calculus.CGB2.BeforeAX.Axioms
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.Arithmetic.Model
open Turing.Calculus.CGB2.Proof

variable {A : Type} [L_arith.Structure A]

noncomputable def prepend (E : ExtraAxioms A) (m : CMemA A) : CMemA A :=
  let prepared := E.prepend (pairC A) m.t m.w
  ⟨prepared.1, prepared.2, m.d, m.h⟩

@[simp] theorem prepend_pair (E : ExtraAxioms A) (m : CMemA A) :
    pairC A (prepend E m).t (prepend E m).w =
      E.entries.foldr (pairC A) (pairC A m.t m.w) :=
  E.pair_prepend (pairC A) m.t m.w

noncomputable def stepCmd (E : ExtraAxioms A) (cmd : CCmdA A) (m : CMemA A) : Option (CMemA A) :=
  match cmd with
  | .ax a x y => cStepCmdA A (.ax a x y) (prepend E m)
  | _ => cStepCmdA A cmd m

open Classical in
noncomputable def parsedOutput (cmd : CCmdA A) (tail : A) (m out : CMemA A) : A × CMemA A :=
  match cmd with
  | .ax a x _ =>
    if a = addA A m.d x then (sndC A tail, ⟨zeroA A, out.w, fstC A tail, zeroA A⟩)
    else (tail, out)
  | _ => (tail, out)

noncomputable def stepPl (E : ExtraAxioms A) (code : A) (m : CMemA A) : Option (A × CMemA A) :=
  (stepCmd E (cDecodeStepA A code).1 m).map (parsedOutput (cDecodeStepA A code).1 (cDecodeStepA A code).2 m)

open Classical in
noncomputable def enumStep (E : ExtraAxioms A) (st : CStoreA A) : Option (CStoreA A) :=
  (stepPl E (if st.pl = zeroA A then pairC A (zeroA A) st.np else subA A st.pl (ofNatA A 1)) st.mem).map
    (fun result => ⟨if st.pl = zeroA A then succA A st.np else st.np, result.1, result.2⟩)

noncomputable def StepCode (E : ExtraAxioms A) (s t : A) : Prop :=
  enumStep E (decodeCStoreA A s) = some (decodeCStoreA A t)

noncomputable def Reaches (E : ExtraAxioms A) (k a b : A) (start finish : CStoreA A) : Prop :=
  betaA A a b (zeroA A) = encodeCStoreA A start ∧
  (∀ i, ltA A i k → StepCode E (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b k = encodeCStoreA A finish

def Halts (E : ExtraAxioms A) : Prop :=
  ∃ (k a b : A) (finish : CStoreA A), Reaches E k a b (cInitStoreA A) finish ∧ enumStep E finish = none

noncomputable def TailStepCode (E : ExtraAxioms A) (s t : A) : Prop :=
  ∃ w, cFstA A s = succA A w ∧ stepPl E w (decodeCMemA A (cSndA A s)) =
    some (cFstA A t, decodeCMemA A (cSndA A t))

noncomputable def TailReaches (E : ExtraAxioms A) (k a b tail mem lastTail lastMem : A) : Prop :=
  betaA A a b (zeroA A) = cPairA A tail mem ∧
  (∀ i, ltA A i k → TailStepCode E (betaA A a b i) (betaA A a b (succA A i))) ∧
  betaA A a b k = cPairA A lastTail lastMem

def TailExecSome (E : ExtraAxioms A) (tail : A) (start finish : CMemA A) : Prop :=
  ∃ k a b, TailReaches E k a b tail (encodeCMemA A start) (zeroA A) (encodeCMemA A finish)

def TailExecNone (E : ExtraAxioms A) (tail : A) (start : CMemA A) : Prop :=
  ∃ k a b w last, TailReaches E k a b tail (encodeCMemA A start) (succA A w) last ∧
    stepPl E w (decodeCMemA A last) = none

def TailRunsTo (E : ExtraAxioms A) (tail : A) (start finish : CMemA A) : Prop :=
  TailExecSome E tail start finish ∨ TailExecNone E tail start

end Turing.Calculus.CGB2.BeforeAX.Internal
