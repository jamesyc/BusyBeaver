module

public import ZF171.Internal.FirstHalt

/-! Convert the packed arithmetic configuration to the three numeric fields
used by the set-language halting sentence. -/

@[expose] public section

namespace ZF171.Internal
open _root_.FirstOrder _root_.FirstOrder.Language Turing.Machine.Binary.Terminal Turing.Arithmetic.Model Turing.Arithmetic.Model.BinaryHistory
open ZF171.Verification

variable (A : Type) [L_arith.Structure A]

noncomputable def projectedState (z : A) : A := subA A (cFstA A z) (ofNatA A 1)
noncomputable def projectedLeft (z : A) : A := cFstA A (cSndA A z)
noncomputable def shiftedRight (z : A) : A := cSndA A (cSndA A (cSndA A z))
noncomputable def bitStack (x v : A) : A := addA A x (mulA A (ofNatA A 2) v)
noncomputable def projectedRight (z : A) : A := bitStack A (scannedCode A z) (shiftedRight A z)

def StackCons (b : Bool) (tail word : A) : Prop :=
  word = bitStack A (ofNatA A (if b then 1 else 0)) tail

def NumericStep (q l r q' l' r' : A) : Prop :=
  ∃ (i : Fin 171) (b : Bool) (a : Action (Fin 171)), table i b = some a ∧
    q = ofNatA A i.val ∧ q' = ofNatA A a.next.val ∧ ∃ t, StackCons A b t r ∧
      match a.direction with
      | .right => StackCons A a.write l l' ∧ r' = t
      | .left => ∃ bit : Bool, ∃ m, StackCons A bit l' l ∧ StackCons A a.write t m ∧
          StackCons A bit m r'

variable {A} (hPA : A ⊨ PA)
include hPA

private theorem unoffset {q : Nat} {x : A} (hx : x = ofNatA A (q+1)) :
    subA A x (ofNatA A 1) = ofNatA A q := by
  apply pa_sub_eq_of_add_eq hPA
  rw [pa_ofNat_add hPA, hx, Nat.add_comm]

private theorem div_split (x : A) : ∃ b : Bool,
    modA A x (ofNatA A 2) = ofNatA A (if b then 1 else 0) ∧
    StackCons A b (divA A x (ofNatA A 2)) x := by
  have htwo : ofNatA A 2 ≠ zeroA A := (basicLaws_of_model hPA).succ_ne_zero _
  obtain ⟨n,hn,hv⟩ := pa_lt_ofNat_cases hPA (pa_mod_lt hPA x _ htwo)
  have eqn := pa_div_add_mod hPA x _ htwo
  rw [pa_add_comm hPA, hv] at eqn
  rcases (show n=0 ∨ n=1 by omega) with rfl | rfl
  · exact ⟨false,hv,eqn⟩
  · exact ⟨true,hv,eqn⟩

private theorem fstPair (x y : A) : cFstA A (cPairA A x y) = x := by
  rw [cFstA,pa_cUnpair_cPair hPA]
private theorem sndPair (x y : A) : cSndA A (cPairA A x y) = y := by
  rw [cSndA,pa_cUnpair_cPair hPA]

theorem projected_transition {z z' : A} (h : ArithStepA A candidate z z')
    (active : cFstA A z ≠ zeroA A) (continues : cFstA A z' ≠ zeroA A) :
    NumericStep A (projectedState A z) (projectedLeft A z) (projectedRight A z)
      (projectedState A z') (projectedLeft A z') (projectedRight A z') := by
  rcases h with h | ⟨q,b,hq,hb,hs⟩
  · exact (active h.1).elim
  · dsimp only at hs
    generalize htr : candidate.trans q b = tr at hs
    rcases tr with ⟨w,d,nq⟩
    cases nq with
    | none =>
      cases d <;> simp only at hs <;> rw [hs, fstPair hPA] at continues <;> exact (continues rfl).elim
    | some next =>
      let a : Action (Fin 171) := ⟨w,match d with | .left=>.left | .right=>.right,next⟩
      have ht : table q b = some a := by rw [table_eq_port,htr]; cases d <;> rfl
      refine ⟨q,b,a,ht,unoffset hPA hq,?_,shiftedRight A z,?_,?_⟩
      · cases d <;> simp only at hs <;> rw [hs,projectedState,fstPair hPA] <;> exact unoffset hPA rfl
      · change bitStack A (scannedCode A z) _ = bitStack A _ _
        rw [show scannedCode A z = _ from hb]
      · cases d with
        | left =>
          rw [hs]
          simp only [a,projectedLeft,projectedRight,scannedCode,shiftedRight,
            sndPair hPA,fstPair hPA]
          obtain ⟨bit,hbit,hleft⟩ := div_split hPA (projectedLeft A z)
          exact ⟨bit,_,hleft,rfl,congrArg (fun x => bitStack A x _) hbit⟩
        | right =>
          rw [hs]
          simp only [a,projectedLeft,projectedRight,scannedCode,shiftedRight,
            sndPair hPA,fstPair hPA]
          refine ⟨rfl,?_⟩
          let x := shiftedRight A z
          have hsplit := pa_div_add_mod hPA x (ofNatA A 2) ((basicLaws_of_model hPA).succ_ne_zero _)
          rw [pa_add_comm hPA] at hsplit
          exact hsplit.symm

/-- β, Cantor projections, state reindexing, and the inclusive right stack
preserve first-order definability with parameters in every PA model. -/
theorem projected_definable (a b : A) :
    DefinableFun1 A (fun i => projectedState A (betaA A a b i)) ∧
    DefinableFun1 A (fun i => projectedLeft A (betaA A a b i)) ∧
    DefinableFun1 A (fun i => projectedRight A (betaA A a b i)) := by
  have hβ : DefinableFun1 A (fun i => betaA A a b i) :=
    DefinableFun1.app2 (g := modA A) (pa_definableFun2_mod hPA) (DefinableFun1.const a)
      (DefinableFun1.comp DefinableFun1.succ
        (DefinableFun1.app2 DefinableFun2.mul DefinableFun1.succ (DefinableFun1.const b)))
  have hs := DefinableFun1.comp (pa_definableFun1_cSnd hPA) hβ
  have hss := DefinableFun1.comp (pa_definableFun1_cSnd hPA) hs
  unfold projectedState projectedLeft projectedRight shiftedRight bitStack scannedCode
  exact ⟨DefinableFun1.app2 (pa_definableFun2_sub hPA)
      (DefinableFun1.comp (pa_definableFun1_cFst hPA) hβ) (DefinableFun1.const _),
    DefinableFun1.comp (pa_definableFun1_cFst hPA) hs,
    DefinableFun1.app2 DefinableFun2.add (DefinableFun1.comp (pa_definableFun1_cFst hPA) hss)
      (DefinableFun1.app2 DefinableFun2.mul (DefinableFun1.const _) (DefinableFun1.comp
        (pa_definableFun1_cSnd hPA) hss))⟩

/-- An arbitrary PA model that satisfies the packed halting sentence has
a definable trace in the coordinates used by the membership-language formula. -/
theorem numeric_run_of_sigma1 (h : A ⊨ sigma1Halts candidate) :
    ∃ (k : A) (q l r : A → A),
      DefinableFun1 A q ∧ DefinableFun1 A l ∧ DefinableFun1 A r ∧
      q (zeroA A) = zeroA A ∧ l (zeroA A) = zeroA A ∧ r (zeroA A) = zeroA A ∧
      (∀ i : A, ltA A i k → NumericStep A (q i) (l i) (r i)
        (q (succA A i)) (l (succA A i)) (r (succA A i))) ∧
      q k = ofNatA A 120 ∧ ∃ t : A, StackCons A false t (r k) := by
  obtain ⟨a,b,k,hi,hs,act,hq,hb⟩ := exists_pre_halt_of_sigma1 hPA h
  obtain ⟨dq,dl,dr⟩ := projected_definable hPA a b
  refine ⟨k,_,_,_,dq,dl,dr,?_,?_,?_,?_,?_,?_⟩
  · rw [hi,projectedState,initZConfigA,fstPair hPA]
    exact unoffset (q := 0) hPA rfl
  · rw [hi,projectedLeft,initZConfigA,sndPair hPA,fstPair hPA]
  · simp only [hi,projectedRight,bitStack,scannedCode,shiftedRight,initZConfigA,
      sndPair hPA,fstPair hPA,(basicLaws_of_model hPA).mul_zero,(basicLaws_of_model hPA).add_zero]
  · intro i hlt
    have hi' := ((pa_lt_iff_le_and_ne hPA).mp hlt).1
    have hsi : leA A (succA A i) k := by
      obtain ⟨d,hd⟩ := hlt
      exact ⟨d, by rw [pa_succ_add hPA, ← (basicLaws_of_model hPA).add_succ, hd]⟩
    exact projected_transition hPA (hs i hlt) (act i hi') (act _ hsi)
  · exact unoffset (q := 120) hPA hq
  · exact ⟨_,congrArg (fun x => bitStack A x _) hb⟩

end ZF171.Internal
