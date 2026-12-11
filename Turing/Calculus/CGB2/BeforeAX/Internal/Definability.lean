/- The trace definitions and their codings follow Cryptids CProofArith (Apache 2.0). -/
module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Arithmetic

@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.Arithmetic.Model

variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA)
include hPA

theorem pair_defined {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => cPairA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_cPair hPA) hf hg

theorem fst_defined {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cFstA A (f x)) :=
  (pa_definableFun1_cFst hPA).comp hf

theorem snd_defined {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun x => cSndA A (f x)) :=
  (pa_definableFun1_cSnd hPA).comp hf

theorem pairC_defined {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => pairC A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_pairC hPA) hf hg

theorem stack_defined (xs : List A) {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun z => xs.foldr (pairC A) (f z)) := by
  induction xs with
  | nil => exact hf
  | cons p ps ih => exact pairC_defined hPA (DefinableFun1.const p) ih

theorem prepend_defined (E : ExtraAxioms A) {f : A → A} (hf : DefinableFun1 A f) :
    DefinableFun1 A (fun z => encodeCMemA A (prepend E (decodeCMemA A (f z)))) := by
  rcases E with ⟨entries⟩
  cases entries with
  | nil => simpa only [prepend, ExtraAxioms.prepend, pa_encodeCMemA_decode hPA] using hf
  | cons p ps =>
    simp only [encodeCMemA, prepend, ExtraAxioms.prepend, decodeCMemA, pa_cPair_cUnpair hPA]
    exact pair_defined hPA (DefinableFun1.const p)
      (pair_defined hPA
        (stack_defined hPA ps
          (pairC_defined hPA (fst_defined hPA hf) (fst_defined hPA (snd_defined hPA hf))))
        (snd_defined hPA (snd_defined hPA hf)))

omit hPA in
open Classical in
theorem stepPl_dispatch (E : ExtraAxioms A) (code : A) (m : CMemA A) :
    stepPl E code m =
      if fstC A code = zeroA A ∨ fstC A code = ofNatA A 1
      then cStepPlA A code m else cStepPlA A code (prepend E m) := by
  by_cases shift : fstC A code = zeroA A
  · rw [ite_eq_left (Or.inl shift)]
    simp only [stepPl, cStepPlA, cDecodeStepA, ite_eq_left shift, stepCmd]
    cases cStepCmdA A .shift m <;> rfl
  · by_cases mp : fstC A code = ofNatA A 1
    · rw [ite_eq_left (Or.inr mp)]
      simp only [stepPl, cStepPlA, cDecodeStepA, ite_eq_right shift, ite_eq_left mp, stepCmd]
      cases cStepCmdA A (.mp (fstC A (sndC A code))) m <;> rfl
    · rw [ite_eq_right (fun h => h.elim shift mp)]
      simp only [stepPl, cStepPlA, cDecodeStepA, ite_eq_right shift, ite_eq_right mp, stepCmd]
      cases cStepCmdA A
        (.ax (subA A (fstC A code) (ofNatA A 2)) (fstC A (sndC A (sndC A code))) (fstC A (sndC A code)))
        (prepend E m) <;> simp [parsedOutput, prepend]
      split_ifs <;> simp_all

omit hPA in
theorem stepPl_none_iff (E : ExtraAxioms A) (code : A) (m : CMemA A) :
    (stepPl E code m = none) ↔
      fstC A code = zeroA A ∧ addA A m.t m.h = ofNatA A 1 := by
  classical
  rw [stepPl_dispatch]
  split
  · exact pa_cStepPlA_none_iff code m
  · rename_i ax
    rw [pa_cStepPlA_none_iff]
    simp only [not_or] at ax
    simp only [ax.1, false_and]

open Classical in
private theorem tailStep_dispatch (E : ExtraAxioms A) (z z' : A) :
    let code := subA A (cFstA A z) (ofNatA A 1)
    let inherited := fstC A code = zeroA A ∨ fstC A code = ofNatA A 1
    let prepared := cPairA A (cFstA A z) (encodeCMemA A (prepend E (decodeCMemA A (cSndA A z))))
    TailStepCode E z z' ↔
      (inherited ∧ cTailStepCode A z z') ∨ (¬inherited ∧ cTailStepCode A prepared z') := by
  intro code inherited prepared
  have conversion (w : A) (head : cFstA A z = succA A w) : code = w := by
    change subA A (cFstA A z) (ofNatA A 1) = w
    rw [head]
    apply pa_sub_eq_of_add_eq hPA
    rw [show ofNatA A 1 = succA A (zeroA A) from rfl, pa_succ_add hPA, pa_zero_add hPA]
  have prepared_fst : cFstA A prepared = cFstA A z :=
    (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).1
  have prepared_mem : decodeCMemA A (cSndA A prepared) = prepend E (decodeCMemA A (cSndA A z)) := by
    have snd : cSndA A prepared = encodeCMemA A (prepend E (decodeCMemA A (cSndA A z))) :=
      (Prod.ext_iff.mp (pa_cUnpair_cPair hPA _ _)).2
    rw [snd, pa_decodeCMemA_encode hPA]
  by_cases guard : inherited
  · simp only [guard, true_and, not_true_eq_false, false_and, or_false]
    unfold TailStepCode cTailStepCode
    apply exists_congr
    intro w
    apply and_congr_right
    intro head
    rw [stepPl_dispatch, ← conversion w head]
    exact iff_of_eq (congrArg (· = _) (ite_eq_left guard))
  · simp only [guard, false_and, not_false_eq_true, true_and, false_or]
    unfold TailStepCode cTailStepCode
    simp only [prepared_fst, prepared_mem]
    apply exists_congr
    intro w
    apply and_congr_right
    intro head
    rw [stepPl_dispatch, ← conversion w head]
    exact iff_of_eq (congrArg (· = _) (ite_eq_right guard))

theorem tailStep_defined (E : ExtraAxioms A) : Definable2 A (TailStepCode E) := by
  apply Definable2.of_pair hPA
  have first := pa_definableFun1_cFst hPA
  have last := pa_definableFun1_cSnd hPA
  have code := DefinableFun1.app2 (pa_definableFun2_sub hPA) (fst_defined hPA first)
    (DefinableFun1.const (ofNatA A 1))
  have tag := (pa_definableFun1_fstC hPA).comp code
  have guard := (Definable1.eq_const_right (c := zeroA A) tag).or
    (Definable1.eq_const_right (c := ofNatA A 1) tag)
  have prepare := pair_defined hPA (fst_defined hPA first) (prepend_defined hPA E (snd_defined hPA first))
  have old := pa_definable2_cTailStepCode hPA
  exact Definable1.equiv (fun z => tailStep_dispatch hPA E (cFstA A z) (cSndA A z))
    ((guard.and (Definable1.comp2 old first last)).or (guard.not.and (Definable1.comp2 old prepare last)))

theorem beta_defined {fa fb : A → A} {fi : A → A}
    (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb) (hfi : DefinableFun1 A fi) :
    DefinableFun2 A (fun x y => betaA A (fa x) (fb x) (fi y)) := by
  have heq : (fun x y => betaA A (fa x) (fb x) (fi y)) =
      (fun x y => modA A (fa x) (addA A (ofNatA A 1) (mulA A (succA A (fi y)) (fb x)))) := by
    funext x y; simp [betaA, pa_ofNat_succ, pa_ofNat_zero, pa_succ_add hPA, pa_zero_add hPA]
  rw [heq]
  exact DefinableFun2.app2 (pa_definableFun2_mod hPA) (DefinableFun2.comp_left hfa)
    (DefinableFun2.app2 DefinableFun2.add (DefinableFun2.const (ofNatA A 1))
      (DefinableFun2.app2 DefinableFun2.mul (DefinableFun2.comp_right (DefinableFun1.succ.comp hfi))
        (DefinableFun2.comp_left hfb)))

theorem tailReaches_defined (E : ExtraAxioms A) {fk fa fb ft0 fm0 ftk fmk : A → A}
    (hfk : DefinableFun1 A fk) (hfa : DefinableFun1 A fa) (hfb : DefinableFun1 A fb)
    (hft0 : DefinableFun1 A ft0) (hfm0 : DefinableFun1 A fm0)
    (hftk : DefinableFun1 A ftk) (hfmk : DefinableFun1 A fmk) :
    Definable1 A (fun x => TailReaches E (fk x) (fa x) (fb x) (ft0 x) (fm0 x) (ftk x) (fmk x)) := by
  have hb0 := pa_definableFun1_beta hPA hfa hfb (DefinableFun1.const (zeroA A))
  have hbk := pa_definableFun1_beta hPA hfa hfb hfk
  have hbi2 := beta_defined hPA hfa hfb DefinableFun1.id
  have hbsi2 := beta_defined hPA hfa hfb DefinableFun1.succ
  have hstep2 := Definable2.app2 (tailStep_defined hPA E) hbi2 hbsi2
  have hall := Definable1.all
    ((Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hfk)).imp hstep2)
  refine Definable1.equiv (fun x => ?_)
    ((Definable1.eq_funs hb0 (pair_defined hPA hft0 hfm0)).and
      (hall.and (Definable1.eq_funs hbk (pair_defined hPA hftk hfmk))))
  rfl

theorem tailExecSome_defined (E : ExtraAxioms A) {ftail fm0 fm1 : A → A}
    (hft : DefinableFun1 A ftail) (hfm0 : DefinableFun1 A fm0) (hfm1 : DefinableFun1 A fm1) :
    Definable1 A (fun x => TailExecSome E (ftail x) (decodeCMemA A (fm0 x)) (decodeCMemA A
      (fm1 x))) := by
  have hpx := pa_definableFun1_cFst hPA
  have hkp := pa_definableFun1_cSnd hPA
  have hk := fst_defined hPA hkp
  have ha := fst_defined hPA (snd_defined hPA hkp)
  have hb := snd_defined hPA (snd_defined hPA hkp)
  have hex := pa_definable1_ex hPA
    (R := fun x p => TailReaches E (cFstA A p) (cFstA A (cSndA A p)) (cSndA A (cSndA A p))
      (ftail x) (fm0 x) (zeroA A) (fm1 x))
    (tailReaches_defined hPA E hk ha hb (hft.comp hpx) (hfm0.comp hpx)
      (DefinableFun1.const (zeroA A)) (hfm1.comp hpx))
  refine Definable1.equiv (fun x => ?_) hex
  simp only [TailExecSome, pa_encodeCMemA_decode hPA]
  constructor
  · rintro ⟨k, a, b, h⟩
    exact ⟨cPairA A k (cPairA A a b), by simp [cFstA, cSndA, pa_cUnpair_cPair hPA, h]⟩
  · rintro ⟨p, h⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cSndA A (cSndA A p), h⟩

theorem tailExecNone_defined (E : ExtraAxioms A) {ftail fm0 : A → A}
    (hft : DefinableFun1 A ftail) (hfm0 : DefinableFun1 A fm0) :
    Definable1 A (fun x => TailExecNone E (ftail x) (decodeCMemA A (fm0 x))) := by
  have hpx := pa_definableFun1_cFst hPA
  have hkp := pa_definableFun1_cSnd hPA
  have hk := fst_defined hPA hkp
  have ha := fst_defined hPA (snd_defined hPA hkp)
  have hb :=
    fst_defined hPA (snd_defined hPA (snd_defined hPA hkp))
  have hw :=
    fst_defined hPA (snd_defined hPA (snd_defined hPA
    (snd_defined hPA hkp)))
  have hmk :=
    snd_defined hPA (snd_defined hPA (snd_defined hPA
    (snd_defined hPA hkp)))
  have hmt := fst_defined hPA hmk
  have hmh :=
    snd_defined hPA (snd_defined hPA (snd_defined hPA hmk))
  have hnone := (Definable1.eq_const_right (c := zeroA A) ((pa_definableFun1_fstC hPA).comp hw)).and
    (Definable1.eq_const_right (c := ofNatA A 1) (DefinableFun1.app2 DefinableFun2.add hmt hmh))
  have hex := pa_definable1_ex hPA
    (R := fun x p => TailReaches E (cFstA A p) (cFstA A (cSndA A p))
      (cFstA A (cSndA A (cSndA A p))) (ftail x) (fm0 x)
      (succA A (cFstA A (cSndA A (cSndA A (cSndA A p)))))
      (cSndA A (cSndA A (cSndA A (cSndA A p)))) ∧
      (fstC A (cFstA A (cSndA A (cSndA A (cSndA A p)))) = zeroA A ∧
       addA A (decodeCMemA A (cSndA A (cSndA A (cSndA A (cSndA A p))))).t
         (decodeCMemA A (cSndA A (cSndA A (cSndA A (cSndA A p))))).h = ofNatA A 1))
    ((tailReaches_defined hPA E hk ha hb (hft.comp hpx) (hfm0.comp hpx)
      (DefinableFun1.succ.comp hw) hmk).and hnone)
  refine Definable1.equiv (fun x => ?_) hex
  simp only [TailExecNone, pa_encodeCMemA_decode hPA]
  have hnone_iff : ∀ (w mk : A),
      (stepPl E w (decodeCMemA A mk) = none) ↔
        (fstC A w = zeroA A ∧ addA A (decodeCMemA A mk).t (decodeCMemA A mk).h = ofNatA A 1) :=
    fun w mk => stepPl_none_iff E w (decodeCMemA A mk)
  constructor
  · rintro ⟨k, a, b, w, mk, hr, hc⟩
    refine ⟨cPairA A k (cPairA A a (cPairA A b (cPairA A w mk))), ?_⟩
    simp only [cFstA, cSndA, pa_cUnpair_cPair hPA]
    exact ⟨hr, (hnone_iff w mk).mp hc⟩
  · rintro ⟨p, hr, hc⟩
    exact ⟨cFstA A p, cFstA A (cSndA A p), cFstA A (cSndA A (cSndA A p)),
      cFstA A (cSndA A (cSndA A (cSndA A p))),
      cSndA A (cSndA A (cSndA A (cSndA A p))), hr, (hnone_iff _ _).mpr hc⟩

end Turing.Calculus.CGB2.BeforeAX.Internal
