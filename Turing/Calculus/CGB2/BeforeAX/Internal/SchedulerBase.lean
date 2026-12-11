/- Scheduler arithmetic adapted from Cryptids CProofArith (Apache 2.0).
Copyright (c) 2026 Google LLC. -/
module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Definability
public import Turing.Calculus.CGB2.BeforeAX.Internal.Traces
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.Arithmetic.Model
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {E : ExtraAxioms A}
include hPA

theorem sub_succ_one (w : A) : subA A (succA A w) (ofNatA A 1) = w :=
  pa_sub_eq_of_add_eq hPA (by
    rw [pa_add_comm hPA,pa_ofNat_succ,pa_ofNat_zero,(basicLaws_of_model hPA).add_succ,(basicLaws_of_model hPA).add_zero])

theorem sub_defined {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => subA A (f x) (g x)) :=
  DefinableFun1.app2 (pa_definableFun2_sub hPA) hf hg

omit hPA in
theorem add_defined {f g : A → A} (hf : DefinableFun1 A f) (hg : DefinableFun1 A g) :
    DefinableFun1 A (fun x => addA A (f x) (g x)) :=
  DefinableFun1.app2 DefinableFun2.add hf hg

theorem stepPl_le {code tail : A} {m out : CMemA A}
    (step : stepPl E code m = some (tail,out)) : leA A tail code := by
  classical
  rw [stepPl_dispatch] at step
  split at step <;> exact pa_cStepPlA_snd_le hPA step

omit hPA in
open Classical in
theorem enum_some_iff (s t : CStoreA A) :
    (enumStep E s = some t) ↔
      t.np = (if s.pl = zeroA A then succA A s.np else s.np) ∧
      stepPl E (if s.pl = zeroA A then pairC A (zeroA A) s.np else subA A s.pl (ofNatA A 1)) s.mem =
        some (t.pl,t.mem) := by
  classical
  unfold enumStep
  cases h : stepPl E (if s.pl = zeroA A then pairC A (zeroA A) s.np else
      subA A s.pl (ofNatA A 1)) s.mem with
  | none => simp
  | some out =>
    cases out
    cases t
    simp [eq_comm,and_comm,and_left_comm,and_assoc]

theorem stepPl_defined {fc fm ft fo : A → A}
    (hc : DefinableFun1 A fc) (hm : DefinableFun1 A fm)
    (ht : DefinableFun1 A ft) (ho : DefinableFun1 A fo) :
    Definable1 A (fun x => stepPl E (fc x) (decodeCMemA A (fm x)) =
      some (ft x,decodeCMemA A (fo x))) := by
  have d := Definable1.comp2 (tailStep_defined hPA E)
    (pair_defined hPA (DefinableFun1.succ.comp hc) hm) (pair_defined hPA ht ho)
  apply Definable1.equiv (fun x => ?_) d
  simp only [TailStepCode,cFstA,cSndA,pa_cUnpair_cPair hPA]
  constructor
  · intro h
    exact ⟨fc x,rfl,h⟩
  · rintro ⟨w,eq,h⟩
    rwa [←(basicLaws_of_model hPA).succ_inj eq] at h

theorem stepCode_defined : Definable2 A (StepCode E) := by
  classical
  apply Definable2.of_pair hPA
  have sx := pa_definableFun1_cFst hPA
  have sy := pa_definableFun1_cSnd hPA
  have np := fst_defined hPA sx
  have pl := fst_defined hPA (snd_defined hPA sx)
  have mem := snd_defined hPA (snd_defined hPA sx)
  have nextNp := fst_defined hPA sy
  have nextPl := fst_defined hPA (snd_defined hPA sy)
  have nextMem := snd_defined hPA (snd_defined hPA sy)
  have empty := Definable1.eq_const_right (c := zeroA A) pl
  have opened := (Definable1.eq_funs nextNp (DefinableFun1.succ.comp np)).and
    (stepPl_defined hPA (E := E) (pairC_defined hPA (DefinableFun1.const (zeroA A)) np) mem nextPl nextMem)
  have continued := (Definable1.eq_funs nextNp np).and
    (stepPl_defined hPA (E := E) (sub_defined hPA pl (DefinableFun1.const (ofNatA A 1))) mem nextPl nextMem)
  apply Definable1.equiv (fun x => ?_) ((empty.and opened).or (empty.not.and continued))
  rw [StepCode,enum_some_iff]
  simp only [decodeCStoreA]
  by_cases h : cFstA A (cSndA A (cFstA A x)) = zeroA A <;> simp [h]

theorem enumNone_defined {f : A → A} (hf : DefinableFun1 A f) :
    Definable1 A (fun x => enumStep E (decodeCStoreA A (f x)) = none) := by
  classical
  apply Definable1.equiv (fun x => ?_) (pa_definable1_cEnumStepNone hPA hf)
  let s := decodeCStoreA A (f x)
  change (enumStep E s = none) ↔ (cEnumStepA A s = none)
  simp only [enumStep,Option.map_eq_none_iff,stepPl_none_iff]
  rw [←pa_cStepPlA_none_iff]
  unfold cEnumStepA
  dsimp only
  cases h : cStepPlA A (if s.pl = zeroA A then pairC A (zeroA A) s.np else subA A s.pl (ofNatA A 1)) s.mem <;> simp [h]

theorem reaches_defined {fk fa fb fs ft : A → A}
    (hk : DefinableFun1 A fk) (ha : DefinableFun1 A fa) (hb : DefinableFun1 A fb)
    (hs : DefinableFun1 A fs) (ht : DefinableFun1 A ft) :
    Definable1 A (fun x => Reaches E (fk x) (fa x) (fb x)
      (decodeCStoreA A (fs x)) (decodeCStoreA A (ft x))) := by
  have first := pa_definableFun1_beta hPA ha hb (DefinableFun1.const (zeroA A))
  have last := pa_definableFun1_beta hPA ha hb hk
  have steps := Definable2.app2 (stepCode_defined hPA (E := E))
    (beta_defined hPA ha hb DefinableFun1.id) (beta_defined hPA ha hb DefinableFun1.succ)
  have all := Definable1.all
    ((Definable2.app2 Definable2.lt DefinableFun2.snd (DefinableFun2.comp_left hk)).imp steps)
  apply Definable1.equiv (fun x => ?_) ((Definable1.eq_funs first hs).and
    (all.and (Definable1.eq_funs last ht)))
  simp only [Reaches,pa_encodeCStoreA_decode hPA]

theorem enum_refl (s : CStoreA A) : ∃ a b, Reaches E (zeroA A) a b s s :=
  Turing.Arithmetic.BetaTraces.refl hPA (encodeCStoreA A s)

theorem enum_single {s t : CStoreA A} (step : enumStep E s = some t) :
    ∃ a b, Reaches E (ofNatA A 1) a b s t := by
  apply Turing.Arithmetic.BetaTraces.single hPA
  simpa only [StepCode,pa_decodeCStoreA_encode hPA] using step

theorem enum_trans {k a b n c d : A} {s t u : CStoreA A}
    (first : Reaches E k a b s t) (second : Reaches E n c d t u) :
    ∃ e f, Reaches E (addA A k n) e f s u := Turing.Arithmetic.BetaTraces.trans hPA first second

theorem halt_of_reach {k a b : A} {s : CStoreA A}
    (first : Reaches E k a b (cInitStoreA A) s)
    (rest : ∃ n c d t, Reaches E n c d s t ∧ enumStep E t = none) : Halts E := by
  obtain ⟨n,c,d,t,second,stop⟩ := rest
  obtain ⟨e,f,together⟩ := enum_trans hPA first second
  exact ⟨addA A k n,e,f,t,together,stop⟩

end Turing.Calculus.CGB2.BeforeAX.Internal
