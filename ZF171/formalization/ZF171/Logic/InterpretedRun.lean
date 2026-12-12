module

public import ZF171.Logic.OmegaLanguage

open Turing.Logic.Membership

/-! The packed PA halting sentence implies the membership-language sentence
whenever arithmetic is interpreted in the model's own von Neumann naturals. -/

@[expose] public section

namespace ZF171.Logic.OmegaPresentation
open _root_.FirstOrder _root_.FirstOrder.Language Turing.Arithmetic.Model
open Turing.Arithmetic.Model.BinaryHistory
open ZF171.Internal ZF171.Verification
open Turing.SetTheory.Arithmetic Turing.Theory.ZF

variable {A : Type} [L_arith.Structure A] {V : Type u} {E : V → V → Prop}
variable (I : OmegaPresentation A E)

include I

private noncomputable def index (x : V) : A := by
  classical
  exact if h : ∃ a, I.val a = x then Classical.choose h else zeroA A

private theorem index_val (a : A) : I.index (I.val a) = a := by
  classical
  have ex : ∃ x : A, I.val x = I.val a := ⟨a,rfl⟩
  simpa [index,ex] using I.injective (Classical.choose_spec ex)

private noncomputable def interpreted (f : A → A) (v : V) : V := I.val (f (I.index v))

private theorem interpreted_val (f : A → A) (a : A) :
    I.interpreted f (I.val a) = I.val (f a) := by rw [interpreted,index_val]

private theorem coordinate {f : A → A} (hf : DefinableFun1 A f) (k : A) :
    Turing.SetTheory.Membership.DefinableOn E (I.val k) (I.interpreted f) := by
  refine ⟨_,I.lift_definable hf,?_,?_⟩
  · rintro x _ y z ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    rw [I.injective (ha.trans hb.symm)]
  · intro x hx
    obtain ⟨i,rfl,_⟩ := (I.members _ _).mp hx
    exact ⟨i,rfl,(I.interpreted_val _ _).symm⟩

theorem numeral_val (n : Nat) : Numeral E n (I.val (ofNatA A n)) := by
  induction n with
  | zero => exact (I.zero _).mpr rfl
  | succ n ih => exact ⟨_,ih,(I.succ _ _).mpr rfl⟩

private theorem bit_val {b x y} (h : StackCons A b x y) : BitCons E b (I.val x) (I.val y) := by
  let n := if b then 1 else 0
  exact ⟨_,_,_,I.numeral_val n,I.numeral_val 2,(I.mul _ _ _).mpr rfl,
    (I.add _ _ _).mpr (congrArg I.val h)⟩

private theorem step_val {q l r q' l' r' : A} (h : NumericStep A q l r q' l' r') :
    RunSemantics.InternalStep E (I.val q) (I.val l) (I.val r) (I.val q') (I.val l') (I.val r') := by
  apply (RunSemantics.internalStep_iff ..).mpr
  obtain ⟨i,b,a,ht,rfl,rfl,t,hb,hm⟩ := h
  refine ⟨i,b,a,ht,I.numeral_val _,I.numeral_val _,I.val t,I.bit_val hb,?_⟩
  cases d : a.direction <;> rw [d] at hm
  · obtain ⟨b,m,hl,hw,hr⟩ := hm
    exact ⟨b,I.val m,I.bit_val hl,I.bit_val hw,I.bit_val hr⟩
  · exact ⟨I.bit_val hm.1,congrArg I.val hm.2⟩

theorem internalHalts_of_sigma1 (hPA : A ⊨ PA) (M : Model E) (h : A ⊨ sigma1Halts candidate) :
    RunSemantics.InternalHalts E := by
  obtain ⟨k,q,l,r,dq,dl,dr,hq0,hl0,hr0,steps,hq,⟨t,hr⟩⟩ := numeric_run_of_sigma1 hPA h
  apply ModelGraphs.internalHalts_of_definable_run M (q := I.interpreted q)
    (l := I.interpreted l) (r := I.interpreted r)
    (k := I.val k) (dom := I.val (succA A k)) (z := I.val (zeroA A))
  · exact (I.naturals _).mpr ⟨_,rfl⟩
  · exact (I.succ _ _).mpr rfl
  · exact (I.zero _).mpr rfl
  · exact (I.members _ _).mpr ⟨_,rfl,(pa_lt_succ_iff_le hPA).mpr (pa_zero_le hPA _)⟩
  · exact I.coordinate dq _
  · exact I.coordinate dl _
  · exact I.coordinate dr _
  · rw [interpreted_val,hq0]
  · rw [interpreted_val,hl0]
  · rw [interpreted_val,hr0]
  · intro x hx
    obtain ⟨i,rfl,hi⟩ := (I.members _ _).mp hx
    have his : leA A (succA A i) k := by
      obtain ⟨d,hd⟩ := hi
      exact ⟨d, by rw [pa_succ_add hPA,← (basicLaws_of_model hPA).add_succ,hd]⟩
    refine ⟨I.val (succA A i),(I.succ _ _).mpr rfl,
      (I.members _ _).mpr ⟨_,rfl,(pa_lt_succ_iff_le hPA).mpr his⟩,?_⟩
    simpa only [interpreted_val] using I.step_val (steps i hi)
  · rw [interpreted_val,interpreted_val,hq]
    exact ⟨I.numeral_val _,I.val t,I.bit_val hr⟩

end ZF171.Logic.OmegaPresentation
