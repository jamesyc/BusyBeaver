module
public import I3_276.Proof.ModelPackedRewrite
public import Turing.Calculus.RelationEquations.Guarded.Dictionary
public import Turing.Calibration.Ground.SelectorCollapse
public import Turing.Calculus.GuardedEquations.Search.Model.RowState

open Turing.Arithmetic.CodedVector (appendVector appendVector_assoc appendVector_cons appendVector_empty_suffix appendVector_nil)
@[expose] public section

open Turing

namespace I3_276.CodedPacked

open Turing.Equational Turing.Calculus.RelationEquations
open Turing.Equational.SearchProgram (modelTemplate modelApplication joinVectors ClosedVector closed_application contextWord modelMatch)
open Turing.ArithmeticMachine.SourceWords
open Turing.Calculus.RelationEquations.Guarded.Templates (Pattern equations)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

/- The internal word quotient and its operations follow the constructions in
Turing.Calculus.GuardedEquations.Search.Model.TermQuotient, specialized to one-word substitutions. -/

def modelSetoid (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] : Setoid M where
  r := Derives
  iseqv := ⟨Derives.refl,Derives.symm,Derives.trans⟩

abbrev ModelClass (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :=
  Quotient (modelSetoid M)

def modelClass (t : M) : ModelClass M := Quotient.mk _ t

theorem modelClass_eq {a b : M} : modelClass a = modelClass b ↔ Derives a b :=
  ⟨Quotient.exact,Quotient.sound (s := modelSetoid M)⟩

noncomputable def modelRep (t : ModelClass M) : M :=
  Classical.choose (Quotient.exists_rep t)

@[simp] theorem modelClass_rep (t : ModelClass M) : modelClass (modelRep t) = t :=
  Classical.choose_spec (Quotient.exists_rep t)

theorem joinVectors_append (a b : List M) :
    joinVectors (a ++ b) = appendVector (joinVectors a) (joinVectors b) := by
  induction a with
  | nil => simp [joinVectors]
  | cons x xs ih => simp [joinVectors,ih,appendVector_assoc]

theorem modelApplication_congr (tag : M) {a b : List M} (same : List.Forall₂ Derives a b) :
    Derives (modelApplication tag a) (modelApplication tag b) := by
  have length_eq := same.length_eq
  have joined : ∀ {a b : List M}, List.Forall₂ Derives a b →
      Derives (joinVectors a) (joinVectors b) := by
    intro a b related
    induction related with
    | nil => exact Derives.refl _
    | @cons x y xs ys hd tl ih =>
      change Derives (appendVector x (joinVectors xs)) (appendVector y (joinVectors ys))
      have left := hd.context 0 (joinVectors xs)
      have right := ih.context y 0
      simp only [contextWord,appendVector_nil,appendVector_empty_suffix] at left right
      exact left.trans right
  unfold modelApplication
  rw [length_eq]
  have inner := (joined same).context (?[⟪(b.length : M),tag⟫]) 0
  simpa only [contextWord,appendVector_empty_suffix,appendVector_cons,appendVector_nil] using inner

noncomputable def quotientApply (tag : Nat) (args : List (ModelClass M)) : ModelClass M :=
  modelClass (modelApplication (tag : M) (args.map modelRep))

theorem quotientApply_class (tag : Nat) (args : List M) :
    quotientApply tag (args.map modelClass) = modelClass (modelApplication (tag : M) args) := by
  apply modelClass_eq.mpr
  apply modelApplication_congr
  induction args with
  | nil => exact .nil
  | cons h t ih =>
    exact .cons (modelClass_eq.mp (modelClass_rep (modelClass h))) ih

noncomputable def modelAlgebra : NativeAlgebra (ModelClass M) where
  domain := quotientApply 1 []
  embedding := quotientApply 0 []
  membership := quotientApply 2 []
  seed := quotientApply 3 []
  identity := quotientApply 5 []
  neg x := quotientApply 3 [x]
  converse x := quotientApply 4 [x]
  choice x := quotientApply 1 [x]
  nand x y := quotientApply 3 [x,y]
  product x y := quotientApply 4 [x,y]
  other := quotientApply

theorem modelAlgebra_operation (tag : Nat) (args : List (ModelClass M)) :
    (modelAlgebra (M := M)).operation tag args = quotientApply tag args := by
  unfold NativeAlgebra.operation
  split <;> rfl

def ModelSafe (x : ModelClass M) : Prop :=
  ∃ t : M, ClosedVector 3 t ∧ modelClass t = x

def ModelClosed (x : ModelClass M) : Prop :=
  ∃ t : M, ClosedVector 0 t ∧ modelClass t = x

theorem modelSafe_of_closed {a : M} (guard : ClosedVector 3 a) : ModelSafe (modelClass a) :=
  ⟨a,guard,rfl⟩

abbrev ClosedClass (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] :=
  {x : ModelClass M // ModelClosed x}

def closedClass (t : M) (good : ClosedVector 0 t) : ClosedClass M :=
  ⟨modelClass t,t,good,rfl⟩

noncomputable def closedRep (x : ClosedClass M) : M := Classical.choose x.property

theorem closedRep_valid (x : ClosedClass M) : ClosedVector 0 (closedRep x) :=
  (Classical.choose_spec x.property).1

@[simp] theorem closedRep_class (x : ClosedClass M) : modelClass (closedRep x) = x.val :=
  (Classical.choose_spec x.property).2

noncomputable def closedApply (tag : Nat) (args : List (ClosedClass M)) : ClosedClass M :=
  closedClass (modelApplication (tag : M) (args.map closedRep))
    (closed_application 0 _ _ (Arithmetic.zero_le _) (by
      intro w member
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp member
      exact closedRep_valid x))

theorem closedApply_value (tag : Nat) (args : List (ClosedClass M)) :
    (closedApply tag args).val = quotientApply tag (args.map Subtype.val) := by
  rw [show args.map Subtype.val = (args.map closedRep).map modelClass from by simp [List.map_map]]
  exact (quotientApply_class _ _).symm

noncomputable def modelClosedAlgebra : NativeAlgebra (ClosedClass M) where
  domain := closedApply 1 []
  embedding := closedApply 0 []
  membership := closedApply 2 []
  seed := closedApply 3 []
  identity := closedApply 5 []
  neg x := closedApply 3 [x]
  converse x := closedApply 4 [x]
  choice x := closedApply 1 [x]
  nand x y := closedApply 3 [x,y]
  product x y := closedApply 4 [x,y]
  other := closedApply

theorem closedAlgebra_operation (tag : Nat) (args : List (ClosedClass M)) :
    (modelClosedAlgebra (M := M)).operation tag args = closedApply tag args := by
  unfold NativeAlgebra.operation
  split <;> rfl

theorem closedAlgebra_eval (v : Fin 4 → ClosedClass M) (p : Pattern) :
    ((modelClosedAlgebra (M := M)).eval v p).val = (modelAlgebra (M := M)).eval (Subtype.val ∘ v) p := by
  induction p with
  | capture => rfl
  | constant => simp only [NativeAlgebra.eval,closedAlgebra_operation,modelAlgebra_operation,
      closedApply_value,List.map_nil]
  | unary _ _ ih => simp only [NativeAlgebra.eval,closedAlgebra_operation,modelAlgebra_operation,
      closedApply_value,List.map_cons,List.map_nil,ih]
  | binary _ _ _ ih₁ ih₂ => simp only [NativeAlgebra.eval,closedAlgebra_operation,modelAlgebra_operation,
      closedApply_value,List.map_cons,List.map_nil,ih₁,ih₂]

theorem modelAlgebra_eval (values : M) (p : Pattern) :
    (modelAlgebra (M := M)).eval (fun i => modelClass values.[(i.val : M)]) p =
      modelClass (modelTemplate values p) := by
  induction p with
  | capture => rfl
  | constant tag =>
    rw [NativeAlgebra.eval,modelAlgebra_operation,modelTemplate]
    exact quotientApply_class tag []
  | unary tag _ ih =>
    rw [NativeAlgebra.eval,modelAlgebra_operation,ih,modelTemplate]
    exact quotientApply_class tag [_]
  | binary tag _ _ ih₁ ih₂ =>
    rw [NativeAlgebra.eval,modelAlgebra_operation,ih₁,ih₂,modelTemplate]
    exact quotientApply_class tag [_,_]


structure WordChoice (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] where
  word : M
  afterA : M
  fields : Fin 4 → M
  typed : InternalDictionary.Choice word fields afterA

private theorem ordinary_closed (u : WordChoice M) (i : Fin 4) :
    ClosedVector 0 (ModelRelabel.word (u.fields i)) := by
  apply ModelRelabel.closed_map (Or.inl rfl)
  obtain ⟨_,_,b,c⟩ := u.typed.next
  obtain ⟨_,d⟩ := u.typed.fourth
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact u.typed.first.1
  · exact b.1
  · exact c.1
  · exact d.1.lower (Arithmetic.zero_le _)

private noncomputable def view (u : WordChoice M) (i : Fin 4) : ClosedClass M :=
  closedClass (ModelRelabel.word (u.fields i)) (ordinary_closed u i)

private noncomputable def packFour (f : Fin 4 → M) : M := ?[f 0,f 1,f 2,f 3]

private theorem packFour_read (f : Fin 4 → M) :
    (fun i : Fin 4 => (packFour f).[(i.val : M)]) = f := by
  funext i
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have three : (3 : M) = 2+1 := by exact_mod_cast (show (3 : Nat) = 2+1 by decide)
  rcases cases with rfl | rfl | rfl | rfl <;>
    simp [packFour,three,nth_adjoin_succ]

private theorem row_on_view (e : Turing.Calculus.RelationEquations.Guarded.Templates.Equation) (he : e ∈ equations) (u : WordChoice M) :
    Guarded.Dictionary.Row (modelClosedAlgebra (M := M)) e (view u) := by
  let v := packFour (ModelRelabel.word ∘ u.fields)
  have hv : ∀ i : Fin 4, v.[(i.val : M)] = ModelRelabel.word (u.fields i) :=
    fun i => congrFun (packFour_read (ModelRelabel.word ∘ u.fields)) i
  have typed : Substitution v := ⟨u.word,u.afterA, by
    have eq : (fun i : Fin 4 => ModelRelabel.word v.[(i.val : M)]) = u.fields :=
      funext fun i => (congrArg ModelRelabel.word (hv i)).trans (ModelRelabel.word_involution _)
    rw [eq]; exact u.typed⟩
  have assignment : Subtype.val ∘ view u = (fun i : Fin 4 => modelClass v.[(i.val : M)]) := by
    funext i
    exact congrArg modelClass (hv i).symm
  apply Subtype.ext
  rw [closedAlgebra_eval, closedAlgebra_eval, assignment, modelAlgebra_eval, modelAlgebra_eval]
  apply modelClass_eq.mpr
  exact Derives.single ⟨e,he,v,0,0,typed,Or.inl (by simp [modelMatch,contextWord])⟩

private theorem ordinary_values (a b c : ClosedClass M) :
    ∃ u : WordChoice M, view u 0 = a ∧ view u 1 = b ∧ view u 2 = c := by
  obtain ⟨w,d,p⟩ := InternalDictionary.ordinary_coverage
    (ModelRelabel.closed_map (Or.inl rfl) (closedRep_valid a))
    (ModelRelabel.closed_map (Or.inl rfl) (closedRep_valid b))
    (ModelRelabel.closed_map (Or.inl rfl) (closedRep_valid c)) 0
  let u : WordChoice M := ⟨w,0,![ModelRelabel.word (closedRep a),ModelRelabel.word (closedRep b),ModelRelabel.word (closedRep c),d],p⟩
  have recover (x : ClosedClass M) : modelClass (ModelRelabel.word (ModelRelabel.word (closedRep x))) = x.val :=
    (congrArg modelClass (ModelRelabel.word_involution _)).trans (closedRep_class x)
  exact ⟨u,Subtype.ext (recover a),Subtype.ext (recover b),Subtype.ext (recover c)⟩

private theorem guarded_values (d : ClosedClass M) (h : ModelSafe d.val) :
    ∃ u : WordChoice M, view u 3 = d := by
  obtain ⟨q,hq,eq⟩ := h
  obtain ⟨w,a,b,c,afterA,p⟩ := InternalDictionary.guarded_coverage (ModelRelabel.closed_map (Or.inr rfl) hq)
  let u : WordChoice M := ⟨w,afterA,![a,b,c,ModelRelabel.word q],p⟩
  exact ⟨u,Subtype.ext ((congrArg modelClass (ModelRelabel.word_involution _)).trans eq)⟩

theorem recovered_rows :
    (modelClosedAlgebra (M := M)).ModelsOn (ModelSafe ∘ Subtype.val) := by
  refine ⟨Guarded.Dictionary.Semantics.recover view (ModelSafe ∘ Subtype.val)
    ordinary_values guarded_values row_on_view, ?_⟩
  exact modelSafe_of_closed (closed_application 3 3 [] le_rfl (by simp))

/-- An unrestricted reference row may require several coupled rows. The
result is an internally finite derivation in the same arithmetic model. -/
theorem derives_of_modelRewrite {x y : M} (edge : SearchProgram.ModelRewrite x y) : Derives x y := by
  obtain ⟨e,he,v,front,rest,hv,orient⟩ := edge
  let val : Fin 4 → ClosedClass M := fun i =>
    closedClass v.[(i.val : M)] ((SearchProgram.modelSlot_safe hv i).lower (Arithmetic.zero_le _))
  have safe : ModelSafe (val 3).val := by
    apply modelSafe_of_closed
    simpa [SearchProgram.bias] using SearchProgram.modelSlot_safe hv 3
  have row := (recovered_rows (M := M)).equations e he (val 0) (val 1) (val 2) (val 3) safe
  have bySlots : NativeAlgebra.valuation (val 0) (val 1) (val 2) (val 3) = val :=
    (by
        funext i
        have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
        rcases cases with rfl | rfl | rfl | rfl <;> rfl)
  have equality := congrArg Subtype.val row
  rw [bySlots, closedAlgebra_eval, closedAlgebra_eval] at equality
  change (modelAlgebra (M := M)).eval (fun i : Fin 4 => modelClass v.[(i.val : M)]) e.1 =
    (modelAlgebra (M := M)).eval (fun i : Fin 4 => modelClass v.[(i.val : M)]) e.2 at equality
  rw [modelAlgebra_eval, modelAlgebra_eval] at equality
  have context := (modelClass_eq.mp equality).context front rest
  rcases orient with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact context
  · exact context.symm

theorem derives_of_modelDerives {x y : M} (h : SearchProgram.ModelDerives x y) : Derives x y := by
  obtain ⟨n,trace⟩ := h
  have relation := derives_definable (M := M)
  exact Turing.Arithmetic.InternalTrace.Chain.last_holds trace (Derives x) (by definability) (Derives.refl x)
    (fun _ _ before edge => before.trans (derives_of_modelRewrite edge))

/-- A coded collapse yields a packed-capture derivation. The witnesses in
this theorem may be nonstandard words and chains of nonstandard length. -/
theorem derives_of_selectorCollapse
    (collapse : (Calibration.TermWords.stagedAlgebra (M := M)).constant .D =
      Calibration.TermWords.stagedAlgebra.constant .J) :
    Derives (SearchProgram.selectorConst (M := M) 1) (SearchProgram.selectorConst 0) :=
  derives_of_modelDerives (SearchProgram.modelDerives_of_selectorCollapse collapse)

end I3_276.CodedPacked
