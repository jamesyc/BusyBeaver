module
public import I0469.UltrapowerAbsoluteness
public import I0469.ConstructibleReplacement

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Logic.ZFModel (RelativeConstructible)
open I0451.Logic.SetAssignments (at_defines)
open RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable [TransitiveClass.ContainsOmega P]
local notation "Point" => Subtype P

/-- The ultrafilter tests only constructible subsets. All these sets
are present in a transitive inner model with the same ordinals and base. -/
theorem ultrafilter_ascent (X U : Point) (transitive : IsTransitive X.val)
    (ords : ∀ α : Ordinal V, P (α : V)) (filter : UltrafilterOn X U) : UltrafilterOn X.val U.val := by
  have agrees := TransitiveClass.constructible_iff X transitive ords (definableSubsets_val (P := P))
  have present {x : V} (h : RelativeConstructible X.val x) : P x :=
    TransitiveClass.class_contains_constructible X transitive ords (definableSubsets_val (P := P)) h
  let member (p : Point) (x : V) (hx : x ∈ p.val) : Point := ⟨x,TransitiveClass.mem p.property hx⟩
  refine ⟨filter.1,fun A hA => ?_,fun A hA B hB => ?_,fun A hA B ab bx known => ?_,fun A ax known => ?_⟩
  · let a := member U A hA
    obtain ⟨sub,known,nonempty⟩ := filter.2.1 a hA
    exact ⟨(class_subset_iff a X).mp sub,(agrees a).mp known,fun e =>
      nonempty (Subtype.ext (e.trans TransitiveClass.empty_val.symm))⟩
  · let a := member U A hA
    let b := member U B hB
    obtain ⟨c,hc,ca,cb⟩ := filter.2.2.1 a hA b hB
    exact ⟨c.val,hc,(class_subset_iff c a).mp ca,(class_subset_iff c b).mp cb⟩
  · let a := member U A hA
    let b : Point := ⟨B,present known⟩
    exact filter.2.2.2.1 a hA b ((class_subset_iff a b).mpr ab) ((class_subset_iff b X).mpr bx) ((agrees b).mpr known)
  · let a : Point := ⟨A,present known⟩
    rcases filter.2.2.2.2 a ((class_subset_iff a X).mpr ax) ((agrees a).mpr known) with ha | ⟨b,hb,law⟩
    · exact .inl ha
    · exact .inr ⟨b.val,hb,fun t ht => law (member X t ht) ht⟩

/-- Existing local collapses survive, and uniqueness in the outer
model prevents any new collapse certificate from changing a value. -/
theorem collapse_ascent (X U : Point) (transitive : IsTransitive X.val)
    (ords : ∀ α : Ordinal V, P (α : V)) (filter : UltrafilterOn X U)
    (collapse : I0Theory.realizesUltrapowerDef.Evalb ![X,U]) :
    I0Theory.realizesUltrapowerDef.Evalb ![X.val,U.val] := by
  letI := class_zf X.val
  have agrees := TransitiveClass.constructible_iff X transitive ords (definableSubsets_val (P := P))
  have known {x : V} (h : RelativeConstructible X.val x) : P x :=
    TransitiveClass.class_contains_constructible X transitive ords (definableSubsets_val (P := P)) h
  have ambient := ultrafilter_ascent X U transitive ords filter
  have internal := (realizes_ultrapower_eval X U).mp collapse
  have point {f : V} (ad : Admissible X.val f) : P f := by
    obtain ⟨t,rfl⟩ := (representative_eval X.val f).mp ad
    exact known t.graph.property
  have read (f : Point) (ad : Admissible X f) :
      ∃ y : Point, RelativeConstructible X y ∧ ValueAt X U f y ∧ ValueAt X.val U.val f.val y.val := by
    obtain ⟨y,⟨built,hit⟩,_⟩ := internal.1 f ad
    exact ⟨y,built,hit,class_value_sound X U f y transitive ords hit⟩
  apply (realizes_ultrapower_eval X.val U.val).mpr
  refine ⟨fun f hf => ?_,fun y hy => ?_,fun f g hf hg y z fy gz => ?_⟩
  · let t : Point := ⟨f,point hf⟩
    obtain ⟨y,built,_,hit⟩ := read t ((class_admissible_iff X t transitive ords).mpr hf)
    exact ⟨y.val,⟨(agrees y).mp built,hit⟩,fun _ other => ultrapower_value_unique ambient other.2 hit⟩
  · let z : Point := ⟨y,known hy⟩
    obtain ⟨f,hf,hit⟩ := internal.2.1 z ((agrees z).mpr hy)
    exact ⟨f.val,(class_admissible_iff X f transitive ords).mp hf,class_value_sound X U f z transitive ords hit⟩
  · let a : Point := ⟨f,point hf⟩
    let b : Point := ⟨g,point hg⟩
    have ha := (class_admissible_iff X a transitive ords).mpr hf
    have hb := (class_admissible_iff X b transitive ords).mpr hg
    obtain ⟨s,hs,as',hit⟩ := read a ha
    obtain ⟨t,ht,bt,hit'⟩ := read b hb
    obtain rfl := ultrapower_value_unique ambient fy hit
    obtain rfl := ultrapower_value_unique ambient gz hit'
    have cmp := (internal.2.2 a b ha hb s t as' bt).2.2
    exact ⟨(agrees s).mp hs,(agrees t).mp ht,Subtype.ext_iff.symm.trans (cmp.1.trans (class_codeEqual_iff U a b)),
      cmp.2.trans (class_codeMember_iff U a b)⟩

end PalomarI0469.I0Witness
