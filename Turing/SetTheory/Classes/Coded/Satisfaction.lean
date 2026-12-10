module
public import Turing.SetTheory.Classes.Coded.Collection
public import Turing.SetTheory.Classes.Coded.TransitiveClass

@[expose] public section
namespace Turing.Theory.I0.Iteration.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.ZFModel
open Turing.FirstOrder.MembershipFragment (Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

abbrev ConstructiblePoint (X : V) := {x : V // RelativeConstructible X x}

instance {X : V} : TransitiveClass (RelativeConstructible X) where
  mem := class_mem
  defined := by
    have relation := (relativeConstructible_defines (V := V)).to_definable
    definability

/-- Read a formula of the relative constructible class in the ambient model. -/
noncomputable def ambient (X : V) {n : Nat} (φ : Formula n) : SetTheorySemiformula V n :=
  TransitiveClass.relativize (RelativeConstructible X) φ

theorem ambient_eval (X : V) {n : Nat} (φ : Formula n) (v : Fin n → ConstructiblePoint X) :
    (ambient X φ).Eval (fun i => (v i).val) id ↔ φ.eval (fun a b : ConstructiblePoint X => a.val ∈ b.val) v :=
  TransitiveClass.relativize_eval φ v

end Turing.Theory.I0.Iteration.RelativeHierarchy
