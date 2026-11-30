module
public import I0469.ConstructibleCollection
public import I0469.TransitiveClass

@[expose] public section
namespace PalomarI0469.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel
open I0451.Identity (Formula)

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

end PalomarI0469.RelativeHierarchy
