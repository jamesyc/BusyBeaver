module
public import Turing.Theory.I0.Iteration.Witness
public import Turing.SetTheory.Classes.Coded.Reflection

public section

open Turing.SetTheory

namespace Turing.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.FirstOrder.MembershipFragment (Formula)
open Turing.SetTheory.Coding.ZFModel (relativeConstructibleStage)

open Turing.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

attribute [local irreducible] MapAt

noncomputable def Witness.classMap {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : ConstructiblePoint X :=
  let image := (w.class_image x.property).exists
  ⟨Classical.choose image, (Classical.choose_spec image).1⟩

theorem Witness.classMap_at {height κ lower X U graph : V} (w : Witness height κ lower X U graph)
    (x : ConstructiblePoint X) : MapAt X U x.val (w.classMap x).val :=
  (Classical.choose_spec (w.class_image x.property).exists).2

end Turing.Theory.I0.Iteration
