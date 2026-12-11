module
public import Turing.SetTheory.Classes.Coded.MapOperations
public import Turing.Theory.I0.Iteration.Limit.CarrierDiagramDefinition
public import Turing.Theory.I0.Iteration.Limit.CarrierLimitTail
public import Turing.SetTheory.Rank.FoundationSemantics

public section

open Turing.SetTheory
namespace Turing.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory


open Turing.SetTheory.RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
local notation "E" => (fun (a b : V) => a ∈ b)

end Turing.Theory.I0.Iteration
