module
public import Turing.Theory.I0.Iteration.Choice.ChoiceForcingCarrier
public import Turing.SetTheory.Choice.CarrierPresentation
public import Turing.SetTheory.Choice.DependentOnTuples
public import Turing.SetTheory.Graphs.FiniteTupleSurjection
public import Turing.SetTheory.Choice.DependentChoice

public section

open Turing.SetTheory Turing.SetTheory.Choice
namespace Turing.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Rank (cumulativeLevel)
open Turing.SetTheory.Choice

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Ordinary dependent choice holds throughout L(V_{λ+1}) at a limit
height containing the naturals. Its carrier relations have branches by
ambient DC, and its ordinal covers reduce arbitrary relations to them. -/
theorem rank_constructible_pointed (γ : Ordinal V) (closed : Turing.SetTheory.Rank.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) (carrier : X = cumulativeLevel (γ.succ : V))
    (dc : PointedDC V) : PointedDC (ConstructiblePoint X) := by
  let C := carrierPoint X
  have present : Turing.SetTheory.Coding.ZFModel.RelativeConstructible X (cumulativeLevel (γ.succ : V)) := by
    rw [← carrier]
    exact base_in_class X
  have carrierDC : PointedOn C := fun r a =>
    carrier_pointed_choice γ closed present naturals dc C r a (by change X ⊆ _; rw [carrier])
  have charts := rank_carrier_presentation γ closed naturals carrier
  obtain ⟨q,fn,onto⟩ := charts.words
  exact pointed_of_tuple_choice (carrierDC.of_surjection fn onto) charts.covers

end Turing.SetTheory.RelativeHierarchy
