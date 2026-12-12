module
public import Turing.Theory.I0.Iteration.IterationFixedOrdinals

public section


open Turing.OmegaInterpretation

open Turing.SetTheory
namespace Turing.Theory.I0.Iteration

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open Turing.FirstOrder.MembershipFragment (Formula)
open Turing.SetTheory.RelativeHierarchy
open Turing.SetTheory.Classes (RelativeStage includeStage)
open Turing.FirstOrder.MembershipFragment (toFormula toFormula_eval)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Each fixed formula reflects at arbitrarily late stages whose
index is fixed by every finite iterate. -/
theorem Witness.reflecting_common_fixed_stage {height κ W X U graph history square : V}
    (w : Witness height κ W X U graph) (closed : Turing.SetTheory.Rank.SuccClosed w.heightOrdinal.toOrdinal)
    (clock : CarrierRangeClock X) (pairs : square ∈ (X ×ˢ X) ^ X) (onto : range square = X ×ˢ X)
    (states : ∀ n ∈ (ω : V), IterationState height W X (znth history n))
    (start : Ordinal V) {k : Nat} (φ : Formula k) :
    ∃ δ : Ordinal V, start < δ ∧
      (∀ n ∈ (ω : V), MapAt X (kpair.π₁ (znth history n)) δ.val δ.val) ∧
      ∀ args : Fin k → RelativeStage X δ,
        φ.eval (· ∈ ·) args ↔ φ.eval (· ∈ ·) (includeStage X δ ∘ args) := by
  obtain ⟨growth, defined, bounds, monotone⟩ := Turing.SetTheory.Classes.least_growth_function X (toFormula φ)
  obtain ⟨δ, beyond, fixed, reflects⟩ := w.iteration_fixed_ordinals_of_clock closed clock states
    growth defined (fun a => (bounds a).1) monotone start
  refine ⟨δ, beyond, fixed, fun args => ?_⟩
  have closed := Turing.SetTheory.Classes.eval_of_growth_closure X start δ beyond (toFormula φ)
    (fun a small => ⟨(bounds a).1.toOrdinal, reflects a.val small, bounds a⟩) args
  simpa only [toFormula_eval] using closed

end Turing.Theory.I0.Iteration
