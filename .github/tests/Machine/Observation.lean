module
import Turing.SetTheory.BinaryObservation

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.I3.NamedModels

open Turing.SetTheory.Arithmetic Turing.Machine.Binary Turing.SetTheory.Standard
open Turing.Logic.FirstOrder Turing.Logic.Membership.UncheckedSetFormula

namespace ObservationCheck

private def labels : StateEncoding Bool where
  states := [true, false]
  covers q := by cases q <;> decide
  code := ⟨fun q => if q then 7 else 0, by intro q p h; cases q <;> cases p <;> simp_all⟩

private def table : Transition Bool
  | false, true => some ⟨true, .right, true⟩
  | _, _ => none

private def start : Zipper Bool := ⟨false, 5, [true], true, []⟩
private def observed : Zipper Bool := ⟨true, 6, [true, true], false, []⟩

/-- Observe both a state and the new left stack after a transition from a nonblank tape. -/
private def endpoint (c : Levels) : UncheckedSetFormula :=
  both (observeState labels.code true c) (numeral 3 c.left)

private theorem endpointScope {d c} (h : inScope d c) :
    Scoped d (endpoint c) :=
  (scope_both _ _ _).mpr ⟨scope_observeState labels.code true h, scope_numeral _ h.2.1⟩

example : Closed (binaryObservation labels table start endpoint) :=
  binaryObservation_closed labels table start endpoint endpointScope

example (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservation labels table start endpoint) valuation ↔
      ∃ n c, Turing.PartialRun.advance (Turing.Machine.Binary.step table) start.project n = some c ∧ c.state = true ∧
        TapeEncoding.packHalf c.tape.left = 3 := by
  have evalEndpoint {d c env default} (h : inScope d c) :
      holds memSet (endpoint c) d env default ↔
        StateObservation memSet labels.code true (levelValue env c) ∧
          (levelValue env c).left = Turing.SetTheory.Standard.natSet 3 := by
    rw [endpoint, holds_both, holds_observeState labels.code true h, holds_numeral _ h.2.1]
    exact and_congr_right fun _ => ⟨numeral_eq, by
      intro eq
      change env c.left = Turing.SetTheory.Standard.natSet 3 at eq
      rw [eq]
      exact numeral_natSet _⟩
  rw [eval_binaryObservation_iff_execute labels table start endpoint endpointScope valuation
    (fun c => StateObservation memSet labels.code true c ∧ c.left = Turing.SetTheory.Standard.natSet 3)
    evalEndpoint]
  simp only [stateObservation_iff]
  simp only [encodeConfiguration, natSet_injective.eq_iff]

private def continuing : Transition Bool := fun q b =>
  if q then some ⟨false, .left, false⟩ else table q b

/-- The observed state can still take another transition. -/
example (valuation : Nat → ZFSet.{0}) :
    eval memSet (binaryObservation labels continuing start (observeState labels.code true)) valuation := by
  exact (eval_observeState_iff_execute labels continuing start true valuation).mpr
    ⟨1, observed.project, rfl, rfl⟩

example : (Zipper.step continuing observed).isSome = true := rfl

end ObservationCheck
