module
public import Turing.Theory.ZF.Foundation.Axioms.Infinity

open Turing.Logic.Membership
@[expose] public section
namespace Turing.SetTheory.Representation.FoundationBridge
open Turing.Logic.Membership
open Turing.Theory.ZF
open Turing.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

/-- Every actual pinned BasicSetTheory axiom has an exact source-Turing.SetTheory.Representation proof.
No theorem premise stands in for an axiom's derivation. -/
theorem source_bst_axiom {p : SetTheorySentence} (hp : BasicSetTheory p) :
 Turing.Theory.ZF.Provable (axiomSource p) := by
 cases hp with
 | equality p hp => exact source_equality_axiom hp
 | empty_set => exact source_bstEmpty
 | extensionality => exact source_bstExtensionality
 | pairing => exact source_bstPair
 | union => exact source_bstUnion
 | power_set => exact source_bstPower
 | infinity => exact source_bstInfinity
 | foundation => exact source_bstFoundation

end Turing.SetTheory.Representation.FoundationBridge
