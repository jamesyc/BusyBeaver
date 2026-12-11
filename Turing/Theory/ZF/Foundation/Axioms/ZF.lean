module
public import Turing.Theory.ZF.Foundation.Deduction.TheoryProof
public import Turing.Theory.ZF.Foundation.Axioms.BasicTheory
public import Turing.Theory.ZF.Foundation.Axioms.Separation
public import Turing.Theory.ZF.Foundation.Axioms.Replacement.Proof
public import Foundation.FirstOrder.SetTheory.ZF.Model

open Turing.Logic.Membership
@[expose] public section
namespace Turing.SetTheory.Representation.FoundationBridge
open Turing.Logic.Membership
open Turing.Theory.ZF
open Turing.Logic.Membership.Foundation
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
/-- Actual Foundation.ZF axiom translation, without importing unrelated
old gate/calibration or hierarchy-recursion developments. -/
theorem foundation_zf_axiom_translation :
 ∀ p ∈ (𝗭𝗙 : SetTheory), Turing.Theory.ZF.Provable (axiomSource p) := by
 intro p hp
 rcases hp with (hb | hs) | hr
 · exact source_bst_axiom hb
 · cases hs with
   | separation q => exact source_separation_axiom q
 · cases hr with
   | replacement q => exact source_replacement_axiom q
end Turing.SetTheory.Representation.FoundationBridge
