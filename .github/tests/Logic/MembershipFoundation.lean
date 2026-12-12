module
import Turing.Logic.Membership.Foundation.Semantics.FromSource
import Turing.Logic.Membership.Foundation.Semantics.ToSource
import Turing.Logic.Membership.Foundation.Syntax.Rewriting

open Turing.Logic.Membership

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.Axioms Turing.Theory.ZF.FoundationModels
  Turing.Calculus.CGB2.Certificates.Theory Foundation.FirstOrder.SetTheory.BST.BST

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory Turing.Logic.Membership.Foundation
example {V : Type} [SetStructure V] (p : Turing.Logic.Membership.Formula) (s : Nat → V) :
    Semiformula.Eval ![] s (ofSource 0 p) ↔
      Turing.Logic.Membership.eval (fun x y : V => x ∈ y) p (certificateAssignment 0 ![] s) :=
  certificate_ofSource_eval p 0 ![] s
