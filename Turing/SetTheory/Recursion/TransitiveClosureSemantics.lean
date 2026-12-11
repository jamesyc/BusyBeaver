module

public import Foundation.FirstOrder.SetTheory.TransitiveClosure
public import Turing.SetTheory.Recursion.TransitiveClosureSyntax

@[expose] public section

namespace Turing.SetTheory.Recursion

open FFL.FirstOrder.SetTheory

/-- The syntax module uses the pinned Foundation formula for transitive closure. -/
theorem transitiveClosureDef_eq :
    transitiveClosureDef = TransitiveClosure.transClosure.dfn := rfl

end Turing.SetTheory.Recursion
