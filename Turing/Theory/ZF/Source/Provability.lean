module
public import Turing.Theory.ZF.Source.Axioms
public import Turing.Logic.Membership.Deduction
@[expose] public section
namespace Turing.SetTheory.Representation

/-- Compatibility for clients of the finite-context presentation of ZF. -/
abbrev SourceTheorem := Turing.Theory.ZF.Provable

theorem SourceTheorem.mp {p q : Formula} (hp : SourceTheorem p) (hi : SourceTheorem (.imp p q)) :
    SourceTheorem q := Turing.Logic.Membership.Theory.Derives.app hi hp

end Turing.SetTheory.Representation
