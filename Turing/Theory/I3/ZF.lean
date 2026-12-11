module
public import Turing.Theory.I3.Extension
public import Turing.Theory.ZF.Axioms
@[expose] public section

namespace Turing.Theory.I3

abbrev ZFI3Axiom := withI3 Turing.Theory.ZF.Axiom

abbrev ZFI3Provable := Turing.Logic.Membership.Theory.Derives ZFI3Axiom

abbrev ZFI3Consistent := Turing.Logic.Membership.Theory.Consistent ZFI3Axiom

def ZFI3Model {V : Type u} (E : V → V → Prop) : Prop :=
  ZFI3Axiom.SatisfiesTheory E

end Turing.Theory.I3

namespace Turing.Logic.FirstOrder
export Turing.Theory.I3 (ZFI3Axiom ZFI3Provable ZFI3Consistent ZFI3Model)
end Turing.Logic.FirstOrder
