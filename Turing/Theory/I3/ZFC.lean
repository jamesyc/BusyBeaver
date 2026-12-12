module
public import Turing.Theory.I3.Extension
public import Turing.Logic.Membership.TheorySemantics
public import Turing.Theory.ZF.Axioms

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.Membership (Formula choiceAxiom)

/-- The ZFC + I₃ preset is an ordinary composition of theory extensions. -/
def ZFCI3Axiom : Theory :=
  Membership.withI3 (Turing.Logic.AxiomSet.adjoin Turing.Theory.ZF.Axiom choiceAxiom)

def ZFCI3Provable (p : Formula) : Prop :=
  Turing.Logic.Membership.Theory.Derives ZFCI3Axiom p

def ZFCI3Consistent : Prop := ¬ ZFCI3Provable .bot

def ZFCI3Model {V : Type u} (E : V → V → Prop) : Prop :=
  Turing.Logic.Membership.Theory.AssignmentValid ZFCI3Axiom E

end Turing.Theory.I3
