module
public import Turing.Theory.I3.Sentence
public import Turing.Logic.Membership.TheorySemantics
public import Turing.Theory.ZF.Axioms

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.Membership (Formula choiceAxiom)

/-- The ZFC + I₃ predicate in its original right-associated form. -/
def ZFCI3Axiom (p : Formula) : Prop := Turing.Theory.ZF.Axiom p ∨ p = choiceAxiom ∨ p = i3Axiom

def ZFCI3Provable (p : Formula) : Prop :=
  Turing.Logic.Membership.Theory.Derives ZFCI3Axiom p

def ZFCI3Consistent : Prop := ¬ ZFCI3Provable .bot

def ZFCI3Model {V : Type u} (E : V → V → Prop) : Prop :=
  Turing.Logic.Membership.Theory.Models ZFCI3Axiom E

end Turing.Theory.I3
