module
public import Turing.Theory.I3.Sentence
public import Turing.Logic.Membership.Extensions
public import Turing.Theory.ZF.Compatibility
@[expose] public section

namespace Turing.Logic.FirstOrder

/-- Extend any axiom predicate in the membership language by the I₃ sentence. -/
def withI3 (base : Turing.Logic.Membership.Theory) : Turing.Logic.Membership.Theory :=
  base.extend (· = i3Axiom)

abbrev ZFI3Axiom := withI3 Axiom

abbrev ZFI3Provable := Turing.Logic.Membership.Theory.Derives ZFI3Axiom

abbrev ZFI3Consistent := Turing.Logic.Membership.Theory.Consistent ZFI3Axiom

def ZFI3Model {V : Type u} (E : V → V → Prop) : Prop :=
  ZFI3Axiom.SatisfiesTheory E

def ZFCI3Axiom (p : Formula) : Prop := Axiom p ∨ p = choiceAxiom ∨ p = i3Axiom

def ZFCI3Provable (p : Formula) : Prop :=
  Turing.Logic.Membership.Theory.Derives ZFCI3Axiom p

def ZFCI3Consistent : Prop := ¬ ZFCI3Provable .bot

def ZFCI3Model {V : Type u} (E : V → V → Prop) : Prop :=
  Turing.Logic.Membership.Theory.SatisfiesTheory ZFCI3Axiom E

end Turing.Logic.FirstOrder
