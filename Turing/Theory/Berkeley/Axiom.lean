module
public import Turing.Theory.Berkeley.Sentence
public import Turing.Theory.ZF.Axioms
@[expose] public section

namespace Turing.Theory.Berkeley
open Turing.Logic.FirstOrder

/-- ZF plus the displayed Berkeley sentence. Choice is not an added axiom. -/
def Axiom (p : Formula) : Prop := Turing.Theory.ZF.Axiom p ∨ p = berkeleyAxiom

def Provable (p : Formula) : Prop := Turing.Logic.Membership.Theory.Derives Axiom p
def Consistent : Prop := ¬Provable .bot

def Model {V : Type} (mem : V → V → Prop) : Prop :=
  ∀ p, Axiom p → ∀ s : Nat → V, eval mem p s

theorem model_is_ZF {V : Type} {mem : V → V → Prop} (h : Model mem) :
    Turing.Theory.ZF.Model mem := fun p hp => h p (Or.inl hp)

end Turing.Theory.Berkeley
