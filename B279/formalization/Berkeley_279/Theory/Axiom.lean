module
public import Turing.Theory.Berkeley.ZF
@[expose] public section

namespace Berkeley_279.Theory
open Turing.Logic.Membership

export Turing.Theory.Berkeley
  (bijection initialOrdinal criticalPoint berkeleyAt berkeleyAxiom berkeleyAxiom_closed)

/-- The axiom predicate used by the published machine statement. -/
def Axiom : Turing.Logic.Membership.Theory := Turing.Theory.Berkeley.zfBerkeley

def Provable (p : Formula) : Prop := Axiom.Derives p

def Consistent : Prop := Axiom.Consistent

def Model {V : Type} (mem : V → V → Prop) : Prop := Axiom.AssignmentValid mem

theorem model_is_ZF {V : Type} {mem : V → V → Prop} (h : Model mem) :
    Turing.Theory.ZF.Model mem := fun p hp => h p (Or.inl hp)
end Berkeley_279.Theory
