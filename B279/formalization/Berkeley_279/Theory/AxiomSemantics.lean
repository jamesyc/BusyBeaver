module
public import Berkeley_279.Theory.Axiom
public import Turing.Theory.Berkeley.AxiomSemantics
@[expose] public section

namespace Berkeley_279.Theory
export Turing.Theory.Berkeley
  (IsBijection IsInitialOrdinal IsCriticalPoint IsBerkeley HasMovingSet IsBerkeley.hasMovingSet
   holds_bijection holds_initialOrdinal holds_criticalPoint holds_berkeleyAt eval_berkeleyAxiom)
end Berkeley_279.Theory
