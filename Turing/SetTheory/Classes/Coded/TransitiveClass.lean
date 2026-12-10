module
public import Turing.SetTheory.Classes.TransitiveClass
public import Turing.SetTheory.Rank.FoundationSemantics

public section
namespace Turing.Theory.I0.Iteration

export Turing.SetTheory.Classes (TransitiveClass)

namespace TransitiveClass

export Turing.SetTheory.Classes.TransitiveClass
  (mem defined relativize relativize_eval ContainsOmega empty_val succ_val ofNat_val
    omega_val transitive_iff ordinal_iff singleton_val sUnion_val inter_val sdiff_val insert_val)

namespace ContainsOmega

export Turing.SetTheory.Classes.TransitiveClass.ContainsOmega (omega_mem)

end ContainsOmega
end TransitiveClass
end Turing.Theory.I0.Iteration
