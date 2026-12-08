module
public import Turing.Theory.ZF.Source.Deduction
public import Turing.Logic.Membership.Soundness

namespace Turing.SetTheory.Representation.FiniteCode
export Turing.Logic.Membership (eval_rename)
end Turing.SetTheory.Representation.FiniteCode

namespace Turing.SetTheory.Representation.NDSemantics

export Turing.Logic.Membership
  (eval_rename ContextTrue RowTrue shift_eval subst_eval context_cons context_shift sound)

end Turing.SetTheory.Representation.NDSemantics
