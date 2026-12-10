module
public import Turing.FirstOrder.MembershipFragment
@[expose] public section
namespace Turing.FirstOrder.MembershipFragment
abbrev Assignment (D : Type) := D → D
def replace {D : Type} [DecidableEq D] (s : Assignment D) (i x : D) : Assignment D :=
  fun k => if k = i then x else s k
end Turing.FirstOrder.MembershipFragment
namespace Turing.Theory.I0.Iteration
abbrev SliceScope : Unit := ()
end Turing.Theory.I0.Iteration
