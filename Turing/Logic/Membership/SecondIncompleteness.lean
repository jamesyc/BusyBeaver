module
public import Turing.Logic.SecondIncompleteness
public import Turing.Logic.Membership.Deduction

/-! Membership-calculus instances of the abstract second-incompleteness contract. -/
@[expose] public section
namespace Turing.Logic

namespace Membership.Theory

def deduction (T : Theory) : ImplicationalDeduction Formula where
  proves := T.Derives
  falsum := .bot
  imp := .imp
  apply_imp := Derives.app
  compose := fun a b => a.close_pair b fun _ h j =>
    ND.ii (ND.ie (ND.wk (fun _ => List.mem_cons_of_mem _) j)
      (ND.ie (ND.wk (fun _ => List.mem_cons_of_mem _) h) (ND.ctx List.mem_cons_self)))
  apply_under := fun a b => a.close_pair b fun _ h j =>
    ND.ii (ND.ie (ND.ie (ND.wk (fun _ => List.mem_cons_of_mem _) h) (ND.ctx List.mem_cons_self))
      (ND.ie (ND.wk (fun _ => List.mem_cons_of_mem _) j) (ND.ctx List.mem_cons_self)))

/-- An instance whose box and diagonal witness must preserve sentence closure. -/
def closedDeduction (T : Theory) : ImplicationalDeduction {p : Formula // Closed p} where
  proves p := T.Derives p.val
  falsum := ⟨.bot, trivial⟩
  imp p q := ⟨.imp p.val q.val, p.property, q.property⟩
  apply_imp := T.deduction.apply_imp
  compose := T.deduction.compose
  apply_under := T.deduction.apply_under

end Membership.Theory
end Turing.Logic
