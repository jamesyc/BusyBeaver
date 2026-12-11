module
public import Turing.Calculus.SevenHead.Codes.HeadEvaluation
@[expose] public section
namespace Turing.Calculus.SevenHead.Codes
universe u
variable {α : Type u}

theorem evalCode_erase_self_under_two (n i j : Nat) (hni : n ≠ i) (hnj : n ≠ j)
    (mem : α → α → Prop) (s : Assignment α) (c x y : α) :
    evalCode mem n (Turing.Store.set (Turing.Store.set (Turing.Store.set s n c) i x) j y) ↔
      evalCode mem n (Turing.Store.set (Turing.Store.set s i x) j y) := by
  rw [Turing.Store.set_comm s (a := n) (b := i) hni c x,
    Turing.Store.set_comm (Turing.Store.set s i x) (a := n) (b := j) hnj c y]
  exact evalCode_self_independent n mem (Turing.Store.set (Turing.Store.set s i x) j y) c

end Turing.Calculus.SevenHead.Codes
