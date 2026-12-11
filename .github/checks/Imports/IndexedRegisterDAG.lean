module
import Turing.RegisterMachine.DAG.Indexed
import Turing.RegisterMachine.Tree.Checked
meta import Turing.RegisterMachine.DAG.Indexed
meta import Turing.RegisterMachine.Tree

namespace IndexedRegisterDAG

open Turing.RegisterMachine

def shared : IndexedDAG 1 2 where
  node i := if h : i.val = 0 then .leaf .halt
    else .branch ⟨0, Nat.pos_of_ne_zero h⟩ ⟨0, Nat.pos_of_ne_zero h⟩

#guard shared.nodeCount == 2
#guard shared.leafCount 1 == 2
#guard shared.lookup 1 0 == some ([false], .halt)
#guard shared.lookup 1 1 == some ([true], .halt)
#guard shared.lookup 1 2 == none

def cached : shared.CheckedCounts where
  atNode i := i.val + 1
  valid i := by
    have bound : i.val < 2 := i.isLt
    have cases : i = 0 ∨ i = 1 := by
      rcases show i.val = 0 ∨ i.val = 1 by omega with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases cases with rfl | rfl <;> rfl

#guard shared.lookupCached cached 1 1 == some ([true], .halt)

example : shared.lookupCached cached 1 1 = (shared.unfoldTree 1).nthSite 1 :=
  shared.lookupCached_eq_unfoldTree cached 1 1

example : shared.lookup 1 1 = (shared.unfoldTree 1).nthSite 1 :=
  shared.lookup_eq_unfoldTree 1 1

example : (ProgramTree.branch (.leaf (.halt : DAGPrim 1)) (.leaf .halt)).wellFormed = true := rfl

end IndexedRegisterDAG
