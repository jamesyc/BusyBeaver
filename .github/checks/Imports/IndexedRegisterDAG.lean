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
#guard shared.lookupUncached 1 0 == some ([false], .halt)
#guard shared.lookupUncached 1 1 == some ([true], .halt)
#guard shared.lookupUncached 1 2 == none

def cached : shared.CheckedCounts where
  atNode i := i.val + 1
  valid i := by
    have bound : i.val < 2 := i.isLt
    have cases : i = 0 ∨ i = 1 := by
      rcases show i.val = 0 ∨ i.val = 1 by omega with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases cases with rfl | rfl <;> rfl

#guard shared.lookup cached 1 1 == some ([true], .halt)

example : shared.lookup cached 1 1 = (shared.unfoldTree 1).nthSite 1 :=
  shared.lookup_eq_unfoldTree cached 1 1

example : shared.lookupUncached 1 1 = (shared.unfoldTree 1).nthSite 1 :=
  shared.lookupUncached_eq_unfoldTree 1 1

example : (ProgramTree.branch (.leaf (.halt : DAGPrim 1)) (.leaf .halt)).wellFormed = true := rfl

-- The automatic cache is executable, checked, and reusable by direct DAG resolution.
example : shared.countArray = #[1, 2] := by decide
example : (shared.prepare.toOption.map fun cache => cache.atNode 1) = some 2 := by decide
#guard (shared.prepare.toOption.bind fun cache =>
    (shared.instruction? cache 1 (fun _ => true) 0).map fun instruction =>
      match instruction with | .halt => true | _ => false) == some true
#guard (shared.checkCounts #[1, 3]).toOption.isNone

#guard (shared.prepare.toOption.bind fun cache =>
    (shared.checkProgram cache 1 (fun _ => true)).toOption.map fun checked =>
      match checked.program ⟨0, cache.positive shared 1⟩ with | .halt => true | _ => false) == some true

def unresolved : IndexedDAG 1 1 where
  node _ := .leaf (.inc 0)

-- An unresolved successor stays a compilation error, rather than becoming halt.
#guard (unresolved.prepare.toOption.map fun cache =>
    match unresolved.checkProgram cache 0 (fun _ => true) with
    | .error counters => counters == [0]
    | .ok _ => false) == some true

end IndexedRegisterDAG
