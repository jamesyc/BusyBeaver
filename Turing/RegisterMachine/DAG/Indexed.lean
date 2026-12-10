module

public import Turing.RegisterMachine.Tree

@[expose] public section

namespace Turing.RegisterMachine

/-- Children refer only to earlier nodes, enforcing acyclicity at construction. -/
inductive IndexedNode (R before : Nat) where
  | leaf (op : DAGPrim R)
  | branch (left right : Fin before)

structure IndexedDAG (R count : Nat) where
  node (index : Fin count) : IndexedNode R index.val

namespace IndexedDAG

variable {R count : Nat} (graph : IndexedDAG R count)

def nodeCount (_ : IndexedDAG R count) : Nat := count

def earlier (parent : Fin count) (child : Fin parent.val) : Fin count :=
  ⟨child.val, Nat.lt_trans child.isLt parent.isLt⟩

def unfoldTree (index : Fin count) : ProgramTree R :=
  match graph.node index with
  | .leaf op => .leaf op
  | .branch left right => .branch (unfoldTree (earlier index left)) (unfoldTree (earlier index right))
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

def leafCount (index : Fin count) : Nat :=
  match graph.node index with
  | .leaf _ => 1
  | .branch left right => leafCount (earlier index left) + leafCount (earlier index right)
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

theorem unfold_size (index : Fin count) : (graph.unfoldTree index).size = graph.leafCount index := by
  rw [unfoldTree, leafCount]
  cases graph.node index with
  | leaf => rfl
  | branch left right =>
    rw [ProgramTree.branch_size, unfold_size (earlier index left), unfold_size (earlier index right)]
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

/-- A proposed cache is checked by a local equation at each node. -/
structure CheckedCounts where
  atNode : Fin count → Nat
  valid : ∀ i, atNode i = match graph.node i with
    | .leaf _ => 1
    | .branch left right => atNode (earlier i left) + atNode (earlier i right)

theorem CheckedCounts.eq_leafCount (cache : graph.CheckedCounts) (i : Fin count) :
    cache.atNode i = graph.leafCount i := by
  rw [cache.valid i, leafCount]
  cases graph.node i with
  | leaf => rfl
  | branch left right =>
    dsimp only
    rw [CheckedCounts.eq_leafCount cache (earlier i left), CheckedCounts.eq_leafCount cache (earlier i right)]
termination_by i.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

def lookupAux (countAt : Fin count → Nat) (index : Fin count) (pc : Nat)
    (prefixRev : List Bool) : Option (List Bool × DAGPrim R) :=
  match graph.node index with
  | .leaf op => if pc = 0 then some (prefixRev.reverse, op) else none
  | .branch left right =>
    let limit := countAt (earlier index left)
    if pc < limit then lookupAux countAt (earlier index left) pc (false :: prefixRev)
    else lookupAux countAt (earlier index right) (pc - limit) (true :: prefixRev)
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

/-- Resolve a leaf by index without constructing the unfolded tree. -/
def lookup (index : Fin count) (pc : Nat) : Option (List Bool × DAGPrim R) :=
  graph.lookupAux graph.leafCount index pc []

/-- Use checked counts to resolve a leaf without recounting child subgraphs. -/
def lookupCached (cache : graph.CheckedCounts) (index : Fin count)
    (pc : Nat) : Option (List Bool × DAGPrim R) :=
  graph.lookupAux cache.atNode index pc []

private theorem lookupAux_eq_unfoldTree (index : Fin count) (pc : Nat) (prefixRev : List Bool) :
    graph.lookupAux graph.leafCount index pc prefixRev =
      (graph.unfoldTree index).nthSiteAux pc prefixRev := by
  rw [lookupAux, unfoldTree]
  cases graph.node index with
  | leaf => rfl
  | branch left right =>
    simp only [ProgramTree.branch, DAGTree.nthSiteAux, unfold_size]
    split
    · exact lookupAux_eq_unfoldTree (earlier index left) _ _
    · exact lookupAux_eq_unfoldTree (earlier index right) _ _
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

theorem lookup_eq_unfoldTree (index : Fin count) (pc : Nat) :
    graph.lookup index pc = (graph.unfoldTree index).nthSite pc := lookupAux_eq_unfoldTree graph index pc []

theorem lookupCached_eq_unfoldTree (cache : graph.CheckedCounts) (index : Fin count) (pc : Nat) :
    graph.lookupCached cache index pc = (graph.unfoldTree index).nthSite pc := by
  have same : cache.atNode = graph.leafCount := funext (CheckedCounts.eq_leafCount graph cache)
  rw [lookupCached, same]
  exact graph.lookup_eq_unfoldTree index pc

/-- Branches always have the right cached counts. Leaf primitive validity
suffices to validate the entire unfolding. -/
theorem unfold_wellFormed
    (valid : ∀ index op, graph.node index = .leaf op → DAGTree.primValid op = true)
    (index : Fin count) : (graph.unfoldTree index).wellFormed = true := by
  rw [unfoldTree]
  cases h : graph.node index with
  | leaf op => exact valid index op h
  | branch left right =>
    simp only [ProgramTree.branch_wellFormed, unfold_wellFormed valid (earlier index left),
      unfold_wellFormed valid (earlier index right), Bool.and_self]
termination_by index.val
decreasing_by all_goals first | exact left.isLt | exact right.isLt

end IndexedDAG
end Turing.RegisterMachine
