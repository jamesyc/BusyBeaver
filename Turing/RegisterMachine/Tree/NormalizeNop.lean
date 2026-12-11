module

public import Turing.RegisterMachine.Tree.Navigation

/-! Normalize zero-depth breaks in structured register programs. -/

@[expose] public section

namespace Turing.RegisterMachine.DAGTree

variable {R : Nat}

/-- The compiler's zero-depth break advances to the next leaf. At a left
child this is the standard right-sibling jump. -/
def normalizeOp : DAGPrim R → DAGPrim R
  | .breakTo 0 => .jmpSib
  | op => op

/-- Rewrite zero-depth breaks as right-sibling jumps. Use `safeNop` to check
that the rewrite preserves the resolved program. -/
def normalizeNop : DAGTree R → DAGTree R
  | .leaf op => .leaf (normalizeOp op)
  | .node n left right => .node n (normalizeNop left) (normalizeNop right)

@[simp] theorem normalizeNop_size (tree : DAGTree R) : (normalizeNop tree).size = tree.size := by
  cases tree <;> rfl

@[simp] theorem normalizeNop_leaf (op : DAGPrim R) :
    normalizeNop (.leaf op) = .leaf (normalizeOp op) := rfl

@[simp] theorem normalizeNop_locate (tree : DAGTree R) (path : List Bool) (base : Nat) :
    (normalizeNop tree).locate path base = tree.locate path base := by
  induction tree generalizing path base with
  | leaf op =>
    rw [normalizeNop_leaf]
    cases path <;> rfl
  | node count left right ihl ihr =>
    cases path with
    | nil => rfl
    | cons edge rest =>
      cases edge <;> simp only [normalizeNop, DAGTree.locate, normalizeNop_size, ihl, ihr]

@[simp] theorem normalizeNop_afterPath (tree : DAGTree R) (path : List Bool) :
    (normalizeNop tree).afterPath path = tree.afterPath path := by
  simp only [DAGTree.afterPath, normalizeNop_locate]

theorem normalizeNop_nthSiteAux (tree : DAGTree R) (i : Nat) (pre : List Bool) :
    (normalizeNop tree).nthSiteAux i pre =
      (tree.nthSiteAux i pre).map (fun site => (site.1, normalizeOp site.2)) := by
  induction tree generalizing i pre with
  | leaf op =>
    rw [normalizeNop_leaf]
    simp only [DAGTree.nthSiteAux]
    split <;> rfl
  | node count left right ihl ihr =>
    simp only [normalizeNop, DAGTree.nthSiteAux, normalizeNop_size]
    split <;> simp only [ihl, ihr]

theorem normalizeNop_nthSite (tree : DAGTree R) (i : Nat) :
    (normalizeNop tree).nthSite i =
      (tree.nthSite i).map (fun site => (site.1, normalizeOp site.2)) :=
  normalizeNop_nthSiteAux tree i []

/-- A structural condition: every zero-depth break is an immediate left child. -/
def safeNop : DAGTree R → Bool → Bool
  | .leaf (.breakTo 0), leftChild => leftChild
  | .leaf _, _ => true
  | .node _ left right, _ => safeNop left true && safeNop right false

private theorem safeNop_nthSiteAux (tree : DAGTree R) (leftChild : Bool) (i : Nat)
    (pre path : List Bool) (safe : tree.safeNop leftChild = true)
    (hprefix : leftChild = true → pre.head? = some false)
    (site : tree.nthSiteAux i pre = some (path, .breakTo 0)) :
    path.getLast? = some false := by
  induction tree generalizing leftChild i pre path with
  | leaf op =>
    cases i with
    | zero =>
      simp only [DAGTree.nthSiteAux, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at site
      rcases site with ⟨rfl, rfl⟩
      simpa only [List.getLast?_reverse] using hprefix safe
    | succ i => simp [DAGTree.nthSiteAux] at site
  | node count left right ihl ihr =>
    have both : safeNop left true = true ∧ safeNop right false = true :=
      Bool.and_eq_true_iff.mp safe
    simp only [DAGTree.nthSiteAux] at site
    split at site
    · exact ihl true i (false :: pre) path both.1 (by intro; rfl) site
    · exact ihr false (i - left.size) (true :: pre) path both.2 (by simp) site

/-- Normalize one instruction, preserving its operands and the resolver's
success or failure. The PC types agree by `normalizeNop_size`. -/
private theorem normalize_resolveSite (tree : DAGTree R) (mapReg : Fin R → Fin R)
    (path : List Bool) (op : DAGPrim R)
    (leftChild : op = .breakTo 0 → path.getLast? = some false) :
    HEq (tree.normalizeNop.resolveSite mapReg (path, normalizeOp op))
      (tree.resolveSite mapReg (path, op)) := by
  cases tree <;> apply heq_of_eq
  all_goals
    cases op <;> try (simp only [normalizeOp, DAGTree.resolveSite,
      normalizeNop_locate, normalizeNop_afterPath]; rfl)
    rename_i depth
    cases depth with
    | zero =>
      obtain ⟨pre, rfl⟩ := List.getLast?_eq_some_iff.mp (leftChild rfl)
      simp only [normalizeOp, DAGTree.resolveSite, leftChild rfl, BEq.rfl, ↓reduceIte,
        List.dropLast_concat, normalizeNop_locate, DAGTree.cutPath,
        DAGTree.cutPathRev, Option.map_some, List.reverse_reverse, Option.bind_some,
        DAGTree.afterPath_append_false]
      rfl
    | succ depth =>
      simp only [normalizeOp, DAGTree.resolveSite, normalizeNop_afterPath]
      rfl

/-- Normalization preserves resolution itself, including its success or failure. -/
theorem normalizeNop_instruction? (tree : DAGTree R) (safe : tree.safeNop false = true)
    (mapReg : Fin R → Fin R) (i : Nat) :
    HEq (tree.normalizeNop.instruction? mapReg i) (tree.instruction? mapReg i) := by
  unfold DAGTree.instruction?
  rw [normalizeNop_nthSite]
  cases h : tree.nthSite i with
  | none => cases tree <;> rfl
  | some site =>
    rcases site with ⟨path, op⟩
    simp only [Option.map_some, Option.bind_some]
    apply normalize_resolveSite
    intro eq
    subst op
    exact safeNop_nthSiteAux tree false i [] path safe (by simp) h

/-- Normalization preserves the compiled program under any register map. -/
theorem normalizeNop_program (tree : DAGTree R) (safe : tree.safeNop false = true)
    (mapReg : Fin R → Fin R) : HEq (tree.normalizeNop.program mapReg) (tree.program mapReg) := by
  cases tree <;> apply heq_of_eq <;> funext pc
  all_goals
    exact congrArg (·.getD Instruction.halt)
      (eq_of_heq (normalizeNop_instruction? _ safe mapReg pc.val))

end Turing.RegisterMachine.DAGTree

namespace Turing.RegisterMachine.ProgramTree

export DAGTree (normalizeNop safeNop normalizeNop_instruction? normalizeNop_program)

end Turing.RegisterMachine.ProgramTree
