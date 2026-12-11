module
import Turing.RegisterMachine.Tree.Execution
import Turing.RegisterMachine.Tree.Tokens

set_option warningAsError true in
assert_not_imported Cryptids.Zf173.Core.RMDefs ZfThirdParty.Tree

open Turing.RegisterMachine

-- The right leaf of the left subtree jumps back to the decrement.
private def tree : DAGTree 1 :=
  .node 3 (.node 2 (.leaf (.dec 0)) (.leaf (.continueTo 1))) (.leaf .halt)

example : tree.wellFormed = true := rfl

example : tree.program id ⟨1, by decide⟩ = .jmp ⟨0, by decide⟩ := rfl

example : tree.inlineProgram id ⟨1, by decide⟩ = .decNZ 0 ⟨2, by decide⟩ ⟨1, by decide⟩ := rfl

example (start : State (Fin 1) (Fin tree.size)) :
    Halts (tree.program id) start ↔ Halts (tree.inlineProgram id) start :=
  halts_bypass_iff _ _ (tree.inline_bypasses id) start

private def rootHalt : DAGTree 1 := .leaf .halt
private def escaped : DAGTree 1 := .leaf (.continueTo 1)

example : rootHalt.sitePath? 0 = some [] ∧ rootHalt.sitePath? 1 = none := by decide
example : rootHalt.instruction? id 0 = some .halt := rfl
example : escaped.wellFormed = true ∧ escaped.resolutionError? = some (.unresolved 0 []) := by decide
example : escaped.resolutionError? (fun _ => false) = none := rfl
example : (DAGTree.node 1 escaped rootHalt).resolutionError? = some .malformedTree := rfl

example (p : Fin 1 → Fin 1) (pc : Fin tree.size) :
    tree.instruction? p pc.val = some (tree.program p pc) :=
  DAGTree.instruction?_of_checked (selected := fun _ => true) (by decide) p pc rfl

example : tree.subtree [false, true] = some (.leaf (.continueTo 1)) := rfl

-- A decrement resolves its zero exit around the loop and its positive exit inside it.
example (mapReg : Fin 1 → Fin 1) :
    tree.program mapReg ⟨0, by decide⟩ = .decNZ (mapReg 0) ⟨2, by decide⟩ ⟨1, by decide⟩ := by
  obtain ⟨zero, positive, hz, hp, instruction⟩ := DAGTree.program_dec_of_leaf
    (root := tree) (pref := [false, false]) (pc := ⟨0, by decide⟩) (mapReg := mapReg)
    (reg := 0) rfl rfl rfl rfl
  have zeroEq : (⟨2, by decide⟩ : Fin tree.size) = zero := Option.some.inj hz
  have positiveEq : (⟨1, by decide⟩ : Fin tree.size) = positive := Option.some.inj hp
  simpa only [← zeroEq, ← positiveEq] using instruction

-- A normally exiting left subtree can be followed by a halting right subtree.
example (reaches : Fin tree.size → Nat → Fin tree.size → Nat → Prop)
    (halts : Fin tree.size → Nat → Prop)
    (prepend : ∀ {a b x y}, reaches a x b y → halts b y → halts a x)
    (initial middle final : Nat)
    (left : DAGTree.SubtreeExecution (root := tree) reaches halts
      (.node 2 (.leaf (.dec 0)) (.leaf (.continueTo 1))) initial .norm middle)
    (right : DAGTree.SubtreeExecution (root := tree) reaches halts (.leaf .halt) middle .halt final) :
    DAGTree.SubtreeExecution (root := tree) reaches halts tree initial .halt final :=
  DAGTree.SubtreeExecution.nodeSeqHalt (root := tree) rfl prepend left right

private def increment : DAGTree 1 := .leaf (.inc 0)
private def incrementPair : DAGTree 1 := .node 2 increment increment

private def recognizeIncrement (t : DAGTree 1) : Option Bool :=
  if t = incrementPair then some false else if t = increment then some true else none

example : incrementPair.tokenize recognizeIncrement = some [false] := rfl

example : (DAGTree.node 3 increment incrementPair).tokenize recognizeIncrement =
    some [true, false] := rfl

example : rootHalt.tokenize recognizeIncrement = none := rfl
