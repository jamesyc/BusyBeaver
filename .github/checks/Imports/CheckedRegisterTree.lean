module
import Turing.RegisterMachine.Tree.Checked

open Turing.RegisterMachine

private def rootHalt : DAGTree 1 := .leaf .halt

private def reachableTree : DAGTree 1 :=
  .node 3 (.node 2 (.leaf .jmpSib) rootHalt) (.leaf .jmpSib)

private def live (pc : Fin reachableTree.size) := decide (pc.val < 2)
private def entryPC : Fin reachableTree.size := ⟨0, by decide⟩
private def haltPC : Fin reachableTree.size := ⟨1, by decide⟩

private def reached : DAGTree.CheckedFrom reachableTree live id entryPC where
  accepted := rfl
  initial := rfl
  closed := by
    intro before after active ran
    have range : before.pc.val < 2 := of_decide_eq_true active
    have which : before.pc = entryPC ∨ before.pc = haltPC := by
      have values : before.pc.val = 0 ∨ before.pc.val = 1 := by omega
      exact values.imp Fin.ext Fin.ext
    rcases which with zero | one
    · have instruction : reachableTree.program id before.pc = .jmp haltPC := by rw [zero]; rfl
      simp [step, instruction] at ran
      subst after
      rfl
    · have instruction : reachableTree.program id before.pc = .halt := by rw [one]; rfl
      simp [step, instruction] at ran

example : reachableTree.resolutionError? = some (.unresolved 2 [true]) := rfl

example (regs : Fin 1 → Nat) {n : Nat} {out : State (Fin 1) (Fin reachableTree.size)}
    (ran : run (reachableTree.program id) n ⟨entryPC, regs⟩ = some out) :
    reachableTree.instruction? id out.pc.val = some (reachableTree.program id out.pc) :=
  reached.run_resolves regs ran
