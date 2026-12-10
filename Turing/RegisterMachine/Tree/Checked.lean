module

public import Turing.RegisterMachine.Tree

@[expose] public section

namespace Turing.RegisterMachine.DAGTree

variable {R : Nat} {tree : DAGTree R} {selected : Fin tree.size → Bool}

/-- A compilation certificate for the selected sites of a structured program. -/
structure Checked (tree : DAGTree R) (selected : Fin tree.size → Bool := fun _ => true) : Type where
  accepted : tree.resolutionError? selected = none

/-- Resolve selected sites in PC order and return either a certificate or the first error. -/
def check (tree : DAGTree R) (selected : Fin tree.size → Bool := fun _ => true) :
    Except ResolutionError (Checked tree selected) :=
  match h : tree.resolutionError? selected with
  | none => .ok ⟨h⟩
  | some error => .error error

def Checked.instruction (_ : Checked tree selected) (mapReg : Fin R → Fin R)
    (pc : {pc : Fin tree.size // selected pc = true}) : Instruction (Fin R) (Fin tree.size) :=
  tree.program mapReg pc.val

theorem Checked.instruction_resolves (checked : Checked tree selected) (mapReg : Fin R → Fin R)
    (pc : {pc : Fin tree.size // selected pc = true}) :
    tree.instruction? mapReg pc.val.val = some (checked.instruction mapReg pc) :=
  instruction?_of_checked checked.accepted mapReg pc.val pc.property

/-- A certificate for the entire tree exposes a program on all of its labels. -/
def Checked.program (checked : Checked tree) (mapReg : Fin R → Fin R) : Program (Fin R) (Fin tree.size) :=
  fun pc => checked.instruction mapReg ⟨pc, rfl⟩

/-- A selected compilation suffices from this entry point once execution is proved
to stay within the selected sites. Closure is relative to the supplied register map. -/
structure CheckedFrom (tree : DAGTree R) (selected : Fin tree.size → Bool)
    (mapReg : Fin R → Fin R) (entry : Fin tree.size) extends Checked tree selected where
  initial : selected entry = true
  closed : ∀ {before after : State (Fin R) (Fin tree.size)}, selected before.pc = true →
    step (tree.program mapReg) before = some after → selected after.pc = true

theorem CheckedFrom.run_resolves {mapReg : Fin R → Fin R} {entry : Fin tree.size}
    (checked : CheckedFrom tree selected mapReg entry) (regs : Fin R → Nat)
    {n : Nat} {finish : State (Fin R) (Fin tree.size)}
    (ran : run (tree.program mapReg) n ⟨entry, regs⟩ = some finish) :
    tree.instruction? mapReg finish.pc.val = some (tree.program mapReg finish.pc) := by
  have active : selected finish.pc = true :=
    Turing.PartialRun.invariant (P := fun state => selected state.pc = true)
      checked.closed checked.initial ran
  exact checked.toChecked.instruction_resolves mapReg ⟨finish.pc, active⟩

end Turing.RegisterMachine.DAGTree

namespace Turing.RegisterMachine.ProgramTree
export DAGTree (Checked CheckedFrom check)
end Turing.RegisterMachine.ProgramTree
