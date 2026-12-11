module
public import Turing.Machine.PartialRun

/-! Minsky programs with an arbitrary type of register names and control labels.
Finite tables specialize both types to `Fin`; a symbolic program can use an
inductive type for either. A missing successor denotes a halt. -/
@[expose] public section

namespace Turing.RegisterMachine

universe u v w

inductive Instruction (Reg : Type u) (Label : Type v) where
  | inc (reg : Reg) (next : Label)
  | decNZ (reg : Reg) (zeroTarget positiveTarget : Label)
  | jmp (next : Label)
  | halt
  deriving DecidableEq, Repr

abbrev Program (Reg : Type u) (Label : Type v) := Label → Instruction Reg Label

structure State (Reg : Type u) (Label : Type v) where
  pc : Label
  regs : Reg → Nat

variable {Reg : Type u} {Label : Type v} [DecidableEq Reg]

def write {α : Type w} (regs : Reg → α) (reg : Reg) (value : α) : Reg → α :=
  fun r => if r = reg then value else regs r

def step (program : Program Reg Label) (s : State Reg Label) : Option (State Reg Label) :=
  match program s.pc with
  | .inc r next => some ⟨next, write s.regs r (s.regs r + 1)⟩
  | .decNZ r zero positive =>
    match s.regs r with
    | 0 => some ⟨zero, s.regs⟩
    | n + 1 => some ⟨positive, write s.regs r n⟩
  | .jmp next => some ⟨next, s.regs⟩
  | .halt => none

abbrev run (program : Program Reg Label) (n : Nat) (s : State Reg Label) :=
  Turing.PartialRun.advance (step program) s n

abbrev Halts (program : Program Reg Label) := Turing.PartialRun.Halts (step program)

end Turing.RegisterMachine
