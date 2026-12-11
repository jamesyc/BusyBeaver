module
public import Turing.Machine.Tape.Symbolic
public import Turing.RegisterMachine.Basic
@[expose] public section

namespace Turing.RegisterMachine.DecoderFrame

open Turing.Machine.Tape

abbrev Registers := Nat → List Atom

def variables : Registers := fun r => [.rep r]

abbrev assign : Registers → Nat → List Atom → Registers := Turing.RegisterMachine.write

def bitsOf (pc : String) : List Atom := pc.toList.map (fun ch => .bit (ch == '1'))

/-- The control state, rear tape and register order of a right-facing unary decoder. -/
structure Layout where
  root : Nat
  rear : String
  count : Nat
  descending : Bool

def Layout.registers (layout : Layout) : List Nat :=
  if layout.descending then (List.range layout.count).reverse else List.range layout.count

theorem Layout.mem_registers {layout : Layout} {r : Nat} (h : r ∈ layout.registers) :
    r < layout.count := by
  unfold Layout.registers at h
  split at h <;> simpa using h

def Layout.frameNames (layout : Layout) (pc : List Char) (width : Nat) (rs : Registers) :
    WordConfig :=
  let file := layout.registers.flatMap fun i => [.bit false,.bit true] ++ rs i
  ⟨layout.root,true,bitsOf layout.rear,pc.map (fun ch => .bit (ch == '1')) ++
    List.replicate (width - pc.length) (.bit true) ++ [.rep layout.count,.bit false] ++
    file ++ List.replicate 4 (.bit false)⟩

def Layout.frame (layout : Layout) (pc : String) (width : Nat) (rs : Registers) : WordConfig :=
  layout.frameNames pc.toList width rs

theorem Layout.frameNames_eq (layout : Layout) (pc : List Char) (width : Nat) (rs : Registers) :
    layout.frameNames pc width rs = layout.frame (String.ofList pc) width rs := by
  simp [Layout.frame]

theorem Layout.first_bit (layout : Layout) (pc : String) {width : Nat} (positive : 0 < width)
    (rs : Registers) : ∃ b xs, (layout.frame pc width rs).front = .bit b :: xs := by
  unfold Layout.frame Layout.frameNames
  cases pc.toList with
  | nil =>
    cases width with
    | zero => omega
    | succ width => exact ⟨true,_,rfl⟩
  | cons a xs => exact ⟨_,_,rfl⟩

/-- The padding variable follows the register variables. -/
def Layout.values (layout : Layout) (rs : Nat → α) (extra : α) (i : Nat) : α :=
  if i = layout.count then extra else rs i

end Turing.RegisterMachine.DecoderFrame
