module
public import I3_276.Machine.SymbolicReplay
public import Turing.RegisterMachine.Basic
@[expose] public section

open Turing

namespace I3_276.VM
open Turing.Machine.Packed

abbrev Instruction := Turing.RegisterMachine.Instruction Nat String

abbrev Registers := Nat → List Atom

def variables : Registers := fun r => [.rep r]

def assign (rs : Registers) (r : Nat) (x : List Atom) : Registers :=
  fun i => if i = r then x else rs i

def bitsOf (s : String) : List Atom := s.toList.map (fun ch => .bit (ch == '1'))

def frame (pc : String) (width : Nat) (rs : Registers) : WordConfig :=
  let file := (List.range 11).reverse.flatMap fun i => [.bit false,.bit true] ++ rs i
  ⟨78,true,bitsOf "101111100",
    bitsOf pc ++ List.replicate (width - pc.length) (.bit true) ++ [.rep 11,.bit false] ++
      file ++ List.replicate 4 (.bit false)⟩

/-- The same tape display before a binary address has been packaged as a string. -/
def frameNames (pc : List Char) (width : Nat) (rs : Registers) : WordConfig :=
  let file := (List.range 11).reverse.flatMap fun j => [.bit false,.bit true] ++ rs j
  ⟨78,true,bitsOf "101111100", pc.map (fun ch => .bit (ch == '1')) ++
    List.replicate (width - pc.length) (.bit true) ++ [.rep 11,.bit false] ++
    file ++ List.replicate 4 (.bit false)⟩

theorem frameNames_eq (pc n rs) : frameNames pc n rs = frame (String.ofList pc) n rs := by
  simp [frameNames,frame,bitsOf]

def checkStop (src : WordConfig) : Bool :=
  match replay 500 src with
  | none => false
  | some out => out.q == 276

end I3_276.VM
