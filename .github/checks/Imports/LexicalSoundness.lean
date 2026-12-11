module
import Turing.Search.Arithmetic.LexicalPlacement

set_option warningAsError true in
assert_not_imported I3_276.Search.Compile Cryptids.Zf173.Core.TuringMachine

open Turing.Compiler Turing.Compiler.Lexical
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

private def rows : Rows := fun _ => some .halt

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
    {R : Nat → M → Prop} {H : Prop}
    (vm : CodeMachine rows R H) {s : M} (seen : R 0 s) : H := by
  have placed : Placed rows (.op .halt) 0 (fun _ => 0) := .halt rfl
  have stopped : (Program.op .halt).Runs .halt s s := ⟨rfl, rfl⟩
  simpa [End] using placed_sound vm placed stopped seen
