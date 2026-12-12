module
public import I3_276.Machine.RegisterGraph
public import Turing.RegisterMachine.Tape.UnarySimulation
public import Turing.RegisterMachine.Basic
@[expose] public section

open I3_276.Shared

open Turing

namespace I3_276.VM
open Turing.Machine.Packed
open Turing.Machine.Tape.WordConfig (decode)
def PositiveReach (a b : Configuration) : Prop := ∃ n, 0 < n ∧ Turing.PartialRun.advance (Turing.Machine.Packed.step machine) a n = some b

theorem positive_edge {pc rs dst} (h : FirstTrace (frame pc 64 rs) dst)
    (v : Nat → Nat) : PositiveReach (decode (frame pc 64 rs) v) (decode dst v) := by
  obtain ⟨b,xs,hfront⟩ := layout.first_bit (controlBits pc) (show 0 < 64 by decide) rs
  have positive : 0 < symStepCost v (frame pc 64 rs) := by
    simp [symStepCost, Turing.Machine.Tape.symStepCost, hfront]
  obtain ⟨n, progress, path⟩ := Turing.Machine.Tape.FirstTrace.costed_positive h positive
  exact ⟨n, progress, path.realizes (fun stepEq => symStep_run_cost stepEq v)⟩

def Valid : Instruction → Prop
  | .inc r dst => r < 11 ∧ dst.length ≤ 64
  | .decNZ r _ nz => r < 11 ∧ nz.length ≤ 64
  | _ => True

instance (instr : Instruction) : Decidable (Valid instr) := by
  cases instr <;> unfold Valid <;> infer_instance

end I3_276.VM
