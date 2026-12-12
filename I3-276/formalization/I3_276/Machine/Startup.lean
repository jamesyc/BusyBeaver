module
public import I3_276.Literal
public meta import I3_276.Literal
public meta import Turing.Verification.PackedReplay
public import Turing.Machine.Packed
public import Turing.Machine.Simulation
@[expose] public section

open I3_276.Shared

open Turing

namespace I3_276

open Turing.Machine.Packed

/-- Low bit first, as in the literal machine semantics. -/
def tapeBits (bits : List Bool) : Nat :=
  bits.foldr (fun b tail => 2 * tail + b.toNat) 0

/-- Control address, trailing ones, separator, and reverse-ordered unary registers.
Each register is separated by a zero and has a mandatory first one. -/
def registerFrame (address : List Bool) (padding : Nat) (values : List Nat) : Configuration :=
  ⟨78, 0x7d, tapeBits (address ++ List.replicate padding true ++ [false] ++
    values.reverse.flatMap (fun n => false :: List.replicate (n+1) true))⟩

def firstVisit : Configuration := ⟨78, 0x7d, 0x24⟩

def bootFrame : Configuration :=
  registerFrame [false, false, true, false, false, true, false] 88 [0,0,7,0,0,0,0,0,0,0,0]


/-- Re-entry at the start of the scheduler with all eleven registers zero. -/
def schedulerFrame : Configuration := registerFrame [] 198 (List.replicate 11 0)

section
set_option maxRecDepth 32768
set_option maxHeartbeats 9000000

theorem blank_to_firstVisit : Turing.PartialRun.advance (Turing.Machine.Packed.step machine) blank 56 = some firstVisit := by decide +kernel

/-- The literal bootstrap initializes the eleven-register frame. -/
theorem blank_to_bootFrame : Turing.PartialRun.advance (Turing.Machine.Packed.step machine) blank 40140 = some bootFrame := by replay_segment 2048

theorem bootFrame_halting_iff : Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) blank ↔ Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) bootFrame :=
  Turing.PartialRun.halts_iff_of_advance blank_to_bootFrame

/-- The first two phases of literal execution join at the initialization frame. -/
theorem blank_to_scheduler : Turing.PartialRun.advance (Turing.Machine.Packed.step machine) blank 106890 = some schedulerFrame := by
  have initialized : Turing.PartialRun.advance (Turing.Machine.Packed.step machine) bootFrame 66750 = some schedulerFrame := by replay_segment 2048
  have replay := Turing.PartialRun.advance_join blank_to_bootFrame initialized
  exact replay

theorem scheduler_halting_iff : Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) blank ↔ Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) schedulerFrame :=
  Turing.PartialRun.halts_iff_of_advance blank_to_scheduler

end
end I3_276
