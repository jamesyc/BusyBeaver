/- Adapted from I3-276 at Turing commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module

public import Berkeley_279.Machine.GraphExecution
public import Berkeley_279.Machine.Decoder
public meta import Berkeley_279.Machine.Decoder
public meta import Turing.Verification.PackedReplay
public import Turing.RegisterMachine.Decoder.Soundness

open Turing.Machine.Simulation (Terminates)
@[expose] public section

open Berkeley_279.Machine

namespace Berkeley_279.Native.Decoder

open Turing.Machine Turing.Machine.Packed
open Turing.RegisterMachine (DecoderSoundness ReachesFrame)

abbrev State := Turing.RegisterMachine.State Nat Nat

abbrev step := Turing.RegisterMachine.step program

def accepts (pc : Nat) (instr : Turing.RegisterMachine.Instruction Nat Nat) : Prop :=
  verifySite (addr pc) (decode instr) = true ∧ Valid (decode instr)

def frame (s : State) (c : Configuration) : Prop :=
  ∃ slack, c = (CounterState.mk (addr s.pc) s.regs slack).config

private theorem reachesFrame {a b : Configuration} {s : State} (reach : PositiveReach a b)
    (endFrame : frame s b) : ReachesFrame (Packed.step mirrorMachine) frame a s := by
  obtain ⟨n, pos, runTo⟩ := reach
  exact ⟨n, b, pos, runTo, endFrame⟩

theorem decoderSound : DecoderSoundness accepts (Packed.step mirrorMachine) frame := by
  constructor
  · intro s c r dst represented checked
    obtain ⟨slack, rfl⟩ := represented
    exact reachesFrame (counter_increment ⟨addr s.pc, s.regs, slack⟩ r (addr dst) checked.1 checked.2)
      ⟨slack + 1, rfl⟩
  · intro s c r z p represented checked empty
    obtain ⟨slack, rfl⟩ := represented
    exact reachesFrame
      (counter_decrement_zero ⟨addr s.pc, s.regs, slack⟩ r (addr p) (addr z) checked.1 checked.2 empty)
      ⟨slack, rfl⟩
  · intro s c r z p n represented checked value
    obtain ⟨slack, rfl⟩ := represented
    have move := counter_decrement_positive ⟨addr s.pc, s.regs, slack⟩ r (addr p) (addr z)
      checked.1 checked.2 (by change s.regs r ≠ 0; omega)
    have sub : s.regs r - 1 = n := by omega
    exact reachesFrame move ⟨slack + 1, by simp only [CounterState.update, sub]⟩
  · intro s c dst represented checked
    obtain ⟨slack, rfl⟩ := represented
    exact reachesFrame (counter_jump ⟨addr s.pc, s.regs, slack⟩ (addr dst) checked.1) ⟨slack, rfl⟩
  · intro s c represented checked
    obtain ⟨slack, rfl⟩ := represented
    have stopped := verifySite_sound checked.1 (CounterState.mk (addr s.pc) s.regs slack).values
    simpa only [Turing.PartialRun.Halts, CounterState.config] using stopped

variable (verifiedAt : ∀ i, i < count →
  verifySite (addr i) (decode (cmd i)) = true ∧ Valid (decode (cmd i)))

include verifiedAt in
theorem simulation : Turing.Machine.Simulation.SegmentSimulation step (Packed.step mirrorMachine)
    (fun s c => s.pc < count ∧ frame s c) :=
  decoderSound.segmentSimulation program (· < count)
    (fun pc active => by
      exact verifiedAt pc active)
    (fun {s _} _ next => Turing.RegisterMachine.step_preserves_scope program _ (targets_valid s.pc) next)

/-- The literal bootstrap reaches the first main-loop test with logical
`nextproof = 2`; its physical register slot is six. -/
def start : State := ⟨21, fun r => if r = 6 then 2 else 0⟩

def startFrame : Configuration := (CounterState.mk (addr start.pc) start.regs 126).config

set_option maxRecDepth 32768 in
set_option maxHeartbeats 9000000 in
theorem blank_to_start : Turing.PartialRun.advance (Turing.Machine.Packed.step mirrorMachine) blank 72604 = some startFrame := by
  replay_segment 2048

theorem start_halting_iff : Turing.PartialRun.Halts (Turing.Machine.Packed.step mirrorMachine) blank ↔ Turing.PartialRun.Halts (Turing.Machine.Packed.step mirrorMachine) startFrame :=
  Turing.PartialRun.halts_iff_of_advance blank_to_start

include verifiedAt in
/-- The exact supplied 279-state table halts exactly when this concrete native
register program does. The supplied site checks are the only premise here. -/
theorem graph_blank_halting_iff_of :
    Turing.PartialRun.Halts (Turing.Machine.Packed.step Berkeley_279.Machine.machine) blank ↔ Terminates step start := by
  apply reflected_blank_halting_iff.symm.trans
  apply start_halting_iff.trans
  simpa only [Terminates.iff_halts, Turing.PartialRun.Halts] using
    (simulation verifiedAt).halts_iff (s := start) (c := startFrame) ⟨by decide, 126, rfl⟩

end Berkeley_279.Native.Decoder
