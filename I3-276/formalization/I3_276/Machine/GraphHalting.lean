module

public import I3_276.Machine.GraphExecution
public import I3_276.Machine.Decoder
public import I3_276.Machine.Startup
public import Turing.RegisterMachine.Decoder.Soundness

open Turing.Machine.Simulation (Terminates)
@[expose] public section

open I3_276.Shared

namespace I3_276.VM.Decoder

open Turing.Machine Turing.Machine.Packed
open Turing.RegisterMachine (DecoderSoundness)

abbrev State := Turing.RegisterMachine.State Nat Nat

abbrev step := Turing.RegisterMachine.step program

def accepts (pc : Nat) (instr : Turing.RegisterMachine.Instruction Nat Nat) : Prop :=
  verifySite (addr pc) (decode instr) = true ∧ Valid (decode instr)

abbrev frame := layout.represents 64 controlBits addr

theorem decoderSound : DecoderSoundness accepts (Packed.step machine) frame := by
  apply layout.sound 64 controlBits addr _ FirstTrace (fun c => checkStop c = true) accepts
    _ positive_edge checkStop_sound
  intro pc instr h
  refine ⟨verifySite_first h.1, ?_⟩
  change layout.Fits 64 controlBits (decode instr)
  have valid := h.2
  cases e : decode instr <;> rw [e] at valid <;>
    simpa only [Turing.RegisterMachine.DecoderFrame.UnaryLayout.Fits, Valid,
      layout, controlBits_length] using valid

variable (verifiedAt : ∀ i, i < count →
  verifySite (addr i) (decode (cmd i)) = true ∧ Valid (decode (cmd i)))

include verifiedAt in
theorem simulation : Turing.Machine.Simulation.SegmentSimulation step (Packed.step machine)
    (fun s c => s.pc < count ∧ frame s c) :=
  decoderSound.segmentSimulation program (· < count)
    (fun pc active => by
      exact verifiedAt pc active)
    (fun {s _} _ next => Turing.RegisterMachine.step_preserves_scope program _ (targets_valid s.pc) next)

def start : State := ⟨0, fun _ => 0⟩

set_option maxRecDepth 16384 in
include verifiedAt in
/-- The literal blank run and the native register program halt together. -/
theorem graph_blank_halting_iff_of : Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) blank ↔ Terminates step start := by
  apply scheduler_halting_iff.trans
  simpa only [Terminates.iff_halts, Turing.PartialRun.Halts] using
    (simulation verifiedAt).halts_iff (s := start) (c := schedulerFrame) ⟨by decide, 134, rfl⟩

end I3_276.VM.Decoder
