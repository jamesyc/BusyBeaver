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
open Turing.RegisterMachine (DecoderSoundness ReachesFrame)

abbrev State := Turing.RegisterMachine.State Nat Nat

abbrev step := Turing.RegisterMachine.step program

def accepts (pc : Nat) (instr : Turing.RegisterMachine.Instruction Nat Nat) : Prop :=
  verifySite (addr pc) (decode instr) = true ∧ Valid (decode instr)

def frame (s : State) (c : Configuration) : Prop :=
  ∃ slack, c = (CounterState.mk (addr s.pc) s.regs slack).config

private theorem reachesFrame {a b : Configuration} {s : State} (reach : PositiveReach a b)
    (endFrame : frame s b) : ReachesFrame (Packed.step machine) frame a s := by
  obtain ⟨n, pos, runTo⟩ := reach
  exact ⟨n, b, pos, (run_eq_advance _ _ _).symm.trans runTo, endFrame⟩

theorem decoderSound : DecoderSoundness accepts (Packed.step machine) frame := by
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
    have stopped := checkStop_sound checked.1 (CounterState.mk (addr s.pc) s.regs slack).values
    simpa only [HaltsFrom, Turing.PartialRun.Halts, run_eq_advance, CounterState.config] using stopped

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
theorem graph_blank_halting_iff_of : HaltsFrom machine blank ↔ Terminates step start := by
  apply scheduler_halting_iff.trans
  simpa only [Terminates.iff_halts, HaltsFrom, Turing.PartialRun.Halts, run_eq_advance] using
    (simulation verifiedAt).halts_iff (s := start) (c := schedulerFrame) ⟨by decide, 134, rfl⟩

end I3_276.VM.Decoder
