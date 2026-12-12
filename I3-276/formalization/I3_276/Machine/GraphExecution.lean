module
public import I3_276.Machine.RegisterGraph
public import Turing.RegisterMachine.Tape.DecoderFrameArithmetic
public import Turing.RegisterMachine.Basic
@[expose] public section

open I3_276.Shared

open Turing

namespace I3_276.VM
open Turing.Machine.Packed
open Turing.Machine.Tape.WordConfig (decode)
structure CounterState where
  pc : String
  regs : Nat → Nat
  extra : Nat

def CounterState.values (s : CounterState) (i : Nat) : Nat :=
  layout.values s.regs s.extra i

def CounterState.config (s : CounterState) : Configuration :=
  decode (frame s.pc 64 «variables») s.values

def CounterState.update (s : CounterState) (dst : String) (r n : Nat) : CounterState :=
  ⟨dst, Turing.Store.set s.regs r n, s.extra+1⟩

def PositiveReach (a b : Configuration) : Prop := ∃ n, 0 < n ∧ Turing.PartialRun.advance (Turing.Machine.Packed.step machine) a n = some b

theorem positive_edge {pc rs dst} (h : FirstTrace (frame pc 64 rs) dst)
    (v : Nat → Nat) : PositiveReach (decode (frame pc 64 rs) v) (decode dst v) := by
  obtain ⟨b,xs,hfront⟩ := layout.first_bit (controlBits pc) (show 0 < 64 by decide) rs
  have positive : 0 < symStepCost v (frame pc 64 rs) := by
    simp [symStepCost, Turing.Machine.Tape.symStepCost, hfront]
  obtain ⟨n, progress, path⟩ := Turing.Machine.Tape.FirstTrace.costed_positive h positive
  exact ⟨n, progress, path.realizes (fun stepEq => symStep_run_cost stepEq v)⟩

private theorem inc_target (s : CounterState) (r : Nat) (hr : r < 11)
    (dst : String) (len : dst.length ≤ 64) :
    decode (frame dst 65 (Turing.Store.set «variables» r [.bit true,.rep r])) s.values =
      (s.update dst r (s.regs r+1)).config :=
  layout.decode_eq (layout.increment (controlBits dst) 64 (by simpa using len) r hr s.regs s.extra)

private theorem zero_frame (s : CounterState) (r : Nat) (hr : r < 11)
    (zero : s.regs r = 0) (pc : String) :
    decode (frame pc 64 (Turing.Store.set «variables» r [])) s.values =
    decode (frame pc 64 «variables») s.values :=
  layout.decode_eq (layout.empty (controlBits pc) 64 r hr s.regs s.extra zero)

private def residual (s : CounterState) (r : Nat) : Nat → Nat :=
  layout.values (Turing.Store.set s.regs r (s.regs r-1)) s.extra

private theorem dec_source (s : CounterState) (r : Nat) (hr : r < 11)
    (pos : s.regs r ≠ 0) :
    decode (frame s.pc 64 (Turing.Store.set «variables» r [.bit true,.rep r])) (residual s r) = s.config :=
  layout.decode_eq (layout.decrement_source (controlBits s.pc) 64 r hr s.regs s.extra (s.regs r-1) (by omega))

private theorem dec_target (s : CounterState) (r : Nat) (dst : String)
    (len : dst.length ≤ 64) :
    decode (frame dst 65 «variables») (residual s r) =
    (s.update dst r (s.regs r-1)).config :=
  layout.decode_eq (layout.grow (controlBits dst) 64 (by simpa using len) _ s.extra)

def Valid : Instruction → Prop
  | .inc r dst => r < 11 ∧ dst.length ≤ 64
  | .decNZ r _ nz => r < 11 ∧ nz.length ≤ 64
  | _ => True

instance (instr : Instruction) : Decidable (Valid instr) := by
  cases instr <;> unfold Valid <;> infer_instance

theorem counter_increment (s : CounterState) (r : Nat) (dst : String)
    (checked : verifySite s.pc (.inc r dst) = true) (wf : Valid (.inc r dst)) :
    PositiveReach s.config (s.update dst r (s.regs r + 1)).config := by
  have h := positive_edge (verifySite_first checked) s.values
  rw [inc_target s r wf.1 dst wf.2] at h
  exact h

theorem counter_decrement_zero (s : CounterState) (r : Nat) (positive zero : String)
    (checked : verifySite s.pc (.decNZ r zero positive) = true)
    (wf : Valid (.decNZ r zero positive)) (empty : s.regs r = 0) :
    PositiveReach s.config ({s with pc := zero} : CounterState).config := by
  have h := positive_edge (verifySite_first checked).1 s.values
  rw [zero_frame s r wf.1 empty s.pc, zero_frame s r wf.1 empty zero] at h
  exact h

theorem counter_decrement_positive (s : CounterState) (r : Nat) (positive zero : String)
    (checked : verifySite s.pc (.decNZ r zero positive) = true)
    (wf : Valid (.decNZ r zero positive)) (nonempty : s.regs r ≠ 0) :
    PositiveReach s.config (s.update positive r (s.regs r - 1)).config := by
  have h := positive_edge (verifySite_first checked).2 (residual s r)
  rw [dec_source s r wf.1 nonempty, dec_target s r positive wf.2] at h
  exact h

theorem counter_jump (s : CounterState) (dst : String)
    (checked : verifySite s.pc (.jmp dst) = true) :
    PositiveReach s.config ({s with pc := dst} : CounterState).config :=
  positive_edge (verifySite_first checked) s.values

end I3_276.VM
