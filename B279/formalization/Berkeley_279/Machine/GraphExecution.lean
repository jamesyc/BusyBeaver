/- Adapted from I3-276 at Turing commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.RegisterGraph
public import Turing.RegisterMachine.Tape.DecoderFrameArithmetic
public import Turing.RegisterMachine.Basic
@[expose] public section

open Berkeley_279.Machine

open Turing

namespace Berkeley_279.Native
open Turing.Machine.Packed
open Turing.Machine.Tape.WordConfig (decode)
structure CounterState where
  pc : String
  regs : Nat → Nat
  extra : Nat

def CounterState.values (s : CounterState) (i : Nat) : Nat :=
  layout.values s.regs s.extra i

def CounterState.config (s : CounterState) : Configuration :=
  decode (frame s.pc 55 «variables») s.values

def CounterState.update (s : CounterState) (dst : String) (r n : Nat) : CounterState :=
  ⟨dst, Turing.Store.set s.regs r n, s.extra+1⟩

def PositiveReach (a b : Configuration) : Prop := ∃ n, 0 < n ∧ Turing.PartialRun.advance (Turing.Machine.Packed.step mirrorMachine) a n = some b

theorem positive_edge {pc rs dst} (h : FirstTrace (frame pc 55 rs) dst)
    (v : Nat → Nat) : PositiveReach (decode (frame pc 55 rs) v) (decode dst v) := by
  let c := frame pc 55 rs
  obtain ⟨b,xs,hfront⟩ := layout.first_bit (controlBits pc) (show 0 < 55 by decide) rs
  have valid : c.q < mirrorMachine.workingStates := by change 106 < 282; decide
  let t := moveBit c.q c.right c.rear b xs
  have first : symStep c = some t := by
    change c.front = .bit b :: xs at hfront
    simp [symStep, Turing.Machine.Tape.symStep, hfront, valid, t]
  have physical : step mirrorMachine (decode c v) = some (decode t v) := by
    simpa only [Turing.Machine.Tape.WordConfig.decode, show c.front = .bit b :: xs from hfront, pack] using
      moveBit_sound valid c.right c.rear b xs v
  obtain ⟨u,stepTo,path⟩ := h
  have same : t = u := Option.some.inj (first.symm.trans stepTo)
  subst u
  obtain ⟨n,hn⟩ := Trace.realizes path v
  exact ⟨n+1,Nat.zero_lt_succ _,by rw [Turing.PartialRun.advance,physical]; exact hn⟩

private theorem inc_target (s : CounterState) (r : Nat) (hr : r < 9)
    (dst : String) (len : dst.length ≤ 55) :
    decode (frame dst 56 (Turing.Store.set «variables» r [.bit true,.rep r])) s.values =
      (s.update dst r (s.regs r+1)).config :=
  layout.decode_eq (layout.increment (controlBits dst) 55 (by simpa using len) r hr s.regs s.extra)

private theorem zero_frame (s : CounterState) (r : Nat) (hr : r < 9)
    (zero : s.regs r = 0) (pc : String) :
    decode (frame pc 55 (Turing.Store.set «variables» r [])) s.values =
    decode (frame pc 55 «variables») s.values :=
  layout.decode_eq (layout.empty (controlBits pc) 55 r hr s.regs s.extra zero)

private def residual (s : CounterState) (r : Nat) : Nat → Nat :=
  layout.values (Turing.Store.set s.regs r (s.regs r-1)) s.extra

private theorem dec_source (s : CounterState) (r : Nat) (hr : r < 9)
    (pos : s.regs r ≠ 0) :
    decode (frame s.pc 55 (Turing.Store.set «variables» r [.bit true,.rep r])) (residual s r) = s.config :=
  layout.decode_eq (layout.decrement_source (controlBits s.pc) 55 r hr s.regs s.extra (s.regs r-1) (by omega))

private theorem dec_target (s : CounterState) (r : Nat) (dst : String)
    (len : dst.length ≤ 55) :
    decode (frame dst 56 «variables») (residual s r) =
    (s.update dst r (s.regs r-1)).config :=
  layout.decode_eq (layout.grow (controlBits dst) 55 (by simpa using len) _ s.extra)

def Valid : Instruction → Prop
  | .inc r dst => r < 9 ∧ dst.length ≤ 55
  | .decNZ r _ nz => r < 9 ∧ nz.length ≤ 55
  | _ => True

instance (instr : Instruction) : Decidable (Valid instr) := by
  cases instr <;> unfold Valid <;> infer_instance

theorem valid_of_verifySite {pc instr} (h : verifySite pc instr = true) : Valid instr := by
  cases instr with
  | inc r dst =>
    simp only [verifySite, verifySiteNames, Turing.RegisterMachine.Instruction.map, id_eq,
      Header.regCheck, Bool.and_eq_true, decide_eq_true_eq, String.length_toList] at h
    exact ⟨h.1.1.1, h.1.2⟩
  | decNZ r z nz =>
    simp only [verifySite, verifySiteNames, Turing.RegisterMachine.Instruction.map, id_eq,
      Header.decCheck_eq, Header.regCheck, Bool.and_eq_true, decide_eq_true_eq,
      String.length_toList] at h
    exact ⟨h.2.1.1.1, h.2.1.2⟩
  | jmp | halt => trivial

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

end Berkeley_279.Native
