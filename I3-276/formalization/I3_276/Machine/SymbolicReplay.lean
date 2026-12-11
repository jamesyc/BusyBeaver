module
public import I3_276.Machine.SymbolicTape
public import Turing.Machine.Tape.SymbolicTrace
@[expose] public section

namespace I3_276.VM

open I3_276.Shared
open Turing.Machine.Tape

export Turing.Machine.Tape (insertOne normalizeSide samePose insertOne_pack normalizeSide_pack samePose_decode)
abbrev Trace := Turing.Machine.Tape.Trace symStep
abbrev FirstTrace := Turing.Machine.Tape.FirstTrace symStep

theorem Trace.realizes {a b} (h : Trace a b) : Realizes a b :=
  Turing.Machine.Tape.Trace.realizes symStep_sound h

/-- Stop at the next root or halt. -/
abbrev replay := Turing.PartialRun.searchAfterFirst symStep (fun t => t.q == 78 || t.q == 276)

theorem replay_sound {n : Nat} {c t : WordConfig} (h : replay n c = some t) : Realizes c t :=
  Trace.realizes (searchAfterFirst_trace h)

end I3_276.VM
