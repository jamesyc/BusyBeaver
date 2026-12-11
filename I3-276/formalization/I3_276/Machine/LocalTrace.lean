module
public import I3_276.Machine.SymbolicReplay
@[expose] public section

namespace I3_276.VM

open Turing.Machine.Tape

export Turing.Machine.Tape (extend)
abbrev symStep_extend := @Turing.Machine.Tape.symStep_extend _ I3_276.Shared.machine straightRows [76]
abbrev searchLocal := Turing.PartialRun.searchWithin symStep

theorem searchLocal_trace {stop n c out} (h : searchLocal stop n c = some out) (l r) :
    Trace (extend c l r) (extend out l r) :=
  Turing.Machine.Tape.searchWithin_trace symStep_extend h l r

end I3_276.VM
