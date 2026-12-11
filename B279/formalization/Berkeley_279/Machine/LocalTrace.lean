/- Adapted from I3-276 at Turing commit ef71a41a8fa406b5a0379bd6edfa68f98d7cc468.
   Original project license and notices are preserved in the package. -/
module
public import Berkeley_279.Machine.SymbolicReplay
@[expose] public section

namespace Berkeley_279.Native

open Turing.Machine.Tape

export Turing.Machine.Tape (extend)
abbrev symStep_extend := @Turing.Machine.Tape.symStep_extend _ Berkeley_279.Machine.mirrorMachine straightRows [5]
abbrev searchLocal := Turing.PartialRun.searchWithin symStep

theorem searchLocal_trace {stop n c out} (h : searchLocal stop n c = some out) (l r) :
    Trace (extend c l r) (extend out l r) :=
  Turing.Machine.Tape.searchWithin_trace symStep_extend h l r

end Berkeley_279.Native
