module
public import Turing.Search.Compiler.Program
@[expose] public section
namespace Turing.Equational.SearchProgram
open Turing.Compiler

/-- Physical slots used by the guarded-equation backend. -/
abbrev np : Register := 0
abbrev pl : Register := 1
abbrev goal : Register := 2
abbrev fr : Register := 3
abbrev gues : Register := 4
abbrev lv : Register := 5
abbrev dc : Register := 6
abbrev u : Register := 7
abbrev tmp : Register := 8
abbrev tok : Register := 9
abbrev expected : Register := 10

/-- Register roles of the guarded equation-search compiler. One backend slot is unused. -/
inductive RegisterRole
  | trialIndex | payload | goal | incumbent | guess | contextWord | dictionary
  | auxiliary | scratch | token | expected
  deriving DecidableEq, Repr

def RegisterRole.physical : RegisterRole → Register
  | .trialIndex => np
  | .payload => pl
  | .goal => SearchProgram.goal
  | .incumbent => fr
  | .guess => gues
  | .contextWord => lv
  | .dictionary => dc
  | .auxiliary => u
  | .scratch => tmp
  | .token => tok
  | .expected => SearchProgram.expected

theorem RegisterRole.physical_injective {a b : RegisterRole} (h : a.physical = b.physical) : a = b := by
  cases a <;> cases b <;> revert h <;> decide

end Turing.Equational.SearchProgram
