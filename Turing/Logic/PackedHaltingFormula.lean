module

public import Turing.Machine.Packed.SymbolicTable
public import Turing.Logic.BinaryHaltingFormula.Syntax

open Turing.Logic.Membership

/-! Compile packed rows to a membership sentence while retaining their
literal state numerals and terminal convention. -/

@[expose] public section

namespace Turing.Logic.Membership.UncheckedSetFormula

open Turing.Machine.Packed

variable {format : RowFormat}

/-- The literal machine starts at `start` with both tape halves zero. -/
def packedHalting (m : Machine format) (start : Nat) : Formula :=
  binaryHalting (stateEncoding m start) (symbolicTable m start) (startLabel m start)

theorem packedHalting_closed (m : Machine format) (start : Nat) :
    Closed (packedHalting m start) :=
  binaryHalting_closed _ _ _

/-- The standard packed-machine start is state zero on a blank tape. -/
def packedBlankHalting (m : Machine format) : Formula := packedHalting m 0

end Turing.Logic.Membership.UncheckedSetFormula

namespace Turing.Logic.Membership
open Turing.Machine.Packed

/-- A scoped blank-tape sentence for any row format and initial state. -/
def packedHaltingSentence {format : RowFormat} (m : Machine format) (start : Nat := 0) : Sentence :=
  ⟨UncheckedSetFormula.packedHalting m start, UncheckedSetFormula.packedHalting_closed m start⟩

end Turing.Logic.Membership
