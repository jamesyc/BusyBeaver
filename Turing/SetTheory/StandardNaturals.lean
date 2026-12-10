module

public import Mathlib.SetTheory.ZFC.Basic

@[expose] public section
namespace Turing.SetTheory.Standard

/-- The von Neumann numeral built inside Mathlib's cumulative hierarchy. -/
def natSet : Nat → ZFSet.{0}
  | 0 => ∅
  | n + 1 => insert (natSet n) (natSet n)

/-- The set of standard von Neumann numerals. -/
noncomputable def natSetOmega : ZFSet.{0} := ZFSet.range natSet

end Turing.SetTheory.Standard

namespace Turing.Theory.ZF
export Turing.SetTheory.Standard (
  natSet natSetOmega)
end Turing.Theory.ZF
