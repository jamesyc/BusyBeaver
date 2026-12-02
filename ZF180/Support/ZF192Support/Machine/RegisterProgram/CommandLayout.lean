module
public import ZF192Support.Machine.RegisterProgram.Instructions

@[expose] public section
namespace RegisterMachine.Source.CommandLayout

/-- Dispatch targets for tags zero, one, and at least two. -/
abbrev shiftEntry : Nat := 4351
abbrev mpEntry : Nat := 4244
abbrev axEntry : Nat := 50

theorem dispatchRows :
    program 48 = some (.dec 4 shiftEntry 49) ∧
    program 49 = some (.dec 4 mpEntry axEntry) := by decide +kernel

abbrev mpFieldEnd : Nat := mpEntry + 14
abbrev mpCopyArgument : Nat := mpFieldEnd + 19
abbrev mpCons : Nat := mpCopyArgument + 7
abbrev mpCompareSetup : Nat := mpCons + 27
abbrev mpCompare : Nat := mpCompareSetup + 3
abbrev mpAccept : Nat := mpCompare + 10
abbrev mpCopyResult : Nat := mpAccept + 19
abbrev mpReturn : Nat := shiftEntry - 1

/-- The end of AX, read backwards from the MP entry. Each block has a
checked footprint in the command proof. -/
abbrev axReturn : Nat := mpEntry - 1
abbrev axCompareOffset : Nat := axReturn - 12
abbrev axLoadOffset : Nat := axCompareOffset - 3
abbrev axLoadScratch : Nat := axLoadOffset - 3
abbrev axCompareHead : Nat := axLoadScratch - 12
abbrev axGateEntry : Nat := axCompareHead - 4

end RegisterMachine.Source.CommandLayout
