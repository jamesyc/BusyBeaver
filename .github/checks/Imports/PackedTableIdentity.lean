module
import Turing.Machine.Packed.Table

open Turing.Machine.Packed

private def clean := Machine.ofLiteral .standard 1 0
private def padded := Machine.ofLiteral .standard 1 (2 ^ 22)

example : clean.table.Canonical 2 ∧ ¬padded.table.Canonical 2 := by decide
example (read : Bool) : clean.row? 0 read = padded.row? 0 read := by cases read <;> rfl

example : clean.SourceIdentity [(⟨0, false, false⟩, ⟨0, false, false⟩)] :=
  Machine.ofTransitions_sourceIdentity rfl

example : RowFormat.packRowsDiagnostic .standard [⟨0, false, false⟩, ⟨512, false, false⟩] =
    .error ⟨1, 512, 512⟩ := rfl
