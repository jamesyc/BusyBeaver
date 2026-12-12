module
import Turing.Theory.ZF.PackedHalting

open Turing.Machine.Packed Turing.Arithmetic.Syntax

example (m : Machine ⟨10⟩) :
    ∃ p : SigmaFormula, p.bound 0 ∧
      ∀ env : Nat → Nat, p.value env ↔ Turing.PartialRun.Halts (step m) blank := by
  obtain ⟨p, closed, _, reads⟩ := Turing.Theory.ZF.packedHalting_sigma1 m
  exact ⟨p, closed, reads⟩
