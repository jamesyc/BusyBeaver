module
public import Berkeley_279.Statement
public import Turing.Theory.ZF.PackedHalting

open Turing.Logic.Membership
@[expose] public section
open Turing.Arithmetic.Syntax

namespace Berkeley_279
open Turing.Logic.FirstOrder
open Turing.Machine.Packed

theorem haltingSentence_reads_clock : Turing.Theory.ZF.ReadsOnOmega haltingSentence
    (Turing.Arithmetic.Machine.haltsDef Machine.machine).val :=
  Turing.Theory.ZF.packedHalting_reads_clock Machine.machine

/-- Representation of the exact public sentence in every model of the
stated Berkeley theory, not merely the standard set universe. -/
theorem halting_is_sigma1 :
    ∃ p : SigmaFormula, p.bound 0 ∧ Theory.RepresentsArithmetic p haltingSentence ∧
      ∀ env : Nat → Nat, p.value env ↔ Turing.PartialRun.Halts (Turing.Machine.Packed.step Machine.machine) blank := by
  obtain ⟨p,scope,rep,meaning⟩ := Turing.Theory.ZF.packedHalting_sigma1 Machine.machine
  exact ⟨p,scope,⟨haltingSentence_closed,fun V E inhabited model =>
    rep V E inhabited (Theory.model_is_ZF model)⟩,meaning⟩

theorem halting_unprovable_of_nonhalting (sound : Theory.ArithmeticSigma1Sound)
    (nonhalting : ¬Turing.PartialRun.Halts (Turing.Machine.Packed.step Machine.machine) blank) : ¬Theory.Provable haltingSentence := by
  obtain ⟨p,scope,rep,meaning⟩ := halting_is_sigma1
  exact fun proof => nonhalting ((meaning _).mp (sound p scope haltingSentence rep proof (fun _ => 0)))

end Berkeley_279
