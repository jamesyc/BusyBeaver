module
public import I3_276.Proof.InternalArithmetic

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

open I3_276.Shared

open Turing

namespace I3_276

open Turing.Calculus.RelationEquations Turing.Machine.Packed Turing.Logic.FirstOrder

/-- A genuine finite halting computation supplies a proof of the precise
  276-state halting sentence in ZFC + I3. -/
theorem halting_provable_of_halts (halted : Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) blank) :
    ZFCI3Provable haltingSentence :=
  haltingSentence_reads_clock.provable_of_true (Arithmetic.Machine.haltsDef machine).sigma_prop
    ((Arithmetic.Machine.eval_blankHalting_iff_halts machine).mpr halted)

/-- Arithmetic Σ₁-soundness gives both directions of the positive
  truth/provability calibration, without any comparison to another machine. -/
theorem halts_iff_halting_provable (sound : ArithmeticSigma1Sound.{0}) :
    Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) blank ↔ ZFCI3Provable haltingSentence := by
  refine ⟨halting_provable_of_halts, ?_⟩
  intro proof
  by_contra nonhalting
  exact (halting_unprovable_of_nonhalting sound nonhalting) proof

end I3_276
