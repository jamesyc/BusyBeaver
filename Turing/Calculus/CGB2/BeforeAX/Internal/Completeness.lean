module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Compiler
public import Turing.Calculus.CGB2.BeforeAX.Internal.SchedulerComplete
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FirstOrder FirstOrder.Language Turing.ModelMachine.Sigma1
variable {A : Type} [L_arith.Structure A] (hPA : A ⊨ PA) {E : ExtraAxioms A}
include hPA

/-- Actual coded enumeration halts on every internally compiled contradiction,
including proofs whose certificates and execution lengths are nonstandard. -/
theorem halts_of_compiles (reset : E.first ≠ cISwA A E.second (zeroA A))
    (proof : Compiles E (ofNatA A 1)) : Halts E :=
  halts_of_halting_word hPA (halting_word hPA reset proof)

theorem halts_of_cProof (reset : E.first ≠ cISwA A E.second (zeroA A))
    (proof : CProofA A (ofNatA A 1)) : Halts E :=
  halts_of_halting_word hPA (proof_halting_word hPA reset proof)

end Turing.Calculus.CGB2.BeforeAX.Internal
