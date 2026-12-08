module

public import ZF171.Bridge
public import ZF171.Enumeration.Result
public import TuringCryptids.CGB2
public import Cryptids.Semantics.Zf173
public import Cryptids.Semantics.Zf.Soundness

@[expose] public section
namespace ZF171

/-- A blank-tape halting computation exists exactly when O'Rear's specified
Hilbert calculus derives the code of self-membership. -/
theorem halts_iff_refutation : Halts ↔ ConjectureMachines.ZFInconsistent :=
  halts_iff_port.trans (Verification.halts_iff_cgb2.trans
    (TuringCryptids.CGB2.cGB2Inconsistent_iff.trans
      ConjectureMachines.Semantics.Zf173.cgb2Inconsistent_iff_zfInconsistent))

/-- Mathlib's cumulative hierarchy validates the Hilbert axioms and rules.
Consequently the concrete blank-tape computation never halts. -/
theorem nonhalting : ¬ Halts :=
  fun h => ConjectureMachines.Semantics.Zf.not_zfInconsistent (halts_iff_refutation.mp h)

end ZF171
