module

/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
public import Turing.Theory.ZF.ORear.SetPredicate.Schemas
public import Turing.Theory.ZF.ORear.Bisimulation.Laws
public import Turing.Theory.ZF.ORear.FromZF.Interpretation

/-!
# Direction 1 Entry (`ZFInconsistent → CGB2Inconsistent`) (`Turing.Theory.ZF.ORear.FromZF.Result`)

Instantiates `cgb2Inconsistent_of_zfInconsistent_of_kits` with `SOps.sOpsKit` and
`bisimKit SOps.sOpsKit`. Constructive: `permitted_axioms ⊆ ["propext", "Quot.sound"]`.
-/

@[expose] public section

namespace Turing.Theory.ZF.ORear

open Turing.ClassicalProof.Named Turing.Calculus.ORear

/-- **Direction 1**: `Turing.Calculus.ORear.ZFInconsistent → CGB2Inconsistent`. -/
theorem cgb2Inconsistent_of_zfInconsistent :
    Turing.Calculus.ORear.ZFInconsistent → CGB2Inconsistent :=
  cgb2Inconsistent_of_zfInconsistent_of_kits SOps.sOpsKit (bisimKit SOps.sOpsKit)

end Turing.Theory.ZF.ORear
