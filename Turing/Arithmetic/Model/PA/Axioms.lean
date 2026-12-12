/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under the Apache License, Version 2.0. See Turing/NOTICE.md.
-/
module
public import Turing.Arithmetic.Model.Theory

/-! Full Peano arithmetic is the specialization admitting every induction formula. -/
@[expose] public section
namespace Turing.Arithmetic.Model
open _root_.FirstOrder _root_.FirstOrder.Language

/-- Elementary arithmetic laws together with induction for every first-order formula. -/
def PA : L_arith.Theory := withInduction (fun _ _ => True)

end Turing.Arithmetic.Model
