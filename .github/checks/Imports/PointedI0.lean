module
import Turing.Theory.I0.Pointed

set_option warningAsError true in
assert_not_imported Turing.SetTheory.Choice.DependentChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Choice Turing.Theory.I0

example {V : Type} [SetStructure V] [Nonempty V] :
    V↓[ℒₛₑₜ] ⊧* zfPointedDCI0 ↔
      ∃ zf : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙, letI := zf; PointedDC V ∧ V↓[ℒₛₑₜ] ⊧ properUltrapowerSentence :=
  models_zfPointedDCI0_iff
