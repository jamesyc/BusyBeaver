module
public import Turing.Theory.I0.Iteration.Theory

@[expose] public section
namespace Turing.Theory.I0.Iteration.Standalone
open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.SetTheory

open I0Theory (zfcI0 i0SetAxiom)

instance : 𝗘𝗤 ℒₛₑₜ ⪯ zfcI0 := WeakerThan.trans (inferInstance : 𝗘𝗤 ℒₛₑₜ ⪯ 𝗭𝗙) inferInstance

attribute [local irreducible] i0SetAxiom

end Turing.Theory.I0.Iteration.Standalone
