module
public import Turing.Arithmetic.Definability.FunctionalGraph
@[expose] public section

namespace Turing.SetTheory.Representation.ArithmeticRepresentation
export Turing.Arithmetic.Definability (graphValue graphValue_spec)

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
variable {M : Type*} [ORingStructure M]
abbrev GraphTotalIn {n} (φ : 𝚺ᴬ₁.Semisentence (n+1)) : Prop :=
  Turing.Arithmetic.Definability.DefinesTotalFunctionIn (M := M) φ
end Turing.SetTheory.Representation.ArithmeticRepresentation
