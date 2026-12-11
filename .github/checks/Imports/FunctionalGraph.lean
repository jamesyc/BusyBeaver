module
import Turing.Encoding.Lists.MemberDefinability
import Turing.Encoding.Histories.TraceEquations

open Turing.Arithmetic.Definability (graphValue graphValue_spec)

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

-- Having a unique output is enough to read the function. No induction axioms are required.
open Turing.Arithmetic.Definability in
example {M : Type*} [ORingStructure M] (φ : 𝚺ᴬ₁.Semisentence (n + 1))
    (h : DefinesTotalFunctionIn (M := M) φ) (v : Fin n → M) :
    φ.val.Evalb (graphValue φ h v :> v) :=
  (graphValue_spec φ h _ v).mpr rfl

open Turing.Encoding in
example {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x y : M) :
    Lists.modelListHead (Lists.modelListCons x y) = x :=
  Lists.modelListHead_cons x y
