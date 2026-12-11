module
public import Turing.Calculus.CGB2.Proof.Tait
public import Turing.Calculus.CGB2.BeforeAX.Internal.Logic
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Internal
open Turing.ModelMachine.Sigma1
open Turing.Internal.Tait

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := Turing.Arithmetic.NativePA.arithmeticStructure V
local instance : PAModel V := Turing.Arithmetic.NativePA.model

/-- Internal Foundation refutations compile to a halting native proof word,
provided each internal axiom has its actual native translation compiled. -/
theorem refutation_words (E : ExtraAxioms (PAM V))
    (reset : E.first ≠ cISwA (PAM V) E.second (zeroA (PAM V)))
    (U : Theory ℒₛₑₜ) [U.Δ₁]
    (axioms : ∀ p ∈ U.Δ₁Class (V := V), ∀ m,
      Compiles E (swA (PAM V) pam_models_PA (Turing.Calculus.CGB2.Proof.Tait.encode (chiS m p))))
    (proof : Bootstrapping.Provable U (^⊥ : V)) :
    Compiles E (ofNatA (PAM V) 1) :=
  proofExtension_refutation E reset (Turing.Calculus.CGB2.Proof.Tait.refutation (proofExtension E reset)
    (proofExtension_raw_defined E reset) U axioms proof)

end Turing.Calculus.CGB2.BeforeAX.Internal
