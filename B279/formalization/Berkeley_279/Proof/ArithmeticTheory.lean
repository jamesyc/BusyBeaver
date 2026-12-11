module
public import Berkeley_279.Interpretation.ClosedTheory
public import Turing.Calculus.CGB2.Certificates.Tait
public import Turing.Calculus.CGB2.BeforeAX.Internal.Tait
public import Turing.SetTheory.Omega.TotalInterpretation
@[expose] public section

namespace Berkeley_279.ArithmeticCalibration
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Internal.Tait Turing.Calculus.CGB2.BeforeAX.Internal
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Internal
open Turing.ModelMachine.Sigma1

def premises : List Nat :=
  (NamedTheory.closedMatrices.map Turing.ClassicalProof.Named.toCGB2).reverse

/-- Set sentences certified by the actual Hilbert calculus with the four
closed literal consequences as an explicit finite implication prefix. -/
noncomputable abbrev U := Turing.Calculus.CGB2.Certificates.Theory.setTheory premises

/-- Arithmetic consequences certified through the total omega interpretation
in the same set model. Craig padding makes its axiom predicate Delta-one. -/
noncomputable abbrev T :=
  Turing.Calculus.CGB2.Certificates.Theory.arithmeticTheory premises Turing.OmegaInterpretation.Total.interp

section Internal
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := Turing.Arithmetic.NativePA.arithmeticStructure V
local instance : PAModel V := Turing.Arithmetic.NativePA.model

theorem native_axioms : ∀ p ∈ U.Δ₁Class (V := V), ∀ m,
    Compiles (Source.extraAxiomsA (A := PAM V))
      (swA (PAM V) pam_models_PA (Turing.Calculus.CGB2.Proof.Tait.encode (chiS m p))) :=
  Turing.Calculus.CGB2.Certificates.Theory.native_axioms premises
    (proofExtension Source.extraAxiomsA (Source.first_noncollisionA pam_models_PA))
    (proofExtension_raw_defined Source.extraAxiomsA (Source.first_noncollisionA pam_models_PA))
    (fun _ proof => NamedTheory.compiles_of_internal_certificate pam_models_PA proof)

end Internal
end Berkeley_279.ArithmeticCalibration
