module
public import Berkeley_279.Calibration.ModelCalibration
public import Berkeley_279.Source.ArithmeticQuotation
public import Turing.Calculus.CGB2.BeforeAX.Internal.Completeness
@[expose] public section

namespace Berkeley_279.Native.Model
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Internal
open Turing.ModelMachine.Sigma1 Turing.Arithmetic.NativePA Turing.Calculus.CGB2.BeforeAX.Internal
open Turing.ArithmeticMachine

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

/-- The actual internal compiler and scheduler, followed by the verified
physical implementation, turn a compiled contradiction into halting of the
literal 279-state machine. The proof allows nonstandard proof and run lengths. -/
theorem actual_halts_of_compiles
    (proof : Compiles (Source.extraAxiomsA (A := PAM V)) (ofNatA (PAM V) 1)) :
    (haltsDef Berkeley_279.Machine.machine).val.Evalb (![] : Fin 0 → V) :=
  actual_halts_of_proof_search
    (halts_of_compiles (pam_models_PA (M := V))
      (Source.first_noncollisionA (pam_models_PA (M := V))) proof)

end Berkeley_279.Native.Model
