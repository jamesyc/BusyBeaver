module
public import Turing.Calculus.CGB2.BeforeAX.Internal.Compiler
public import Turing.Calculus.CGB2.Proof.Logic
public import Turing.Arithmetic.NativePA.Definability
@[expose] public section

namespace Turing.Calculus.CGB2.BeforeAX.Internal
open Turing.ClassicalProof.Arithmetic Turing.ClassicalProof.Arithmetic.Internal
open Turing.ModelMachine.Sigma1

section NamedArithmetic
variable {M : Type} [PAStructure M] [PAModel M]

/-- The actual four-axiom proof-word compiler interprets the internal Hilbert
calculus in its unswapped code convention. -/
noncomputable def proofExtension (E : ExtraAxioms (PAM M))
    (reset : E.first ≠ cISwA (PAM M) E.second (zeroA (PAM M))) : Turing.Calculus.CGB2.Proof.Logic.Extension M where
  Prov p := Compiles E (swA (PAM M) pam_models_PA p)
  base := compiles_proof pam_models_PA reset
  mp first second := compiles_mp pam_models_PA reset
    (by simpa only [pa_swA_cIA pam_models_PA] using first) second
  gen x {_} previous := by
    simpa only [pa_swA_cQA pam_models_PA] using
      compiles_gen pam_models_PA reset (swA (PAM M) pam_models_PA x) previous

theorem proofExtension_defined (E : ExtraAxioms (PAM M))
    (reset : E.first ≠ cISwA (PAM M) E.second (zeroA (PAM M))) :
    Definable1 (PAM M) (proofExtension E reset).Prov :=
  (compiles_defined pam_models_PA).comp_fun (pa_definableFun1_swA pam_models_PA)

theorem proofExtension_refutation (E : ExtraAxioms (PAM M))
    (reset : E.first ≠ cISwA (PAM M) E.second (zeroA (PAM M)))
    (proof : (proofExtension E reset).Prov (cFA (PAM M))) :
    Compiles E (ofNatA (PAM M) 1) := by
  have contradiction := (proofExtension E reset).mp
    ((proofExtension E reset).base (cProof_cExFalso (ofNatA (PAM M) 1))) proof
  simpa only [proofExtension, pa_swA_one pam_models_PA] using contradiction

end NamedArithmetic

section FoundationArithmetic
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.Arithmetic.NativePA
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := arithmeticStructure V
local instance : PAModel V := model

/-- The same predicate is first-order definable in Foundation arithmetic,
so its use in Foundation's nonstandard proof induction is justified. -/
theorem proofExtension_raw_defined (E : ExtraAxioms (PAM V))
    (reset : E.first ≠ cISwA (PAM V) E.second (zeroA (PAM V))) :
    ℒₒᵣ-predicate (fun x : V => (proofExtension E reset).Prov ⟨x⟩) :=
  definable1_raw (proofExtension_defined E reset)

end FoundationArithmetic
end Turing.Calculus.CGB2.BeforeAX.Internal
