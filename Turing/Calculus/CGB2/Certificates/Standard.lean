module
public import Turing.Calculus.CGB2.Certificates.Theory
public import Turing.Calculus.CGB2.Proof.Quotation
@[expose] public section

namespace Turing.Calculus.CGB2.Certificates.Theory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.Internal Turing.Internal.Tait
open Turing.ClassicalProof.Arithmetic Turing.Arithmetic.Model
open Turing.Calculus.CGB2.Certificates.Formula
open Turing.ClassicalProof.Named (CGB2Proof cI)

section PA
variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance standardPAStructure : PAStructure V := Turing.Arithmetic.NativePA.arithmeticStructure V
local instance standardPAModel : PAModel V := Turing.Arithmetic.NativePA.model

theorem prefix_quote (premises : List Nat) (p : Nat) :
    impPrefix premises (p : V) = (premises.foldr Turing.ClassicalProof.Named.cI p : Nat) := by
  induction premises with
  | nil => rfl
  | cons a rest ih =>
    have quote := congrArg PAM.raw (Turing.Calculus.CGB2.Proof.Quotation.imp (modelsPA (V := V)) a (rest.foldr Turing.ClassicalProof.Named.cI p))
    simpa only [impPrefix,List.foldr_cons,ih,raw_cIA,raw_ofNatA] using quote
end PA

local instance standardNatPAStructure : PAStructure Nat := Turing.Arithmetic.NativePA.arithmeticStructure Nat
local instance standardNatPAModel : PAModel Nat := Turing.Arithmetic.NativePA.model

/-- Standard finite Hilbert proofs provide the exact bounded certificates
used by the recursive theory; no concrete proof trace is expanded. -/
theorem certificate_of_proof (premises : List Nat) (G : Turing.Arithmetic.CodeFunction) (s : Nat)
    (proof : Turing.ClassicalProof.Named.CGB2Proof
      (premises.foldr Turing.ClassicalProof.Named.cI (CGB2Recode.recode (chiS 0 (G.f Nat s))))) :
    ∃ witness : Nat, (certificateFormula premises G).val.Evalb ![s,witness] := by
  obtain ⟨w, checked⟩ := Turing.Calculus.CGB2.Proof.Quotation.proof (modelsPA (V := Nat)) proof
  refine ⟨w.raw, (certificate_iff premises G s w.raw).mpr ?_⟩
  have equal : ofNatA (PAM Nat)
      (premises.foldr Turing.ClassicalProof.Named.cI (CGB2Recode.recode (chiS 0 (G.f Nat s)))) =
      (⟨target premises G s⟩ : PAM Nat) := by
    apply PAM.ext
    rw [raw_ofNatA]
    simpa only [target, Arithmetic.natCast_nat] using
      (prefix_quote (V := Nat) premises (CGB2Recode.recode (chiS 0 (G.f Nat s)))).symm
  exact equal ▸ checked

theorem proves_of_native (L : Language) [L.Encodable] [L.LORDefinable]
    (premises : List Nat) (G : Turing.Arithmetic.CodeFunction) (p : Sentence L)
    (proof : Turing.ClassicalProof.Named.CGB2Proof
      (premises.foldr Turing.ClassicalProof.Named.cI (CGB2Recode.recode (chiS 0 (G.f Nat (⌜p⌝ : Nat)))))) :
    theory L premises G ⊢ p := by
  obtain ⟨w, checked⟩ := certificate_of_proof premises G _ proof
  exact Turing.Arithmetic.Craig.Language.proves_of_certificate L (certificates premises G) p w checked

end Turing.Calculus.CGB2.Certificates.Theory
