module
public import Turing.Calculus.CGB2.Certificates.Transport
public import Turing.Calculus.CGB2.Proof.Tait
public import Turing.Calculus.SevenHead.Internal.Tait.Padding
@[expose] public section

namespace Turing.Calculus.CGB2.Certificates.Theory
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open Turing.ClassicalProof.Arithmetic Turing.Arithmetic.Model
open Turing.Internal Turing.Internal.Tait

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗣𝗔]
local instance : PAStructure V := Turing.Arithmetic.NativePA.arithmeticStructure V
local instance : PAModel V := Turing.Arithmetic.NativePA.model

/-- Craig axioms, including nonstandard padding, are actual native theorems.
The only extension-specific input discharges the finite closed premises. -/
theorem native_axioms (premises : List Nat) (P : Turing.Calculus.CGB2.Proof.Logic.Extension V)
    (defined : ℒₒᵣ-predicate (fun x : V => P.Prov ⟨x⟩))
    (discharge : ∀ p : PAM V,
      CProofA (PAM V) ((premises.map (ofNatA (PAM V))).foldr (cIA (PAM V)) p) → P.Prov p) :
    ∀ p ∈ (setTheory premises).Δ₁Class (V := V), ∀ m,
      P.Prov (Turing.Calculus.CGB2.Proof.Tait.encode (chiS m p)) := by
  intro p hp m
  obtain ⟨s, _, n, _, rfl, hs, _, closed, checked⟩ :=
    (Turing.Arithmetic.Craig.Language.paddedAxiom_iff ℒₛₑₜ (certificates premises Turing.Arithmetic.CodeFunction.identity) p).mp hp
  have cert := (certificate_iff premises Turing.Arithmetic.CodeFunction.identity s n).mp checked
  have pure : CProofA (PAM V)
      ((premises.map (ofNatA (PAM V))).foldr (cIA (PAM V)) (Turing.Calculus.CGB2.Proof.Tait.encode (chiS 0 s))) := by
    have equal : (⟨target premises Turing.Arithmetic.CodeFunction.identity s⟩ : PAM V) =
        (premises.map (ofNatA (PAM V))).foldr (cIA (PAM V)) (Turing.Calculus.CGB2.Proof.Tait.encode (chiS 0 s)) :=
      PAM.ext (prefix_raw premises (Turing.Calculus.CGB2.Proof.Tait.encode (chiS 0 s)))
    exact equal ▸ (show CProofA (PAM V) ⟨target premises Turing.Arithmetic.CodeFunction.identity s⟩ from ⟨⟨n⟩,cert⟩)
  let L := Turing.Calculus.CGB2.Proof.Tait.intLogic P defined
  have left : L.Pr (chiS 0 s) := (L.pr_iff _).mpr (discharge _ pure)
  have right := L.verums n
  have joined := L.conjunction left right
  rw [chiS_closed (by simp [hs.isUFormula,(IsSemiformula.qqVerums (n := 0) n).isUFormula])
    closed m,chiS_conjunction hs.isUFormula (IsSemiformula.qqVerums (n := 0) n).isUFormula]
  exact (L.pr_iff _).mp joined

end Turing.Calculus.CGB2.Certificates.Theory
