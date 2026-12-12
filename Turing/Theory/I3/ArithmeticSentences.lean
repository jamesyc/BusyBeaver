module
public import Turing.Arithmetic.OmegaZFC
public import Turing.Theory.I3.ArithmeticSoundness
public import Turing.Theory.I3.NamedModels
public import Turing.Theory.I3.OmegaCompleteness
public import Turing.Arithmetic.OmegaSigma
public import Turing.Arithmetic.SigmaTranslation
public import Foundation.FirstOrder.Arithmetic.R0.Basic

open Turing.Logic.Membership
@[expose] public section
open Turing.Arithmetic.Syntax

open Turing.Theory.I3

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder
open Turing.Logic.FirstOrder.Expanded (OmegaDomain)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- A closed source sentence reads the given arithmetic sentence in the
internal naturals of every ZFC + I3 model. -/
structure ReadsOnOmega (H : Turing.Logic.Membership.Formula) (φ : ArithmeticSentence) : Prop where
  closed : Closed H
  reads : ∀ (V : Type) (E : V → V → Prop) (inhabited : Nonempty V) (model : ZFCI3Model E)
    (s : Nat → V) (D : OmegaDomain (Turing.Logic.FirstOrder.Expanded.zfcExpansion model.zfc) inhabited),
    Turing.Logic.Membership.eval E H s ↔ φ.Evalb (![] : Fin 0 → D.Points)

variable {H : Turing.Logic.Membership.Formula} {φ : ArithmeticSentence}
    (reading : ReadsOnOmega H φ) (sigma : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ)
include reading sigma

theorem ReadsOnOmega.provable_of_true (standard : φ.Evalb (![] : Fin 0 → Nat)) : ZFCI3Provable H := by
  apply provable_of_omega_models reading.closed
  intro V E inhabited model env D
  let : D.Points↓[ℒₒᵣ] ⊧* 𝗣𝗔 := D.models_peano
  apply (reading.reads V E inhabited model env D).mpr
  simpa [Matrix.empty_eq] using (bold_sigma_one_completeness' (M := D.Points) sigma standard)

/-- Supply the source proof system's Σ₁ formula and its standard interpretation
from the same arithmetic reading used in nonstandard models. -/
theorem ReadsOnOmega.sigma_representation :
    ∃ p : SigmaFormula, p.bound 0 ∧ RepresentsArithmetic.{0} p H ∧
      ∀ env : Nat → Nat, p.value env ↔ φ.Evalb (![] : Fin 0 → Nat) := by
  obtain ⟨p, scope, rep⟩ := sigma_representable φ sigma
  refine ⟨p, scope, ⟨reading.closed, ?_⟩, ?_⟩
  · intro V E inhabited model s env
    have zfc := ZFCI3Model.zfc model
    obtain ⟨w, omega⟩ := zfc.zf.omega s
    let L := Turing.Logic.FirstOrder.Expanded.zfcExpansion zfc
    let D : OmegaDomain L inhabited := ⟨w, omega⟩
    let family : Nat → D.Points := fun i =>
      ⟨(env i).val, ((L.contextWithChoice inhabited).natObject_iff omega _).mp (env i).property⟩
    have same : (fun i : Fin 0 => family i.val) = ![] := funext fun i => i.elim0
    exact (reading.reads V E inhabited model s D).trans
      (((same ▸ rep D.Points family)).trans (D.sigma_eval p family).symm)
  · intro env
    have empty : (fun i : Fin 0 => env i.val) = ![] := funext fun i => i.elim0
    exact empty ▸ (rep Nat env).symm

end Turing.Theory.I3
