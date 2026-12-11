module
public import Turing.SetTheory.Classes.Coded.Basic
public import Turing.SetTheory.Omega.TransitiveSubtype

public section

open Turing.SetTheory
namespace Turing.SetTheory.RelativeHierarchy
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.ZFModel
open Turing.OmegaInterpretation (arithmeticTranslation)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem arithmetic_iff (φ : ArithmeticSentence) :
    (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ ↔
      V↓[ℒₛₑₜ] ⊧ arithmeticTranslation.translate φ :=
  Turing.OmegaInterpretation.subtype_arithmetic_iff (P := RelativeConstructible X)
    (fun {_ _} ha hb => class_mem ha hb) (fun _ _ => Iff.rfl) φ

end Turing.SetTheory.RelativeHierarchy
