module
public import I0469.ChoiceForcingNameModel
public import I0469.SetForcingCheckInfinity
public import I0469.SetForcingModel

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Identity (Formula)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)

/-- The quotient of the names by generic equality is a ZF extension of
the ground, also when the ground's membership is externally ill-founded. -/
theorem generic_extension_zf (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one) :
    (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  let N := genericNameModel trans G refl
  have ext := generic_extension_extensional trans G refl
  apply N.models_zf ext refl trans
  · intro p hp q hq qp a b h
    exact nameLanguage.monotone trans (name_language_monotone trans) (.mem 0 1 : Formula 2) ![a,b] hp hq qp h
  · exact (checkEmbedding trans G refl topIn top).models_infinity ext

end PalomarI0469.SetForcing
