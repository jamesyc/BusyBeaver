module
public import I0469.ChoiceForcingPreparation
public import I0469.ChoiceForcingTransfer
public import I0469.ChoiceForcingNoNewSubsets
public import I0469.ChoiceForcingOrdinals
public import I0469.SetForcingChoice

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (RelativeConstructible)
open I0Witness OrdinalChoice SetTheoryClosure RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙] [Countable V]
variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

/-- In the history-collapse quotient, a generating carrier is well
ordered, and the original proper I₀ witness survives. The ground-class
identification specifies where the six witness parameters are interpreted. -/
theorem collapse_models_target {θ : Ordinal V} {C base height κ W X U g : V}
    (positive : (0 : V) ∈ (θ : V)) (limit : RankStatement.SuccClosed θ)
    (poset : Q = historySpace (θ : V) C)
    (orderReads : ∀ p ∈ Q, ∀ q ∈ Q, Refines order p q ↔ q ⊆ p)
    (pop : IsNonempty C) (covers : ∀ S : V, IsNonempty S → OrdinalCover C S)
    (w : Witness height κ W X U g) (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal)
    (deciders : ∀ r : V, ∃ B ⊆ Q, (∀ p ∈ Q, ∃ q ∈ B, p ⊆ q) ∧
      ∀ q ∈ B, ∀ x ∈ W, Supports Q r x q ∨ ∀ t ∈ Q, q ⊆ t → ¬Supports Q r x t)
    (image : letI := generic_extension_zf trans G refl topIn top
      ∀ z, RelativeConstructible (check trans G refl one base) z ↔ ∃ a : V, z = check trans G refl one a) :
    (GenericExtension trans G refl)↓[ℒₛₑₜ] ⊧* I0Theory.zfcI0 := by
  let M := GenericExtension trans G refl
  letI := generic_extension_zf trans G refl topIn top
  let B := check trans G refl one base
  letI := class_zf B
  let j := checkEmbedding trans G refl topIn top
  have keep := end_embedding_preserves_i0 j (P := RelativeConstructible B) image
    (fun β => generic_ordinal_is_ground trans refl topIn top G β.val β.ordinal) w closed
    (fun A sub => no_new_subsets_of_dense_deciders trans G refl topIn top orderReads deciders A sub)
  have ac := generic_choice trans G refl topIn top limit positive pop poset orderReads covers
  constructor
  rintro σ ((baseAx | choice) | i0)
  · exact Theory.models M 𝗭𝗙 baseAx
  · change σ = Axiom.choice at choice
    exact choice.symm ▸ ac
  · change σ = I0Theory.i0SetAxiom at i0
    exact i0.symm ▸ models_iff_witness.mpr ⟨_,_,_,_,_,_,keep⟩

end PalomarI0469.SetForcing
