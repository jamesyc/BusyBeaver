module
public import I0469.ChoiceForcingLevyClosure

public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OrdinalChoice SetTheoryClosure
open I0451.Logic.SetAssignments (at_iff_mem_kpair)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

include topIn top in
/-- Closed forcing adds no sequences of old elements of length κ if
the ground has κ-history choice. The deterministic rule for a given
extension sequence forces its checked ground branch to equal that sequence. -/
theorem closed_sequence_is_ground (κ : Ordinal V) (dc : HistoryChoice κ.val) (closed : ClosedChoice.ClosedThrough Q order κ)
    (B : V) (f : GenericExtension trans G refl)
    (fn : letI := generic_extension_zf trans G refl topIn top; f ∈ (check trans G refl one B) ^ (check trans G refl one κ.val)) :
    ∃ g ∈ B ^ κ.val, check trans G refl one g = f := by
  letI := generic_extension_zf trans G refl topIn top
  let M := GenericExtension trans G refl
  let j := checkEmbedding trans G refl topIn top
  let t := j.toEmbedding κ.val
  let C := j.toEmbedding B
  by_cases empty : κ.val = ∅
  · have et : t = ∅ := (congrArg j.toEmbedding empty).trans j.map_empty
    have ef : f = ∅ := by
      apply subset_empty_iff_eq_empty.mp
      have sub := subset_prod_of_mem_function fn
      simpa only [show check trans G refl one κ.val = ∅ from et,empty_prod] using sub
    exact ⟨∅,by simp [empty,mem_function_iff],(j.map_empty).trans ef.symm⟩
  obtain ⟨i,hi⟩ := (ne_empty_iff_isNonempty.mp empty).nonempty
  obtain ⟨z,hz,_⟩ := exists_of_mem_function fn _ ((j.mem_iff _ _).mpr hi)
  have pop : IsNonempty C := ⟨z,hz⟩
  let rule (u x : M) := (⟨domain u,x⟩ₖ : M) ∈ f
  let r := boundedRelationGraph (historySpace t C) C rule (by unfold rule; definability)
  have serial (a : M) (ha : a ∈ t) (u : M) (uf : u ∈ C ^ a) : ∃ y ∈ C, I0451.AssignmentCode.At (· ∈ ·) r u y := by
    obtain ⟨y,hy,edge⟩ := exists_of_mem_function fn a ha
    refine ⟨y,hy,(at_iff_mem_kpair _ _ _).mpr (boundedRelationGraph_reads.mpr ⟨mem_historySpace.mpr ⟨a,ha,uf⟩,hy,?_⟩)⟩
    simpa only [rule,domain_eq_of_mem_function uf] using edge
  obtain ⟨g,gf,law⟩ := checked_ground_branch trans G refl topIn top κ dc closed B r pop serial
  refine ⟨g,gf,function_ext (j.map_function gf) fn (fun a ha y hy hit => ?_)⟩
  have read := (boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp (law a ha y ((at_iff_mem_kpair _ _ _).mpr hit)))).2.2
  have dom : domain ((j.toEmbedding g) ↾ a) = a := by
    rw [domain_restrict_eq,domain_eq_of_mem_function (j.map_function gf)]
    exact inter_eq_right_of_subset ((j.map_ordinal κ.val κ.ordinal).toIsTransitive.transitive _ ha)
  change (⟨domain ((j.toEmbedding g) ↾ a),y⟩ₖ : M) ∈ f at read
  rwa [dom] at read

/-- The concrete column collapse preserves all shorter ground sequences. -/
theorem levy_no_new_sequences {γ κ : Ordinal V} (before : κ < γ) (regular : RegularLength γ.val)
    (positive : (0 : V) ∈ γ.val) (dc : ∀ α : Ordinal V, α < γ → HistoryChoice α.val) (X B : V) :
    let Q := levy γ.val X
    let order := extensionOrder Q
    let tr := extensionOrder_trans Q
    let ref := extensionOrder_refl Q
    ∀ G : GroundGeneric Q (Refines order), ∀ (f : GenericExtension tr G ref),
      (let topIn : (∅ : V) ∈ Q := levy_empty positive
       let top : ∀ p ∈ Q, Refines order p ∅ := fun p hp => extensionOrder_iff.mpr ⟨hp,topIn,empty_subset p⟩
       letI := generic_extension_zf tr G ref topIn top
       f ∈ (check tr G ref ∅ B) ^ (check tr G ref ∅ κ.val)) →
      ∃ g ∈ B ^ κ.val, check tr G ref ∅ g = f := by
  let Q := levy γ.val X
  let ord := extensionOrder Q
  let hi : (∅ : V) ∈ Q := levy_empty positive
  let top : ∀ p ∈ Q, Refines ord p ∅ := fun p hp => extensionOrder_iff.mpr ⟨hp,hi,empty_subset p⟩
  dsimp only
  intro G f fn
  exact closed_sequence_is_ground (extensionOrder_trans Q) G (extensionOrder_refl Q) hi top κ (dc κ before)
    (levy_closed_through γ κ regular positive before dc X) B f fn

end PalomarI0469.SetForcing
