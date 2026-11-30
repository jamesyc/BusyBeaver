module
public import I0469.OrdinalChoice

public section
namespace PalomarI0469.OrdinalChoice

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.SetAssignments (at_iff_mem_kpair)
open SetTheoryClosure

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- A branch through a history-dependent rule, allowing an arbitrary
initial length. Both the history and its domain are sets of the model. -/
@[expose] def LegalBranch (Y r height f : V) : Prop :=
  f ∈ Y ^ height ∧ ∀ i ∈ height, ∀ y, (⟨i,y⟩ₖ : V) ∈ f → (⟨f ↾ i,y⟩ₖ : V) ∈ r

theorem legalBranch_definable (Y r : V) : ℒₛₑₜ-relation[V] (LegalBranch Y r) := by
  unfold LegalBranch
  definability

/-- History choice at a longer ordinal extends any legal branch of
shorter length. Until the old length is reached the new rule prescribes
the old value exactly. -/
theorem extend_legal_branch {short long : Ordinal V} {Y r p : V} (le : short ≤ long)
    (choice : HistoryChoiceOn (long : V) Y) (inhabited : IsNonempty Y)
    (serial : ∀ i ∈ (long : V), ∀ f ∈ Y ^ i, ∃ y ∈ Y, (⟨f,y⟩ₖ : V) ∈ r)
    (prior : LegalBranch Y r (short : V) p) :
    ∃ g, LegalBranch Y r (long : V) g ∧ g ↾ (short : V) = p := by
  let old := (short : V)
  let new := (long : V)
  let rule (f y : V) := (domain f ∈ old ∧ (⟨domain f,y⟩ₖ : V) ∈ p) ∨
    (domain f ∉ old ∧ (⟨f,y⟩ₖ : V) ∈ r)
  have defined : ℒₛₑₜ-relation[V] rule := by unfold rule; definability
  let histories := historySpace new Y
  let R := boundedRelationGraph histories Y rule defined
  have total (i : V) (hi : i ∈ new) (f : V) (fn : f ∈ Y ^ i) :
      ∃ y ∈ Y, I0451.AssignmentCode.At (fun x y : V => x ∈ y) R f y := by
    have available : f ∈ histories := mem_historySpace.mpr ⟨i,hi,fn⟩
    have pick (y : V) (hy : y ∈ Y) (ok : rule f y) :
        I0451.AssignmentCode.At (fun x y : V => x ∈ y) R f y :=
      (at_iff_mem_kpair _ _ _).mpr (boundedRelationGraph_reads.mpr ⟨available,hy,ok⟩)
    by_cases inOld : i ∈ old
    · obtain ⟨y,hy,hit⟩ := exists_of_mem_function prior.1 i inOld
      exact ⟨y,hy,pick y hy (.inl ((domain_eq_of_mem_function fn).symm ▸ And.intro inOld hit))⟩
    · obtain ⟨y,hy,hit⟩ := serial i hi f fn
      exact ⟨y,hy,pick y hy (.inr ⟨(domain_eq_of_mem_function fn).symm ▸ inOld,hit⟩)⟩
  obtain ⟨g,fn,branch⟩ := choice R inhabited total
  have law {i y : V} (hi : i ∈ new) (entry : (⟨i,y⟩ₖ : V) ∈ g) :
      (i ∈ old ∧ (⟨i,y⟩ₖ : V) ∈ p) ∨ (i ∉ old ∧ (⟨g ↾ i,y⟩ₖ : V) ∈ r) := by
    have h := (boundedRelationGraph_reads.mp ((at_iff_mem_kpair _ _ _).mp
      (branch i hi y ((at_iff_mem_kpair _ _ _).mpr entry)))).2.2
    simpa only [rule, domain_restrict_eq, domain_eq_of_mem_function fn,
      inter_eq_right_of_subset (long.ordinal.toIsTransitive.transitive i hi)] using h
  have eq : g ↾ old = p := by
    apply mem_ext_iff.mpr
    intro q
    constructor
    · intro h
      obtain ⟨hit,i,hi,y,rfl⟩ := mem_restrict_iff.mp h
      exact ((law (le i hi) hit).resolve_right fun h => h.1 hi).2
    · intro h
      obtain ⟨i,hi,y,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function prior.1 q h)
      obtain ⟨v,_,hit⟩ := exists_of_mem_function fn i (le i hi)
      have priorHit := ((law (le i hi) hit).resolve_right fun bad => bad.1 hi).2
      letI := IsFunction.of_mem prior.1
      exact kpair_mem_restrict_iff.mpr ⟨(IsFunction.unique priorHit h) ▸ hit,hi⟩
  refine ⟨g,⟨fn,fun i hi y hit => ?_⟩,eq⟩
  rcases law hi hit with ⟨early,oldHit⟩ | ⟨_,ok⟩
  · have same : g ↾ i = p ↾ i := by
      rw [← eq,restrict_restrict_of_subset (short.ordinal.toIsTransitive.transitive i early)]
    exact same.symm ▸ prior.2 i early y oldHit
  · exact ok

/-- A directed union of partial functions is a function on the union of
their domains, including when that domain is empty. -/
theorem directed_union_function {D Y F : V}
    (stages : ∀ f ∈ F, domain f ⊆ D ∧ f ∈ Y ^ domain f)
    (directed : ∀ f ∈ F, ∀ g ∈ F, ∃ h ∈ F, f ⊆ h ∧ g ⊆ h)
    (covers : ∀ i ∈ D, ∃ f ∈ F, i ∈ domain f) : (⋃ˢ F) ∈ Y ^ D := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨f,hf,hit⟩ := mem_sUnion_iff.mp hp
    obtain ⟨i,hi,y,hy,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function (stages f hf).2 p hit)
    exact mem_prod_iff.mpr ⟨i,(stages f hf).1 i hi,y,hy,rfl⟩
  · intro i hi
    obtain ⟨f,hf,found⟩ := covers i hi
    obtain ⟨y,hy⟩ := mem_domain_iff.mp found
    refine ⟨y,mem_sUnion_iff.mpr ⟨f,hf,hy⟩,fun z hz => ?_⟩
    obtain ⟨g,hg,hit⟩ := mem_sUnion_iff.mp hz
    obtain ⟨h,hh,lf,rg⟩ := directed f hf g hg
    letI := IsFunction.of_mem (stages h hh).2
    exact IsFunction.unique (rg _ hit) (lf _ hy)

/-- The union of a directed family of legal branches is a legal branch
at the supremum of their lengths. Directedness replaces any global choice
of branches or of witnesses to membership in the union. -/
theorem union_legal_branches {Y r F : V} (height : Ordinal V)
    (stages : ∀ f ∈ F, IsOrdinal (domain f) ∧ domain f ⊆ (height : V) ∧ LegalBranch Y r (domain f) f)
    (directed : ∀ f ∈ F, ∀ g ∈ F, ∃ h ∈ F, f ⊆ h ∧ g ⊆ h)
    (covers : ∀ i ∈ (height : V), ∃ f ∈ F, i ∈ domain f) :
    LegalBranch Y r (height : V) (⋃ˢ F) := by
  have fn := directed_union_function (fun f hf => And.intro (stages f hf).2.1 (stages f hf).2.2.1) directed covers
  letI := IsFunction.of_mem fn
  have atStage {f i y : V} (hf : f ∈ F) (hi : i ∈ domain f)
      (entry : (⟨i,y⟩ₖ : V) ∈ ⋃ˢ F) : (⟨i,y⟩ₖ : V) ∈ f := by
    obtain ⟨z,hz⟩ := mem_domain_iff.mp hi
    exact IsFunction.unique (mem_sUnion_iff.mpr ⟨f,hf,hz⟩) entry ▸ hz
  refine ⟨fn,fun i _ y entry => ?_⟩
  obtain ⟨f,hf,hit⟩ := mem_sUnion_iff.mp entry
  have inDom := mem_domain_of_kpair_mem hit
  have same : (⋃ˢ F) ↾ i = f ↾ i := by
    apply mem_ext_iff.mpr
    intro p
    constructor
    · intro h
      obtain ⟨prior,j,hj,z,rfl⟩ := mem_restrict_iff.mp h
      exact kpair_mem_restrict_iff.mpr ⟨atStage hf ((stages f hf).1.toIsTransitive.transitive i inDom j hj) prior,hj⟩
    · intro h
      obtain ⟨prior,j,hj,z,rfl⟩ := mem_restrict_iff.mp h
      exact kpair_mem_restrict_iff.mpr ⟨mem_sUnion_iff.mpr ⟨f,hf,prior⟩,hj⟩
  exact same.symm ▸ (stages f hf).2.2.2 i inDom y hit

end PalomarI0469.OrdinalChoice
