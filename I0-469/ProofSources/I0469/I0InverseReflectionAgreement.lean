module
public import I0469.I0InverseReflectionLocalRoot
public import I0451.Logic.ElementarySets

public section
namespace PalomarI0469.InverseReflection
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.Identity (Elementary)
open I0451.AssignmentCode (Domain)
open I0451.Logic.SetAssignments (CodedElementary at_iff_mem_kpair)
open I0451.Logic.ZFModel (elementary_preserves_kpair cumulativeLevel)
open I0Witness SetTheoryClosure
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

/-- Agreement on one sequence implies agreement on every internally
finite coordinate that it contains. This is the simultaneous prescription
used for bounded arguments in a limit-root refinement. -/
theorem agree_on_sequence {j : V → V} (elem : Elementary (· ∈ ·) j) (nat : ∀ i ∈ (ω : V), j i = i)
    {D k s : V} (transitive : IsTransitive D) (fn : k ∈ D ^ D) (coded : CodedElementary D k)
    (sIn : s ∈ D) (seq : Seq s) (atS : value k s = j s) {i : V} (hi : i ∈ (ω : V)) (slot : i ∈ lh s) :
    value k (znth s i) = j (znth s i) := by
  let E := fun x y : V => x ∈ y
  let z := znth s i
  let p : V := ⟨i,z⟩ₖ
  have entry : p ∈ s := seq.znth slot
  have pairIn := transitive.transitive s sIn p entry
  have ends : ({i,z} : V) ∈ D := transitive.transitive p pairIn _ (by simp [p,kpair])
  have iIn := transitive.transitive _ ends i (by simp)
  have zIn := transitive.transitive _ ends z (by simp)
  obtain ⟨f,graph,elementary⟩ := coded.decoded_elementary
  let fa : Domain E D := ⟨i,iIn⟩
  let fb : Domain E D := ⟨z,zIn⟩
  let pair : Domain E D := ⟨p,pairIn⟩
  let s' : Domain E D := ⟨s,sIn⟩
  have read (x : Domain E D) := (graph.at_iff x _).mp ((at_iff_mem_kpair _ _ _).mpr (function_value_entry fn x.property))
  have fixed : (f fa).val = i := (graph.at_iff fa i).mp (fixes_natural_ordinals transitive coded i hi iIn)
  have tag := elementary_preserves_kpair transitive elementary (p := pair) (x := fa) (y := fb) rfl
  have m : (f pair).val ∈ (f s').val := (elementary.mem_iff pair s').mp entry
  rw [tag,fixed,read fb,read s',atS] at m
  have mapped := (SetTheoryMap.relation elem (I0451.Logic.SetAssignments.at_defines (V := V)) ![s,i,z]).mp
    ((at_iff_mem_kpair _ _ _).mpr entry)
  change I0451.AssignmentCode.At E (j s) (j i) (j z) at mapped
  rw [nat i hi] at mapped
  have imageSeq : Seq (j s) := (SetTheoryMap.relation elem SetTheory.seq.defined ![s]).mp seq
  letI := imageSeq.IsFunction
  exact IsFunction.unique m ((at_iff_mem_kpair _ _ _).mp mapped)

/-- The charted root can prescribe the images of an entire argument
sequence while capturing a prescribed target in its range. -/
theorem root_with_requested_images {j : V → V} (elem : Elementary (· ∈ ·) j) {D W g q κ β s B : V}
    (fixD : j D = D) (fixW : j W = W) (gfn : g ∈ W ^ W) (lower : ∀ x ∈ W, value g x = j x)
    (subsets : ∀ d ∈ W, ∀ a ⊆ d, a ∈ W) (cofinal : ∀ b ∈ W, ∃ d ∈ W, b ∈ j d)
    (chart : q ∈ D ^ (℘ W)) (onto : range q = D) (wd : W ⊆ D) (gIn : g ∈ D)
    (nat : ∀ i ∈ (ω : V), j i = i) (ord : IsOrdinal κ) (rankIn : cumulativeLevel κ ⊆ D)
    (critIn : κ ∈ D) (moves : κ ∈ j κ) (fixed : ∀ u ∈ κ, u ∈ D ∧ j u = u)
    (below : β ∈ κ) (sIn : s ∈ D) (seq : Seq s) (bIn : B ∈ D) (transitive : IsTransitive D) :
    ∃ c ∈ κ, ∃ k, β ∈ c ∧ CriticalFactor D c k ∧ value k c = κ ∧ value k (k ↾ W) = g ∧
      (∃ pre ∈ D, value k pre = B) ∧ ∀ i ∈ (ω : V), i ∈ lh s → value k (znth s i) = j (znth s i) := by
  obtain ⟨k,c,fn,coded,co,ck,bc,changed,small,rank,agree,inRange,_,root,rise⟩ :=
    square_root_from_chart elem fixD fixW gfn lower subsets cofinal chart onto wd gIn nat ord rankIn critIn moves fixed below sIn bIn
  obtain ⟨pre,edge⟩ := mem_range_iff.mp inRange
  letI := IsFunction.of_mem fn
  exact ⟨c,ck,k,bc,⟨co,fn,coded,changed,small,rank⟩,rise,root,
    ⟨pre,(mem_of_mem_functions fn edge).1,value_of_entry edge⟩,
    fun i hi h => agree_on_sequence elem nat transitive fn coded sIn seq agree hi h⟩

end PalomarI0469.InverseReflection
