module
public import I0469.SetForcingClosedChoiceFusion
import Mathlib.Tactic.FinCases

@[expose] public section
namespace PalomarI0469.SetForcing
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open ClosedChoice OrdinalChoice SetTheoryClosure
open I0451.Logic.SetAssignments (at_iff_mem_kpair)
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

namespace MembershipEndEmbedding
variable {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (j : MembershipEndEmbedding V M)
local notation "f" => j.toEmbedding

theorem map_restriction {g B D : V} (fn : g ∈ B ^ D) (i : V) : f (g ↾ i) = (SetTheory.restrict (f g) (f i)) := by
  apply mem_ext_iff.mpr
  intro p
  constructor
  · intro hp
    obtain ⟨u,hu,rfl⟩ := (j.mem_image_iff p _).mp hp
    obtain ⟨hit,a,ha,b,rfl⟩ := mem_restrict_iff.mp hu
    rw [j.map_kpair]
    exact kpair_mem_restrict_iff.mpr ⟨(j.edge_iff _ _ _).mpr hit,(j.mem_iff _ _).mpr ha⟩
  · intro hp
    obtain ⟨hit,x,hx,y,rfl⟩ := mem_restrict_iff.mp hp
    obtain ⟨u,hu,equal⟩ := (j.mem_image_iff _ g).mp hit
    obtain ⟨a,_,b,_,rfl⟩ := mem_prod_iff.mp (subset_prod_of_mem_function fn u hu)
    rw [j.map_kpair] at equal
    obtain ⟨rfl,rfl⟩ := kpair_inj equal
    exact (j.map_kpair a b) ▸ (j.mem_iff _ _).mpr (kpair_mem_restrict_iff.mpr ⟨hu,(j.mem_iff a i).mp hx⟩)

end MembershipEndEmbedding

variable {Q order one : V}
variable (trans : ∀ a ∈ Q, ∀ b ∈ Q, ∀ c ∈ Q, Refines order a b → Refines order b c → Refines order a c)
variable (G : GroundGeneric Q (Refines order)) (refl : ∀ p ∈ Q, Refines order p p)
variable (topIn : one ∈ Q) (top : ∀ p ∈ Q, Refines order p one)

private theorem check_rule_defined (name : V) :
    ℒₛₑₜ-relation₃[V] (fun h x p : V => ForcesMember Q order p (checkName one (⟨h,x⟩ₖ : V)) name) := by
  have d := checkName_definable (V := V) one
  have pair : (ℒₛₑₜ).DefinableFunction (fun e : Fin 3 → V => checkName one (⟨e 0,e 1⟩ₖ : V)) :=
    DefinableFunction₁.comp (F := checkName one) (DefinableFunction₂.comp (F := kpair) (DefinableFunction.projection 0) (DefinableFunction.projection 1))
  exact Definable.substitution forcesMember_defines.to_definable
    (f := ![fun _ => Q,fun _ => order,fun e : Fin 3 → V => e 2,fun e => checkName one (⟨e 0,e 1⟩ₖ : V),fun _ => name])
    (by intro i; fin_cases i <;> first | exact DefinableFunction.const _ | exact DefinableFunction.projection _ | exact pair)

private theorem complete_branch_defined (B height : V) (R : V → V → V → Prop) (d : ℒₛₑₜ-relation₃[V] R) :
    ℒₛₑₜ-predicate[V] (fun t => ∃ g ∈ B ^ height, ∀ i ∈ height, R (g ↾ i) (value g i) t) := by
  definability

private theorem blocked_history_defined (Q order B height : V) (R : V → V → V → Prop) (d : ℒₛₑₜ-relation₃[V] R) :
    ℒₛₑₜ-predicate[V] (fun t => ∃ i ∈ height, ∃ h ∈ B ^ i, ∀ u ∈ Q, Refines order u t → ∀ x ∈ B, ¬R h x u) := by
  unfold Refines
  definability

/-- Closed forcing supplies the branch as the check of an actual ground
sequence, even when the successor relation is new. -/
theorem checked_ground_branch (γ : Ordinal V) (dc : HistoryChoice γ.val) (closed : ClosedThrough Q order γ) (B : V) :
    letI := generic_extension_zf trans G refl topIn top
    let height := check trans G refl one γ.val
    let C := check trans G refl one B
    ∀ r : GenericExtension trans G refl, IsNonempty C →
      (∀ i ∈ height, ∀ u ∈ C ^ i, ∃ x ∈ C, I0451.AssignmentCode.At (· ∈ ·) r u x) →
      ∃ g ∈ B ^ γ.val, ∀ a ∈ height, ∀ x,
        I0451.AssignmentCode.At (· ∈ ·) (check trans G refl one g) a x →
        I0451.AssignmentCode.At (· ∈ ·) r ((check trans G refl one g) ↾ a) x := by
  classical
  let := generic_extension_zf trans G refl topIn top
  let M := GenericExtension trans G refl
  let j := checkEmbedding trans G refl topIn top
  let f := j.toEmbedding
  let N := genericNameModel trans G refl
  dsimp only
  intro r pop serial
  obtain ⟨r,rfl⟩ := N.onto r
  let R (h x p : V) := ForcesMember Q order p (checkName one (⟨h,x⟩ₖ : V)) r
  have dR : ℒₛₑₜ-relation₃[V] R := check_rule_defined r
  have mono (h x q t : V) (ht : t ∈ Q) (le : Refines order t q) (claim : R h x q) : R h x t :=
    force_member_mono trans ht le claim
  have reads (h x : V) : (⟨f h,f x⟩ₖ : M) ∈ N.val r ↔ ∃ p, G.holds p ∧ R h x p := by
    rw [← j.map_kpair]
    exact quotientMembership_mk trans G refl _ _
  let good (t : V) := ∃ g ∈ B ^ γ.val, ∀ i ∈ γ.val, R (g ↾ i) (value g i) t
  let bad (t : V) := ∃ i ∈ γ.val, ∃ h ∈ B ^ i, ∀ u ∈ Q, Refines order u t → ∀ x ∈ B, ¬ R h x u
  have d : ℒₛₑₜ-predicate[V] (fun t => good t ∨ bad t) :=
    (complete_branch_defined B γ.val R dR).or (blocked_history_defined Q order B γ.val R dR)
  obtain ⟨seed,inB⟩ := pop.nonempty
  obtain ⟨b,hb,_⟩ := (j.mem_image_iff seed B).mp inB
  obtain ⟨t,inG,branch | blocked⟩ := G.meets_predicate _ d (fun p hp => by
    by_cases stops : ∃ q ∈ Q, Refines order q p ∧ bad q
    · obtain ⟨q,hq,le,done⟩ := stops
      exact ⟨q,hq,le,.inr done⟩
    · have dense (i : V) (hi : i ∈ γ.val) (h : V) (fn : h ∈ B ^ i) (q : V) (hq : q ∈ Q)
          (qp : Refines order q p) : ∃ v ∈ Q, Refines order v q ∧ ∃ x ∈ B, R h x v := by
        by_contra no
        exact stops ⟨q,hq,qp,i,hi,h,fn,fun u hu le x hx hit => no ⟨u,hu,le,x,hx,hit⟩⟩
      obtain ⟨q,hq,le,g,fn,law⟩ := fuse γ hp ⟨b,hb⟩ dc closed trans R dR mono dense
      exact ⟨q,hq,le,.inl ⟨g,fn,law⟩⟩)
  · obtain ⟨g,fn,law⟩ := branch
    have mapped := j.map_function fn
    refine ⟨g,fn,fun a ha x atX => ?_⟩
    obtain ⟨i,hi,rfl⟩ := (j.mem_image_iff a γ.val).mp ha
    change I0451.AssignmentCode.At (· ∈ ·) (f g) (f i) x at atX
    change I0451.AssignmentCode.At (· ∈ ·) (N.val r) ((f g) ↾ (f i)) x
    letI : IsFunction (f g) := IsFunction.of_mem mapped
    have val := (j.edge_iff g i _).mpr (function_value_entry fn hi)
    have same := IsFunction.unique ((at_iff_mem_kpair _ _ _).mp atX) val
    rw [same,← j.map_restriction fn i]
    exact (at_iff_mem_kpair _ _ _).mpr ((reads _ _).mpr ⟨t,inG,law i hi⟩)
  · obtain ⟨i,hi,h,fn,stops⟩ := blocked
    obtain ⟨x,hx,accept⟩ := serial (f i) ((j.mem_iff _ _).mpr hi) (f h) (j.map_function fn)
    obtain ⟨y,hy,rfl⟩ := (j.mem_image_iff x B).mp hx
    obtain ⟨p,hp,yes⟩ := (reads h y).mp ((at_iff_mem_kpair _ _ _).mp accept)
    obtain ⟨u,hu,ut,up⟩ := G.directed inG hp
    exact False.elim (stops u (G.condition _ hu) ut y hy (mono _ _ _ _ (G.condition _ hu) up yes))

theorem check_history_choice (γ : Ordinal V) (dc : HistoryChoice γ.val) (closed : ClosedThrough Q order γ) (B : V) :
    letI := generic_extension_zf trans G refl topIn top
    HistoryChoiceOn (check trans G refl one γ.val) (check trans G refl one B) := by
  let := generic_extension_zf trans G refl topIn top
  let j := checkEmbedding trans G refl topIn top
  intro r pop serial
  obtain ⟨g,fn,branch⟩ := checked_ground_branch trans G refl topIn top γ dc closed B r pop serial
  exact ⟨j.toEmbedding g,j.map_function fn,branch⟩

/-- Internally closed set forcing preserves full history-dependent
choice at γ. No external countability of the ground is needed. -/
theorem closed_history_choice (γ : Ordinal V) (dc : HistoryChoice γ.val) (closed : ClosedThrough Q order γ) :
    letI := generic_extension_zf trans G refl topIn top
    HistoryChoice (check trans G refl one γ.val) := by
  let := generic_extension_zf trans G refl topIn top
  let N := genericNameModel trans G refl
  intro X r populated total
  obtain ⟨a,rfl⟩ := N.onto X
  let B := domain a
  have sub : N.val a ⊆ N.val (B ×ˢ Q) := by
    intro z hz
    obtain ⟨b,p,entry,_,eq⟩ := (N.members z a).mp hz
    exact (N.full_name B z).mpr ⟨b,mem_domain_of_kpair_mem entry,eq⟩
  obtain ⟨g,fn,onto⟩ := evaluation_graph trans G refl topIn top B
  obtain ⟨h,fs,rangeH⟩ := subset_retraction sub populated
  have source := check_history_choice trans G refl topIn top γ dc closed B
  exact ((source.of_surjection fn onto).of_surjection fs rangeH) r populated total

end PalomarI0469.SetForcing
