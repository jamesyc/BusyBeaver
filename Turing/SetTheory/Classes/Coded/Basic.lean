module
public import Turing.SetTheory.Classes.Coded.Ordinals
public import Turing.SetTheory.Classes.Coded.Satisfaction
public import Init.Data.Subtype.Basic

@[expose] public section

open Turing.SetTheory
open Turing.SetTheory.Classes (TransitiveClass)
namespace Turing.SetTheory.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.ZFModel

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

instance {X : V} : TransitiveClass.ContainsOmega (RelativeConstructible X) :=
  ⟨class_ordinal X (Ordinal.ω (V := V))⟩

def carrierPoint (X : V) : ConstructiblePoint X := ⟨X, base_in_class X⟩

instance {X : V} : Nonempty (ConstructiblePoint X) := ⟨carrierPoint X⟩

private theorem pointEmpty {X : V} (a : ConstructiblePoint X) (empty : ∀ z : ConstructiblePoint X, z ∉ a) :
    a.val = ∅ := by
  apply mem_ext_iff.mpr
  intro z
  exact ⟨fun member => (empty ⟨z, class_mem a.property member⟩ member).elim,
    fun member => (not_mem_empty member).elim⟩

private theorem pointSucc {X : V} (a b : ConstructiblePoint X)
    (successor : ∀ z : ConstructiblePoint X, z ∈ b ↔ z = a ∨ z ∈ a) :
    b.val = SetTheory.succ a.val := by
  apply mem_ext_iff.mpr
  intro z
  rw [mem_succ_iff]
  constructor
  · intro inside
    rcases (successor ⟨z, class_mem b.property inside⟩).mp inside with same | earlier
    · exact Or.inl (congrArg Subtype.val same)
    · exact Or.inr earlier
  · rintro (same | earlier)
    · exact same.symm ▸ (successor a).mpr (.inl rfl)
    · exact (successor ⟨z, class_mem a.property earlier⟩).mpr (.inr earlier)

theorem class_empty_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧] :
    (∅ : ConstructiblePoint X).val = (∅ : V) := pointEmpty _ (by simp)

theorem class_succ_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭] (a : ConstructiblePoint X) :
    (SetTheory.succ a).val = SetTheory.succ a.val := pointSucc a _ (fun _ => mem_succ_iff)

theorem class_ofNat_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭] (n : Nat) :
    (SetTheory.ofNat n : ConstructiblePoint X).val = (SetTheory.ofNat n : V) := by
  induction n with
  | zero => exact class_empty_val
  | succ n ih =>
    change (SetTheory.succ (SetTheory.ofNat n : ConstructiblePoint X)).val = SetTheory.succ (SetTheory.ofNat n : V)
    rw [class_succ_val, ih]

/-- The constructible class has exactly the natural numbers of the ambient model. -/
theorem class_omega_val {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] :
    (ω : ConstructiblePoint X).val = (ω : V) :=
  TransitiveClass.omega_val (TransitiveClass.ContainsOmega.omega_mem (P := RelativeConstructible X))

/-- The constructible class has the basic ZF operations. Its power set
contains the ambient subsets that belong to the class. -/
theorem class_basic (X : V) : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  constructor
  intro σ axiomMember
  cases axiomMember with
  | equality _ h => exact Theory.models (ConstructiblePoint X) (𝗘𝗤 ℒₛₑₜ) h
  | empty_set =>
    simp [models_iff, isEmpty, -Subtype.forall, -Subtype.exists]
    exact ⟨⟨∅, class_ordinal X (⊥ : Ordinal V)⟩, fun _ => not_mem_empty⟩
  | extensionality =>
    simp [models_iff, -Subtype.forall, -Subtype.exists]
    intro a b
    refine ⟨fun same z => same ▸ Iff.rfl, fun ext => Subtype.ext (mem_ext_iff.mpr ?_)⟩
    intro z
    exact ⟨fun h => (ext ⟨z, class_mem a.property h⟩).mp h,
      fun h => (ext ⟨z, class_mem b.property h⟩).mpr h⟩
  | pairing =>
    simp [models_iff, -Subtype.forall, -Subtype.exists]
    intro a b
    refine ⟨⟨{a.val, b.val}, class_pair a.property b.property⟩, fun z => ?_⟩
    change z.val ∈ ({a.val, b.val} : V) ↔ z = a ∨ z = b
    simp [Subtype.ext_iff]
  | union =>
    simp [models_iff, -Subtype.forall, -Subtype.exists]
    intro a
    refine ⟨⟨⋃ˢ a.val, class_union a.property⟩, fun z => ?_⟩
    change z.val ∈ ⋃ˢ a.val ↔ ∃ y : ConstructiblePoint X, y.val ∈ a.val ∧ z.val ∈ y.val
    exact mem_sUnion_iff.trans
      ⟨fun ⟨y, inA, contains⟩ => ⟨⟨y, class_mem a.property inA⟩, inA, contains⟩,
        fun ⟨y, inA, contains⟩ => ⟨y.val, inA, contains⟩⟩
  | power_set =>
    simp [models_iff, isSubsetOf, -Subtype.forall, -Subtype.exists]
    intro a
    refine ⟨⟨classPower X a.val, class_power a.property⟩, fun z => ?_⟩
    change z.val ∈ classPower X a.val ↔ ∀ y : ConstructiblePoint X, y.val ∈ z.val → y.val ∈ a.val
    exact (mem_classPower X a.val z.val).trans
      ⟨fun hs y member => hs.1 y.val member,
        fun hs => ⟨fun y member => hs ⟨y, class_mem z.property member⟩ member, z.property⟩⟩
  | infinity =>
    simp [models_iff, isEmpty, isSucc, Rew.q_subst, Matrix.comp_vecCons', Function.comp_def,
      -Subtype.forall, -Subtype.exists]
    have omegaClass : RelativeConstructible X (ω : V) := class_ordinal X ⟨ω, inferInstance⟩
    refine ⟨⟨ω, omegaClass⟩, ?_, ?_⟩
    · intro e empty
      change e.val ∈ (ω : V)
      rw [pointEmpty e empty]
      exact zero_mem_ω
    · intro a natural b successor
      change a.val ∈ (ω : V) at natural
      change b.val ∈ (ω : V)
      rw [pointSucc a b successor]
      exact ω_succ_closed natural
  | foundation =>
    simp [models_iff, isNonempty, Rew.q_subst, Matrix.comp_vecCons', Function.comp_def,
      -Subtype.forall, -Subtype.exists]
    intro a w witness
    letI : IsNonempty a.val := ⟨w.val, witness⟩
    obtain ⟨y, inside, least⟩ := SetTheory.foundation a.val
    exact ⟨⟨y, class_mem a.property inside⟩, inside, fun z member => least z.val member⟩

end Turing.SetTheory.RelativeHierarchy
