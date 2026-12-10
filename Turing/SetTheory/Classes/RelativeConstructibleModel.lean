/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Turing.SetTheory.Classes.RelativeConstructibleSeparation

/-! The relative constructible class is a model of ZF. -/
@[expose] public section

namespace Turing.SetTheory.Classes

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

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

/-- The constructible class has the basic ZF operations. Its power set
contains the ambient subsets that belong to the class. -/
theorem class_basic (X : V) : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  constructor
  intro σ axiomMember
  cases axiomMember with
  | equality _ h => exact Theory.models (ConstructiblePoint X) (𝗘𝗤 ℒₛₑₜ) h
  | empty_set =>
    simp [models_iff, isEmpty, -Subtype.forall, -Subtype.exists]
    exact ⟨⟨∅, ordinal_in_class X (⊥ : Ordinal V)⟩, fun _ => not_mem_empty⟩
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
    obtain ⟨P, present, members⟩ := class_powerset a.property
    refine ⟨⟨P, present⟩, fun z => ?_⟩
    change z.val ∈ P ↔ ∀ y : ConstructiblePoint X, y.val ∈ z.val → y.val ∈ a.val
    exact (members z.val).trans
      ⟨fun hs y member => hs.1 y.val member,
        fun hs => ⟨fun y member => hs ⟨y, class_mem z.property member⟩ member, z.property⟩⟩
  | infinity =>
    simp [models_iff, isEmpty, isSucc, Rew.q_subst, Matrix.comp_vecCons', Function.comp_def,
      -Subtype.forall, -Subtype.exists]
    have omegaClass : RelativeConstructible X (ω : V) := ordinal_in_class X ⟨ω, inferInstance⟩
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
    let : IsNonempty a.val := ⟨w.val, witness⟩
    obtain ⟨y, inside, least⟩ := SetTheory.foundation a.val
    exact ⟨⟨y, class_mem a.property inside⟩, inside, fun z member => least z.val member⟩

private theorem image_formula {X : V} (A : ConstructiblePoint X) {n : Nat}
    (φ : SetTheorySemisentence (n + 2)) (params : Fin n → ConstructiblePoint X) :
    ∃ ψ : SetTheorySemisentence (n + 2), ∀ y : ConstructiblePoint X,
      ψ.Evalb (y :> A :> params) ↔ ∃ x : ConstructiblePoint X, x.val ∈ A.val ∧ φ.Evalb (x :> y :> params) := by
  let positions : Fin (n + 2) → Fin (n + 3) := 0 :> 1 :> fun i => i.succ.succ.succ
  let membership : SetTheorySemisentence (n + 3) := “#0 ∈ #2”
  refine ⟨.exs (membership ⋏ (Rew.subst (Semiterm.bvar ∘ positions) ▹ φ)), fun y => ?_⟩
  change (∃ x : ConstructiblePoint X, x.val ∈ A.val ∧
    (Rew.subst (Semiterm.bvar ∘ positions) ▹ φ).Evalb (x :> y :> A :> params)) ↔ _
  apply exists_congr fun x => and_congr_right fun _ => ?_
  simp only [Semiformula.Evalb.eq_1, Semiformula.eval_substs]
  have inputs : Semiterm.val (L := ℒₛₑₜ) (x :> y :> A :> params) Empty.elim ∘
      (Semiterm.bvar ∘ positions) = x :> y :> params := by
    funext i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => cases j using Fin.cases <;> rfl
  rw [inputs]

theorem class_replacement {X : V} (A : ConstructiblePoint X) {n : Nat}
    (φ : SetTheorySemisentence (n + 2)) (params : Fin n → ConstructiblePoint X)
    (total : ∀ x : ConstructiblePoint X, ∃! y : ConstructiblePoint X, φ.Evalb (x :> y :> params)) :
    ∃ B : ConstructiblePoint X, ∀ y : ConstructiblePoint X,
      y.val ∈ B.val ↔ ∃ x : ConstructiblePoint X, x.val ∈ A.val ∧ φ.Evalb (x :> y :> params) := by
  let read (x y : V) := (relativize X φ).Eval (x :> y :> fun i => (params i).val) id
  have simple : ℒₛₑₜ-relation[V] read := by
    let terms : Fin (n + 2) → SetTheorySemiterm V 2 := #0 :> #1 :> fun i => &((params i).val)
    refine ⟨(Rew.subst terms) ▹ relativize X φ, fun env => ?_⟩
    have inputs : Semiterm.val env id ∘ terms = env 0 :> env 1 :> fun i => (params i).val := by
      funext i
      cases i using Fin.cases with
      | zero => rfl
      | succ j => cases j using Fin.cases <;> rfl
    rw [Semiformula.eval_substs, inputs]
  let R (x y : V) := RelativeConstructible X y ∧ read x y
  have defined : ℒₛₑₜ-relation[V] R := by
    have belongs := (relativeConstructible_defines (V := V)).to_definable
    unfold R
    definability
  have holds (x y : ConstructiblePoint X) : R x.val y.val ↔ φ.Evalb (x :> y :> params) := by
    refine (and_iff_right y.property).trans ?_
    have law := relativize_eval X φ (x :> y :> params)
    have eq : Subtype.val ∘ (x :> y :> params) = x.val :> y.val :> Subtype.val ∘ params := by
      simp only [Matrix.comp_vecCons'']
    rw [eq] at law
    exact law
  have unique (x : V) (inA : x ∈ A.val) : ∃! y, R x y := by
    let p : ConstructiblePoint X := ⟨x, class_mem A.property inA⟩
    obtain ⟨y, sat, only⟩ := total p
    exact ⟨y.val, (holds p y).mpr sat, fun z related =>
      congrArg (fun x : ConstructiblePoint X => x.val)
        (only ⟨z, related.1⟩ ((holds p ⟨z, related.1⟩).mp related))⟩
  obtain ⟨range, image⟩ := replacement_rel_exists_of_mem_existsUnique A.val R unique defined
  have member (y : ConstructiblePoint X) : y.val ∈ range ↔
      ∃ x : ConstructiblePoint X, x.val ∈ A.val ∧ φ.Evalb (x :> y :> params) := by
    constructor
    · intro hy
      obtain ⟨x, hx, sat⟩ := (image _).mp hy
      let p : ConstructiblePoint X := ⟨x, class_mem A.property hx⟩
      exact ⟨p, hx, (holds p y).mp sat⟩
    · rintro ⟨x, hx, sat⟩
      exact (image _).mpr ⟨x.val, hx, (holds x y).mpr sat⟩
  obtain ⟨δ, bounded⟩ := class_set_stage (X := X) (A := range) fun y hy => by
    obtain ⟨_, _, sat⟩ := (image y).mp hy
    exact sat.1
  let container : ConstructiblePoint X := ⟨relativeConstructibleStage X δ.val, stage_in_class X δ⟩
  obtain ⟨ψ, reads⟩ := image_formula A φ params
  obtain ⟨B, spec⟩ := class_separation container ψ (A :> params)
  refine ⟨B, fun y => ?_⟩
  rw [spec, reads y, ← member y]
  exact ⟨And.right, fun inside => ⟨bounded _ inside, inside⟩⟩

private theorem append_one {α : Type} {n : Nat} (x : α) (v : Fin n → α) :
    Fin.append ![x] v ∘ Fin.cast (Nat.add_comm n 1) = x :> v := by
  rw [Fin.append_left_eq_cons, Function.comp_assoc]
  rfl

private theorem append_two {α : Type} {n : Nat} (x y : α) (v : Fin n → α) :
    Fin.append ![x, y] v ∘ Fin.cast (Nat.add_comm n 2) = x :> y :> v := by
  funext i
  cases i using Fin.cases with
  | zero =>
    have idx : Fin.cast (Nat.add_comm n 2) (0 : Fin (n + 2)) = (0 : Fin 2).castAdd n := rfl
    change Fin.append ![x, y] v (Fin.cast (Nat.add_comm n 2) 0) = x
    rw [idx, Fin.append_left]
    rfl
  | succ j =>
    cases j using Fin.cases with
    | zero =>
      have idx : Fin.cast (Nat.add_comm n 2) ((0 : Fin (n + 1)).succ) = (1 : Fin 2).castAdd n := rfl
      change Fin.append ![x, y] v (Fin.cast (Nat.add_comm n 2) ((0 : Fin (n + 1)).succ)) = y
      rw [idx, Fin.append_left]
      rfl
    | succ j =>
      have idx : Fin.cast (Nat.add_comm n 2) j.succ.succ = j.natAdd 2 := by
        apply Fin.ext
        change (j.val + 1) + 1 = 2 + j.val
        omega
      change Fin.append ![x, y] v (Fin.cast (Nat.add_comm n 2) j.succ.succ) = v j
      rw [idx, Fin.append_right]

/-- The relative constructible class of an arbitrary set models ZF,
also when the ambient model is externally ill-founded. -/
theorem class_zf (X : V) : (ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  constructor
  rintro σ ((base | sep) | repl)
  · exact (class_basic X).models_set base
  · cases sep with
    | separation φ =>
      simp [models_iff, Axiom.separationSchema, Semiformula.eval_univCl, Matrix.comp_vecCons', Function.comp_def,
        -Subtype.forall, -Subtype.exists]
      intro s a
      obtain ⟨n, ψ, params, reads⟩ := bind_free_parameters φ s
      obtain ⟨B, spec⟩ := class_separation a ψ params
      refine ⟨B, fun y => ?_⟩
      have law := reads ![y]
      rw [append_one] at law
      exact (spec y).trans (and_congr Iff.rfl (by simpa only [Matrix.vec_single_eq_const] using law))
  · cases repl with
    | replacement φ =>
      simp [models_iff, Axiom.replacementSchema, Semiformula.eval_univCl, Matrix.comp_vecCons', Function.comp_def,
        -Subtype.forall, -Subtype.exists]
      intro s total a
      obtain ⟨n, ψ, params, reads⟩ := bind_free_parameters φ s
      have agrees (x y : ConstructiblePoint X) : ψ.Evalb (x :> y :> params) ↔ φ.Eval (x :> fun _ : Fin 1 => y) s := by
        have law := reads ![x, y]
        rw [append_two] at law
        simpa only [Matrix.vec_single_eq_const] using law
      obtain ⟨B, spec⟩ := class_replacement a ψ params (fun x => by simpa only [agrees] using total x)
      exact ⟨B, fun y => (spec y).trans (exists_congr fun x => and_congr Iff.rfl (agrees x y))⟩

section Operations

variable {X : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem class_empty_val : (∅ : ConstructiblePoint X).val = (∅ : V) := pointEmpty _ (by simp)

theorem class_succ_val (a : ConstructiblePoint X) : (succ a).val = succ a.val :=
  pointSucc a _ (fun _ => mem_succ_iff)

omit [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙] in
theorem class_subset_iff (a b : ConstructiblePoint X) : a ⊆ b ↔ a.val ⊆ b.val :=
  ⟨fun h x hx => h ⟨x, class_mem a.property hx⟩ hx, fun h x hx => h x.val hx⟩

theorem class_inter_val (a b : ConstructiblePoint X) : (a ∩ b).val = a.val ∩ b.val := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    let q : ConstructiblePoint X := ⟨x, class_mem (a ∩ b).property hx⟩
    have both := mem_inter_iff.mp (show q ∈ a ∩ b from hx)
    exact mem_inter_iff.mpr ⟨both.1, both.2⟩
  · intro hx
    let q : ConstructiblePoint X := ⟨x, class_mem a.property (mem_inter_iff.mp hx).1⟩
    have both := mem_inter_iff.mp hx
    exact (show q ∈ a ∩ b from mem_inter_iff.mpr ⟨both.1, both.2⟩)

theorem class_sdiff_val (a b : ConstructiblePoint X) : (a \ b).val = a.val \ b.val := by
  apply mem_ext_iff.mpr
  intro x
  constructor
  · intro hx
    let q : ConstructiblePoint X := ⟨x, class_mem (a \ b).property hx⟩
    have inside := mem_sdiff_iff.mp (show q ∈ a \ b from hx)
    exact mem_sdiff_iff.mpr ⟨inside.1, inside.2⟩
  · intro hx
    let q : ConstructiblePoint X := ⟨x, class_mem a.property (mem_sdiff_iff.mp hx).1⟩
    have inside := mem_sdiff_iff.mp hx
    exact (show q ∈ a \ b from mem_sdiff_iff.mpr ⟨inside.1, inside.2⟩)

theorem class_power_mem_iff (a : ConstructiblePoint X) (x : V) :
    x ∈ (℘ a).val ↔ x ⊆ a.val ∧ RelativeConstructible X x := by
  constructor
  · intro hx
    let y : ConstructiblePoint X := ⟨x, class_mem (℘ a).property hx⟩
    exact ⟨(class_subset_iff y a).mp (mem_power_iff.mp (show y ∈ ℘ a from hx)), y.property⟩
  · rintro ⟨subset, known⟩
    let y : ConstructiblePoint X := ⟨x, known⟩
    exact mem_power_iff.mpr ((class_subset_iff y a).mpr subset)

theorem class_power_transitive (a : ConstructiblePoint X) (transitive : IsTransitive a.val) :
    IsTransitive (℘ a).val := by
  constructor
  intro y hy z hz
  obtain ⟨sub, known⟩ := (class_power_mem_iff a y).mp hy
  exact (class_power_mem_iff a z).mpr ⟨transitive.transitive z (sub z hz), class_mem known hz⟩


/-- The natural numbers of the constructible class are exactly those of
the ambient model. -/
theorem class_omega_val : (ω : ConstructiblePoint X).val = (ω : V) := by
  let D := (ω : ConstructiblePoint X)
  let A : ConstructiblePoint X := ⟨ω, ordinal_in_class X (Ordinal.ω : Ordinal V)⟩
  have inductiveOut : IsInductive D.val := by
    refine ⟨class_empty_val (X := X) ▸ (empty_mem_ω (V := ConstructiblePoint X)), ?_⟩
    intro x hx
    let x' : ConstructiblePoint X := ⟨x, class_mem D.property hx⟩
    exact class_succ_val x' ▸ (ω_succ_closed (show x' ∈ D from hx))
  have inductiveIn : IsInductive A := by
    refine ⟨?_, ?_⟩
    · change (∅ : ConstructiblePoint X).val ∈ (ω : V)
      rw [class_empty_val]
      exact empty_mem_ω
    · intro x hx
      change (succ x).val ∈ (ω : V)
      rw [class_succ_val]
      exact ω_succ_closed hx
  exact subset_antisymm ((class_subset_iff D A).mp inductiveIn.ω_subset) inductiveOut.ω_subset

end Operations

end Turing.SetTheory.Classes
