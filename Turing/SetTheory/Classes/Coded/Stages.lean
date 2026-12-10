module
public import Turing.SetTheory.Coding.MembershipFormula
public import Turing.SetTheory.Classes.Coded.Hierarchy
public import Turing.SetTheory.Classes.Coded.TransitiveClass

public section
namespace Turing.Theory.I0.Iteration.TransitiveClass

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.ZFModel (RelativeConstructible relativeConstructibleStage relativeConstructibleStageDef relativeConstructibleStage_defines definableSubsets)
open MembershipFormula (lower lower_eval)
open RelativeHierarchy (mem_stage_limit stage_successor stage_zero_of_transitive)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => Subtype P

private noncomputable def stageFormula : SetTheorySemiformula V 3 :=
  relativize P (lower relativeConstructibleStageDef id Empty.elim)

private theorem stageFormula_eval (y base a : Point) :
    (stageFormula (P := P)).Eval ![y.val, base.val, a.val] id ↔ y = relativeConstructibleStage base a := by
  have reads : (lower relativeConstructibleStageDef id Empty.elim).eval (· ∈ ·) ![y, base, a] ↔
      relativeConstructibleStageDef.Evalb ![y, base, a] := by
    simpa only [Semiformula.Evalb.eq_1, Function.comp_id, Empty.eq_elim] using
      lower_eval (V := Point) relativeConstructibleStageDef id Empty.elim ![y, base, a]
  have eval := relativize_eval (P := P) (lower relativeConstructibleStageDef id Empty.elim) ![y, base, a]
  have args : (fun i : Fin 3 => (![y, base, a] i).val) = ![y.val, base.val, a.val] := by
    rw [Matrix.fun_eq_vec_three (fun i : Fin 3 => (![y, base, a] i).val)] <;> rfl
  rw [stageFormula, ← args]
  exact eval.trans (reads.trans (relativeConstructibleStage_defines.iff ![y, base, a]))

private theorem absolute_stage_predicate (base : Point) :
    ℒₛₑₜ-predicate[V] (fun a => ∀ s : V, P s →
      (stageFormula (P := P)).Eval ![s, base.val, a] id → s = relativeConstructibleStage base.val a) := by
  let reads (a s : V) := (stageFormula (P := P)).Eval ![s, base.val, a] id
  have defined : ℒₛₑₜ-relation[V] reads := by
    let args : Fin 3 → SetTheorySemiterm V 2 := ![#1, &base.val, #0]
    refine ⟨(Rew.subst args) ▹ stageFormula (P := P), fun env => ?_⟩
    have values : Semiterm.val env id ∘ args = ![env 1, base.val, env 0] := by
      simp [args, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]
    rw [Semiformula.eval_substs, values]
  have classDef := TransitiveClass.defined (P := P)
  letI := (relativeConstructibleStage_defines (V := V)).to_definable
  have stage : ℒₛₑₜ-function₁[V] (relativeConstructibleStage base.val) :=
    DefinableFunction₂.comp (F := relativeConstructibleStage) (DefinableFunction.const base.val)
      (DefinableFunction.projection 0)
  exact Definable.all (R := fun e s => P s → reads (e 0) s → s = relativeConstructibleStage base.val (e 0))
    ((classDef.retraction ![0]).imp ((defined.retraction ![1, 0]).imp stage))

/-- Stage absoluteness follows by internal ordinal induction once
definable subsets agree and the class contains the ambient ordinals. -/
theorem stage_val (base : Point) (transitive : IsTransitive base.val)
    (ordinals : ∀ a : Ordinal V, P (a : V))
    (definable : ∀ s : Point, (definableSubsets s).val = definableSubsets s.val) (α : Ordinal V) :
    (relativeConstructibleStage base (⟨α, ordinals α⟩ : Point)).val = relativeConstructibleStage base.val (α : V) := by
  let correct (a : V) := ∀ s : V, P s →
    (stageFormula (P := P)).Eval ![s, base.val, a] id → s = relativeConstructibleStage base.val a
  let lifted (a : Ordinal V) : Point := ⟨a, ordinals a⟩
  let internal (a : Ordinal V) : Ordinal Point := ((ordinal_iff (lifted a)).mpr a.ordinal).toOrdinal
  have read (a : Ordinal V) (h : correct (a : V)) :
      (relativeConstructibleStage base (lifted a)).val = relativeConstructibleStage base.val (a : V) :=
    h _ (relativeConstructibleStage base (lifted a)).property ((stageFormula_eval _ base (lifted a)).mpr rfl)
  have all : ∀ a : Ordinal V, correct (a : V) := by
    apply transfinite_induction correct (absolute_stage_predicate base)
    intro a earlier s belongs seen
    have actual := (stageFormula_eval ⟨s, belongs⟩ base (lifted a)).mp seen
    change (⟨s, belongs⟩ : Point) = relativeConstructibleStage base (lifted a) at actual
    rw [show s = (relativeConstructibleStage base (lifted a)).val from congrArg Subtype.val actual]
    by_cases zero : (a : V) = ∅
    · have inClass : lifted a = (∅ : Point) := Subtype.ext (zero.trans empty_val.symm)
      rw [inClass, zero, stage_zero_of_transitive (V := Point) ((transitive_iff base).mpr transitive),
        stage_zero_of_transitive transitive, insert_val]
    · by_cases successor : (a : V) = SetTheory.succ (⋃ˢ (a : V))
      · let b : Ordinal V := (IsOrdinal.sUnion fun i hi => a.ordinal.of_mem hi).toOrdinal
        have shape : (a : V) = SetTheory.succ (b : V) := successor
        have below : b < a := by
          change (b : V) ∈ (a : V)
          exact shape.symm ▸ mem_succ_self _
        have height : lifted a = SetTheory.succ (lifted b) := Subtype.ext (shape.trans (succ_val (lifted b)).symm)
        rw [height, shape]
        change (relativeConstructibleStage base ((internal b).succ : Point)).val =
          relativeConstructibleStage base.val (b.succ : V)
        rw [stage_successor base (internal b), stage_successor base.val b, definable]
        change definableSubsets (relativeConstructibleStage base (lifted b)).val =
          definableSubsets (relativeConstructibleStage base.val (b : V))
        exact congrArg definableSubsets (read b (earlier b below))
      · have nz : lifted a ≠ (∅ : Point) := fun h => zero ((congrArg Subtype.val h).trans empty_val)
        have ns : lifted a ≠ SetTheory.succ (⋃ˢ lifted a) := fun h =>
          successor (by simpa only [succ_val, sUnion_val] using congrArg Subtype.val h)
        apply mem_ext_iff.mpr
        intro z
        rw [mem_stage_limit base.val a zero successor]
        constructor
        · intro hz
          let p : Point := ⟨z, TransitiveClass.mem (relativeConstructibleStage base (lifted a)).property hz⟩
          obtain ⟨b, hb, inside⟩ := (mem_stage_limit base (internal a) nz ns p).mp hz
          have below : b.val ∈ (a : V) := hb
          let β := (IsOrdinal.of_mem below).toOrdinal
          have name : b = lifted β := Subtype.ext rfl
          exact ⟨b.val, below, (read β (earlier β below)) ▸ (name ▸ inside)⟩
        · rintro ⟨b, hb, hz⟩
          let β := (IsOrdinal.of_mem hb).toOrdinal
          have inside : z ∈ (relativeConstructibleStage base (lifted β)).val := (read β (earlier β hb)).symm ▸ hz
          let p : Point := ⟨z, TransitiveClass.mem (relativeConstructibleStage base (lifted β)).property inside⟩
          exact (mem_stage_limit base (internal a) nz ns p).mpr ⟨lifted β, hb, inside⟩
  exact read α (all α)

/-- Constructibility relative to the transitive base is absolute for
points of the class, and all ambient constructible points lie in it. -/
theorem constructible_iff (base : Point) (transitive : IsTransitive base.val)
    (ordinals : ∀ a : Ordinal V, P (a : V))
    (definable : ∀ s : Point, (definableSubsets s).val = definableSubsets s.val) (x : Point) :
    RelativeConstructible base x ↔ RelativeConstructible base.val x.val := by
  constructor
  · rintro ⟨a, ordinal, inside⟩
    have ord := (ordinal_iff a).mp ordinal
    have name : a = (⟨a.val, ordinals ord.toOrdinal⟩ : Point) := Subtype.ext rfl
    exact ⟨a.val, ord, stage_val base transitive ordinals definable ord.toOrdinal ▸ (name ▸ inside)⟩
  · rintro ⟨a, ordinal, inside⟩
    let i : Point := ⟨a, ordinals ordinal.toOrdinal⟩
    have present : x.val ∈ (relativeConstructibleStage base i).val :=
      (stage_val base transitive ordinals definable ordinal.toOrdinal).symm ▸ inside
    exact ⟨i, (ordinal_iff i).mpr ordinal, present⟩

theorem class_contains_constructible (base : Point) (transitive : IsTransitive base.val)
    (ordinals : ∀ a : Ordinal V, P (a : V))
    (definable : ∀ s : Point, (definableSubsets s).val = definableSubsets s.val)
    {x : V} (constructed : RelativeConstructible base.val x) : P x := by
  obtain ⟨a, ordinal, inside⟩ := constructed
  let i : Point := ⟨a, ordinals ordinal.toOrdinal⟩
  exact TransitiveClass.mem (relativeConstructibleStage base i).property
    ((stage_val base transitive ordinals definable ordinal.toOrdinal).symm ▸ inside)

end Turing.Theory.I0.Iteration.TransitiveClass
