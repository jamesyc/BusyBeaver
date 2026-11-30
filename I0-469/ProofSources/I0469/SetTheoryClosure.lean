module
public import Foundation.FirstOrder.SetTheory.ZF.ZF
public import Foundation.FirstOrder.SetTheory.Recursion.Seq

public section
namespace PalomarI0469.SetTheoryClosure

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V]

theorem seq_function_into [V↓[ℒₛₑₜ] ⊧* 𝗭] {g Y : V} (seq : Seq g) (rangeIn : range g ⊆ Y) :
    g ∈ Y ^ lh g := by
  have graph := IsFunction.mem_function g (hf := seq.IsFunction)
  rw [seq.domain_eq] at graph
  exact mem_function_of_mem_function_of_subset graph rangeIn

section Replacement

variable [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

noncomputable def historySpace (height X : V) : V := ⋃ˢ repl (fun α : V => X ^ α) (by definability) height

theorem mem_historySpace {height X f : V} : f ∈ historySpace height X ↔ ∃ α ∈ height, f ∈ X ^ α := by
  rw [historySpace, mem_sUnion_iff]
  constructor
  · rintro ⟨space, inRange, hf⟩
    obtain ⟨α, hα, rfl⟩ := (repl_spec _).mp inRange
    exact ⟨α, hα, hf⟩
  · rintro ⟨α, hα, hf⟩
    exact ⟨X ^ α, (repl_spec _).mpr ⟨α, hα, rfl⟩, hf⟩

noncomputable def functionGraphOver (A : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) : V :=
  repl (fun t => ⟨t, F t⟩ₖ) (by letI := defined; definability) A

theorem mem_functionGraphOver (A : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (p : V) :
    p ∈ functionGraphOver A F defined ↔ ∃ t ∈ A, p = ⟨t, F t⟩ₖ := repl_spec _

theorem functionGraphOver_apply (A : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F) (t y : V) :
    (⟨t, y⟩ₖ : V) ∈ functionGraphOver A F defined ↔ t ∈ A ∧ y = F t := by
  rw [mem_functionGraphOver]
  constructor
  · rintro ⟨x, hx, eq⟩
    obtain ⟨rfl, assigned⟩ := kpair_inj eq
    exact ⟨hx, assigned⟩
  · rintro ⟨ht, rfl⟩
    exact ⟨t, ht, rfl⟩

theorem functionGraphOver_function (A B : V) (F : V → V) (defined : ℒₛₑₜ-function₁[V] F)
    (bounded : ∀ t ∈ A, F t ∈ B) : functionGraphOver A F defined ∈ B ^ A := by
  apply mem_function.intro
  · intro p hp
    obtain ⟨t, member, rfl⟩ := (mem_functionGraphOver A F defined p).mp hp
    exact mem_prod_iff.mpr ⟨t, member, F t, bounded t member, rfl⟩
  · intro t member
    exact ⟨F t, (functionGraphOver_apply A F defined t _).mpr ⟨member, rfl⟩,
      fun y pair => ((functionGraphOver_apply A F defined t y).mp pair).2⟩

noncomputable def boundedRelationGraph (A B : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R) : V :=
  sep (A ×ˢ B) (fun p => ∃ x y, p = (⟨x, y⟩ₖ : V) ∧ R x y) (by definability)

theorem mem_boundedRelationGraph {A B p : V} {R : V → V → Prop} {defined : ℒₛₑₜ-relation[V] R} :
    p ∈ boundedRelationGraph A B R defined ↔ p ∈ A ×ˢ B ∧ ∃ x y, p = (⟨x, y⟩ₖ : V) ∧ R x y := mem_sep_iff

theorem boundedRelationGraph_reads {A B x y : V} {R : V → V → Prop} {defined : ℒₛₑₜ-relation[V] R} :
    (⟨x, y⟩ₖ : V) ∈ boundedRelationGraph A B R defined ↔ x ∈ A ∧ y ∈ B ∧ R x y := by
  simp [mem_boundedRelationGraph, kpair_iff, and_assoc]

/-- A definable total, single-valued relation on a set yields a graph
in the model, with the specified domain and codomain. -/
theorem relation_graph_exists (A B : V) (R : V → V → Prop) (defined : ℒₛₑₜ-relation[V] R)
    (total : ∀ x ∈ A, ∃! y, R x y) (bounded : ∀ x ∈ A, ∀ y, R x y → y ∈ B) :
    ∃ g ∈ B ^ A, ∀ x ∈ A, ∀ y, (⟨x, y⟩ₖ : V) ∈ g ↔ R x y := by
  let g := boundedRelationGraph A B R defined
  have reads (x y : V) : (⟨x, y⟩ₖ : V) ∈ g ↔ x ∈ A ∧ y ∈ B ∧ R x y := by
    exact boundedRelationGraph_reads
  have agrees (x : V) (inside : x ∈ A) (y : V) : (⟨x, y⟩ₖ : V) ∈ g ↔ R x y :=
    ⟨fun found => ((reads x y).mp found).2.2,
      fun found => (reads x y).mpr ⟨inside, bounded x inside y found, found⟩⟩
  refine ⟨g, mem_function.intro (fun _ h => (mem_boundedRelationGraph.mp h).1) ?_, agrees⟩
  intro x inside
  simpa only [agrees x inside] using total x inside

end Replacement

/-- Express the two Foundation schemata using their definable predicates
and relations. The same bridge applies to both inner classes. -/
theorem models_zf (basic : V↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧)
    (separate : ∀ (A : V) (P : V → Prop), (ℒₛₑₜ-predicate[V] P) →
      ∃ B : V, ∀ z, z ∈ B ↔ z ∈ A ∧ P z)
    (replace : ∀ (A : V) (R : V → V → Prop), (ℒₛₑₜ-relation[V] R) →
      (∀ x, ∃! y, R x y) → ∃ B : V, ∀ z, z ∈ B ↔ ∃ x ∈ A, R x z) : V↓[ℒₛₑₜ] ⊧* 𝗭𝗙 := by
  constructor
  rintro σ ((base | sep) | repl)
  · exact basic.models_set base
  · cases sep with
    | separation φ =>
      simp [models_iff, Axiom.separationSchema, Semiformula.eval_univCl, Matrix.comp_vecCons', Function.comp_def,
        -Subtype.forall, -Subtype.exists]
      intro s x
      apply separate x (fun z => φ.Eval (fun _ => z) s)
      refine ⟨(Rew.rewriteMap s) ▹ φ, fun v => ?_⟩
      rw [Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one v]
      simp [Matrix.vec_single_eq_const, Function.comp_def]
  · cases repl with
    | replacement φ =>
      simp [models_iff, Axiom.replacementSchema, Semiformula.eval_univCl, Matrix.comp_vecCons', Function.comp_def,
        -Subtype.forall, -Subtype.exists]
      intro s total X
      refine replace X (fun x y => φ.Eval (x :> fun _ : Fin 1 => y) s) ?_ total
      refine ⟨(Rew.rewriteMap s) ▹ φ, fun v => ?_⟩
      rw [Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_two v]
      simp [Matrix.vec_single_eq_const, Function.comp_def]

end PalomarI0469.SetTheoryClosure
