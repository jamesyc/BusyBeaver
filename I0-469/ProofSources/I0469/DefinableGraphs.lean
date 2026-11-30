module
public import I0469.SetTheoryClosure

public section
namespace PalomarI0469.SetTheoryClosure

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

theorem historySpace_definable : ℒₛₑₜ-function₂[V] (historySpace : V → V → V) := by
  let reads (out height X : V) := ∀ f, f ∈ out ↔ ∃ a ∈ height, f ∈ X ^ a
  have encoded : ℒₛₑₜ-relation₃[V] reads := by unfold reads; definability
  exact encoded.of_iff fun v => by
    change v 0 = historySpace (v 1) (v 2) ↔ reads (v 0) (v 1) (v 2)
    simpa only [reads, mem_historySpace] using (mem_ext_iff (x := v 0) (y := historySpace (v 1) (v 2)))

theorem parameter_function_definable (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) (parameter : V) :
    ℒₛₑₜ-function₁[V] (F parameter) := by
  letI := defined
  exact Language.DefinableFunction₂.comp (Language.DefinableFunction.const parameter)
    (Language.DefinableFunction.projection 0)

noncomputable def parameterGraph (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) (A parameter : V) : V :=
  functionGraphOver A (F parameter) (parameter_function_definable F defined parameter)

theorem mem_parameterGraph (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) (A parameter p : V) :
    p ∈ parameterGraph F defined A parameter ↔ ∃ i ∈ A, p = (⟨i, F parameter i⟩ₖ : V) :=
  mem_functionGraphOver _ _ _ _

theorem parameterGraph_apply (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) (A parameter i y : V) :
    (⟨i, y⟩ₖ : V) ∈ parameterGraph F defined A parameter ↔ i ∈ A ∧ y = F parameter i :=
  functionGraphOver_apply A (F parameter) (parameter_function_definable F defined parameter) i y

theorem parameterGraph_function (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) (A B parameter : V)
    (bounded : ∀ i ∈ A, F parameter i ∈ B) : parameterGraph F defined A parameter ∈ B ^ A :=
  functionGraphOver_function A B (F parameter) (parameter_function_definable F defined parameter) bounded

theorem parameterGraph_definable (F : V → V → V) (defined : ℒₛₑₜ-function₂[V] F) :
    ℒₛₑₜ-function₂[V] (parameterGraph F defined) := by
  let reads (out A param : V) := ∀ p, p ∈ out ↔ ∃ i ∈ A, p = (⟨i, F param i⟩ₖ : V)
  have encoded : ℒₛₑₜ-relation₃[V] reads := by unfold reads; definability
  exact encoded.of_iff fun v => by
    change v 0 = parameterGraph F defined (v 1) (v 2) ↔ reads (v 0) (v 1) (v 2)
    simpa only [parameterGraph, reads, mem_functionGraphOver] using
      (mem_ext_iff (x := v 0) (y := parameterGraph F defined (v 1) (v 2)))

def parameterGraphDef (step : SetTheorySemisentence 3) : SetTheorySemisentence 3 :=
  “g A param. ∀ r, r ∈ g ↔ ∃ p ∈ A, ∃ y, !step y param p ∧ !kpair.dfn r p y”

/-- Replacement of a uniformly defined operation keeps its parameter
as an explicit argument in the resulting graph formula. -/
theorem parameterGraph_defines {F : V → V → V} {step : SetTheorySemisentence 3}
    (defined : ℒₛₑₜ-function₂[V] F via step) :
    ℒₛₑₜ-function₂[V] (parameterGraph F defined.to_definable) via parameterGraphDef step := by
  refine .mk fun v => ?_
  change (parameterGraphDef step).Evalb v ↔ v 0 = parameterGraph F defined.to_definable (v 1) (v 2)
  rw [mem_ext_iff]
  simp [parameterGraphDef, defined.iff, kpair.defined.iff, mem_parameterGraph,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem value_of_entry {f q y : V} [IsFunction f] (entry : (⟨q, y⟩ₖ : V) ∈ f) : value f q = y := by
  apply mem_ext_iff.mpr
  intro z
  rw [value, mem_sep_iff]
  exact ⟨fun ⟨_, y', inside, edge⟩ => (IsFunction.unique edge entry) ▸ inside,
    fun inside => ⟨mem_sUnion_iff.mpr ⟨y, mem_range_of_kpair_mem entry, inside⟩, y, inside, entry⟩⟩

def composeDef : SetTheorySemisentence 3 :=
  “out f g. ∀ p, p ∈ out ↔ ∃ x y z,
    (∃ a ∈ f, !kpair.dfn a x y) ∧ (∃ b ∈ g, !kpair.dfn b y z) ∧ !kpair.dfn p x z”

theorem compose_defines : ℒₛₑₜ-function₂[V] SetTheory.compose via composeDef := by
  refine .mk fun v => ?_
  change composeDef.Evalb v ↔ v 0 = SetTheory.compose (v 1) (v 2)
  rw [mem_ext_iff]
  simp [composeDef, kpair.defined.iff, mem_compose_iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

theorem compose_definable : ℒₛₑₜ-function₂[V] SetTheory.compose := compose_defines.to_definable

end PalomarI0469.SetTheoryClosure
