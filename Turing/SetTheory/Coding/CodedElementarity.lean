module
public import Turing.SetTheory.Coding.AssignmentTuples
public import Turing.SetTheory.Coding.SetSatisfaction

@[expose] public section
namespace Turing.SetTheory.Coding.SetAssignments

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.SetTheory.Coding.AssignmentCode Turing.SetTheory.Coding.SetFormulaPrograms

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def PreservesSatisfaction (d target j : V) : Prop :=
  ∀ word, IsFormulaWord word → ∀ i ∈ lh word,
    ∀ args, Tuple d args (nodeArity word i) → ∀ images, ReadsTuple j args images →
      (Satisfies d word i args ↔ Satisfies target word i images)

def CodedElementary (d j : V) : Prop :=
  j ∈ assignments d ∧ PreservesSatisfaction d d j

def preservesSatisfactionDef : SetTheorySemisentence 3 :=
  “D target j. ∀ word, !formulaWordDef word →
    ∀ length, !lh.dfn length word → ∀ index ∈ length,
      ∀ arity, !arityDef arity word index → ∀ args, !tupleDef D args arity →
        ∀ images, !readsTupleDef j args images →
          (!satisfiesDef D word index args ↔ !satisfiesDef target word index images)”

theorem preservesSatisfaction_defines :
    Defined (fun v : Fin 3 → V => PreservesSatisfaction (v 0) (v 1) (v 2)) preservesSatisfactionDef :=
  .mk fun v => by
    simp [preservesSatisfactionDef, PreservesSatisfaction, formulaWord_defines.iff,
      lh.defined.iff, arity_defines.iff, tuple_defines.iff, readsTuple_defines.iff, satisfies_defines.iff]

def codedElementaryDef : SetTheorySemisentence 2 :=
  “D j. !mapDef j D ∧ !preservesSatisfactionDef D D j”

theorem codedElementary_defines :
    Defined (fun v : Fin 2 → V => CodedElementary (v 0) (v 1)) codedElementaryDef :=
  .mk fun v => by
    have map : Defined (fun env : Fin 2 → V => IsMap (fun a b : V => a ∈ b) (env 1) (env 0)) mapDef :=
      .mk fun env => by rw [Matrix.fun_eq_vec_two env]; exact eval_mapDef _ _
    simp [codedElementaryDef, CodedElementary, map.iff, mem_universe, preservesSatisfaction_defines.iff]

end Turing.SetTheory.Coding.SetAssignments
