module
public import I0469.ConstructibleStageEnumeration
public import I0451.Logic.FiniteFormulaEncoding
import Mathlib.Basic.Logic.Basic

public section
namespace PalomarI0469.RelativeHierarchy

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (Domain)
open I0451.Logic.SetFormulaPrograms
open I0451.Logic.ZFModel (domainMem cumulativeLevel cumulativeLevel_mono)
open SetTheoryClosure (functionGraphOver functionGraphOver_apply functionGraphOver_function compose_onto
  subset_retraction tupleUniverse_surjection paired_surjection)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (a b : V) => a ∈ b)

@[expose] def QueryDetermines (S word i args x : V) : Prop :=
  ∀ y ∈ S, Satisfies S word i (args ⁀' y) ↔ y = x

def queryDeterminesDef : SetTheorySemisentence 5 :=
  “S word i args x. ∀ y ∈ S,
    (∃ extended, !seqCons.dfn extended args y ∧ !satisfiesDef S word i extended) ↔ y = x”

theorem queryDetermines_defines :
    Defined (fun v : Fin 5 → V => QueryDetermines (v 0) (v 1) (v 2) (v 3) (v 4)) queryDeterminesDef :=
  .mk fun v => by simp [queryDeterminesDef, QueryDetermines, seqCons.defined.iff, satisfies_defines.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- A point is singled out over a set structure using a tuple of
parameters from the indicated parameter set. -/
@[expose] def UniquelyDefinedFrom (D S x : V) : Prop :=
  ∃ word, IsFormulaWord word ∧ ∃ i ∈ lh word, ∃ args ∈ tupleUniverse D,
    nodeArity word i = SetTheory.succ (lh args) ∧ QueryDetermines S word i args x

def uniquelyDefinedFromDef : SetTheorySemisentence 3 :=
  “D S x. ∃ word len, !formulaWordDef word ∧ !lh.dfn len word ∧ ∃ i ∈ len, ∃ args size arity,
    !tupleUniverseDef D args ∧ !lh.dfn size args ∧ !succ.dfn arity size ∧ !arityDef arity word i ∧
    !queryDeterminesDef S word i args x”

theorem uniquelyDefinedFrom_defines : ℒₛₑₜ-relation₃[V] UniquelyDefinedFrom via uniquelyDefinedFromDef :=
  .mk fun v => by simp [uniquelyDefinedFromDef, UniquelyDefinedFrom, formulaWord_defines.iff,
    lh.defined.iff, tupleUniverse_defines.iff, succ.defined.iff, arity_defines.iff,
    queryDetermines_defines.iff, eq_comm, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- Definable closure in the set structure, using the model's own
formula words and parameter tuples. -/
noncomputable def definableHull (D S : V) : V :=
  sep S (UniquelyDefinedFrom D S) (by
    letI := (uniquelyDefinedFrom_defines (V := V)).to_definable
    exact DefinableRel₃.comp (P := UniquelyDefinedFrom) (DefinableFunction.const D)
      (DefinableFunction.const S) (DefinableFunction.projection 0))

theorem mem_definableHull {D S x : V} : x ∈ definableHull D S ↔ x ∈ S ∧ UniquelyDefinedFrom D S x :=
  mem_sep_iff

def definableHullDef : SetTheorySemisentence 3 := “H D S. ∀ x, x ∈ H ↔ x ∈ S ∧ !uniquelyDefinedFromDef D S x”

theorem definableHull_defines : ℒₛₑₜ-function₂[V] definableHull via definableHullDef :=
  .mk fun v => by simp [definableHullDef, uniquelyDefinedFrom_defines.iff, mem_ext_iff, mem_definableHull,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- A finite first-order formula that uniquely defines a point over a
stage gives a query for the model's internally coded hull. -/
theorem mem_definableHull_of_formula {D S x : V} {n : Nat} (included : D ⊆ S) (inside : x ∈ S)
    (φ : I0451.Identity.Formula (n + 1)) (params : Fin n → Domain E D)
    (defines : ∀ y (hy : y ∈ S), φ.eval (domainMem S) (Fin.cases (⟨y,hy⟩ : Domain E S)
      (fun i => ⟨(params i).val, included _ (params i).property⟩)) ↔ y = x) : x ∈ definableHull D S := by
  have empty : IsFormulaWord (∅ : V) := by simp [IsFormulaWord]
  obtain ⟨word, i, encoded⟩ := encode_finite_formula φ ∅ empty
  obtain ⟨args, matchD⟩ := matching_arguments_exist params
  let vS : Fin n → Domain E S := fun j => ⟨(params j).val, included _ (params j).property⟩
  have matchS : MatchesArguments args vS :=
    ⟨⟨matchD.tuple.1, matchD.tuple.2.1, subset_trans matchD.tuple.2.2 included⟩, matchD.reads⟩
  have paramArgs : args ∈ tupleUniverse D :=
    (mem_tupleUniverse _ _).mpr ⟨matchD.tuple.1, matchD.tuple.2.1.symm ▸ ofNat_mem_ω n, matchD.tuple.2.2⟩
  have arity : nodeArity word i = SetTheory.succ (lh args) :=
    encoded.arity.trans ((num_succ_def n).trans (congrArg SetTheory.succ matchD.tuple.2.1.symm))
  refine mem_definableHull.mpr ⟨inside, word, encoded.formed, i, encoded.indexMem, args, paramArgs, arity, ?_⟩
  intro y hy
  have determines := encoded.evaluates (matchS.append (⟨y, hy⟩ : Domain E S))
  exact determines.trans (defines y hy)

theorem subset_definableHull {D S : V} (included : D ⊆ S) : D ⊆ definableHull D S := by
  intro x hx
  have inside : x ∈ S := included x hx
  refine mem_definableHull_of_formula included inside (.eq 0 1 : I0451.Identity.Formula (1 + 1))
    (fun _ => ⟨x,hx⟩) fun y hy => ?_
  have equality : (⟨y, hy⟩ : Domain E S) = ⟨x, inside⟩ ↔ y = x := Subtype.ext_iff
  have second : (1 : Fin (1 + 1)) = (0 : Fin 1).succ := rfl
  simpa only [I0451.Identity.Formula.eval, second, Fin.cases_zero, Fin.cases_succ] using equality

private noncomputable def hullQuery (S fallback p : V) : V := by
  classical
  let result := descriptorValue S p
  exact if result = ({⋃ˢ result} : V) then ⋃ˢ result else fallback

private theorem hullQuery_definable (S fallback : V) : ℒₛₑₜ-function₁[V] (hullQuery S fallback) := by
  classical
  let result (p : V) := descriptorValue S p
  let reads (y p : V) :=
    (result p = ({⋃ˢ result p} : V) ∧ y = ⋃ˢ result p) ∨
    (result p ≠ ({⋃ˢ result p} : V) ∧ y = fallback)
  have defined : ℒₛₑₜ-relation[V] reads := by
    letI := descriptorValue_definable (V := V)
    unfold reads result
    definability
  exact defined.of_iff fun _ => eq_ite_iff

/-- Enumerate the canonical hull by normalized formula words, node
indices and parameter tuples. The fallback handles unused queries. -/
theorem definableHull_enumeration (γ : Ordinal V) (closed : RankStatement.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {D S fallback : V}
    (included : D ⊆ S) (fallbackIn : fallback ∈ D) :
    let queries := cumulativeLevel (γ.succ : V) ×ˢ ((ω : V) ×ˢ tupleUniverse D)
    ∃ g ∈ definableHull D S ^ queries, range g = definableHull D S := by
  classical
  let C := cumulativeLevel (γ.succ : V)
  let queries := C ×ˢ ((ω : V) ×ˢ tupleUniverse D)
  let out := hullQuery S fallback
  let defined := hullQuery_definable S fallback
  let g := functionGraphOver queries out defined
  have bounded (p : V) (hp : p ∈ queries) : out p ∈ definableHull D S := by
    obtain ⟨w, _, q, hq, rfl⟩ := mem_prod_iff.mp hp
    obtain ⟨i, _, args, argsD, rfl⟩ := mem_prod_iff.mp hq
    let p : V := ⟨w, i, args⟩ₖ
    let R := descriptorValue S p
    let x := ⋃ˢ R
    change out p ∈ definableHull D S
    by_cases single : R = ({x} : V)
    · have read : x ∈ R := Eq.mpr (congrArg (fun A : V => x ∈ A) single) (mem_singleton_iff.mpr rfl)
      obtain ⟨wf, hi, argsS, arity, inS, sat⟩ := mem_descriptorValue.mp read
      have uniquely : UniquelyDefinedFrom D S x := ⟨w, wf, i, hi, args, argsD, arity, fun y hy =>
        ⟨fun holds => mem_singleton_iff.mp (Eq.mp (congrArg (fun A : V => y ∈ A) single)
          (mem_descriptorValue.mpr ⟨wf, hi, argsS, arity, hy, holds⟩)), fun eq => eq.symm ▸ sat⟩⟩
      have computes : out p = x := ite_eq_left single
      exact computes.symm ▸ mem_definableHull.mpr ⟨inS, uniquely⟩
    · have computes : out p = fallback := ite_eq_right single
      exact computes.symm ▸ subset_definableHull included fallback fallbackIn
  have function := functionGraphOver_function queries (definableHull D S) out defined bounded
  refine ⟨g, function, mem_ext_iff.mpr fun x => ?_⟩
  constructor
  · intro hx
    obtain ⟨p, entry⟩ := mem_range_iff.mp hx
    exact (mem_of_mem_functions function entry).2
  · intro hx
    obtain ⟨xIn, word, formed, i, hi, args, argsD, arity, determines⟩ := mem_definableHull.mp hx
    obtain ⟨w, hw, wf, length, sameArity, _, eval⟩ := formula_word_in_carrier γ closed naturals formed
    have iNat : i ∈ (ω : V) := (show IsOrdinal (ω : V) from inferInstance).toIsTransitive.transitive _ formed.2.1 _ hi
    have iWord : i ∈ lh w := length.symm ▸ hi
    have argsS : args ∈ tupleUniverse S := by
      obtain ⟨seq, len, sub⟩ := (mem_tupleUniverse _ _).mp argsD
      exact (mem_tupleUniverse _ _).mpr ⟨seq, len, subset_trans sub included⟩
    let p : V := ⟨w, i, args⟩ₖ
    have pIn : p ∈ queries := mem_prod_iff.mpr ⟨w, hw, _, mem_prod_iff.mpr ⟨i, iNat, args, argsD, rfl⟩, rfl⟩
    have selected : descriptorValue S p = ({x} : V) := by
      apply mem_ext_iff.mpr
      intro y
      rw [mem_descriptorValue, mem_singleton_iff]
      refine ⟨fun h => (determines y h.2.2.2.2.1).mp ((eval S i _).mp h.2.2.2.2.2), ?_⟩
      intro same
      subst y
      exact ⟨wf, iWord, argsS, (sameArity i hi).trans arity, xIn, (eval S i _).mpr ((determines x xIn).mpr rfl)⟩
    have reads : x = out p := by
      change x = hullQuery S fallback p
      simp [hullQuery, selected]
    exact mem_range_of_kpair_mem ((functionGraphOver_apply queries out defined p x).mpr ⟨pIn, reads⟩)

/-- The canonical hull is carrier-enumerable when its parameters are. -/
theorem definableHull_carrier_cover (γ : Ordinal V) (closed : RankStatement.SuccClosed γ)
    (naturals : (ω : V) ⊆ cumulativeLevel (γ : V)) {C D S fallback d pairs tuples : V}
    (carrier : C = cumulativeLevel (γ.succ : V)) (included : D ⊆ S) (start : fallback ∈ D)
    (params : d ∈ D ^ C) (paramOnto : range d = D)
    (pairFn : pairs ∈ (C ×ˢ C) ^ C) (pairOnto : range pairs = C ×ˢ C)
    (tupleFn : tuples ∈ tupleUniverse C ^ C) (tupleOnto : range tuples = tupleUniverse C) :
    ∃ g ∈ definableHull D S ^ C, range g = definableHull D S := by
  have numbers : (ω : V) ⊆ C := carrier.symm ▸
    subset_trans naturals (cumulativeLevel_mono (le_of_lt γ.lt_succ))
  obtain ⟨id, idFn, idOnto⟩ := subset_retraction (subset_refl C) (show IsNonempty C from ⟨0, numbers _ zero_mem_ω⟩)
  obtain ⟨index, indexFn, indexOnto⟩ := subset_retraction numbers (show IsNonempty (ω : V) from inferInstance)
  obtain ⟨arguments, argsFn, argsOnto⟩ := tupleUniverse_surjection params paramOnto
  obtain ⟨tail, tailFn, tailOnto⟩ := paired_surjection pairFn pairOnto indexFn indexOnto
    (compose_function tupleFn argsFn) (compose_onto argsFn tupleOnto argsOnto)
  obtain ⟨queries, queryFn, queryOnto⟩ := paired_surjection pairFn pairOnto idFn idOnto tailFn tailOnto
  obtain ⟨out, outFn, outOnto⟩ := definableHull_enumeration γ closed naturals included start
  rw [← carrier] at outFn
  exact ⟨compose queries out, compose_function queryFn outFn, compose_onto outFn queryOnto outOnto⟩

end PalomarI0469.RelativeHierarchy
