module
public import I0469.SetForcingLevySuccessor
public import I0469.SetForcingLimitDefinitions
public import I0469.SetForcingSplice
public import Foundation.FirstOrder.SetTheory.Recursion.Blueprint

public section
namespace PalomarI0469.SetForcing.Iteration
open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open SetTheoryClosure SetTheory.Replacement
variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

private def columnDef (field : SetTheorySemisentence 2) : SetTheorySemisentence 2 :=
  “out h. ∃ D, !domain.dfn D h ∧ ∀ e, e ∈ out ↔
     ∃ i ∈ D, ∃ row x, !value.dfn row h i ∧ !field x row ∧ !kpair.dfn e i x”

private theorem column_defines (F : V → V) {field : SetTheorySemisentence 2} (d : ℒₛₑₜ-function₁[V] F via field) :
    ℒₛₑₜ-function₁[V] (ClosedChoice.projectHistory F d.to_definable) via columnDef field := by
  refine .mk fun v => ?_
  rw [mem_ext_iff]
  simp [columnDef,ClosedChoice.projectHistory,domain.defined.iff,value.defined.iff,kpair.defined.iff,d.iff,
    mem_parameterGraph,Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

@[expose] noncomputable def posets (h : V) := ClosedChoice.projectHistory kpair.π₁ kpair.π₁.defined.to_definable h
@[expose] noncomputable def orders (h : V) := ClosedChoice.projectHistory kpair.π₂ kpair.π₂.defined.to_definable h

def posetsDef := columnDef kpair.π₁.dfn
def ordersDef := columnDef kpair.π₂.dfn

theorem posets_defines : ℒₛₑₜ-function₁[V] posets via posetsDef := column_defines _ kpair.π₁.defined
theorem orders_defines : ℒₛₑₜ-function₁[V] orders via ordersDef := column_defines _ kpair.π₂.defined

/-- A flat thread with empty names at every coordinate is the initial condition. -/
@[expose] noncomputable def topThread (height : V) : V := height ×ˢ ({∅} : V)

@[expose] noncomputable def stageAt (steps ords cuts i γ δ : V) : V :=
  let P := limitPoset steps cuts i
  let o := limitOrder steps ords cuts i
  let A := rankLevyName P o (topThread i) γ δ
  (⟨successorPoset P o A,successorOrder P o A⟩ₖ : V)

private noncomputable def next (cuts widths ranks h : V) : V :=
  stageAt (posets h) (orders h) cuts (domain h) (value widths (domain h)) (value ranks (domain h))

private def iterationBlueprint : Recursion.Blueprint 3 where
  graph :=
    let ps := columnDef kpair.π₁.dfn
    let os := columnDef kpair.π₂.dfn
    “out h cuts widths ranks. ∃ i s r P o z singleton top γ δ A S R,
      !domain.dfn i h ∧ !ps s h ∧ !os r h ∧ !limitPosetDef P s cuts i ∧ !limitOrderDef o s r cuts i ∧
      !isEmpty z ∧ !singleton.dfn singleton z ∧ !prod.dfn top i singleton ∧ !value.dfn γ widths i ∧ !value.dfn δ ranks i ∧
      !rankLevyNameDef A P o top γ δ ∧ !successorPosetDef S P o A ∧ !successorOrderDef R P o A ∧ !kpair.dfn out S R”

private noncomputable def construction : Recursion.Construction V iterationBlueprint where
  map v := next (v 0) (v 1) (v 2)
  map_defined := by
    have p := column_defines (V := V) _ kpair.π₁.defined
    have o := column_defines (V := V) _ kpair.π₂.defined
    have empty : Defined (fun a : Fin 1 → V => a 0 = ∅) isEmpty :=
      .mk fun a => by simpa [isEmpty,SetTheory.IsEmpty] using (isEmpty_iff_eq_empty (x := a 0))
    refine .mk fun v => ?_
    simp [iterationBlueprint,next,stageAt,topThread,posets,orders,p.iff,o.iff,domain.defined.iff,limitPoset_defines.iff,
      limitOrder_defines.iff,empty.iff,singleton.defined.iff,prod.defined.iff,value.defined.iff,
      rankLevyName_defines.iff,successorPoset_defines.iff,successorOrder_defines.iff,kpair.defined.iff,
      Matrix.comp_vecCons',Function.comp_def,Matrix.vec_single_eq_const]

/-- A uniform stage operation has one set-sized history through any
ordinal of the model. The graph convention here uses value and domain. -/
theorem blueprint_history {k : Nat} {p : Recursion.Blueprint k} (c : Recursion.Construction V p)
    (params : Fin k → V) (height : Ordinal V) :
    ∃ h : V, Seq h ∧ domain h = height.val ∧ ∀ i ∈ height.val, value h i = c.map params (h ↾ i) := by
  obtain ⟨h,attempt,len⟩ := attempt_function_exists (c.map params) (c.map_definable params) height
  have dom := attempt.1.domain_eq.trans len
  letI := attempt.1.1
  exact ⟨h,attempt.1,dom,fun i hi => (attempt.2 i (len.symm ▸ hi) _).mp
    (function_value_entry (IsFunction.mem_function h) (dom.symm ▸ hi))⟩

/-- The iteration up to a ground ordinal is one ground set, even for a
model with externally ill-founded ordinals. Each row records the successor
conditions and their order computed from the earlier rows. -/
theorem history_exists (cuts widths ranks : V) (height : Ordinal V) :
    ∃ h : V, Seq h ∧ domain h = height.val ∧ ∀ i ∈ height.val,
      let prev := h ↾ i
      let P := limitPoset (posets prev) cuts i
      let o := limitOrder (posets prev) (orders prev) cuts i
      let A := rankLevyName P o (topThread i) (value widths i) (value ranks i)
      value h i = (⟨successorPoset P o A,successorOrder P o A⟩ₖ : V) := by
  let c := construction (V := V)
  let params := ![cuts,widths,ranks]
  obtain ⟨h,seq,dom,law⟩ := blueprint_history c params height
  refine ⟨h,seq,dom,fun i hi => ?_⟩
  have sub := height.ordinal.toIsTransitive.transitive i hi
  have size : domain (h ↾ i) = i := by rw [domain_restrict_eq,dom,inter_eq_right_of_subset sub]
  have row := law i hi
  change value h i = next cuts widths ranks (h ↾ i) at row
  simpa only [next,stageAt,size] using row

/-- A thread examines only successor rows below its own length. -/
theorem limitPoset_congr {S T cuts height : V} (rows : ∀ i ∈ height, value S i = value T i) :
    limitPoset S cuts height = limitPoset T cuts height := by
  apply mem_ext_iff.mpr
  intro p
  rw [mem_limit,mem_limit]
  exact ⟨fun h => ⟨h.fn,h.length,fun i hi => rows i hi ▸ h.legal i hi,h.support⟩,
    fun h => ⟨h.fn,h.length,fun i hi => (rows i hi).symm ▸ h.legal i hi,h.support⟩⟩

theorem limitOrder_congr {S T R U cuts height : V} (rows : ∀ i ∈ height, value S i = value T i)
    (ords : ∀ i ∈ height, value R i = value U i) :
    limitOrder S R cuts height = limitOrder T U cuts height := by
  apply mem_ext_iff.mpr
  intro e
  rw [mem_limitOrder,mem_limitOrder,limitPoset_congr (cuts := cuts) rows]
  refine exists_congr fun p => and_congr_right fun _ => exists_congr fun q => and_congr_right fun _ =>
    and_congr_right fun _ => forall_congr' fun i => imp_congr_right fun hi => ?_
  rw [ords i hi]

private theorem column_at (F : V → V) (d : ℒₛₑₜ-function₁[V] F) {h D : V} [IsFunction h]
    (length : domain h = D) {i : V} (hi : i ∈ D) : value (ClosedChoice.projectHistory F d h) i = F (value h i) := by
  have fn : h ∈ range h ^ D := length ▸ IsFunction.mem_function h
  exact ClosedChoice.project_at fn (fun z hz => (repl_spec d).mpr ⟨z,hz,rfl⟩) hi

structure History (cuts widths ranks height : V) where
  graph : V
  function : IsFunction graph
  length : domain graph = height
  row : ∀ i ∈ height, value graph i = stageAt (posets graph) (orders graph) cuts i (value widths i) (value ranks i)

/-- One table computes all the levels and their orders, including at
nonstandard indices of the ground model. -/
theorem history (cuts widths ranks : V) (height : Ordinal V) : Nonempty (History cuts widths ranks height.val) := by
  obtain ⟨h,seq,length,prior⟩ := history_exists cuts widths ranks height
  letI := seq.1
  refine ⟨⟨h,seq.1,length,fun i hi => ?_⟩⟩
  let sub := height.ordinal.toIsTransitive.transitive i hi
  have fn : h ∈ range h ^ height.val := length ▸ IsFunction.mem_function h
  have ff := ClosedChoice.restriction_fn fn sub
  letI := IsFunction.of_mem ff
  have col (F : V → V) (d : ℒₛₑₜ-function₁[V] F) (k : V) (hk : k ∈ i) :
      value (ClosedChoice.projectHistory F d (h ↾ i)) k = value (ClosedChoice.projectHistory F d h) k := by
    rw [column_at F d (domain_eq_of_mem_function ff) hk,column_at F d length (sub k hk),ClosedChoice.restricted_value fn sub hk]
  have ps (k : V) (hk : k ∈ i) : value (posets (h ↾ i)) k = value (posets h) k := col _ _ k hk
  have os (k : V) (hk : k ∈ i) : value (orders (h ↾ i)) k = value (orders h) k := col _ _ k hk
  have e := prior i hi
  change value h i = stageAt (posets (h ↾ i)) (orders (h ↾ i)) cuts i (value widths i) (value ranks i) at e
  simpa only [stageAt,limitPoset_congr (cuts := cuts) ps,limitOrder_congr (cuts := cuts) ps os] using e

theorem History.poset_at {cuts widths ranks height : V} (h : History cuts widths ranks height) {i : V} (hi : i ∈ height) :
    value (posets h.graph) i = kpair.π₁ (stageAt (posets h.graph) (orders h.graph) cuts i (value widths i) (value ranks i)) := by
  letI := h.function
  exact (column_at kpair.π₁ _ h.length hi).trans (congrArg kpair.π₁ (h.row i hi))

theorem History.order_at {cuts widths ranks height : V} (h : History cuts widths ranks height) {i : V} (hi : i ∈ height) :
    value (orders h.graph) i = kpair.π₂ (stageAt (posets h.graph) (orders h.graph) cuts i (value widths i) (value ranks i)) := by
  letI := h.function
  exact (column_at kpair.π₂ _ h.length hi).trans (congrArg kpair.π₂ (h.row i hi))

end PalomarI0469.SetForcing.Iteration
