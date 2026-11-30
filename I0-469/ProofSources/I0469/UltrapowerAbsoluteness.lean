module
public import I0469.UltrapowerCollapse
public import I0469.RelativeClassStages
public import I0469.ConstructibleSatisfactionAbsoluteness

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Logic (ultrapowerEqDef ultrapowerMemDef)
open I0451.Logic.SetAssignments (at_iff_mem_kpair at_defines)
open I0451.Logic.ZFModel (RelativeConstructible relativeConstructible_defines)
open I0Theory (constructibleFunctionDef functionGraph_defines)
open RelativeHierarchy (class_at_iff class_function_iff class_range_val definableSubsets_val)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]
variable {P : V → Prop} [TransitiveClass P] [Nonempty (Subtype P)] [(Subtype P)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => Subtype P
local notation "E" => (fun x y => x ∈ y)

private def memberPoint (a : Point) (x : V) (hx : x ∈ a.val) : Point :=
  ⟨x, TransitiveClass.mem a.property hx⟩

private theorem class_entry_value (g : Point) {t y : V} (h : At E g.val t y) : P y := by
  have inRange := mem_range_of_kpair_mem ((at_iff_mem_kpair g.val t y).mp h)
  have inside : y ∈ (range g).val := (class_range_val g).symm ▸ inRange
  exact TransitiveClass.mem (range g).property inside

private theorem codeEqual_read {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (U f g : M) :
    CodeEqual U f g ↔ ∃ A ∈ U, ∀ t ∈ A, ∃ y, At E f t y ∧ At E g t y := by
  simp [CodeEqual, ultrapowerEqDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

private theorem codeMember_read {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (U f g : M) :
    CodeMember U f g ↔ ∃ A ∈ U, ∀ t ∈ A, ∃ x y, At E f t x ∧ At E g t y ∧ x ∈ y := by
  simp [CodeMember, ultrapowerMemDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

/-- The equality of represented values is absolute. A witness value is
a member of one of the supplied function ranges. -/
theorem class_codeEqual_iff (U f g : Point) :
    CodeEqual U f g ↔ CodeEqual U.val f.val g.val := by
  rw [codeEqual_read, codeEqual_read]
  constructor
  · rintro ⟨A, hA, equal⟩
    refine ⟨A.val, hA, fun t ht => ?_⟩
    let p := memberPoint A t ht
    obtain ⟨y, left, right⟩ := equal p ht
    exact ⟨y.val, (class_at_iff f p y).mp left, (class_at_iff g p y).mp right⟩
  · rintro ⟨A, hA, equal⟩
    refine ⟨memberPoint U A hA, hA, fun t ht => ?_⟩
    obtain ⟨y, left, right⟩ := equal t.val ht
    let q : Point := ⟨y, class_entry_value f left⟩
    exact ⟨q, (class_at_iff f t q).mpr left, (class_at_iff g t q).mpr right⟩

/-- The membership relation on represented values is also absolute
between transitive models containing the measure and both graphs. -/
theorem class_codeMember_iff (U f g : Point) :
    CodeMember U f g ↔ CodeMember U.val f.val g.val := by
  rw [codeMember_read, codeMember_read]
  constructor
  · rintro ⟨A, hA, member⟩
    refine ⟨A.val, hA, fun t ht => ?_⟩
    let p := memberPoint A t ht
    obtain ⟨x, y, left, right, hit⟩ := member p ht
    exact ⟨x.val, y.val, (class_at_iff f p x).mp left, (class_at_iff g p y).mp right, hit⟩
  · rintro ⟨A, hA, member⟩
    refine ⟨memberPoint U A hA, hA, fun t ht => ?_⟩
    obtain ⟨x, y, left, right, hit⟩ := member t.val ht
    let p : Point := ⟨x, class_entry_value f left⟩
    let q : Point := ⟨y, class_entry_value g right⟩
    exact ⟨p, q, (class_at_iff f t p).mpr left, (class_at_iff g t q).mpr right, hit⟩

private theorem admissible_read {M : Type} [SetStructure M] [Nonempty M] [M↓[ℒₛₑₜ] ⊧* 𝗭𝗙] (X f : M) :
    Admissible X f ↔ RelativeConstructible X f ∧ f ∈ range f ^ X ∧
      ∀ y ∈ range f, RelativeConstructible X y := by
  simp [Admissible, constructibleFunctionDef, relativeConstructible_defines.iff, functionGraph_defines.iff,
    range.defined.iff, Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const, and_assoc]

variable [TransitiveClass.ContainsOmega P]

/-- The admissible functions are the same when the constructible base
and all ordinals are present. -/
theorem class_admissible_iff (X f : Point) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P (a : V)) : Admissible X f ↔ Admissible X.val f.val := by
  rw [admissible_read, admissible_read]
  have constructed := TransitiveClass.constructible_iff X transitive ordinals (definableSubsets_val (P := P))
  refine and_congr (constructed f) (and_congr ?_ ?_)
  · exact (class_function_iff f X (range f)).trans (by rw [class_range_val])
  · constructor
    · intro all y hy
      have hy' : y ∈ (range f).val := (class_range_val f).symm ▸ hy
      let p := memberPoint (range f) y hy'
      exact (constructed p).mp (all p hy')
    · intro all y hy
      have hy' : y.val ∈ range f.val := class_range_val f ▸ (show y.val ∈ (range f).val from hy)
      exact (constructed y).mpr (all _ hy')

private theorem admissible_in_class (X : Point) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P (a : V)) {f : V} (present : Admissible X.val f) : P f :=
  TransitiveClass.class_contains_constructible X transitive ordinals (definableSubsets_val (P := P))
    ((admissible_read X.val f).mp present).1

/-- A set-sized collapse certificate is absolute whenever its codes,
range and graph belong to the class. Closure under predecessors is
absolute because the class contains every admissible function. -/
theorem class_localCollapse_iff (X U r v g : Point) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P (a : V)) :
    LocalCollapse X U r v g ↔ LocalCollapse X.val U.val r.val v.val g.val := by
  have classFn := class_function_iff g r v
  have rangeValue := class_range_val g
  constructor
  · intro c
    refine ⟨(TransitiveClass.transitive_iff v).mp c.transitive, classFn.mp c.function,
      rangeValue.symm.trans (congrArg Subtype.val c.onto), ?_, ?_, ?_⟩
    · intro a ha
      exact (class_admissible_iff X (memberPoint r a ha) transitive ordinals).mp (c.admissible _ ha)
    · intro a ha b hb y z left right
      let a' := memberPoint r a ha
      let b' := memberPoint r b hb
      let y' : Point := ⟨y, class_entry_value g left⟩
      let z' : Point := ⟨z, class_entry_value g right⟩
      have result := c.respects a' ha b' hb y' z'
        ((class_at_iff g a' y').mpr left) ((class_at_iff g b' z').mpr right)
      exact ⟨Subtype.ext_iff.symm.trans (result.1.trans (class_codeEqual_iff U a' b')),
        result.2.trans (class_codeMember_iff U a' b')⟩
    · intro b hb a ha hits
      let b' := memberPoint r b hb
      let a' : Point := ⟨a, admissible_in_class X transitive ordinals ha⟩
      obtain ⟨t, ht, eq⟩ := c.closed b' hb a' ((class_admissible_iff X a' transitive ordinals).mpr ha)
        ((class_codeMember_iff U a' b').mpr hits)
      exact ⟨t.val, ht, (class_codeEqual_iff U a' t).mp eq⟩
  · intro c
    refine ⟨(TransitiveClass.transitive_iff v).mpr c.transitive, classFn.mpr c.function,
      Subtype.ext (rangeValue.trans c.onto), ?_, ?_, ?_⟩
    · intro a ha
      exact (class_admissible_iff X a transitive ordinals).mpr (c.admissible a.val ha)
    · intro a ha b hb y z left right
      have result := c.respects a.val ha b.val hb y.val z.val
        ((class_at_iff g a y).mp left) ((class_at_iff g b z).mp right)
      exact ⟨Subtype.ext_iff.trans (result.1.trans (class_codeEqual_iff U a b).symm),
        result.2.trans (class_codeMember_iff U a b).symm⟩
    · intro b hb a ha hits
      obtain ⟨t, ht, eq⟩ := c.closed b.val hb a.val ((class_admissible_iff X a transitive ordinals).mp ha)
        ((class_codeMember_iff U a b).mp hits)
      let p := memberPoint r t ht
      exact ⟨p, ht, (class_codeEqual_iff U a p).mpr eq⟩

theorem class_value_sound (X U f y : Point) (transitive : IsTransitive X.val)
    (ordinals : ∀ a : Ordinal V, P (a : V)) (h : ValueAt X U f y) :
    ValueAt X.val U.val f.val y.val := by
  obtain ⟨r, v, g, there, assigned, collapse⟩ := (ultrapower_value_eval X U f y).mp h
  exact (ultrapower_value_eval X.val U.val f.val y.val).mpr
    ⟨r.val, v.val, g.val, there, (class_at_iff g f y).mp assigned,
      (class_localCollapse_iff X U r v g transitive ordinals).mp collapse⟩

end PalomarI0469.I0Witness
