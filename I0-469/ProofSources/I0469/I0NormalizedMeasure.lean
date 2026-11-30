module
public import I0469.I0ConstructibleRestriction
public import I0451.Logic.RankCollection

public section
namespace PalomarI0469.I0Witness

open FFL FFL.FirstOrder FFL.FirstOrder.Language FFL.FirstOrder.SetTheory
open I0451.AssignmentCode (At)
open I0451.Logic.SetAssignments (At_definable atDef at_defines at_iff_mem_kpair)
open I0451.Logic.ZFModel (RelativeConstructible relativeConstructible_defines boundedCollection_of_zf)
open RelativeHierarchy

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "E" => (fun (x y : V) => x ∈ y)

attribute [local irreducible] MapAt

/-- The value selected by an image graph at the proper seed. -/
@[expose] def SeedValue (X U seed f y : V) : Prop :=
  ∃ F, MapAt X U f F ∧ At E F seed y

theorem seedValue_definable (X U seed : V) : ℒₛₑₜ-relation[V] (SeedValue X U seed) := by
  have mapped := map_at_definable X U
  have reads := At_definable (V := V)
  unfold SeedValue
  definability

private def GraphEvent (R : V → V → Prop) (A C f g : V) : Prop :=
  ∀ t, t ∈ A ↔ t ∈ C ∧ ∃ a b, At E f t a ∧ At E g t b ∧ R a b

private def graphEventDef (φ : SetTheorySemisentence 2) : SetTheorySemisentence 4 :=
  “A C f g. ∀ t, t ∈ A ↔ t ∈ C ∧ ∃ a b, !atDef f t a ∧ !atDef g t b ∧ !φ a b”

private theorem graphEvent_defines {R : V → V → Prop} {φ : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-relation[V] R via φ) : ℒₛₑₜ-relation₄[V] (GraphEvent R) via graphEventDef φ :=
  .mk fun v => by simp [graphEventDef, GraphEvent, at_defines.iff, defined.iff,
    Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const]

section Constructible

variable {height κ W X U graph : V} [(ConstructiblePoint X)↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

local notation "Point" => ConstructiblePoint X
local notation "C" => carrierPoint X
local notation "Rel" => (fun (a b : Point) => a ∈ b)

theorem image_graph_function {j : Point → Point} (elementary : I0451.Identity.Elementary Rel j)
    (fixed : j C = C) (f : Representative X) :
    j f.graph ∈ j (range f.graph) ^ C := by
  have mapped := (SetTheoryMap.relation elementary I0Theory.functionGraph_defines
    ![f.graph, range f.graph, C]).mp f.class_function
  change j f.graph ∈ j (range f.graph) ^ j C at mapped
  rwa [fixed] at mapped

theorem Witness.seedValue_iff (w : Witness height κ W X U graph) (f : Representative X) (y : Point) :
    SeedValue X U graph f.graph.val y.val ↔ At Rel (w.classMap f.graph) ⟨graph, w.proper⟩ y := by
  let s : Point := ⟨graph, w.proper⟩
  have read := class_at_iff (w.classMap f.graph) s y
  constructor
  · rintro ⟨F, mapped, reads⟩
    apply read.mpr
    rw [w.classMap_value f.graph F mapped]
    exact reads
  · exact fun reads => ⟨_, w.classMap_at f.graph, read.mp reads⟩

theorem image_event {j : Point → Point} (elementary : I0451.Identity.Elementary Rel j)
    (fixed : j C = C)
    {R : Point → Point → Prop} {φ : SetTheorySemisentence 2}
    (defined : ℒₛₑₜ-relation R via φ) (f g : Representative X) (s a b : Point) (hs : s ∈ C)
    (atA : At Rel (j f.graph) s a) (atB : At Rel (j g.graph) s b) :
    s ∈ j (binaryEvent f g R defined.to_definable) ↔ R a b := by
  let A := binaryEvent f g R defined.to_definable
  have value (f : Representative X) (t a : Point) (within : t ∈ C) :
      At Rel f.graph t a ↔ a = f.value t :=
    (class_at_iff f.graph t a).trans (f.value_at t a within).symm
  have describes : GraphEvent R A C f.graph g.graph := by
    intro t
    change t.val ∈ A.val ↔ t ∈ C ∧ ∃ a b, At Rel f.graph t a ∧ At Rel g.graph t b ∧ R a b
    rw [mem_binaryEvent]
    constructor
    · rintro ⟨ht, h⟩
      exact ⟨ht, f.value t, g.value t, (value f t _ ht).mpr rfl, (value g t _ ht).mpr rfl, h⟩
    · rintro ⟨ht, p, q, hp, hq, h⟩
      exact ⟨ht, (value f t p ht).mp hp ▸ (value g t q ht).mp hq ▸ h⟩
  have moved := (SetTheoryMap.relation elementary (graphEvent_defines defined)
    ![A, C, f.graph, g.graph]).mp describes
  change GraphEvent R (j A) (j C) (j f.graph) (j g.graph) at moved
  rw [fixed] at moved
  have unique (r : Representative X) {p q : Point}
      (atP : At Rel (j r.graph) s p) (atQ : At Rel (j r.graph) s q) : p = q := by
    letI := IsFunction.of_mem (image_graph_function elementary fixed r)
    exact IsFunction.unique ((at_iff_mem_kpair _ _ _).mp atP) ((at_iff_mem_kpair _ _ _).mp atQ)
  exact (moved s).trans ⟨fun ⟨_, p, q, hp, hq, hr⟩ => unique f hp atA ▸ unique g hq atB ▸ hr,
    fun h => ⟨hs, a, b, atA, atB, h⟩⟩

private theorem Witness.evaluates_at_seed (w : Witness height κ W X U graph)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal) (f : V) (allowed : Admissible X f) :
    ∃! y, RelativeConstructible X y ∧ SeedValue X U graph f y := by
  obtain ⟨rep, rfl⟩ := (representative_eval X f).mp allowed
  let s : Point := ⟨graph, w.proper⟩
  obtain ⟨a, entry, unique⟩ := exists_unique_of_mem_function (image_graph_function w.classMap_elementary w.classMap_carrier rep) s (w.seed_mem_carrier closed)
  refine ⟨a.val, ⟨a.property, (w.seedValue_iff rep a).mpr ((at_iff_mem_kpair _ _ _).mpr entry)⟩, ?_⟩
  rintro y ⟨known, reads⟩
  let b : Point := ⟨y, known⟩
  exact congrArg Subtype.val (unique b ((at_iff_mem_kpair _ _ _).mp ((w.seedValue_iff rep b).mp reads)))

set_option maxHeartbeats 400000 in
/-- The lower-graph measure is isomorphic to the given constructible
model by evaluating the image graphs at the proper seed. -/
private theorem Witness.proper_measure_values (w : Witness height κ W X U graph)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ μ, UltrafilterOn X μ ∧
      (∀ A, A ∈ μ ↔ A ⊆ X ∧ RelativeConstructible X A ∧ ∃ B, MapAt X U A B ∧ graph ∈ B) ∧
      (∀ f, Admissible X f → ∃! y, RelativeConstructible X y ∧ SeedValue X U graph f y) ∧
      (∀ y, RelativeConstructible X y → ∃ f, Admissible X f ∧ SeedValue X U graph f y) ∧
      ∀ f g, Admissible X f → Admissible X g → ∀ a b,
        RelativeConstructible X a → RelativeConstructible X b →
        SeedValue X U graph f a → SeedValue X U graph g b →
          (a = b ↔ CodeEqual μ f g) ∧ (a ∈ b ↔ CodeMember μ f g) := by
  obtain ⟨μ, filter, measured⟩ := w.canonical_measure_from_seed closed
  let s : Point := ⟨graph, w.proper⟩
  have hs : s ∈ C := w.seed_mem_carrier closed
  have eventReads (A : Point) (sub : A.val ⊆ X) : A.val ∈ μ ↔ s ∈ w.classMap A := by
    constructor
    · intro inside
      obtain ⟨_, _, B, mapped, hit⟩ := (measured A.val).mp inside
      change s.val ∈ (w.classMap A).val
      rw [w.classMap_value A B mapped]
      exact hit
    · exact fun inside => (measured A.val).mpr ⟨sub, A.property, _, w.classMap_at A, inside⟩
  refine ⟨μ, filter, measured, w.evaluates_at_seed closed, ?_, ?_⟩
  · intro y known
    let p : Point := ⟨y, known⟩
    obtain ⟨f, edge⟩ := w.proper_seed_generates closed p
    exact ⟨f.graph.val, (representative_eval X _).mpr ⟨f, rfl⟩, (w.seedValue_iff f p).mpr edge⟩
  · intro f g hf hg a b ha hb atA atB
    obtain ⟨r, rfl⟩ := (representative_eval X f).mp hf
    obtain ⟨t, rfl⟩ := (representative_eval X g).mp hg
    let p : Point := ⟨a, ha⟩
    let q : Point := ⟨b, hb⟩
    have pAt := (w.seedValue_iff r p).mp atA
    have qAt := (w.seedValue_iff t q).mp atB
    have eqDef : ℒₛₑₜ-relation (Eq : Point → Point → Prop) via “x y. x = y” := .mk fun v => by simp
    have membershipDef : ℒₛₑₜ-relation Rel via “x y. x ∈ y” := .mk fun v => by simp
    have reads {R : Point → Point → Prop} {φ : SetTheorySemisentence 2}
        (defined : ℒₛₑₜ-relation R via φ) :
        (binaryEvent r t R defined.to_definable).val ∈ μ ↔ R p q :=
      (eventReads _ (binaryEvent_subset r t R defined.to_definable)).trans
        (image_event w.classMap_elementary w.classMap_carrier defined r t s p q hs pAt qAt)
    have equality : p = q ↔ a = b := Subtype.ext_iff
    exact ⟨equality.symm.trans
        ((ultrapower_equality_event μ filter r t).trans (reads eqDef)).symm,
      ((ultrapower_membership_event μ filter r t).trans (reads membershipDef)).symm⟩

set_option maxHeartbeats 400000 in
/-- Restrict the evaluation to a transitive closure of one value.
Collection finds a set of representatives for that closure. -/
private theorem local_collapse_of_seed_values {μ : V}
    (evaluate : V → V → Prop) (evaluationDef : ℒₛₑₜ-relation[V] evaluate)
    (total : ∀ f, Admissible X f → ∃! y, RelativeConstructible X y ∧ evaluate f y)
    (onto : ∀ y, RelativeConstructible X y → ∃ f, Admissible X f ∧ evaluate f y)
    (compare : ∀ f g, Admissible X f → Admissible X g → ∀ a b,
      RelativeConstructible X a → RelativeConstructible X b →
      evaluate f a → evaluate g b →
        (a = b ↔ CodeEqual μ f g) ∧ (a ∈ b ↔ CodeMember μ f g))
    {f y : V} (admissible : Admissible X f) (known : RelativeConstructible X y)
    (value : evaluate f y) : ValueAt X μ f y := by
  let p : Point := ⟨y, known⟩
  let T := TransitiveClosure.transClosure ({p} : Point)
  let R (b a : V) := Admissible X a ∧ evaluate a b
  have defined : ℒₛₑₜ-relation[V] R := by
    have eligible := admissible_definable X
    letI := evaluationDef
    unfold R
    definability
  have yIn : y ∈ T.val :=
    show p ∈ T from TransitiveClosure.self_subset_transClosure p (by simp)
  have transitive : IsTransitive T.val := (TransitiveClass.transitive_iff T).mp
    TransitiveClosure.isTransitive_transClosure
  obtain ⟨pool, collect⟩ := boundedCollection_of_zf R defined T.val
  have bounded : (ℒₛₑₜ).Definable (fun e : Fin 2 → V => e 0 ∈ T.val) :=
    DefinableRel.comp (P := Membership.mem) (DefinableFunction.const T.val) (DefinableFunction.projection 0)
  let codes := sep (insert f pool) (fun a => ∃ b ∈ T.val, R b a) (Definable.exs (bounded.and defined))
  have inCodes (a : V) : a ∈ codes ↔ a ∈ insert f pool ∧ ∃ b ∈ T.val, R b a := mem_sep_iff
  have covers (b : V) (hb : b ∈ T.val) : ∃ a ∈ codes, R b a := by
    obtain ⟨a, inPool, reads⟩ := collect b hb (onto b (class_mem T.property hb))
    exact ⟨a, (inCodes a).mpr ⟨mem_insert.mpr (.inr inPool), b, hb, reads⟩, reads⟩
  have fIn : f ∈ codes := (inCodes f).mpr ⟨mem_insert.mpr (.inl rfl), y, yIn, admissible, value⟩
  let located (a b : V) := b ∈ T.val ∧ R b a
  have locDef : ℒₛₑₜ-relation[V] located := (bounded.and defined).retraction ![1, 0]
  have localValue : ∀ a ∈ codes, ∃! b, located a b := by
    intro a ha
    obtain ⟨_, b, hb, eligible, reads⟩ := (inCodes a).mp ha
    refine ⟨b, ⟨hb, eligible, reads⟩, fun d hd =>
      (total a eligible).unique ⟨class_mem T.property hd.1, hd.2.2⟩ ⟨class_mem T.property hb, reads⟩⟩
  obtain ⟨g, fn, reads⟩ := SetTheoryClosure.relation_graph_exists codes T.val located locDef localValue
    (fun _ _ _ h => h.1)
  have edge (a b : V) (ha : a ∈ codes) : At E g a b ↔ located a b :=
    (at_iff_mem_kpair g a b).trans (reads a ha b)
  refine (ultrapower_value_eval X μ f y).mpr
    ⟨codes, T.val, g, fIn, (edge f y fIn).mpr ⟨yIn, admissible, value⟩, transitive, fn, ?_, ?_, ?_, ?_⟩
  · apply mem_ext_iff.mpr
    intro b
    constructor
    · intro h
      obtain ⟨a, atB⟩ := mem_range_iff.mp h
      exact (mem_of_mem_functions fn atB).2
    · intro hb
      obtain ⟨a, ha, atB⟩ := covers b hb
      exact mem_range_of_kpair_mem ((reads a ha b).mpr ⟨hb, atB⟩)
  · intro a ha
    obtain ⟨_, _, _, eligible, _⟩ := (inCodes a).mp ha
    exact eligible
  · intro a ha b hb x z atX atZ
    obtain ⟨xIn, aOK, xValue⟩ := (edge a x ha).mp atX
    obtain ⟨zIn, bOK, zValue⟩ := (edge b z hb).mp atZ
    exact compare a b aOK bOK x z (class_mem T.property xIn) (class_mem T.property zIn) xValue zValue
  · intro b hb a eligible member
    obtain ⟨z, zLocated, _⟩ := localValue b hb
    obtain ⟨x, xKnown, xValue⟩ := (total a eligible).exists
    have zKnown := class_mem T.property zLocated.1
    have inside := (compare a b eligible zLocated.2.1 x z xKnown zKnown xValue zLocated.2.2).2.mpr member
    have xIn := transitive.transitive z zLocated.1 x inside
    obtain ⟨r, hr, rEligible, rValue⟩ := covers x xIn
    exact ⟨r, hr, (compare a r eligible rEligible x x xKnown xKnown xValue rValue).1.mp rfl⟩

/-- A definable seed evaluation whose equality and membership are the
measure comparisons realizes the exact local-collapse predicate. -/
theorem realizes_of_seed_evaluation {μ : V} (filter : UltrafilterOn X μ)
    (evaluate : V → V → Prop) (defined : ℒₛₑₜ-relation[V] evaluate)
    (total : ∀ f, Admissible X f → ∃! y, RelativeConstructible X y ∧ evaluate f y)
    (onto : ∀ y, RelativeConstructible X y → ∃ f, Admissible X f ∧ evaluate f y)
    (compare : ∀ f g, Admissible X f → Admissible X g → ∀ a b,
      RelativeConstructible X a → RelativeConstructible X b → evaluate f a → evaluate g b →
        (a = b ↔ CodeEqual μ f g) ∧ (a ∈ b ↔ CodeMember μ f g)) :
    I0Theory.realizesUltrapowerDef.Evalb ![X, μ] ∧
    ∀ f, Admissible X f → ∀ y, ValueAt X μ f y ↔ RelativeConstructible X y ∧ evaluate f y := by
  have evaluates (f : V) (hf : Admissible X f) (y : V) :
      ValueAt X μ f y ↔ RelativeConstructible X y ∧ evaluate f y := by
    constructor
    · intro read
      obtain ⟨z, known, value⟩ := (total f hf).exists
      have atZ := local_collapse_of_seed_values (μ := μ) evaluate defined total onto compare hf known value
      exact ultrapower_value_unique filter atZ read ▸ And.intro known value
    · exact fun ⟨known, value⟩ => local_collapse_of_seed_values evaluate defined total onto compare hf known value
  refine ⟨(realizes_ultrapower_eval X μ).mpr ?_, evaluates⟩
  refine ⟨fun f hf => ?_, fun y hy => ?_, fun f g hf hg a b atA atB => ?_⟩
  · obtain ⟨y, ⟨known, value⟩, unique⟩ := total f hf
    exact ⟨y, ⟨known, (evaluates f hf y).mpr ⟨known, value⟩⟩,
      fun z hz => unique z ((evaluates f hf z).mp hz.2)⟩
  · obtain ⟨f, hf, atY⟩ := onto y hy
    exact ⟨f, hf, (evaluates f hf y).mpr ⟨hy, atY⟩⟩
  · obtain ⟨ha, readA⟩ := (evaluates f hf a).mp atA
    obtain ⟨hb, readB⟩ := (evaluates g hg b).mp atB
    exact ⟨ha, hb, compare f g hf hg a b ha hb readA readB⟩

private theorem Witness.normalized_ultrapower (w : Witness height κ W X U graph)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ μ, UltrafilterOn X μ ∧
      (∀ A, A ∈ μ ↔ A ⊆ X ∧ RelativeConstructible X A ∧ ∃ B, MapAt X U A B ∧ graph ∈ B) ∧
      I0Theory.realizesUltrapowerDef.Evalb ![X, μ] ∧
      ∀ f, Admissible X f → ∀ y, ValueAt X μ f y ↔ RelativeConstructible X y ∧ SeedValue X U graph f y := by
  obtain ⟨μ, filter, measured, total, onto, compare⟩ := w.proper_measure_values closed
  obtain ⟨realizes, evaluates⟩ := realizes_of_seed_evaluation filter (SeedValue X U graph)
    (seedValue_definable X U graph) total onto compare
  exact ⟨μ, filter, measured, realizes, evaluates⟩

private def constantGraphDef : SetTheorySemisentence 3 :=
  “f A x. ∀ t ∈ A, !atDef f t x”

private theorem constantGraph_defines : Defined (fun v : Fin 3 → Point => ∀ t ∈ v 1, At Rel (v 0) t (v 2))
    constantGraphDef :=
  .mk fun v => by simp [constantGraphDef, at_defines.iff, Matrix.comp_vecCons', Function.comp_def,
    Matrix.vec_single_eq_const]

theorem image_constant_at_seed {j : Point → Point} (elementary : I0451.Identity.Elementary Rel j)
    (fixed : j C = C) (seed : Point) (inside : seed ∈ C) (x : Point) :
    At Rel (j (Representative.constant x).graph) seed (j x) := by
  let f := Representative.constant x
  have read (t : Point) (ht : t ∈ C) : At Rel f.graph t x :=
    (class_at_iff f.graph t x).mpr
      ((f.value_at t x ht).mp (Representative.constant_value x t ht).symm)
  have moved := (SetTheoryMap.relation elementary constantGraph_defines ![f.graph, C, x]).mp read
  change ∀ t ∈ j C, At Rel (j f.graph) t (j x) at moved
  rw [fixed] at moved
  exact moved _ inside

/-- Normalizing the measure by the proper lower graph preserves the
embedding at every constructible point and hence all witness fields. -/
theorem Witness.with_normalized_measure (w : Witness height κ W X U graph)
    (closed : RankStatement.SuccClosed w.heightOrdinal.toOrdinal) :
    ∃ μ, Witness height κ W X μ graph ∧
      (∀ A, A ∈ μ ↔ A ⊆ X ∧ RelativeConstructible X A ∧ ∃ B, MapAt X U A B ∧ graph ∈ B) ∧
      ∀ a b, MapAt X μ a b ↔ MapAt X U a b := by
  obtain ⟨μ, filter, measured, realizes, evaluates⟩ := w.normalized_ultrapower closed
  have agrees (a b : V) : MapAt X μ a b ↔ MapAt X U a b := by
    by_cases known : RelativeConstructible X a
    · let x : Point := ⟨a, known⟩
      let f := Representative.constant x
      have allowed : Admissible X f.graph.val := (representative_eval X _).mpr ⟨f, rfl⟩
      change MapAt X μ x.val b ↔ MapAt X U x.val b
      rw [embedding_at_eval x b, evaluates f.graph.val allowed b]
      have atX := image_constant_at_seed w.classMap_elementary w.classMap_carrier ⟨graph, w.proper⟩ (w.seed_mem_carrier closed) x
      constructor
      · rintro ⟨h, value⟩
        let y : Point := ⟨b, h⟩
        have atY := (w.seedValue_iff f y).mp value
        letI := IsFunction.of_mem (image_graph_function w.classMap_elementary w.classMap_carrier f)
        have same : y = w.classMap x := IsFunction.unique
          ((at_iff_mem_kpair _ _ _).mp atY) ((at_iff_mem_kpair _ _ _).mp atX)
        have name : (w.classMap x).val = b := (congrArg Subtype.val same).symm
        exact name ▸ w.classMap_at x
      · intro maps
        have same := w.classMap_value x b maps
        exact same ▸ And.intro (w.classMap x).property ((w.seedValue_iff f (w.classMap x)).mpr atX)
    · have source (ν : V) (mapped : MapAt X ν a b) : RelativeConstructible X a := by
        simp [MapAt, I0Theory.ultrapowerEmbeddingDef, relativeConstructible_defines.iff,
          Matrix.comp_vecCons', Function.comp_def, Matrix.vec_single_eq_const] at mapped
        exact mapped.1
      exact ⟨fun h => (known (source μ h)).elim, fun h => (known (source U h)).elim⟩
  have restrict (D T g : V) (before : Restricts X U D T g) : Restricts X μ D T g :=
    ⟨before.1, fun a ha b => (before.2 a ha b).trans (agrees a b).symm⟩
  have stages := (stage_graphs X μ).mpr fun a ha => by
    obtain ⟨b, g, hb, atB, level, existing, sat⟩ := (stage_graphs X U).mp w.stages a ha
    exact ⟨b, g, hb, (agrees _ _).mpr atB, (agrees _ _).mpr level, restrict _ _ _ existing, sat⟩
  exact ⟨μ, ⟨w.even, w.criticalOrdinal, w.below, w.lowerLevel, w.carrier,
    (ultrafilter_eval X μ).mpr filter, realizes, (agrees _ _).mpr w.fixesCarrier,
    (agrees _ _).mpr w.fixesHeight, fun h => w.movesCritical ((agrees _ _).mp h),
    fun a ha => (agrees _ _).mpr (w.fixesBelow a ha), restrict _ _ _ w.restriction, w.proper, stages⟩,
    measured, agrees⟩

end Constructible

end PalomarI0469.I0Witness
