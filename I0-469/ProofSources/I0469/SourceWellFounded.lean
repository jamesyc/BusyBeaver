module
public import I0469.StageRegularity

@[expose] public section
namespace PalomarI0469.SourceBase
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V]

def Regular (T : V) : Prop :=
  ∀ A : V, A ⊆ T → (∃ x : V, x ∈ A) → ∃ x ∈ A, ∀ y ∈ A, y ∉ x

theorem Regular.mono {S T : V} (regular : Regular T) (bound : S ⊆ T) : Regular S := by
  intro A sub present
  exact regular A (subset_trans sub bound) present

def HullMember (a y : V) : Prop := ∀ T : V, IsTransitive T → a ∈ T → y ∈ T

private theorem hullMember_definable (a : V) : ℒₛₑₜ-predicate[V] (HullMember a) := by
  unfold HullMember
  definability

theorem BareModel.hull_exists (model : BareModel V) (a : V) : ∃ H : V, ∀ y, y ∈ H ↔ HullMember a y := by
  obtain ⟨C, member, bounds⟩ := model.container a
  have transitive : IsTransitive C := ⟨fun x hx y hy => (bounds x hx).2 y hy⟩
  obtain ⟨H, facts⟩ := model.separate C (HullMember a) (hullMember_definable a)
  exact ⟨H, fun y => (facts y).trans ⟨And.right, fun h => ⟨h C transitive member, h⟩⟩⟩

noncomputable def BareModel.hull (model : BareModel V) (a : V) : V := Classical.choose (model.hull_exists a)

theorem BareModel.mem_hull (model : BareModel V) (a y : V) : y ∈ model.hull a ↔ HullMember a y :=
  Classical.choose_spec (model.hull_exists a) y

theorem BareModel.mem_own_hull (model : BareModel V) (a : V) : a ∈ model.hull a :=
  (model.mem_hull a a).mpr fun _ _ member => member

theorem BareModel.hull_transitive (model : BareModel V) (a : V) : IsTransitive (model.hull a) := by
  constructor
  intro y hy z hz
  apply (model.mem_hull a z).mpr
  intro T transitive member
  exact transitive.transitive y ((model.mem_hull a y).mp hy T transitive member) z hz

theorem BareModel.hull_minimal (model : BareModel V) {a T : V} (transitive : IsTransitive T)
    (member : a ∈ T) : model.hull a ⊆ T :=
  fun y hy => (model.mem_hull a y).mp hy T transitive member

/-- Membership in the hereditary well-founded class, expressed with
set-sized transitive witnesses and internal subsets. -/
def HereditarilyRegular (a : V) : Prop := ∃ T : V, IsTransitive T ∧ a ∈ T ∧ Regular T

theorem hereditary_iff_hull (model : BareModel V) (a : V) :
    HereditarilyRegular a ↔ Regular (model.hull a) := by
  constructor
  · rintro ⟨T, transitive, member, regular⟩
    exact regular.mono (model.hull_minimal transitive member)
  · intro regular
    exact ⟨_, model.hull_transitive a, model.mem_own_hull a, regular⟩

theorem hereditary_mem {a b : V} (h : HereditarilyRegular a) (below : b ∈ a) : HereditarilyRegular b := by
  obtain ⟨T, transitive, inT, regular⟩ := h
  exact ⟨T, transitive, transitive.transitive a inT b below, regular⟩

/-- Adjoining a set whose elements are already in a regular transitive
container preserves regularity of that container. -/
theorem BareModel.adjoin_regular [Nonempty V] (model : BareModel V) {a T : V}
    (transitive : IsTransitive T) (regular : Regular T) (inside : a ⊆ T) :
    ∃ S : V, IsTransitive S ∧ a ∈ S ∧ Regular S := by
  obtain ⟨one, oneSpec⟩ := model.pair a a
  obtain ⟨family, pairSpec⟩ := model.pair T one
  obtain ⟨S, unionSpec⟩ := model.union family
  have belongs (x : V) : x ∈ S ↔ x ∈ T ∨ x = a := by
    rw [unionSpec]
    constructor
    · rintro ⟨part, member, atPart⟩
      rcases (pairSpec part).mp member with rfl | rfl
      · exact .inl atPart
      · exact .inr (((oneSpec x).mp atPart).elim id id)
    · rintro (inT | same)
      · exact ⟨T, (pairSpec T).mpr (.inl rfl), inT⟩
      · exact ⟨one, (pairSpec one).mpr (.inr rfl), (oneSpec x).mpr (.inl same)⟩
  refine ⟨S, ⟨?_⟩, (belongs a).mpr (.inr rfl), ?_⟩
  · intro x inS y inX
    rcases (belongs x).mp inS with inT | rfl
    · exact (belongs y).mpr (.inl (transitive.transitive x inT y inX))
    · exact (belongs y).mpr (.inl (inside y inX))
  · classical
    intro A sub present
    obtain ⟨inner, spec⟩ := model.separate A (fun x : V => x ∈ T) (by definability)
    by_cases nonempty : ∃ x : V, x ∈ inner
    · obtain ⟨x, hx, least⟩ := regular inner (fun y hy => ((spec y).mp hy).2) nonempty
      have location := (spec x).mp hx
      refine ⟨x, location.1, fun y hy hxy => least y ((spec y).mpr ⟨hy, ?_⟩) hxy⟩
      exact transitive.transitive x location.2 y hxy
    · have onlyA (x : V) (hx : x ∈ A) : x = a := by
        rcases (belongs x).mp (sub x hx) with inT | eq
        · exact (nonempty ⟨x, (spec x).mpr ⟨hx, inT⟩⟩).elim
        · exact eq
      obtain ⟨x, hx⟩ := present
      have atA : a ∈ A := onlyA x hx ▸ hx
      refine ⟨a, atA, fun y hy hya => ?_⟩
      exact model.irrefl a (onlyA y hy ▸ hya)

theorem hereditary_subset [Nonempty V] (model : BareModel V) {a b : V}
    (contains : b ⊆ a) (regular : HereditarilyRegular a) : HereditarilyRegular b := by
  obtain ⟨T, transitive, inT, stable⟩ := regular
  exact model.adjoin_regular transitive stable (fun y hy => transitive.transitive a inT y (contains y hy))

def IsHull (a H : V) : Prop := ∀ y : V, y ∈ H ↔ HullMember a y

private theorem hull_definable : ℒₛₑₜ-relation[V] (IsHull : V → V → Prop) := by
  unfold IsHull HullMember
  definability

private theorem BareModel.hull_iff (model : BareModel V) (a H : V) : IsHull a H ↔ H = model.hull a := by
  constructor
  · intro spec
    exact model.extensionality H (model.hull a) fun x => (spec x).trans (model.mem_hull a x).symm
  · rintro rfl
    exact model.mem_hull a

/-- A set of hereditarily regular elements is hereditarily regular. The
union of their transitive hulls provides one common regular container. -/
theorem hereditary_intro [Nonempty V] (model : BareModel V) {a : V}
    (parts : ∀ x ∈ a, HereditarilyRegular x) : HereditarilyRegular a := by
  have unique (x : V) : ∃! H : V, IsHull x H :=
    ⟨model.hull x, (model.hull_iff x _).mpr rfl, fun H h => (model.hull_iff x H).mp h⟩
  obtain ⟨family, familySpec⟩ := model.replace a IsHull hull_definable unique
  obtain ⟨U, unionSpec⟩ := model.union family
  have inUnion (y : V) : y ∈ U ↔ ∃ x ∈ a, y ∈ model.hull x := by
    rw [unionSpec]
    constructor
    · rintro ⟨H, hH, location⟩
      obtain ⟨x, hx, hull⟩ := (familySpec H).mp hH
      exact ⟨x, hx, (model.hull_iff x H).mp hull ▸ location⟩
    · rintro ⟨x, hx, inHull⟩
      exact ⟨model.hull x, (familySpec _).mpr ⟨x, hx, model.mem_hull x⟩, inHull⟩
  have transitive : IsTransitive U := by
    constructor
    intro y hy z hz
    obtain ⟨x, hx, inside⟩ := (inUnion y).mp hy
    exact (inUnion z).mpr ⟨x, hx, (model.hull_transitive x).transitive y inside z hz⟩
  have regular : Regular U := by
    intro A sub present
    obtain ⟨y, hy⟩ := present
    obtain ⟨x, hx, yInHull⟩ := (inUnion y).mp (sub y hy)
    have localRegular := (hereditary_iff_hull model x).mp (parts x hx)
    obtain ⟨B, spec⟩ := model.separate A (fun z : V => z ∈ model.hull x) (by definability)
    obtain ⟨z, leastInB, hn⟩ := localRegular B (fun w hw => ((spec w).mp hw).2)
      ⟨y, (spec y).mpr ⟨hy, yInHull⟩⟩
    have location := (spec z).mp leastInB
    refine ⟨z, location.1, fun w hw edge => hn w ((spec w).mpr ⟨hw, ?_⟩) edge⟩
    exact (model.hull_transitive x).transitive z location.2 w edge
  exact model.adjoin_regular transitive regular
    (fun x hx => (inUnion x).mpr ⟨x, hx, model.mem_own_hull x⟩)

/-- Every element of the union is contained in a stage. A minimal stage
meeting an internal subset supplies a minimal element of that subset. -/
theorem hereditary_stage_family (model : BareModel V) {L : V}
    (stages : ∀ a ∈ L, RankStage.Equation L a) : HereditarilyRegular L := by
  have : Nonempty V := ⟨L⟩
  obtain ⟨U, unionSpec⟩ := model.union L
  have transitive : IsTransitive U := by
    constructor
    intro x hx y hy
    obtain ⟨a, aL, xa⟩ := (unionSpec x).mp hx
    obtain ⟨b, bL, _, xb⟩ := (stages a aL x).mp xa
    exact (unionSpec y).mpr ⟨b, bL, xb y hy⟩
  have stable : Regular U := by
    intro A inU present
    obtain ⟨S, selected⟩ := model.separate L (fun a : V => ∃ x ∈ A, x ∈ a) (by definability)
    have inhabited : ∃ a : V, a ∈ S := by
      obtain ⟨x, hx⟩ := present
      obtain ⟨a, aL, xa⟩ := (unionSpec x).mp (inU x hx)
      exact ⟨a, (selected a).mpr ⟨aL, x, hx, xa⟩⟩
    obtain ⟨a, selectedA, earliest⟩ := RankStage.regularity_of_stages model stages S
      (fun b hb => ((selected b).mp hb).1) inhabited
    obtain ⟨aL, x, hx, xa⟩ := (selected a).mp selectedA
    obtain ⟨b, bL, ba, xb⟩ := (stages a aL x).mp xa
    exact ⟨x, hx, fun y hy yx => earliest b ((selected b).mpr ⟨bL, y, hy, xb y yx⟩) ba⟩
  apply hereditary_intro model
  intro a aL
  exact model.adjoin_regular transitive stable (fun x xa => (unionSpec x).mpr ⟨a, aL, xa⟩)

abbrev WellFoundedPart (V : Type) [SetStructure V] : Type := {x : V // HereditarilyRegular x}

instance : SetStructure (WellFoundedPart V) where
  mem y x := x.val ∈ y.val

theorem BareModel.wf_nonempty [Nonempty V] (model : BareModel V) : Nonempty (WellFoundedPart V) := by
  obtain ⟨e, empty⟩ := model.empty
  exact ⟨⟨e, hereditary_intro model (fun y hy => (empty y hy).elim)⟩⟩

/-- The hereditary well-founded class satisfies Foundation internally. -/
theorem regularity_in_wf [Nonempty (WellFoundedPart V)] :
    (WellFoundedPart V)↓[ℒₛₑₜ] ⊧ regularity := by
  simp [regularity, models_iff, isNonempty, Rew.q_subst, Matrix.comp_vecCons', Function.comp_def,
    -Subtype.forall, -Subtype.exists]
  intro a witness member
  obtain ⟨T, transitive, inT, stable⟩ := a.property
  obtain ⟨x, inA, minimal⟩ := stable a.val (transitive.transitive a.val inT) ⟨witness.val, member⟩
  exact ⟨⟨x, hereditary_mem a.property inA⟩, inA, fun y hy => minimal y.val hy⟩

theorem hereditary_definable : ℒₛₑₜ-predicate[V] (HereditarilyRegular : V → Prop) := by
  unfold HereditarilyRegular Regular
  definability

def IsInductiveSet (I : V) : Prop :=
  (∀ e : V, (∀ z : V, z ∉ e) → e ∈ I) ∧
  ∀ x ∈ I, ∀ y : V, (∀ z : V, z ∈ y ↔ z = x ∨ z ∈ x) → y ∈ I

private theorem allInductive_definable : ℒₛₑₜ-predicate[V] (fun x : V => ∀ T : V, IsInductiveSet T → x ∈ T) := by
  unfold IsInductiveSet
  definability

theorem BareModel.inductive_wf [Nonempty V] (model : BareModel V) :
    ∃ N : V, IsInductiveSet N ∧ HereditarilyRegular N := by
  obtain ⟨I, inductiveI⟩ := model.inductiveSet
  obtain ⟨N, member⟩ := model.separate I _ allInductive_definable
  have least (x : V) : x ∈ N ↔ ∀ T : V, IsInductiveSet T → x ∈ T :=
    (member x).trans ⟨And.right, fun h => ⟨h I inductiveI, h⟩⟩
  have inductiveN : IsInductiveSet N := by
    constructor
    · intro e empty
      exact (least e).mpr fun T hT => hT.1 e empty
    · intro x hx y successor
      exact (least y).mpr fun T hT => hT.2 x ((least x).mp hx T hT) y successor
  obtain ⟨N', spec⟩ := model.separate N _ hereditary_definable
  have inductiveSubset : IsInductiveSet N' := by
    constructor
    · intro e empty
      exact (spec e).mpr ⟨inductiveN.1 e empty, hereditary_intro model (fun z hz => (empty z hz).elim)⟩
    · intro x hx y successor
      obtain ⟨inN, hereditary⟩ := (spec x).mp hx
      refine (spec y).mpr ⟨inductiveN.2 x inN y successor, hereditary_intro model ?_⟩
      intro z hz
      rcases (successor z).mp hz with rfl | prev
      · exact hereditary
      · exact hereditary_mem hereditary prev
  exact ⟨N, inductiveN, hereditary_intro model fun x hx => ((spec x).mp ((least x).mp hx N' inductiveSubset)).2⟩

/-- The hereditary well-founded class satisfies Foundation's basic
set-theory axioms, including infinity. -/
theorem BareModel.wf_basic [Nonempty V] [Nonempty (WellFoundedPart V)] (model : BareModel V) :
    (WellFoundedPart V)↓[ℒₛₑₜ] ⊧* 𝗕𝗦𝗧 := by
  constructor
  intro σ axiomMember
  cases axiomMember with
  | equality _ h => exact Theory.models (WellFoundedPart V) (𝗘𝗤 ℒₛₑₜ) h
  | empty_set =>
    obtain ⟨e, empty⟩ := model.empty
    have h := hereditary_intro model (a := e) (fun z hz => (empty z hz).elim)
    simp [models_iff, isEmpty, -Subtype.forall, -Subtype.exists]
    exact ⟨⟨e, h⟩, fun z => empty z.val⟩
  | extensionality =>
    simp [models_iff, -Subtype.forall, -Subtype.exists]
    intro x y
    refine ⟨fun same z => same ▸ Iff.rfl, fun ext => Subtype.ext (model.extensionality _ _ ?_)⟩
    intro z
    refine ⟨fun h => (ext ⟨z, hereditary_mem x.property h⟩).1 h,
      fun h => (ext ⟨z, hereditary_mem y.property h⟩).2 h⟩
  | pairing =>
    simp [models_iff, -Subtype.forall, -Subtype.exists]
    intro x y
    obtain ⟨p, spec⟩ := model.pair x.val y.val
    have wf : HereditarilyRegular p := hereditary_intro model fun z hz =>
      ((spec z).mp hz).elim (fun eq => eq.symm ▸ x.property) (fun eq => eq.symm ▸ y.property)
    exact ⟨⟨p, wf⟩, fun z => (spec z.val).trans (or_congr ⟨Subtype.ext, congrArg Subtype.val⟩
      ⟨Subtype.ext, congrArg Subtype.val⟩)⟩
  | union =>
    simp [models_iff, -Subtype.forall, -Subtype.exists]
    intro a
    obtain ⟨u, spec⟩ := model.union a.val
    have wf : HereditarilyRegular u := hereditary_intro model fun x hx => by
      obtain ⟨y, hy, hxy⟩ := (spec x).mp hx
      exact hereditary_mem (hereditary_mem a.property hy) hxy
    refine ⟨⟨u, wf⟩, fun x => ?_⟩
    exact (spec x.val).trans
      ⟨fun ⟨y, hy, hxy⟩ => ⟨⟨y, hereditary_mem a.property hy⟩, hy, hxy⟩,
        fun ⟨y, hy, hxy⟩ => ⟨y.val, hy, hxy⟩⟩
  | power_set =>
    simp [models_iff, isSubsetOf, -Subtype.forall, -Subtype.exists]
    intro a
    obtain ⟨p, spec⟩ := model.power a.val
    have wf : HereditarilyRegular p := hereditary_intro model
      (fun z hz => hereditary_subset model ((spec z).mp hz) a.property)
    refine ⟨⟨p, wf⟩, fun z => ?_⟩
    exact (spec z.val).trans ⟨fun sub x hx => sub x.val hx,
      fun sub x hx => sub ⟨x, hereditary_mem z.property hx⟩ hx⟩
  | infinity =>
    simp [models_iff, isEmpty, isSucc, Rew.q_subst, Matrix.comp_vecCons', Function.comp_def,
      -Subtype.forall, -Subtype.exists]
    obtain ⟨N, isInductive, wf⟩ := model.inductive_wf
    refine ⟨⟨N, wf⟩, ?_, ?_⟩
    · intro e empty
      exact isInductive.1 e.val fun z hz => empty ⟨z, hereditary_mem e.property hz⟩ hz
    · intro x hx y successor
      apply isInductive.2 x.val hx y.val
      intro z
      constructor
      · intro hz
        obtain eq | prev := (successor ⟨z, hereditary_mem y.property hz⟩).1 hz
        · exact .inl (congrArg Subtype.val eq)
        · exact .inr prev
      · rintro (same | prev)
        · exact same.symm ▸ (successor x).2 (.inl rfl)
        · exact (successor ⟨z, hereditary_mem x.property prev⟩).2 (.inr prev)
  | foundation => exact regularity_in_wf

end PalomarI0469.SourceBase
