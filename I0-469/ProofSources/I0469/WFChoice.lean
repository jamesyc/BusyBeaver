module
public import I0469.WFRelativization
public import I0469.ClosedChoice

@[expose] public section
namespace PalomarI0469.SourceBase
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

variable {V : Type} [SetStructure V] [Nonempty V]

theorem wf_subset_iff (x y : WellFoundedPart V) : x ⊆ y ↔ x.val ⊆ y.val := by
  constructor
  · intro h z hz
    exact h ⟨z, hereditary_mem x.property hz⟩ hz
  · intro h z hz
    exact h z.val hz

theorem BareModel.wf_archive_pair (model : BareModel V) (p x y : WellFoundedPart V) :
    ClosedChoice.IsArchivePair p x y ↔ ClosedChoice.IsArchivePair p.val x.val y.val := by
  constructor
  · intro pair s
    constructor
    · intro member
      let t : WellFoundedPart V := ⟨s, hereditary_mem p.property member⟩
      obtain ⟨contains, bounded⟩ := (pair t).mp member
      exact ⟨contains, fun a ha => (bounded ⟨a, hereditary_mem t.property ha⟩ ha).imp
        (congrArg Subtype.val) (congrArg Subtype.val)⟩
    · rintro ⟨contains, bounded⟩
      have regular : HereditarilyRegular s := hereditary_intro model fun a ha =>
        (bounded a ha).elim (fun eq => eq.symm ▸ x.property) (fun eq => eq.symm ▸ y.property)
      exact (pair ⟨s, regular⟩).mpr ⟨contains, fun a ha => (bounded a.val ha).imp Subtype.ext Subtype.ext⟩
  · intro pair s
    constructor
    · intro member
      obtain ⟨contains, bounded⟩ := (pair s.val).mp member
      exact ⟨contains, fun a ha => (bounded a.val ha).imp Subtype.ext Subtype.ext⟩
    · rintro ⟨contains, bounded⟩
      exact (pair s.val).mpr ⟨contains, fun a ha =>
        (bounded ⟨a, hereditary_mem s.property ha⟩ ha).imp (congrArg Subtype.val) (congrArg Subtype.val)⟩

theorem BareModel.wf_edge (model : BareModel V) (r x y : WellFoundedPart V) :
    ClosedChoice.Edge r x y ↔ ClosedChoice.Edge r.val x.val y.val := by
  constructor
  · rintro ⟨p, hp, pair⟩
    exact ⟨p.val, hp, (model.wf_archive_pair p x y).mp pair⟩
  · rintro ⟨p, hp, pair⟩
    exact ⟨⟨p, hereditary_mem r.property hp⟩, hp, (model.wf_archive_pair _ x y).mpr pair⟩

theorem BareModel.wf_edge_endpoints (model : BareModel V) (r : WellFoundedPart V) {x y : V}
    (edge : ClosedChoice.Edge r.val x y) : HereditarilyRegular x ∧ HereditarilyRegular y := by
  obtain ⟨p, hp, pair⟩ := edge
  obtain ⟨s, spec⟩ := model.pair x y
  have xIn : x ∈ s := (spec x).mpr (.inl rfl)
  have yIn : y ∈ s := (spec y).mpr (.inr rfl)
  have regular := hereditary_mem (hereditary_mem r.property hp) ((pair s).mpr ⟨xIn, fun a => (spec a).mp⟩)
  exact ⟨hereditary_mem regular xIn, hereditary_mem regular yIn⟩

/-- Restrict the chosen domain to the hereditary class. Every actual edge
of a hereditary relation already has hereditary endpoints. -/
theorem BareModel.wf_closedChoice (model : BareModel V)
    (choice : ClosedChoice.ClosedChoiceOn (ClosedChoice.Edge (V := V))) :
    ClosedChoice.ClosedChoiceOn (ClosedChoice.Edge (V := WellFoundedPart V)) := by
  intro r a
  obtain ⟨g, D, ⟨first, sub⟩, choose⟩ := choice r.val a.val
  let G : WellFoundedPart V := ⟨g, hereditary_subset model sub r.property⟩
  obtain ⟨A, spec⟩ := model.separate D _ hereditary_definable
  let W : WellFoundedPart V := ⟨A, hereditary_intro model (fun x hx => ((spec x).mp hx).2)⟩
  refine ⟨G, W, ⟨(spec a.val).mpr ⟨first, a.property⟩, (wf_subset_iff G r).mpr sub⟩, ?_⟩
  rintro x member ⟨z, edge⟩
  obtain ⟨y, hy, selected, unique⟩ := choose x.val ((spec x.val).mp member).1
    ⟨z.val, (model.wf_edge r x z).mp edge⟩
  let Y : WellFoundedPart V := ⟨y, (model.wf_edge_endpoints G selected).2⟩
  exact ⟨Y, (spec y).mpr ⟨hy, Y.property⟩, (model.wf_edge G x Y).mpr selected,
    fun b atB => Subtype.ext (unique b.val ((model.wf_edge G x b).mp atB))⟩

end PalomarI0469.SourceBase
