module
public import I0469.WFChoice
public import I0469.RankStatement

@[expose] public section
namespace PalomarI0469.SourceBase
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.AssignmentCode

variable {V : Type} [SetStructure V] [Nonempty V]

local notation "E" => (fun (x y : V) => x ∈ y)
local notation "W" => WellFoundedPart V
local notation "EW" => (fun (x y : W) => x ∈ y)

private theorem wf_bounded_iff (g D : W) : Bounded EW g D ↔ Bounded E g.val D.val := by
  constructor
  · intro h p hp a ha x hx
    let p' : W := ⟨p, hereditary_mem g.property hp⟩
    let a' : W := ⟨a, hereditary_mem p'.property ha⟩
    exact h p' hp a' ha ⟨x, hereditary_mem a'.property hx⟩ hx
  · intro h p hp a ha x hx
    exact h p.val hp a.val ha x.val hx

private theorem hereditary_bounded (model : BareModel V) {g D : V} (regular : HereditarilyRegular D)
    (bound : Bounded E g D) : HereditarilyRegular g :=
  hereditary_intro model fun p hp => hereditary_intro model fun a ha => hereditary_intro model fun x hx =>
    hereditary_mem regular (bound p hp a ha x hx)

private theorem wf_isMap_iff (model : BareModel V) (g D : W) : IsMap EW D g ↔ IsMap E D.val g.val := by
  constructor
  · rintro ⟨bounded, total⟩
    refine ⟨(wf_bounded_iff g D).mp bounded, fun x => ?_⟩
    let d : Domain EW D := ⟨⟨x.val, hereditary_mem D.property x.property⟩, x.property⟩
    obtain ⟨y, edge, unique⟩ := total d
    refine ⟨y.val, (model.wf_edge g d.val y).mp edge, fun z hz => ?_⟩
    let z' : W := ⟨z, (model.wf_edge_endpoints g hz).2⟩
    exact congrArg Subtype.val (unique z' ((model.wf_edge g d.val z').mpr hz))
  · rintro ⟨bounded, total⟩
    refine ⟨(wf_bounded_iff g D).mpr bounded, fun x => ?_⟩
    obtain ⟨y, edge, unique⟩ := total ⟨x.val.val, x.property⟩
    let y' : W := ⟨y, (model.wf_edge_endpoints g edge).2⟩
    exact ⟨y', (model.wf_edge g x.val y').mpr edge,
      fun z hz => Subtype.ext (unique z.val ((model.wf_edge g x.val z).mp hz))⟩

private theorem wf_atom_iff (model : BareModel V) (g i k : W) :
    (∀ x y, At EW g i x → At EW g k y → x ∈ y) ↔
      (∀ x y, At E g.val i.val x → At E g.val k.val y → x ∈ y) := by
  constructor
  · intro h x y hx hy
    let x' : W := ⟨x, (model.wf_edge_endpoints g hx).2⟩
    let y' : W := ⟨y, (model.wf_edge_endpoints g hy).2⟩
    exact h x' y' ((model.wf_edge g i x').mpr hx) ((model.wf_edge g k y').mpr hy)
  · intro h x y hx hy
    exact h x.val y.val ((model.wf_edge g i x).mp hx) ((model.wf_edge g k y).mp hy)

private theorem wf_agree_iff (i g h : W) : Agree EW i g h ↔ Agree E i.val g.val h.val := by
  constructor
  · intro agree p hp notH a ha
    let p' : W := ⟨p, hereditary_mem g.property hp⟩
    exact agree p' hp notH ⟨a, hereditary_mem p'.property ha⟩ ha
  · intro agree p hp notH a ha
    exact agree p.val hp notH a.val ha

private def Trace (U R S : V) : Prop := ∀ x : V, x ∈ S ↔ x ∈ U ∧ x ∈ R

private theorem trace_definable (U : V) : ℒₛₑₜ-relation (Trace U) := by
  unfold Trace
  definability

private theorem trace_unique (model : BareModel V) (U R : V) : ∃! S : V, Trace U R S := by
  obtain ⟨S, spec⟩ := model.separate U (fun x : V => x ∈ R) (by definability)
  exact ⟨S, spec, fun T other => model.extensionality T S fun x => (other x).trans (spec x).symm⟩

/-- Restrict each truth set to permitted assignment codes. This preserves
both closure rules and gives a hereditary family of internal truth sets. -/
private theorem wf_truthFamily (model : BareModel V) (D U j : W) {C : V}
    (truth : TruthSets E D.val U.val C) (identity : RankStatement.IdentityTransfer D.val j.val C)
    (jIn : j.val ∈ U.val) :
    ∃ T : W, TruthSets EW D U T ∧ RankStatement.IdentityTransfer D j T := by
  obtain ⟨T, spec⟩ := model.replace C (Trace U.val) (trace_definable U.val) (trace_unique model U.val)
  have hereditary : HereditarilyRegular T := hereditary_intro model fun S hs => by
    obtain ⟨_, _, trace⟩ := (spec S).mp hs
    exact hereditary_subset model (fun g hg => ((trace g).mp hg).1) U.property
  have traceSet (R : V) (hR : R ∈ C) : ∃ S : W, S.val ∈ T ∧ Trace U.val R S.val := by
    obtain ⟨S, parts, _⟩ := trace_unique model U.val R
    have hS := (spec S).mpr ⟨R, hR, parts⟩
    exact ⟨⟨S, hereditary_mem hereditary hS⟩, hS, parts⟩
  refine ⟨⟨T, hereditary⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro g
    exact (truth.codes g.val).trans (wf_isMap_iff model g D).symm
  · intro i k
    obtain ⟨R, hR, atom⟩ := truth.atom ⟨i.val.val, i.property⟩ ⟨k.val.val, k.property⟩
    obtain ⟨S, hS, trace⟩ := traceSet R hR
    refine ⟨S, hS, fun g hg => ?_⟩
    exact ((trace g.val).trans (and_iff_right hg)).trans
      ((atom g.val hg).trans (wf_atom_iff model g i.val k.val).symm)
  · intro i R S hR hS
    obtain ⟨A, hA, traceR⟩ := (spec R.val).mp hR
    obtain ⟨B, hB, traceS⟩ := (spec S.val).mp hS
    obtain ⟨H, hH, step⟩ := truth.close ⟨i.val.val, i.property⟩ A B hA hB
    obtain ⟨K, hK, traceK⟩ := traceSet H hH
    refine ⟨K, hK, fun g hg => ((traceK g.val).trans (and_iff_right hg)).trans ((step g.val hg).trans ?_)⟩
    constructor
    · rintro ⟨u, hu, implication, same⟩
      let u' : W := ⟨u, hereditary_mem U.property hu⟩
      exact ⟨u', hu, fun r => (traceS u).mpr ⟨hu, implication ((traceR u).mp r).2⟩,
        (wf_agree_iff i.val g u').mpr same⟩
    · rintro ⟨u, hu, implication, same⟩
      exact ⟨u.val, hu, fun a => ((traceS u.val).mp (implication ((traceR u.val).mpr ⟨hu, a⟩))).2,
        (wf_agree_iff i.val g u).mp same⟩
  · rintro R hR ⟨e, he, fixed⟩
    obtain ⟨A, hA, trace⟩ := (spec R.val).mp hR
    refine (trace j.val).mpr ⟨jIn, identity A hA ⟨e.val, ((trace e.val).mp he).2, ?_⟩⟩
    intro x hx
    let x' : W := ⟨x, hereditary_mem D.property hx⟩
    exact (model.wf_edge e x' x').mp (fixed x' hx)

private theorem wf_stage (L a : W) (stage : RankStage.Equation L.val a.val) : RankStage.Equation L a := by
  intro x
  constructor
  · intro hx
    obtain ⟨b, bL, ba, sub⟩ := (stage x.val).mp hx
    let b' : W := ⟨b, hereditary_mem L.property bL⟩
    exact ⟨b', bL, ba, (wf_subset_iff x b').mpr sub⟩
  · rintro ⟨b, bL, ba, sub⟩
    exact (stage x.val).mpr ⟨b.val, bL, ba, (wf_subset_iff x b).mp sub⟩

/-- The emitted rank-embedding sentence survives passage to the hereditary
well-founded part, using trace sets for the truth family. -/
theorem BareModel.wf_rank [Nonempty W] (model : BareModel V) (h : V↓[ℒₛₑₜ] ⊧ RankStatement.sentence) :
    W↓[ℒₛₑₜ] ⊧ RankStatement.sentence := by
  obtain ⟨C, U, j, D, witness⟩ := RankStatement.models_iff_witness.mp h
  obtain ⟨L, stages, anchor⟩ := witness.rank
  let family : W := ⟨L, hereditary_stage_family model stages⟩
  let level : W := ⟨D, hereditary_mem family.property anchor⟩
  let codes : W := ⟨U, hereditary_intro model fun g hg =>
    hereditary_bounded model level.property ((witness.truth.codes g).mp hg).1⟩
  let graph : W := ⟨j, hereditary_mem codes.property witness.moved.2⟩
  obtain ⟨T, truth, identity⟩ := wf_truthFamily model level codes graph witness.truth witness.identity witness.moved.2
  refine RankStatement.models_iff_witness.mpr ⟨T, codes, graph, level, ⟨?_, truth, identity, ?_⟩⟩
  · exact ⟨family, fun a ha => wf_stage family a (stages a.val ha), anchor⟩
  · obtain ⟨⟨p, hp, noLoop, covers⟩, graphIn⟩ := witness.moved
    let p' : W := ⟨p, hereditary_mem level.property hp⟩
    exact ⟨⟨p', hp, fun edge => noLoop ((model.wf_edge graph p' p').mp edge),
      fun a ha b hb z hz => covers a.val ha b.val hb z.val hz⟩, graphIn⟩

end PalomarI0469.SourceBase
