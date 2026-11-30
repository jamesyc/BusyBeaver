module
public import I0469.RankStatement
public import I0451.Logic.RankCollection

@[expose] public section
namespace PalomarI0469.RankStage
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open I0451.Logic.ZFModel (cumulativeLevel cumulativeLevel_defined mem_cumulativeLevel cumulativeLevel_mono)

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def IsLevel (a : V) : Prop := ∃ α : V, IsOrdinal α ∧ a = cumulativeLevel α

private def LeastHeight (a α : V) : Prop :=
  IsOrdinal α ∧ a = cumulativeLevel α ∧
    ∀ β, IsOrdinal β → a = cumulativeLevel β → α ⊆ β

private theorem leastHeight_definable : ℒₛₑₜ-relation[V] (LeastHeight : V → V → Prop) := by
  unfold LeastHeight
  have level := cumulativeLevel_defined (V := V)
  definability

private theorem leastHeight_exists {a : V} (level : IsLevel a) : ∃! α, LeastHeight a α := by
  have definable : ℒₛₑₜ-predicate[V] (fun α : V => a = cumulativeLevel α) := by
    have graph := cumulativeLevel_defined (V := V)
    definability
  obtain ⟨α, ordinal, same⟩ := level
  obtain ⟨β, represents, least⟩ := exists_minimal (fun γ : V => a = cumulativeLevel γ) definable
    ⟨ordinal.toOrdinal, same⟩
  have spec : LeastHeight a β := ⟨β.ordinal, represents, fun γ ord eq => least ord.toOrdinal eq⟩
  refine ⟨β, spec, fun γ other => mem_ext_iff.mpr fun z => ?_⟩
  exact ⟨other.2.2 β β.ordinal represents z, spec.2.2 γ other.1 other.2.1 z⟩

private theorem assemble_level {L a : V} (eq : Equation L a)
    (lower : ∀ b ∈ L ∩ a, IsLevel b) : IsLevel a := by
  obtain ⟨heights, spec⟩ := replacement_rel_exists_of_mem_existsUnique (L ∩ a)
    LeastHeight (fun b hb => leastHeight_exists (lower b hb)) leastHeight_definable
  have ordinal (α : V) (h : α ∈ heights) : IsOrdinal α := by
    obtain ⟨b, _, witness⟩ := (spec α).mp h
    exact witness.1
  let successors := repl SetTheory.succ (by definability) heights
  have members (z : V) : z ∈ successors ↔ ∃ α ∈ heights, z = SetTheory.succ α := by
    exact repl_spec _
  let height : V := ⋃ˢ successors
  have heightOrd : IsOrdinal height := IsOrdinal.sUnion fun s hs => by
    obtain ⟨α, present, rfl⟩ := (members s).mp hs
    letI : IsOrdinal α := ordinal α present
    exact IsOrdinal.succ
  refine ⟨height, heightOrd, mem_ext_iff.mpr fun x => ?_⟩
  have levels : x ∈ cumulativeLevel height ↔ ∃ b ∈ height, x ⊆ cumulativeLevel b :=
    mem_cumulativeLevel heightOrd.toOrdinal
  rw [eq x, levels]
  constructor
  · rintro ⟨b, bL, ba, bounded⟩
    have both := mem_inter_iff.mpr ⟨bL, ba⟩
    obtain ⟨α, witness, _⟩ := leastHeight_exists (lower b both)
    have present : α ∈ heights := (spec α).mpr ⟨b, both, witness⟩
    have before : α ∈ height := mem_sUnion_iff.mpr
      ⟨SetTheory.succ α, (members _).mpr ⟨α, present, rfl⟩, mem_succ_self α⟩
    exact ⟨α, before, witness.2.1 ▸ bounded⟩
  · rintro ⟨γ, below, bounded⟩
    obtain ⟨s, ss, gs⟩ := mem_sUnion_iff.mp below
    obtain ⟨α, present, rfl⟩ := (members s).mp ss
    obtain ⟨b, both, witness⟩ := (spec α).mp present
    have γOrd := IsOrdinal.of_mem below
    have le : γOrd.toOrdinal ≤ witness.1.toOrdinal := by
      rcases mem_succ_iff.mp gs with same | gt
      · exact fun z hz => same ▸ hz
      · exact witness.1.toIsTransitive.transitive γ gt
    have sub : x ⊆ cumulativeLevel α := fun z hz => cumulativeLevel_mono le z (bounded z hz)
    exact ⟨b, (mem_inter_iff.mp both).1, (mem_inter_iff.mp both).2, witness.2.1.symm ▸ sub⟩

/-- In a ZF model the stage clause forces every represented stage to be
one of the model's cumulative levels. -/
theorem stages_are_levels {L : V} (stages : ∀ a ∈ L, Equation L a) : ∀ a ∈ L, IsLevel a := by
  intro a present
  by_contra missing
  have defLevel : ℒₛₑₜ-predicate[V] (IsLevel : V → Prop) := by
    unfold IsLevel
    have level := cumulativeLevel_defined (V := V)
    definability
  obtain ⟨bad, spec⟩ := separation_exists L (fun b => ¬IsLevel b) (by definability)
  have : IsNonempty bad := ⟨a, (spec a).mpr ⟨present, missing⟩⟩
  obtain ⟨m, hm, least⟩ := foundation bad
  obtain ⟨inside, notLevel⟩ := (spec m).mp hm
  refine notLevel (assemble_level (stages m inside) fun b hb => ?_)
  obtain ⟨bL, bm⟩ := mem_inter_iff.mp hb
  by_contra missingB
  exact least b ((spec b).mpr ⟨bL, missingB⟩) bm

/-- Conversely, the image of the ordinals through a fixed level supplies
a stage family for that level. -/
theorem level_has_stages (α : Ordinal V) :
    ∃ L : V, (∀ a ∈ L, Equation L a) ∧ cumulativeLevel (α : V) ∈ L := by
  letI : IsOrdinal (α : V) := α.ordinal
  have bound : IsOrdinal (SetTheory.succ (α : V)) := IsOrdinal.succ
  let L := repl cumulativeLevel cumulativeLevel_defined (SetTheory.succ (α : V))
  have spec (b : V) : b ∈ L ↔ ∃ β ∈ SetTheory.succ (α : V), b = cumulativeLevel β := repl_spec _
  refine ⟨L, ?_, (spec _).mpr ⟨α, mem_succ_self _, rfl⟩⟩
  intro a ha x
  obtain ⟨β, atβ, rfl⟩ := (spec a).mp ha
  have βOrd := IsOrdinal.of_mem atβ
  have levels : x ∈ cumulativeLevel β ↔ ∃ b ∈ β, x ⊆ cumulativeLevel b :=
    mem_cumulativeLevel βOrd.toOrdinal
  rw [levels]
  constructor
  · rintro ⟨γ, below, bounded⟩
    have γIn : γ ∈ SetTheory.succ (α : V) :=
      bound.toIsTransitive.transitive β atβ γ below
    exact ⟨cumulativeLevel γ, (spec _).mpr ⟨γ, γIn, rfl⟩,
      (mem_cumulativeLevel βOrd.toOrdinal).mpr ⟨γ, below, fun _ h => h⟩, bounded⟩
  · rintro ⟨b, bL, bIn, bounded⟩
    obtain ⟨γ, gIn, rfl⟩ := (spec b).mp bL
    have γOrd := IsOrdinal.of_mem gIn
    have below : γ ∈ β := by
      by_contra notBelow
      have le : βOrd.toOrdinal ≤ γOrd.toOrdinal := le_of_not_gt notBelow
      exact mem_irrefl _ (cumulativeLevel_mono le _ bIn)
    exact ⟨γ, below, bounded⟩

theorem level_transitive (α : Ordinal V) : IsTransitive (cumulativeLevel (α : V)) := by
  letI : IsOrdinal (α : V) := α.ordinal
  constructor
  intro x hx y hy
  obtain ⟨β, below, bound⟩ := (mem_cumulativeLevel α).mp hx
  have ordinal := IsOrdinal.of_mem below
  have smaller : ordinal.toOrdinal < α := below
  exact cumulativeLevel_mono (le_of_lt smaller) y (bound y hy)

/-- Each ordinal is contained in its cumulative level. The induction is
internal to the model, including for externally nonstandard ordinals. -/
theorem ordinal_subset_level (α : Ordinal V) : (α : V) ⊆ cumulativeLevel (α : V) := by
  let P (a : V) := a ⊆ cumulativeLevel a
  have defined : ℒₛₑₜ-predicate[V] P := by
    unfold P
    have level := cumulativeLevel_defined (V := V)
    definability
  refine transfinite_induction P defined ?_ α
  intro a previous x before
  exact (mem_cumulativeLevel a).mpr ⟨x, before, previous (IsOrdinal.of_mem before).toOrdinal before⟩

theorem ordinal_mem_level_iff (a b : Ordinal V) : (a : V) ∈ cumulativeLevel (b : V) ↔ a < b := by
  let P (x : V) := x ∉ cumulativeLevel x
  have defined : ℒₛₑₜ-predicate[V] P := by
    have level := cumulativeLevel_defined (V := V)
    unfold P
    definability
  have excluded : ∀ α : Ordinal V, (α : V) ∉ cumulativeLevel (α : V) := by
    apply transfinite_induction P defined
    intro α earlier h
    obtain ⟨β, bound, sub⟩ := (mem_cumulativeLevel α).mp h
    exact earlier (IsOrdinal.of_mem bound).toOrdinal bound (sub β bound)
  constructor
  · intro inside
    by_contra late
    apply excluded b
    rcases lt_or_eq_of_le (le_of_not_gt late) with before | same
    · exact (level_transitive b).transitive (a : V) inside (b : V) before
    · exact (congrArg Ordinal.val same).symm ▸ inside
  · exact ordinal_subset_level b (a : V)

theorem level_succ (α : Ordinal V) : cumulativeLevel (α.succ : V) = ℘ (cumulativeLevel (α : V)) := by
  apply mem_ext_iff.mpr
  intro x
  rw [mem_cumulativeLevel α.succ, mem_power_iff]
  constructor
  · rintro ⟨β, below, sub⟩
    have ordinal := IsOrdinal.of_mem below
    have le : ordinal.toOrdinal ≤ α := by
      rcases mem_succ_iff.mp below with same | lt
      · exact (Ordinal.ext_iff.mpr same).le
      · exact le_of_lt (show ordinal.toOrdinal < α from lt)
    exact fun y hy => cumulativeLevel_mono le y (sub y hy)
  · intro sub
    exact ⟨α, mem_succ_self (α : V), sub⟩

end PalomarI0469.RankStage
