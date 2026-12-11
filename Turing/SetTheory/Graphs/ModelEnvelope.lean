module
public import Turing.SetTheory.Graphs.ModelEmbedding
public import Foundation.FirstOrder.SetTheory.TransitiveClosure
@[expose] public section

/-! Parameter envelopes for arbitrary ZF membership models. The power-hull
and marker constructions are adapted from earlier proofs. See the
repository's provenance notes for the exact source modules. -/

namespace Turing.SetTheory

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open Turing.Logic.FirstOrder

variable {V : Type} [SetStructure V] [Nonempty V] [V↓[ℒₛₑₜ] ⊧* 𝗭𝗙]

def powerBlueprint : NaturalNumberRec.Blueprint 1 where
  zero := “y x. y = x”
  succ := “y prev i x. !power.dfn y prev”

noncomputable def powerIteration : NaturalNumberRec.Construction V powerBlueprint where
  zero := fun v => v 0
  succ := fun _ _ x => ℘ x
  zero_defined := ⟨fun v => by simp [powerBlueprint]⟩
  succ_defined := ⟨fun v => power.defined.eval_iff ![v 0, v 1]⟩

def powerImageBlueprint : Repl.Blueprint 1 where
  graph := powerBlueprint.resultDef

noncomputable def powerImage : Repl.Construction V powerImageBlueprint where
  map := powerIteration.result
  map_defined := powerIteration.result_defined

noncomputable def powerHull (x : V) : V := ⋃ˢ powerImage.result ![x] (ω : V)

theorem mem_powerHull_iff (x z : V) :
    z ∈ powerHull x ↔ ∃ n ∈ (ω : V), z ∈ powerIteration.result ![x] n := by
  unfold powerHull
  simp only [mem_sUnion_iff, Repl.Construction.mem_result]
  constructor
  · rintro ⟨_, ⟨n, hn, rfl⟩, hz⟩
    exact ⟨n, hn, hz⟩
  · rintro ⟨n, hn, hz⟩
    exact ⟨_, ⟨n, hn, rfl⟩, hz⟩

theorem power_transitive {x : V} (hx : IsTransitive x) : IsTransitive (℘ x) := by
  constructor
  intro y hy z hz
  apply mem_power_iff.mpr
  have zy : z ∈ x := mem_power_iff.mp hy z hz
  exact hx.transitive z zy

theorem powerStage_defined (x : V) :
    ℒₛₑₜ-function₁[V] (powerIteration.result ![x]) := by
  let terms : Fin 3 → Semiterm ℒₛₑₜ V 2 := ![#0, #1, &x]
  refine ⟨(Rew.embSubsts terms) ▹ powerBlueprint.resultDef, fun v => ?_⟩
  rw [Semiformula.eval_embSubsts]
  have args : (Semiterm.val (L := ℒₛₑₜ) v id ∘ terms) = ![v 0, v 1, x] := by
    funext i
    have small : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases small i with rfl | rfl | rfl <;> rfl
  rw [args]
  have one : Fin.succ (0 : Fin 1) = (1 : Fin 2) := by decide
  simpa only [Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vec_single_eq_const, one] using
    powerIteration.result_defined.iff ![v 0, v 1, x]

theorem stage_transitive {x n : V} (hx : IsTransitive x) (hn : n ∈ (ω : V)) :
    IsTransitive (powerIteration.result ![x] n) := by
  apply naturalNumber_induction (fun n => IsTransitive (powerIteration.result ![x] n)) ?_ ?_ ?_ n hn
  · have graph := powerStage_defined x
    definability
  · rw [powerIteration.result_zero]
    exact hx
  · intro k hk ih
    rw [powerIteration.result_succ ![x] hk]
    exact power_transitive ih

theorem powerHull_transitive {x : V} (hx : IsTransitive x) : IsTransitive (powerHull x) := by
  constructor
  intro y hy z hz
  obtain ⟨n, hn, h⟩ := (mem_powerHull_iff x y).mp hy
  exact (mem_powerHull_iff x z).mpr ⟨n, hn, (stage_transitive hx hn).transitive y h z hz⟩

private theorem stage_retains_seed {seed n : V} (transitive : IsTransitive seed) (hn : n ∈ (ω : V)) :
    seed ⊆ powerIteration.result ![seed] n := by
  apply naturalNumber_induction (fun k => seed ⊆ powerIteration.result ![seed] k) _ _ _ n hn
  · have stage := powerStage_defined seed
    definability
  · rw [powerIteration.result_zero]
    exact subset_refl _
  · intro k hk ih x hx
    rw [powerIteration.result_succ ![seed] hk]
    change x ∈ ℘ (powerIteration.result ![seed] k)
    rw [mem_power_iff]
    exact (stage_transitive transitive hk).transitive x (ih x hx)

private theorem singleton_mem_powerHull {seed x : V} (hx : x ∈ powerHull seed) :
    ({x} : V) ∈ powerHull seed := by
  obtain ⟨n, hn, atStage⟩ := (mem_powerHull_iff seed x).mp hx
  refine (mem_powerHull_iff seed _).mpr ⟨succ n, ω_succ_closed hn, ?_⟩
  rw [powerIteration.result_succ ![seed] hn]
  change ({x} : V) ∈ ℘ (powerIteration.result ![seed] n)
  rw [mem_power_iff]
  intro y hy
  have same : y = x := by simpa using hy
  exact same.symm ▸ atStage

private theorem fixed_kpair_mem_powerHull {seed b x : V} (transitive : IsTransitive seed)
    (hb : b ∈ seed) (hx : x ∈ powerHull seed) : ⟨b,x⟩ₖ ∈ powerHull seed := by
  obtain ⟨n, hn, atStage⟩ := (mem_powerHull_iff seed x).mp hx
  have before : b ∈ powerIteration.result ![seed] n := stage_retains_seed transitive hn b hb
  refine (mem_powerHull_iff seed _).mpr ⟨succ (succ n), ω_succ_closed (ω_succ_closed hn), ?_⟩
  rw [powerIteration.result_succ ![seed] (ω_succ_closed hn), powerIteration.result_succ ![seed] hn]
  change ⟨b,x⟩ₖ ∈ ℘ (℘ (powerIteration.result ![seed] n))
  rw [mem_power_iff]
  intro z hz
  have forms : z = ({b} : V) ∨ z = ({b,x} : V) := by simpa [kpair] using hz
  rw [mem_power_iff]
  rcases forms with rfl | rfl
  · intro y hy
    have same : y = b := by simpa using hy
    exact same.symm ▸ before
  · intro y hy
    rcases (show y = b ∨ y = x by simpa using hy) with rfl | rfl
    · exact before
    · exact atStage

def Uncontained (D a : V) : Prop :=
  a ∈ D ∧ ∀ y ∈ D, a ∉ y

/-- A parameter is named by an uncontained marker and the first
coordinate shared by its pairs. -/
def NamesParameter (D b : V) : Prop :=
  ∃ A, Uncontained D A ∧ ∃ p ∈ A, ∀ q ∈ p, b ∈ q

theorem parameterEnvelope (b : V) :
    ∃ D, IsTransitive D ∧ b ∈ D ∧ ∀ x ∈ D, NamesParameter D x ↔ x = b := by
  let seed := TransitiveClosure.transClosure ({b} : V)
  have transitive : IsTransitive seed := inferInstance
  have seedContains : b ∈ seed := TransitiveClosure.self_subset_transClosure b (by simp)
  let H := powerHull seed
  have hTrans : IsTransitive H := powerHull_transitive transitive
  have hContains : b ∈ H := (mem_powerHull_iff seed _).mpr
    ⟨0, zero_mem_ω, by rw [powerIteration.result_zero]; exact seedContains⟩
  let A := repl (fun x => ⟨b,x⟩ₖ) (by definability) H
  have members (p : V) : p ∈ A ↔ ∃ x ∈ H, p = ⟨b,x⟩ₖ := repl_spec _
  have covered : A ⊆ H := by
    intro w h
    obtain ⟨x, hx, rfl⟩ := (members w).mp h
    exact fixed_kpair_mem_powerHull transitive seedContains hx
  have new : A ∉ H := by
    intro inH
    have pairIn : ⟨b,A⟩ₖ ∈ A := (members _).mpr ⟨A, inH, rfl⟩
    have setIn : ({b,A} : V) ∈ ⟨b,A⟩ₖ := by simp [kpair]
    have markerIn : A ∈ ({b,A} : V) := by simp
    exact mem_asymm₃ markerIn setIn pairIn
  let D := insert A H
  have hD (x : V) : x ∈ D ↔ x = A ∨ x ∈ H := mem_insert
  have DTrans : IsTransitive D := by
    constructor
    intro x hx y hy
    rcases (hD x).mp hx with rfl | inside
    · exact (hD y).mpr (.inr (covered y hy))
    · exact (hD y).mpr (.inr (hTrans.transitive x inside y hy))
  have marker : Uncontained D A := by
    refine ⟨(hD A).mpr (.inl rfl), fun y hy membership => ?_⟩
    rcases (hD y).mp hy with rfl | inside
    · exact mem_irrefl A membership
    · exact new (hTrans.transitive y inside A membership)
  have onlyMarker (x : V) (named : Uncontained D x) : x = A := by
    rcases (hD x).mp named.1 with rfl | ordinary
    · rfl
    · have singleton := singleton_mem_powerHull ordinary
      exact False.elim (named.2 {x} ((hD _).mpr (.inr singleton)) (by simp))
  refine ⟨D, DTrans, (hD _).mpr (.inr hContains), fun x _ => ?_⟩
  constructor
  · rintro ⟨m, maximal, p, hp, name⟩
    rw [onlyMarker m maximal] at hp
    obtain ⟨y, _, rfl⟩ := (members p).mp hp
    have inSingleton : x ∈ ({b} : V) := name {b} (by simp [kpair])
    simpa using inSingleton
  · intro equal
    subst x
    refine ⟨A, marker, ⟨b,b⟩ₖ, (members _).mpr ⟨b, hContains, rfl⟩, ?_⟩
    intro q hq
    have which : q = ({b} : V) := by simpa [kpair] using hq
    simp [which]

open SetFormula in
def parameterMarker : SetFormula :=
  someSet fun marker => both
    (every fun y => neg (mem marker y))
    (someIn marker fun p => eachIn p fun q => mem 0 q)

theorem parameterMarker_scope : SetFormula.Scoped 1 parameterMarker :=
  (checkBound_sound _ _).mp (by decide +kernel)

theorem parameterMarker_holds {D : V} (transitive : IsTransitive D) (x : {x : V // x ∈ D}) :
    SetFormula.holds (fun a b : {x : V // x ∈ D} => a.val ∈ b.val)
      parameterMarker 1 (fun _ => x) x ↔ NamesParameter D x.val := by
  simp (disch := omega) only [parameterMarker, SetFormula.holds_someSet, SetFormula.holds_both,
    SetFormula.holds_every, SetFormula.holds_neg, SetFormula.holds_mem, SetFormula.holds_someIn,
    SetFormula.holds_eachIn, SetFormula.assign_here, SetFormula.assign_earlier]
  constructor
  · rintro ⟨A, maximal, p, hp, common⟩
    refine ⟨A.val, ⟨A.property, fun y hy => maximal ⟨y, hy⟩⟩, p.val, hp, ?_⟩
    intro q hq
    exact common ⟨q, transitive.transitive p.val p.property q hq⟩ hq
  · rintro ⟨A, maximal, p, hp, common⟩
    exact ⟨⟨A, maximal.1⟩, fun y => maximal.2 y.val y.property,
      ⟨p, transitive.transitive A maximal.1 p hp⟩, hp, fun q => common q.val⟩

theorem parameterEnvelope_fixes (b : V) :
    ∃ D : V, IsTransitive D ∧ b ∈ D ∧
      ∀ {w j : V}, CodedSelfEmbedding w D j →
        Internal.At (fun x y : V => x ∈ y) j b b := by
  obtain ⟨D, transitive, hb, unique⟩ := parameterEnvelope b
  refine ⟨D, transitive, hb, fun {w j} emb => ?_⟩
  let param : {x : V // x ∈ D} := ⟨b,hb⟩
  have marker := (parameterMarker_holds transitive param).mpr ((unique b hb).mpr rfl)
  have saved := (emb.preserves_builder parameterMarker 1 parameterMarker_scope (fun _ => param) param).mp marker
  have named := (parameterMarker_holds transitive (emb.image param)).mp saved
  exact (emb.image_eq_iff param b).mp ((unique _ (emb.image param).property).mp named)

theorem pair_components_in {D x y : V} (transitive : IsTransitive D) (pair : ⟨x,y⟩ₖ ∈ D) :
    x ∈ D ∧ y ∈ D := by
  have a : ({x} : V) ∈ D := transitive.transitive _ pair _ (by simp [kpair])
  have b : ({x,y} : V) ∈ D := transitive.transitive _ pair _ (by simp [kpair])
  exact ⟨transitive.transitive _ a _ (by simp),transitive.transitive _ b _ (by simp)⟩

theorem parameterEnvelope_pair (x y : V) :
    ∃ D : V, IsTransitive D ∧ x ∈ D ∧ y ∈ D ∧
      ∀ {w j : V}, CodedSelfEmbedding w D j →
        Internal.At (fun x y : V => x ∈ y) j x x ∧ Internal.At (fun x y : V => x ∈ y) j y y := by
  obtain ⟨D, transitive, pair, fixed⟩ := parameterEnvelope_fixes ⟨x,y⟩ₖ
  obtain ⟨hx,hy⟩ := pair_components_in transitive pair
  refine ⟨D, transitive, hx, hy, fun {w j} emb => ?_⟩
  let a : {z : V // z ∈ D} := ⟨x,hx⟩
  let b : {z : V // z ∈ D} := ⟨y,hy⟩
  let p : {z : V // z ∈ D} := ⟨⟨x,y⟩ₖ,pair⟩
  have same := (emb.image_eq_iff p _).mpr (fixed emb)
  have code := (emb.preserves_kpair transitive a b p).mp rfl
  obtain ⟨gx,gy⟩ := kpair_inj (code.symm.trans same)
  exact ⟨(emb.image_eq_iff a x).mp gx,(emb.image_eq_iff b y).mp gy⟩

theorem parameterEnvelope_three (x y z : V) :
    ∃ D : V, IsTransitive D ∧ x ∈ D ∧ y ∈ D ∧ z ∈ D ∧
      ∀ {w j : V}, CodedSelfEmbedding w D j →
        Internal.At (fun x y : V => x ∈ y) j x x ∧ Internal.At (fun x y : V => x ∈ y) j y y ∧
          Internal.At (fun x y : V => x ∈ y) j z z := by
  obtain ⟨D, transitive, hx, pair, fixed⟩ := parameterEnvelope_pair x ⟨y,z⟩ₖ
  obtain ⟨hy,hz⟩ := pair_components_in transitive pair
  refine ⟨D, transitive, hx, hy, hz, fun {w j} emb => ?_⟩
  let a : {v : V // v ∈ D} := ⟨y,hy⟩
  let b : {v : V // v ∈ D} := ⟨z,hz⟩
  let p : {v : V // v ∈ D} := ⟨⟨y,z⟩ₖ,pair⟩
  have kept := fixed emb
  have same := (emb.image_eq_iff p _).mpr kept.2
  have code := (emb.preserves_kpair transitive a b p).mp rfl
  obtain ⟨gy,gz⟩ := kpair_inj (code.symm.trans same)
  exact ⟨kept.1,(emb.image_eq_iff a y).mp gy,(emb.image_eq_iff b z).mp gz⟩

end Turing.SetTheory
