module
public import Turing.SetTheory.Membership.Formulas
public import Turing.Logic.SetScope

/-! The update at a cumulative-hierarchy stage is the union of the
powersets of all earlier stages. Both images used below are definable
in pure membership, even if the ambient model has extra symbols. -/
@[expose] public section

namespace Turing.SetTheory.Membership

open Turing.Logic.FirstOrder

variable {V : Type u} {E : V → V → Prop}

def AllPowers (E : V → V → Prop) (graph stage : V) : Prop :=
  ∀ x, E x stage ↔ ∃ i previous, Internal.At E graph i previous ∧ Subset E x previous

private theorem secondCoordinate_formula :
    PureBinary E (fun p y => ∃ i, Internal.OrderedPair E i y p) := by
  let body := SetFormula.someSet fun i => SetFormula.orderedPair i 0 1
  have scope : SetFormula.Scoped 2 body := SetFormula.scope_orderedPair (by decide) (by decide) (by decide)
  refine PureBinary.of_formula (body 2) scope fun s =>
    (SetFormula.eval_levels (default := s 0) body scope).trans ?_
  simp (disch := decide) only [body, SetFormula.holds_someSet, SetFormula.holds_orderedPair,
    SetFormula.assign_here, SetFormula.assign_earlier]
  <;> rfl

private theorem power_formula : PureBinary E (fun a p => ∀ x, E x p ↔ Subset E x a) := by
  let body := SetFormula.every fun x => SetFormula.iff (SetFormula.mem x 0) (SetFormula.subset x 1)
  have scope : SetFormula.Scoped 2 body := by
    simp (disch := decide) only [body, SetFormula.scope_every, SetFormula.scope_iff,
      SetFormula.scope_mem, SetFormula.scope_subset, and_self]
  refine PureBinary.of_formula (body 2) scope fun s =>
    (SetFormula.eval_levels (default := s 0) body scope).trans ?_
  simp (disch := decide) only [body, SetFormula.holds_every, SetFormula.holds_iff,
    SetFormula.holds_mem, SetFormula.holds_subset, SetFormula.assign_here, SetFormula.assign_earlier]
  <;> rfl

theorem range_exists (replace : Replacement E (PureBinary E)) (graph : V) :
    ∃ dom, ∀ y, E y dom ↔ ∃ i, Internal.At E graph i y := by
  obtain ⟨dom, contents⟩ := replace _ secondCoordinate_formula
    (fun _ _ _ ⟨_, hp⟩ ⟨_, hq⟩ => (Internal.orderedPair_injective hp hq).2) graph
  refine ⟨dom, fun y => (contents y).trans ?_⟩
  exact ⟨fun ⟨p, hp, i, pair⟩ => ⟨i, p, hp, pair⟩, fun ⟨i, p, hp, pair⟩ => ⟨p, hp, i, pair⟩⟩

theorem allPowers_exists (ops : Operations E) (replace : Replacement E (PureBinary E))
    (graph : V) : ∃ stage, AllPowers E graph stage := by
  obtain ⟨values, hv⟩ := range_exists replace graph
  obtain ⟨powers, hp⟩ := replace _ power_formula
    (fun _ a b ha hb => ops.extensional a b fun x => (ha x).trans (hb x).symm) values
  refine ⟨ops.union powers, fun x => (ops.mem_union _ _).trans ?_⟩
  constructor
  · rintro ⟨p, member, hx⟩
    obtain ⟨v, hv', power⟩ := (hp p).mp member
    obtain ⟨i, hi⟩ := (hv v).mp hv'
    exact ⟨i, v, hi, (power x).mp hx⟩
  · rintro ⟨i, v, hi, sub⟩
    obtain ⟨p, power⟩ := ops.powerSet v
    exact ⟨p, (hp p).mpr ⟨v, (hv v).mpr ⟨i, hi⟩, power⟩, (power x).mpr sub⟩

theorem allPowers_unique (ext : Internal.Extensional E) {graph a b : V}
    (ha : AllPowers E graph a) (hb : AllPowers E graph b) : a = b :=
  ext a b fun x => (ha x).trans (hb x).symm

end Turing.SetTheory.Membership
