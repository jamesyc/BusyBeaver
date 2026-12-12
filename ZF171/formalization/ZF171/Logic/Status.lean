module

public import ZF171.Nonhalting
public import ZF171.Logic.Standard
public import Turing.Logic.Membership.Extensions
public import Turing.Logic.Membership.TheorySemantics
public import Turing.Theory.ZF.Basic

open Turing.Logic.Membership

/-! Consequences of the standard hierarchy model for H171, and a
characterization of independence by consistency of the extension ZF + H171. -/

@[expose] public section
namespace ZF171.Logic

open Turing.Theory.ZF

/-- Ordinary first-order ZF cannot derive this particular halting sentence. -/
theorem positive_unprovable : ¬ Provable H171 :=
  not_provable_of_nonhalting ZF171.nonhalting

/-- Relative to Lean's metatheory, the hierarchy model validates ordinary ZF. -/
theorem standard_consistency : Consistent := fun h =>
  Turing.Logic.Membership.Theory.provable_valid Turing.SetTheory.Standard.memSet standardModel h (fun _ => (∅ : ZFSet.{0}))

/-- The ordinary-ZF extension obtained by adjoining nonhalting has a
consistency proof in the ambient metatheory, witnessed by the standard hierarchy. -/
theorem consistentWith_nonhalting : Turing.Logic.Membership.Theory.Consistent (Turing.Logic.AxiomSet.adjoin Axiom (Neg H171)) := by
  apply (Theory.consistent_adjoin_iff_not_derives_neg (T := Axiom) (p := Neg H171)).mpr
  intro h
  let s : Nat → ZFSet.{0} := fun _ => ∅
  have valid := Turing.Logic.Membership.Theory.provable_valid Turing.SetTheory.Standard.memSet standardModel h s
  exact valid (fun hh => ZF171.nonhalting
    (Standard.halts_of_internal ((haltFormula_eval Turing.SetTheory.Standard.memSet s).mp hh)))

/-- Exact reduction of the entire independence claim to consistency of
the extension obtained by adjoining the concrete, model-internal halting sentence. -/
theorem independenceGoal_iff_consistentWith : IndependenceGoal ↔ Turing.Logic.Membership.Theory.Consistent (Turing.Logic.AxiomSet.adjoin Axiom H171) := by
  rw [Theory.consistent_adjoin_iff_not_derives_neg]
  exact ⟨fun h => h.1 standard_consistency,
    fun hn => ⟨fun _ => hn, fun _ => ⟨positive_unprovable, hn⟩⟩⟩

end ZF171.Logic
