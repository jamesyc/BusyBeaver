module
public import Berkeley_279.Source.Data
public import Turing.Calculus.CGB2.BeforeAX.Completeness
@[expose] public section

namespace Berkeley_279.Source
open Turing.Calculus.CGB2 Turing.Calculus.CGB2.Emitter

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

def initialSymbolic : Registers Expr := ⟨.input 0, .input 1⟩

def expectedSymbolic : Registers Expr :=
  ⟨(Formula.expr axiom4),
    pairExpr (Formula.expr axiom3) (pairExpr (Formula.expr axiom2)
      (pairExpr (Formula.expr axiom1) (pairExpr (.input 0) (.input 1))))⟩

/-- This finite equality checks symbolic terms, never enormous numeric codes. -/
theorem symbolic_output : symbolic operations initialSymbolic = expectedSymbolic := by
  decide +kernel

theorem operation_count : operations.length = 877 := by decide +kernel
theorem push_count : (operations.filter (· == .push)).length = 142 := by decide +kernel
theorem implication_count : (operations.filter (· == .imp)).length = 138 := by decide +kernel
theorem increment_count : (operations.filter (· == .inc)).length = 597 := by decide +kernel

/-- Exact all-natural-register effect of the supplied abstract macro word.
The physical implementation of its push and implication ports is deliberately
not assumed by this theorem. -/
theorem emitter_output (t w : Nat) :
    execute operations ⟨t, w⟩ =
      ⟨axiom4.code, cPair axiom3.code
        (cPair axiom2.code (cPair axiom1.code (cPair t w)))⟩ := by
  let ρ : Nat → Nat := fun i => if i = 0 then t else w
  have h := symbolic_sound ρ operations initialSymbolic
  rw [symbolic_output] at h
  simpa only [expectedSymbolic, initialSymbolic, Registers.evaluate,
    eval_pairExpr, Formula.eval_expr, Expr.eval, ρ, ite_true,
    ite_eq_right (by decide : ¬(1 : Nat) = 0)] using h.symm

def extraAxioms : BeforeAX.ExtraAxioms :=
  ⟨axiom1.code, axiom2.code, axiom3.code, axiom4.code⟩

/-- The source prefix agrees with the modified calculus, preserving arbitrary
old parameters. This connects the two abstract interfaces. -/
theorem emitter_is_prepend (t w d h : Nat) :
    let result := execute operations ⟨t, w⟩
    (⟨result.top, result.stack, d, h⟩ : CMem) =
      BeforeAX.prepend extraAxioms ⟨t, w, d, h⟩ := by
  rw [emitter_output]
  rfl

/-- The first literal axiom cannot match an implication with zero consequent. -/
theorem first_noncollision : extraAxioms.first ≠ cI extraAxioms.second 0 := by
  change axiom1.code ≠ cI axiom2.code 0
  apply BeforeAX.implication_positive_noncollision
  exact Formula.code_positive _

theorem literal_push_correct (t w d h : Nat) :
    BeforeAX.TailOk extraAxioms BeforeAX.pushWord
      ⟨t, w, d, h⟩ ⟨0, cPair t w, 0, 0⟩ :=
  BeforeAX.pushWord_ok first_noncollision t w d h

theorem literal_pop_correct (t x w d h : Nat) :
    BeforeAX.TailOk extraAxioms BeforeAX.popWord
      ⟨t, cPair x w, d, h⟩ ⟨t, w, 0, x⟩ :=
  BeforeAX.popWord_ok first_noncollision t x w d h

theorem literal_search_sound :
    BeforeAX.EnumeratorHalts extraAxioms →
      BeforeAX.Inconsistent extraAxioms :=
  BeforeAX.inconsistent_of_enumeratorHalts

/-- Full adequacy of the modified abstract proof search for these exact four
axioms. This is not yet a statement about the 279-state transition table. -/
theorem literal_search_iff_inconsistent :
    BeforeAX.EnumeratorHalts extraAxioms ↔
      BeforeAX.Inconsistent extraAxioms :=
  BeforeAX.enumeratorHalts_iff_inconsistent first_noncollision

theorem literal_search_nonhalting_iff_consistent :
    (¬ BeforeAX.EnumeratorHalts extraAxioms) ↔
      BeforeAX.Consistent extraAxioms :=
  BeforeAX.enumerator_nonhalting_iff_consistent first_noncollision

theorem graph_axiom_has_no_free_labels : axiom4.free = [] := by decide +kernel

end Berkeley_279.Source
