module

public import ZF171.Logic.StandardHistory
public import Turing.Theory.ZF.CumulativeHierarchy
public import Turing.Logic.Membership.TheorySemantics
public import Turing.Theory.ZF.Basic
public import ZF171.Logic.HaltingSentence

open Turing.Logic.Membership

/-! Non-derivability of the positive machine sentence from physical nonhalting.
The model used for soundness has standard natural numbers. -/

@[expose] public section

namespace ZF171.Logic

open Turing.Theory.ZF

theorem halts_of_provable (h : Provable H171) : ZF171.Halts := by
  let s : Nat → ZFSet.{0} := fun _ => ∅
  have ht := Turing.Logic.Membership.Theory.provable_valid Turing.SetTheory.Standard.memSet standardModel h s
  exact Standard.halts_of_internal ((haltFormula_eval Turing.SetTheory.Standard.memSet s).mp ht)

theorem not_provable_of_nonhalting (h : ¬ ZF171.Halts) : ¬ Provable H171 :=
  fun hp => h (halts_of_provable hp)

end ZF171.Logic
