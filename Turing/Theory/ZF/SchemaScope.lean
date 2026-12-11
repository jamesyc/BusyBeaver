module
public import Turing.Logic.Membership.Renaming
public import Turing.Theory.ZF.Axioms

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Theory.ZF

theorem fixed_closed {p : Formula} (h : FixedAxiom p) : Closed p := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (checkBound_sound _ _).mp rfl

theorem separation_closed {n : Nat} {p : Formula} (h : Bound p (n+1)) :
    Closed (separationSchema n p) := by
  apply allPrefix_bound
  have shifted := rename_bounded p h sepIndex (m := n+3) (fun i hi => by unfold sepIndex; split <;> omega)
  simpa (disch := omega) [separationFormula,sourceIff,Bound,Nat.add_assoc] using shifted

theorem replacement_closed {n : Nat} {p : Formula} (h : Bound p (n+2)) :
    Closed (replacementSchema n p) := by
  apply allPrefix_bound
  have first := rename_bounded p h repAIndex (m := n+3) (fun i hi => by unfold repAIndex; split <;> (try split) <;> omega)
  have second := rename_bounded p h repBIndex (m := n+3) (fun i hi => by unfold repBIndex; split <;> (try split) <;> omega)
  have third := rename_bounded p h repCIndex (m := n+4) (fun i hi => by unfold repCIndex; split <;> (try split) <;> omega)
  simp (disch := omega) only [replacementFormula,functionalityFormula,sourceIff,Bound,Nat.zero_add,
    Nat.add_assoc,Nat.reduceAdd,first,second,third,true_and,and_true]
  omega

end Turing.Theory.ZF
