module
import Turing.Logic.Membership.EqualityDerivations

set_option warningAsError true in
assert_not_imported Turing.Logic.HenkinModel Turing.Theory.ZF.Axioms

open Turing.Logic.Membership

private def bundled : Formula := .and fixedRefl (.and fixedSym (.and fixedTrans fixedEqElem))
private def presented : Theory := (· = bundled)

-- The equality formulas need not be literal members of the axiom predicate.
example : ¬presented fixedRefl := by simp [presented, bundled, fixedRefl]

example : Theory.EqualityDerivations presented := by
  have all : presented.Derives bundled := .of_axiom rfl
  have rest := all.map (fun _ => ND.ce2)
  have last := rest.map (fun _ => ND.ce2)
  exact ⟨all.map (fun _ => ND.ce1), rest.map (fun _ => ND.ce1),
    last.map (fun _ => ND.ce1), last.map (fun _ => ND.ce2)⟩
