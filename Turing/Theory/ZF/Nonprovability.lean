module

public import Turing.Theory.ZF.Basic
public import Turing.Logic.Membership.SecondIncompleteness

open Turing.Logic.Membership

/-! Gödel's second-incompleteness deduction in ordinary first-order ZF,
parameterized by explicit derivability conditions and a fixed point for the
object-language provability predicate. -/

@[expose] public section
namespace Turing.Theory.ZF


theorem provable_imp_trans {p q r : Formula} (ha : Provable (.imp p q)) (hb : Provable (.imp q r)) :
    Provable (.imp p r) := (Turing.Logic.Membership.Theory.deduction Axiom).compose ha hb

abbrev DerivabilityData := Turing.Logic.DerivabilityData (Turing.Logic.Membership.Theory.deduction Axiom)

theorem no_proof_of_internal_consistency (D : DerivabilityData) (h : Consistent) :
    ¬ Provable (Neg (D.box .bot)) := D.no_proof_of_internal_consistency h

/-- Any consequences of an internal refutation inherit this negative
unprovability statement. The proof-predicate assumptions appear in D. -/
theorem no_negative_of_refutation_implications {R P : Formula}
    (D : DerivabilityData) (h : Consistent)
    (hbox : Provable (.imp (D.box .bot) R)) (hRP : Provable (.imp R P)) :
    ¬ Provable (Neg P) := fun hneg =>
  no_proof_of_internal_consistency D h (provable_imp_trans hbox (provable_imp_trans hRP hneg))

end Turing.Theory.ZF
