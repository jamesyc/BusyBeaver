module
public import Turing.Logic.Syntax
public import Turing.SetTheory.Classes.CodedSatisfaction
@[expose] public section

namespace Turing.Logic.FirstOrder

open SetFormula

/-- There is a nonidentity elementary self-embedding at a nonzero
limit rank. Elementarity uses one uniform truth-set formula, including all internally
coded formulas in models with nonstandard natural numbers. -/
def i3Axiom : Formula :=
  (someSet fun w => someSet fun height => someSet fun stage => someSet fun embedding =>
    allOf [
      omegaSet w,
      rank height stage,
      inductiveSet height,
      functionInto embedding stage stage,
      someIn stage fun x => someIn stage fun y => both (graphValue embedding x y) (neg (eq x y)),
      elementaryOnRank w stage embedding
    ]) 0

def ZFCI3Axiom (p : Formula) : Prop := Axiom p ∨ p = choiceAxiom ∨ p = i3Axiom

def ZFCI3Provable (p : Formula) : Prop :=
  Turing.Logic.Membership.Theory.Derives ZFCI3Axiom p

def ZFCI3Consistent : Prop := ¬ ZFCI3Provable .bot

def ZFCI3Model {V : Type} (E : V → V → Prop) : Prop :=
  ∀ p, ZFCI3Axiom p → ∀ s : Nat → V, eval E p s

theorem i3_closed : Closed i3Axiom :=
  (checkBound_sound _ _).mp (by decide +kernel)

end Turing.Logic.FirstOrder
