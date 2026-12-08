module
public import Turing.Logic.Membership

/-! Fixed axioms and schemas of ordinary first-order ZF. -/

@[expose] public section
universe u

namespace Turing.Theory.ZF

export Turing.Logic.Membership
  (Formula lift rename shift substMap subst Bound pushValue eval Context ContextSub Row
   shiftContext ND sourceIff allPrefix Closed Neg checkBound checkBound_sound)

namespace Formula
export Turing.Logic.Membership.Formula (bot mem eq and or imp all ex)
end Formula

namespace Row
export Turing.Logic.Membership.Row (seq branches)
end Row

namespace ND
export Turing.Logic.Membership.ND
  (ctx pc ii ie exp ci ce1 ce2 di1 di2 branchPair de wk allI allE exI exE)
end ND

end Turing.Theory.ZF

namespace Turing.Theory.ZF

/-- Equality reflexivity. -/
def fixedRefl : Formula := (.all (.eq 0 0))

/-- Equality symmetry. -/
def fixedSym : Formula := (.all (.all (.imp (.eq 1 0) (.eq 0 1))))

/-- Equality transitivity. -/
def fixedTrans : Formula := (.all (.all (.all (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))

/-- Membership respects equality in both arguments. -/
def fixedEqElem : Formula := (.all (.all (.all (.all (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))

/-- Extensionality. -/
def fixedExt : Formula := (.all (.all (.imp (.all (.imp (.mem 0 2) (.mem 0 1))) (.imp (.all (.imp (.mem 0 1) (.mem 0 2))) (.eq 1 0)))))

/-- Empty set. -/
def fixedEmpty : Formula := (.ex (.all (.imp (.mem 0 1) (.bot))))

/-- Pairing. -/
def fixedPair : Formula := (.all (.all (.ex (.all (.and (.imp (.mem 0 1) (.or (.eq 0 3) (.eq 0 2))) (.imp (.or (.eq 0 3) (.eq 0 2)) (.mem 0 1)))))))

/-- Union. -/
def fixedUnion : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.ex (.and (.mem 0 3) (.mem 1 0)))) (.imp (.ex (.and (.mem 0 3) (.mem 1 0))) (.mem 0 1))))))

/-- Power set. -/
def fixedPower : Formula := (.all (.ex (.all (.and (.imp (.mem 0 1) (.all (.imp (.mem 0 1) (.mem 0 3)))) (.imp (.all (.imp (.mem 0 1) (.mem 0 3))) (.mem 0 1))))))

/-- Existence of the least inductive set. -/
def fixedOmega : Formula := (.ex (.and (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.and (.ex (.and (.all (.imp (.mem 0 1) (.bot))) (.mem 0 1))) (.all (.imp (.mem 0 1) (.ex (.and (.all (.and (.imp (.mem 0 1) (.or (.mem 0 2) (.eq 0 2))) (.imp (.or (.mem 0 2) (.eq 0 2)) (.mem 0 1)))) (.mem 0 2)))))) (.all (.imp (.mem 0 2) (.mem 0 1)))))))

/-- Foundation. -/
def fixedFoundation : Formula := (.all (.imp (.ex (.mem 0 1)) (.ex (.and (.mem 0 1) (.all (.imp (.mem 0 1) (.imp (.mem 0 2) (.bot))))))))


/-- For each set, a subset contains exactly those members satisfying the body. -/
def separationFormula (body : Formula) := Formula.all (.ex (.all
 (sourceIff (.mem 0 1) (.and (.mem 0 2) body))))
/-- There is exactly one output for each input in the domain set. -/
def functionalityFormula (a b : Formula) := Formula.all (.all (.all
 (.imp a (.imp b (.eq 1 0)))))
/-- A functional property on a set has a set of output values. -/
def replacementFormula (a b c : Formula) := Formula.imp (functionalityFormula a b)
 (.all (.ex (.all (sourceIff (.mem 0 1) (.ex (.and (.mem 0 3) c))))))
/-- Put the separation element in the innermost slot and shift parameters past the set variables. -/
def sepIndex (i : Nat) := if i=0 then 0 else i+2
/-- Place the replacement input and output under the existence binders. -/
def repAIndex (i : Nat) := if i=0 then 2 else if i=1 then 1 else i+1
/-- Place the replacement input and output under the uniqueness binders. -/
def repBIndex (i : Nat) := if i=0 then 2 else if i=1 then 0 else i+1
/-- Place the replacement input and output under the image-set binders. -/
def repCIndex (i : Nat) := if i=0 then 0 else if i=1 then 1 else i+2

/-- Close the separation instance over all of its parameters. -/
def separationSchema (n : Nat) (phi : Formula) := allPrefix n (separationFormula (rename sepIndex phi))
/-- Close the replacement instance over all of its parameters. -/
def replacementSchema (n : Nat) (phi : Formula) := allPrefix n
 (replacementFormula (rename repAIndex phi) (rename repBIndex phi) (rename repCIndex phi))


/-- All fixed axioms, including logical equality, omega, and foundation. -/
def FixedAxiom (p:Formula):Prop:=
 p=fixedRefl ∨ p=fixedSym ∨ p=fixedTrans ∨ p=fixedEqElem ∨ p=fixedExt ∨
 p=fixedEmpty ∨ p=fixedPair ∨ p=fixedUnion ∨ p=fixedPower ∨ p=fixedOmega ∨ p=fixedFoundation
/-- Full standard schemas, with arbitrary finite parameter lists. -/
def Axiom (p:Formula):Prop:= FixedAxiom p ∨
 (∃ n body,Bound body (n+1) ∧ p=separationSchema n body) ∨
 (∃ n body,Bound body (n+2) ∧ p=replacementSchema n body)
/-- A finite list of ZF axioms derives the formula in classical first-order logic. -/
def Provable (p : Formula) : Prop := Turing.Logic.Membership.Theory.Derives Axiom p
/-- The ZF axioms do not derive falsity. -/
def Consistent:Prop:=¬Provable .bot
/-- Nonemptiness is separately required at every quantified model use. -/
def Model {V:Type u} (E:V→V→Prop):Prop:=∀p,Axiom p→∀s:Nat→V,eval E p s

end Turing.Theory.ZF
