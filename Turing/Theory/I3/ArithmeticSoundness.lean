module
public import Turing.Arithmetic.SigmaSyntax
public import Turing.Theory.I3.Axiom
@[expose] public section

namespace Turing.Logic.FirstOrder

open Internal

/-- Correct arithmetic meaning in every ZFC + I3 model, not just well-founded or
omega-standard models. Both syntax objects are fixed finite external syntax. -/
def RepresentsArithmetic (φ:SigmaFormula) (ψ:Formula):Prop:=
 Closed ψ ∧ ∀(V:Type) (E:V→V→Prop),Nonempty V→ZFCI3Model E→
 ∀(s env:Nat→V),(∀i,NatObject E (env i))→(eval E ψ s ↔ φ.internalEval E env)
/-- Arithmetic Σ₁-soundness of ZFC + I3 under the standard interpretation in its natural numbers. -/
def ArithmeticSigma1Sound:Prop:=
 ∀φ:SigmaFormula,φ.bound 0→∀ψ:Formula,RepresentsArithmetic φ ψ→
 ZFCI3Provable ψ→∀s:Nat→Nat,φ.natEval s

end Turing.Logic.FirstOrder
