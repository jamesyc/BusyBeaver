module
public import Berkeley_279.Theory.Axiom
public import Turing.Logic.Membership.SigmaReading
@[expose] public section

namespace Berkeley_279.Theory
open Turing.Logic.Membership Turing.Logic.FirstOrder

def RepresentsArithmetic (phi : SigmaFormula) (sentence : Formula) : Prop :=
  sigmaReading.Represents Axiom phi sentence

/-- The arithmetic soundness hypothesis of the published machine statement. -/
def ArithmeticSigma1Sound : Prop := sigmaReading.Sound Axiom

theorem provable_valid {V : Type} {mem : V → V → Prop} (model : Model mem)
    {p : Formula} (proved : Provable p) (env : Nat → V) : eval mem p env :=
  Turing.Logic.Membership.Theory.provable_valid mem model proved env

theorem consistent_of_arithmetic_soundness (sound : ArithmeticSigma1Sound) : Consistent :=
  sigmaReading.consistent_of_soundness Axiom sound
end Berkeley_279.Theory
