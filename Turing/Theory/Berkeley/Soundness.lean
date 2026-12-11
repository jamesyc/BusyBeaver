module
public import Turing.Theory.Berkeley.Axiom
public import Turing.Arithmetic.SigmaSyntax
public import Turing.Theory.ZF.Soundness
@[expose] public section

namespace Turing.Theory.Berkeley
open Turing.Logic.FirstOrder

/-- Representation in every model of this theory, including models whose
natural-number objects are nonstandard. -/
def RepresentsArithmetic (phi : SigmaFormula) (sentence : Formula) : Prop :=
  Closed sentence ∧ ∀ (V : Type) (mem : V → V → Prop), Nonempty V → Model mem →
    ∀ (s env : Nat → V), (∀ i, Internal.NatObject mem (env i)) →
      (eval mem sentence s ↔ phi.internalEval mem env)

def ArithmeticSigma1Sound : Prop :=
  ∀ phi : SigmaFormula, phi.bound 0 → ∀ sentence : Formula,
    RepresentsArithmetic phi sentence → Provable sentence →
      ∀ env : Nat → Nat, phi.natEval env

theorem provable_valid {V : Type} {mem : V → V → Prop} (model : Model mem)
    {p : Formula} (proved : Provable p) (env : Nat → V) : eval mem p env := by
  obtain ⟨context, axioms, deduction⟩ := proved
  exact Turing.Theory.ZF.Deduction.sound mem deduction env
    (fun q hq => model q (axioms q hq) env)

/-- The explicit soundness hypothesis is stronger than syntactic consistency. -/
theorem consistent_of_arithmetic_soundness (sound : ArithmeticSigma1Sound) : Consistent := by
  intro contradiction
  let phi : SigmaFormula := .exists_ (.atom (.var 0) (.var 0) true false)
  have bounded : phi.bound 0 := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have represents : RepresentsArithmetic phi .bot := by
    refine ⟨True.intro, ?_⟩
    intro V mem _ _ s env _
    constructor
    · exact False.elim
    · rintro ⟨x, _, a, b, ⟨_, ha⟩, ⟨_, hb⟩, unequal⟩
      exact unequal (ha.trans hb.symm)
  have impossible := sound phi bounded .bot represents contradiction (fun _ => 0)
  simp [phi, SigmaFormula.natEval, SigmaFormula.value, ArithTerm.value] at impossible

end Turing.Theory.Berkeley
