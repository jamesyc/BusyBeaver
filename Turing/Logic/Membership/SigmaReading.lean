module
public import Turing.Logic.Membership.ArithmeticSoundness
public import Turing.SetTheory.Arithmetic.SigmaEvaluation

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Logic.FirstOrder

/-- Standard and internal readings of the shared restricted arithmetic language. -/
def sigmaReading : Turing.Logic.Membership.ArithmeticReading SigmaFormula where
  closed p := p.bound 0
  standard := SigmaFormula.natEval
  internal := fun p => p.internalEval

/-- Soundness for the restricted arithmetic reading rules out a deduction of
falsity in any membership theory. No set-theory axiom is needed. -/
theorem sigmaReading.consistent_of_soundness (T : Turing.Logic.Membership.Theory)
    (sound : sigmaReading.Sound T) : T.Consistent := by
  intro contradiction
  let phi : SigmaFormula := .exists_ (.atom (.var 0) (.var 0) true false)
  have bounded : phi.bound 0 := ⟨Nat.zero_lt_succ 0, Nat.zero_lt_succ 0⟩
  have represents : sigmaReading.Represents T phi .bot := by
    refine ⟨True.intro, ?_⟩
    intro V mem _ _ s env _
    constructor
    · exact False.elim
    · rintro ⟨x, _, a, b, ⟨_, ha⟩, ⟨_, hb⟩, unequal⟩
      exact unequal (ha.trans hb.symm)
  have impossible := sound phi bounded .bot represents contradiction (fun _ => 0)
  simp [sigmaReading, phi, SigmaFormula.natEval, SigmaFormula.value, ArithTerm.value] at impossible

end Turing.Logic.FirstOrder
