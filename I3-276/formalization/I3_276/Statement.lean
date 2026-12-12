module
public import I3_276.Literal
public import Turing.Logic.History
public import Turing.Theory.I3.ArithmeticSoundness
public import Turing.Machine.Packed
public import Turing.Machine.Simulation

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

open Turing

namespace I3_276.Shared

namespace Theory

open Turing.Logic.FirstOrder

abbrev ZFAxiom := Turing.Theory.ZF.Axiom
abbrev choiceAxiom := Turing.Logic.Membership.choiceAxiom
abbrev i3Axiom := Turing.Theory.I3.i3Axiom

/-- The axioms of ZF together with Choice and I3. -/
abbrev Axiom := ZFCI3Axiom
abbrev Provable := ZFCI3Provable
abbrev Consistent := ZFCI3Consistent
abbrev Model {V : Type} (E : V → V → Prop) := ZFCI3Model E
abbrev ArithmeticSigma1Sound := Turing.Theory.I3.ArithmeticSigma1Sound.{0}

end Theory

open Turing.Machine.Packed (blank)
open Turing.Logic.FirstOrder

namespace Internal

open Turing.Logic.FirstOrder.Internal
open Turing.SetTheory.Arithmetic

variable {V : Type} (E : V → V → Prop)

def LiteralStep (s t : Configuration V) : Prop :=
  ∃ q : Fin 276, Numeral E q.val s.state ∧ ∃ read : Bool,
    let row := literal[2 * q.val + (if read then 1 else 0)]?.getD 0
    Move E read (row / 2 % 2 == 1) (row % 2 == 1) (row / 4) s t

/-- An internal finite history of the exact 276-state machine. Its length
and entries may be nonstandard in a model of ZFC + I3. -/
def Halts : Prop :=
  ∃ n domain history zero start finish,
    NatObject E n ∧ Succ E n domain ∧ FunctionOn E history domain ∧ Empty E zero ∧
      ConfigurationCode E ⟨zero, zero, zero⟩ start ∧ At E history zero start ∧
      At E history n finish ∧
      (∃ final, ConfigurationCode E final finish ∧ Numeral E 276 final.state) ∧
      ∀ i, E i n → ∃ next s t before after, Succ E i next ∧
        At E history i before ∧ At E history next after ∧
        ConfigurationCode E s before ∧ ConfigurationCode E t after ∧ LiteralStep E s t

end Internal

/-- A closed set-theoretic sentence for halting of the 276-state machine. -/
def RepresentsHalting (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Theory.Model E →
    ∀ env : Nat → V, eval E H env ↔ Internal.Halts E

/-- Conditional independence for the literal 276-state machine on a blank tape. -/
def ExactClaim : Prop :=
  ∃ H : Formula, RepresentsHalting H ∧
    (Theory.Consistent → ¬ Turing.PartialRun.Halts (Turing.Machine.Packed.step machine) blank ∧ ¬ Theory.Provable (Neg H)) ∧
    (Theory.ArithmeticSigma1Sound → ¬ Theory.Provable H ∧ ¬ Theory.Provable (Neg H))

/-- The conditional independence proposition for the literal I3-276 machine. -/
abbrev IndependenceChallenge : Prop := ExactClaim

end I3_276.Shared
