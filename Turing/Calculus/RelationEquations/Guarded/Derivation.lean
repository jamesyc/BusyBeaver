module
public import Turing.Calculus.RelationEquations.Guarded.Signature

/-! Ground derivability from a supplied list of guarded equation templates. -/
@[expose] public section

namespace Turing.Equational

open Turing.Rewriting Turing.Calculus.RelationEquations.Guarded.Templates

/-- Ground derivability for the four-slot table with its fourth-slot guard. -/
abbrev DerivesFrom := GuardedPattern.DerivesUnder admissible

namespace DerivesFrom

variable {rules : List Equation}

abbrev refl (t : RawTerm) : DerivesFrom rules t t := GuardedPattern.DerivesUnder.refl t
abbrev symm {s t} (h : DerivesFrom rules s t) : DerivesFrom rules t s := GuardedPattern.DerivesUnder.symm h
abbrev trans {r s t} (h : DerivesFrom rules r s) (k : DerivesFrom rules s t) : DerivesFrom rules r t :=
  GuardedPattern.DerivesUnder.trans h k
abbrev instanceOf {eq : Equation} (listed : eq ∈ rules) (values : Fin 4 → RawTerm)
    (safe : Guarded (values 3)) : DerivesFrom rules (eq.1.instantiate values) (eq.2.instantiate values) :=
  GuardedPattern.DerivesUnder.instanceOf listed values safe
abbrev context (ctx : RawContext) {s t : RawTerm} (step : DerivesFrom rules s t) :
    DerivesFrom rules (ctx.fill s) (ctx.fill t) :=
  GuardedPattern.DerivesUnder.context ctx step

end DerivesFrom

end Turing.Equational
