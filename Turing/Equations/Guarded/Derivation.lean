module
public import Turing.Equations.Guarded.Signature

/-! Ground derivability from a supplied list of guarded equation templates. -/
@[expose] public section

namespace Turing.Equational

open Turing.Rewriting Turing.Equations.Guarded.Templates

/-- Equational closure under context and substitutions guarded at the fourth slot. -/
inductive DerivesFrom (rules : List Equation) : RawTerm → RawTerm → Prop where
  | refl (t : RawTerm) : DerivesFrom rules t t
  | symm {s t : RawTerm} : DerivesFrom rules s t → DerivesFrom rules t s
  | trans {r s t : RawTerm} : DerivesFrom rules r s → DerivesFrom rules s t → DerivesFrom rules r t
  | instanceOf {eq : Equation} (listed : eq ∈ rules) (values : Fin 4 → RawTerm)
      (safe : Guarded (values 3)) : DerivesFrom rules (eq.1.instantiate values) (eq.2.instantiate values)
  | context (ctx : RawContext) {s t : RawTerm} : DerivesFrom rules s t → DerivesFrom rules (ctx.fill s) (ctx.fill t)

end Turing.Equational
