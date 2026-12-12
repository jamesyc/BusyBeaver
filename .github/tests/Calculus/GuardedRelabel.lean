module
import Turing.Calculus.RelationEquations.Guarded.Dictionary.Derivation

set_option warningAsError true in
assert_not_imported Turing.Theory.I3.GuardedConsistency Turing.Calculus.RelationEquations.Guarded.Ground

open Turing.Rewriting Turing.Equational Turing.Calculus.RelationEquations.Guarded
open Turing.Calculus.RelationEquations.Guarded.Templates

private def rule : Equation := (.constant 7, .capture 3)

-- Supply a custom rule and its admissible substitution.
example (v : Fin 4 → RawTerm) (safe : Guarded (v 3)) :
    DerivesFrom [rule] (.app 7 []) (v 3) :=
  .instanceOf (eq := rule) (by simp) v safe

-- A different numbering can be used independently at every arity.
example (perm : Nat → Equiv.Perm Nat) (guard : ∀ a k, 3 ≤ perm a k ↔ 3 ≤ k)
    (s t : RawTerm) :
    DerivesFrom [Relabel.equation (fun a => perm a) rule]
      (Relabel.term (fun a => perm a) s) (Relabel.term (fun a => perm a) t) ↔
      DerivesFrom [rule] s t :=
  Relabel.derives_iff perm guard [rule] s t

-- A dictionary can reuse the same argument when every row draws its captures
-- from one entry. The relabeling transports the entry and rule together.
example {Word : Type} (fields : Word → Fin 4 → RawTerm) (perm : Nat → Equiv.Perm Nat)
    (s t : RawTerm) :
    Dictionary.ProvesFrom ([rule].map (Relabel.equation fun a => perm a))
      (fun w => Relabel.term (fun a => perm a) ∘ fields w)
      (Relabel.term (fun a => perm a) s) (Relabel.term (fun a => perm a) t) ↔
      Dictionary.ProvesFrom [rule] fields s t :=
  Dictionary.relabel_iff perm [rule] fields s t
