module
import Turing.Search.Scheduler

set_option warningAsError true in
assert_not_imported Turing.Rewriting Turing.Encoding.Words Turing.Calculus.RelationEquations

open Turing.Search.Scheduler
open Turing.Machine.Simulation (Terminates)

-- Candidate zero and a nonnumeric initial goal require no trial.
example : next (0 : Nat) (· == 0) (fun _ _ => (none, 0)) (State.initial 0) = none := rfl
example : next "found" (· == "found") (fun _ _ => (none, 0)) (State.initial "found") = none := rfl

-- Failure is outside the candidate domain, including candidate zero.
example : evaluate (fun _ _ : Nat => (some 0, 0)) 0 (some 7) = (some 0, 0) := rfl
example : evaluate (fun _ _ : Nat => (some 0, 0)) 0 none = (none, 0) := rfl

example {Candidate : Type u} {initial : Candidate} {goal : Candidate → Bool}
    {edge : Candidate → Candidate → Prop} {trial : Nat → Candidate → Option Candidate × Nat}
    (bounded : ∀ old input, (trial input old).2 ≤ input)
    (sound : ∀ old input proposal, (trial input old).1 = some proposal → edge old proposal)
    (complete : ∀ {old proposal}, edge old proposal → ∀ tail,
      ∃ input, trial input old = (some proposal, tail)) :
    Terminates (next initial goal trial) (State.initial initial) ↔
      ∃ target, Relation.ReflTransGen edge initial target ∧ goal target = true :=
  terminates_iff (step := edge) bounded sound complete

#print axioms Turing.Search.Scheduler.terminates_iff
