module

public import Mathlib.Computability.TuringMachine.Tape
public import Turing.Machine.PartialRun

/-!
# Binary machines with simultaneous write-and-move transitions

The current square has index zero in Mathlib's two-way infinite tape.
A transition reads that square, writes, and then moves one square.
An undefined entry is detected by the next call to `step`.
-/

@[expose] public section

namespace Turing.Machine.Binary

structure Action (Q : Type) where
  write : Bool
  direction : Turing.Dir
  next : Q
  deriving DecidableEq

/-- Construct a literal action after checking its natural-number destination. -/
def Action.checked {n : Nat} (write : Bool) (direction : Turing.Dir) (target : Nat)
    (valid : target < n := by decide) : Action (Fin n) :=
  ⟨write, direction, ⟨target, valid⟩⟩

structure Configuration (Q : Type) where
  state : Q
  tape : Turing.Tape Bool

abbrev Transition (Q : Type) := Q → Bool → Option (Action Q)

def step {Q : Type} (δ : Transition Q) (c : Configuration Q) :
    Option (Configuration Q) :=
  (δ c.state c.tape.head).map fun a =>
    ⟨a.next, (c.tape.write a.write).move a.direction⟩

/-- At time zero the initial configuration is present. Once absent it stays absent. -/
def execute {Q : Type} (δ : Transition Q) (start : Configuration Q) :
    Nat → Option (Configuration Q) :=
  Nat.rec (some start) (fun _ previous => previous.bind (step δ))

theorem execute_succ {Q : Type} (δ : Transition Q) (start : Configuration Q) (n : Nat) :
    execute δ start (n + 1) = (execute δ start n).bind (step δ) := rfl

/-- A finite run ends exactly when some transition in that run is undefined. -/
theorem execute_none_iff {Q : Type} (δ : Transition Q) (start : Configuration Q) (n : Nat) :
    execute δ start n = none ↔ ∃ m < n, ∃ c, execute δ start m = some c ∧
      δ c.state c.tape.head = none := by
  change Turing.PartialRun.advance (step δ) start n = none ↔ _
  rw [Turing.PartialRun.none_iff]
  simp only [execute, Turing.PartialRun.advance, step, Option.map_eq_none_iff]

end Turing.Machine.Binary
