module
import Turing.Arithmetic.Interpretation

namespace InterpretationCheck

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.Arithmetic.Interpretation

/-- Positive naturals represent their predecessors. Zero is available in the
target as the marker and lies outside the interpreted domain. -/
def permissive : Interp ℒₒᵣ where
  mark := “e. e = 0”
  dom := “e x. 0 < x”
  eq := “e x y. x = y”
  lt := “e x y. x < y”
  zero := “e y. y = 1”
  one := “e y. y = 1+1”
  add := “e a b y. ⊤”
  mul := “e a b y. ∃ u v, a = u+1 ∧ b = v+1 ∧ y = (u*v)+1”

def project (x : DomainAt permissive (0 : Nat)) : Nat := x.val - 1

def point (n : Nat) : DomainAt permissive (0 : Nat) :=
  ⟨n + 1, by change 0 < n + 1; omega⟩

-- A valid pair of inputs cannot justify zero as the output of addition.
example : ¬ DomainReads permissive (0 : Nat) project := by
  intro reading
  obtain ⟨x, hx, _⟩ := (reading.add (point 0) (point 0) 0).mp (by simp [permissive])
  have positive := x.property
  change 0 < x.val at positive
  omega

end InterpretationCheck
