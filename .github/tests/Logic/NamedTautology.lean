module
import Turing.ClassicalProof.Named.Tautology

open Turing.ClassicalProof.Named

example (A : FOFormula) (Ax : FOFormula → Prop) : ND Ax [] (.imp A A) := by taut
