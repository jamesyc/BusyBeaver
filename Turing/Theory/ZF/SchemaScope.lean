module
public import Turing.SetTheory.Axioms.Scope
public import Turing.Theory.ZF.Axioms

open Turing.SetTheory.Axioms

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Theory.ZF

theorem fixed_closed {p : Formula} (h : FixedAxiom p) : Closed p := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact (checkBound_sound _ _).mp rfl

theorem Axiom.closed {p : Formula} (h : Axiom p) : Closed p := by
  rcases h with fixed | ⟨n, body, bound, rfl⟩ | ⟨n, body, bound, rfl⟩
  · exact fixed_closed fixed
  · exact separation_closed bound
  · exact replacement_closed bound

end Turing.Theory.ZF
