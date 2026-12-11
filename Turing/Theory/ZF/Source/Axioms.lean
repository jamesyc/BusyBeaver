module
public import Turing.Theory.ZF.Source.Schemas.Definitions
public import Turing.Theory.ZF.SchemaScope

open Turing.SetTheory.Axioms

open Turing.Logic.Membership
@[expose] public section
namespace Turing.SetTheory.Representation
open Turing.Logic.Membership
open Turing.Theory.ZF

theorem separationSchema_in_zfr (n : Nat) (p : Formula) (hp : Bound p (n + 1)) :
    Turing.Theory.ZF.Axiom (separationSchema n p) :=
  Or.inr (Or.inl ⟨n, p, hp, rfl⟩)

theorem replacementSchema_in_zfr (n : Nat) (p : Formula) (hp : Bound p (n + 2)) :
    Turing.Theory.ZF.Axiom (replacementSchema n p) :=
  Or.inr (Or.inr ⟨n, p, hp, rfl⟩)

end Turing.SetTheory.Representation
