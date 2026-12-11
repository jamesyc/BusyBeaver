module
public import Turing.Theory.ZF.Source.Schemas.Definitions

open Turing.Logic.Membership
@[expose] public section
namespace Turing.SetTheory.Representation
open Turing.Logic.Membership
open Turing.Theory.ZF

theorem _root_.Turing.Theory.ZF.Axiom.closed {p : Formula} (h : Turing.Theory.ZF.Axiom p) : Bound p 0 := by
  rcases h with h | ⟨n, body, hb, rfl⟩ | ⟨n, body, hb, rfl⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [fixedRefl, fixedSym, fixedTrans, fixedEqElem, fixedExt, fixedEmpty,
        fixedPair, fixedUnion, fixedPower, fixedOmega, fixedFoundation, Bound]
  · exact separationSchema_closed n body hb
  · exact replacementSchema_closed n body hb

theorem separationSchema_in_zfr (n : Nat) (p : Formula) (hp : Bound p (n + 1)) :
    Turing.Theory.ZF.Axiom (separationSchema n p) :=
  Or.inr (Or.inl ⟨n, p, hp, rfl⟩)

theorem replacementSchema_in_zfr (n : Nat) (p : Formula) (hp : Bound p (n + 2)) :
    Turing.Theory.ZF.Axiom (replacementSchema n p) :=
  Or.inr (Or.inr ⟨n, p, hp, rfl⟩)

end Turing.SetTheory.Representation
