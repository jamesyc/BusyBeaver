module
import Turing.Arithmetic.Interpretation.DomainSemantics

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Formula.Coding
  Turing.Arithmetic.Interpretation.CodedRelational

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Turing.Arithmetic.Interpretation

variable {Target : Language} {ι : Interp Target} {W A : Type}
variable [Tarski.Structure Target W] [ORingStructure A]
variable {e : W} {pr : DomainAt ι e → A}

example (h : DomainReads ι e pr) (hi : Function.Injective pr) (x : DomainAt ι e) :
    h.faithfulEquiv hi x = pr x := rfl

example (h : DomainReads ι e pr) (s : Setoid (DomainAt ι e))
    (kernel : ∀ x y, s.r x y ↔ pr x = pr y) (x : DomainAt ι e) :
    h.quotientEquiv s kernel (Quotient.mk s x) = pr x := rfl

example (h : DomainReads ι e pr) (s : Setoid (DomainAt ι e))
    (kernel : ∀ x y, s.r x y ↔ pr x = pr y) (out : W) (x : DomainAt ι e) :
    W ⊧/![e, out, x.val] ι.eq ↔ ∃ w : DomainAt ι e, w.val = out ∧ s.r w x :=
  (h.eq out x).trans (DomainReads.quotient_represents s kernel out x)

example (h : DomainReads ι e pr) (x y : DomainAt ι e) (out : W)
    (outside : ¬ W ⊧/![e, out] ι.dom) : ¬ W ⊧/![e, x.val, y.val, out] ι.add := by
  intro graph
  obtain ⟨w, rfl, _⟩ := (h.add x y out).mp graph
  exact outside w.property

example (h : DomainReads ι e pr) (hi : Function.Injective pr) (x y : DomainAt ι e) :
    ∃! z : DomainAt ι e, W ⊧/![e, x.val, y.val, z.val] ι.add :=
  h.faithful_existsUnique hi (pr x + pr y) _ (h.add x y)
