module
import Turing.SetTheory.MembershipEndEmbedding

set_option warningAsError true in
assert_not_imported Foundation.FirstOrder.SetTheory.Basic.Misc Foundation.FirstOrder.SetTheory.ZF.ZF

open Turing.SetTheory

example {V : Type u} {W : Type v} [Membership V V] [Membership W W]
    (j : MembershipEndEmbedding V W) (a : V) (empty : ∀ x, x ∉ a) (z : W) :
    z ∉ j.toEmbedding a := j.image_empty_of a empty z

example {V : Type u} {W : Type v} {U : Type w}
    [Membership V V] [Membership W W] [Membership U U]
    (j : MembershipEndEmbedding V W) (k : MembershipEndEmbedding W U) :
    MembershipEndEmbedding V U := j.comp k
