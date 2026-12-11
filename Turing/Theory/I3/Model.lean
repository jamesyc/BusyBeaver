module
public import Turing.Theory.I3.Extension
public import Turing.Logic.SatisfactionSemantics
public import Turing.Logic.Membership.TheorySemantics

open Turing.Logic.Membership

/-! Semantics of the I₃ sentence over a chosen base theory. -/

@[expose] public section

open Turing.Theory.I3

namespace Turing.Logic.FirstOrder.Internal
open Turing.SetTheory.Arithmetic (Omega Inductive At)
variable {V : Type u} (E : V → V → Prop)

def HasI3 : Prop :=
  ∃ w height stage embedding, Omega E w ∧ RankLike E height stage ∧ Inductive E height ∧
    FunctionInto E embedding stage stage ∧
    (∃ x y, E x stage ∧ E y stage ∧ At E embedding x y ∧ x ≠ y) ∧
    InternallyElementaryOn E w stage embedding

end Turing.Logic.FirstOrder.Internal

namespace Turing.Logic.Membership.UncheckedSetFormula
variable {V : Type u} {E : V → V → Prop} {env : Nat → V}

set_option maxHeartbeats 1500000 in
theorem holds_i3 :
    eval E i3Axiom env ↔ Turing.Logic.FirstOrder.Internal.HasI3 E := by
  let body : UncheckedSetFormula := someSet fun w => someSet fun height => someSet fun stage => someSet fun embedding =>
    allOf [omegaSet w, rank height stage, inductiveSet height, functionInto embedding stage stage,
      someIn stage fun x => someIn stage fun y => both (graphValue embedding x y) (neg (eq x y)),
      internallyElementaryOn w stage embedding]
  have semantics : holds E body 0 env (env 0) ↔ Turing.Logic.FirstOrder.Internal.HasI3 E := by
    simp (disch := omega) only [body, allOf, holds_someSet, holds_both, holds_omegaSet, holds_rank, holds_inductiveSet,
      holds_functionInto, holds_someIn, holds_graphValue, holds_neg, holds_eq, holds_internallyElementaryOn,
      holds_falsity, not_false_eq_true, and_true, Turing.Store.get_set, Turing.Store.get_set_other, Turing.Logic.FirstOrder.Internal.HasI3]
    constructor
    · rintro ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, hx, y, hy, value, ne⟩, elementarity⟩
      exact ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, y, hx, hy, value, ne⟩, elementarity⟩
    · rintro ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, y, hx, hy, value, ne⟩, elementarity⟩
      exact ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, hx, y, hy, value, ne⟩, elementarity⟩
  exact (eval_congr_bound i3Axiom i3_closed (t := assignment 0 env (env 0)) (fun i hi => by omega)).trans semantics

end Turing.Logic.Membership.UncheckedSetFormula

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder

variable {V : Type u} {E : V → V → Prop}

/-- The semantic contribution of I₃ is independent of the chosen base theory. -/
theorem Membership.models_withI3_iff (base : Turing.Logic.Membership.Theory) (inh : Nonempty V) :
    Turing.Logic.Membership.Theory.Models (Membership.withI3 base) E ↔
      base.Models E ∧ Turing.Logic.FirstOrder.Internal.HasI3 E := by
  constructor
  · intro model
    obtain ⟨v⟩ := inh
    exact ⟨fun p hp => model p (.inl hp),
      UncheckedSetFormula.holds_i3.mp (model _ (.inr rfl) (fun _ => v))⟩
  · rintro ⟨model, embedding⟩ p (hp | rfl) s
    · exact model p hp s
    · exact UncheckedSetFormula.holds_i3.mpr embedding

end Turing.Theory.I3
