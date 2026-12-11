module
public import Turing.Theory.I3.Axiom
public import Turing.Logic.ModelOperations
public import Turing.Logic.Soundness
public import Turing.Logic.Membership.TheorySemantics

/-! Semantics of the I₃ sentence over a chosen base theory. -/

@[expose] public section

namespace Turing.Logic.FirstOrder.Internal
variable {V : Type u} (E : V → V → Prop)

def HasI3 : Prop :=
  ∃ w height stage embedding, Omega E w ∧ RankLike E height stage ∧ Inductive E height ∧
    FunctionInto E embedding stage stage ∧
    (∃ x y, E x stage ∧ E y stage ∧ At E embedding x y ∧ x ≠ y) ∧
    ElementaryOnRank E w stage embedding

end Turing.Logic.FirstOrder.Internal

namespace Turing.Logic.FirstOrder.SetFormula
variable {V : Type u} {E : V → V → Prop} {env : Nat → V}

set_option maxHeartbeats 1500000 in
theorem holds_i3 :
    eval E i3Axiom env ↔ Internal.HasI3 E := by
  let body : SetFormula := someSet fun w => someSet fun height => someSet fun stage => someSet fun embedding =>
    allOf [omegaSet w, rank height stage, inductiveSet height, functionInto embedding stage stage,
      someIn stage fun x => someIn stage fun y => both (graphValue embedding x y) (neg (eq x y)),
      elementaryOnRank w stage embedding]
  have semantics : holds E body 0 env (env 0) ↔ Internal.HasI3 E := by
    simp (disch := omega) only [body, allOf, holds_someSet, holds_both, holds_omegaSet, holds_rank, holds_inductiveSet,
      holds_functionInto, holds_someIn, holds_graphValue, holds_neg, holds_eq, holds_elementaryOnRank,
      holds_falsity, not_false_eq_true, and_true, assign_here, assign_earlier, Internal.HasI3]
    constructor
    · rintro ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, hx, y, hy, value, ne⟩, elementarity⟩
      exact ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, y, hx, hy, value, ne⟩, elementarity⟩
    · rintro ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, y, hx, hy, value, ne⟩, elementarity⟩
      exact ⟨w, a, s, f, omega, rank, limit, funIn, ⟨x, hx, y, hy, value, ne⟩, elementarity⟩
  exact (eval_congr_bound i3Axiom i3_closed (t := assignment 0 env (env 0)) (fun i hi => by omega)).trans semantics

end Turing.Logic.FirstOrder.SetFormula

namespace Turing.Theory.I3

open Turing.Logic.FirstOrder

variable {V : Type u} {E : V → V → Prop}

/-- The semantic contribution of I₃ is independent of the chosen base theory. -/
theorem models_withI3_iff (base : Turing.Logic.Membership.Theory) (inh : Nonempty V) :
    Turing.Logic.Membership.Theory.Models (withI3 base) E ↔
      base.Models E ∧ Internal.HasI3 E := by
  constructor
  · intro model
    obtain ⟨v⟩ := inh
    exact ⟨fun p hp => model p (.inl hp),
      SetFormula.holds_i3.mp (model _ (.inr rfl) (fun _ => v))⟩
  · rintro ⟨model, embedding⟩ p (hp | rfl) s
    · exact model p hp s
    · exact SetFormula.holds_i3.mpr embedding

theorem ZFI3Model.iff_zf_hasI3 (inh : Nonempty V) :
    ZFI3Model E ↔ ZFModel E ∧ Internal.HasI3 E :=
  models_withI3_iff Turing.Theory.ZF.Axiom inh

theorem ZFCI3Model.toZFI3 (h : ZFCI3Model E) : ZFI3Model E :=
  fun p hp => h p (hp.elim Or.inl (fun e => .inr (.inr e)))

theorem ZFCI3Model.zfc (h : ZFCI3Model E) : ZFCModel E :=
  fun p hp env => h p (hp.elim Or.inl (fun e => Or.inr (Or.inl e))) env

theorem ZFCI3Model.has_i3 (h : ZFCI3Model E) (env : Nat → V) : Internal.HasI3 E :=
  SetFormula.holds_i3.mp (h i3Axiom (Or.inr (Or.inr rfl)) env)

theorem zfI3_consistency_of_model {V : Type u} (E : V → V → Prop) (inhabited : Nonempty V)
    (model : ZFI3Model E) : ZFI3Consistent :=
  Turing.Logic.Membership.Theory.consistent_of_model E ZFI3Axiom inhabited model

theorem consistency_of_model {V : Type u} (E : V → V → Prop) (inhabited : Nonempty V)
    (model : ZFCI3Model E) : ZFCI3Consistent :=
  Turing.Logic.Membership.Theory.consistent_of_model E ZFCI3Axiom inhabited model

end Turing.Theory.I3

namespace Turing.Logic.FirstOrder

export Turing.Theory.I3 (models_withI3_iff)

namespace ZFI3Model
export Turing.Theory.I3.ZFI3Model (iff_zf_hasI3)
end ZFI3Model

namespace ZFCI3Model
export Turing.Theory.I3.ZFCI3Model (toZFI3 zfc has_i3)
end ZFCI3Model

end Turing.Logic.FirstOrder
