module
public import Turing.Theory.I3.Model
public import Turing.Theory.I3.ZF
public import Turing.Theory.I3.ZFC
public import Turing.SetTheory.Membership.ZFC

open Turing.Logic.Membership
@[expose] public section

open Turing.Theory.I3

/-! Model consequences for the explicitly selected ZF and ZFC extensions. -/
namespace Turing.Theory.I3

open Turing.Logic.FirstOrder Turing.Logic.Membership

variable {V : Type u} {E : V → V → Prop}

theorem ZFI3Model.iff_zf_hasI3 (inh : Nonempty V) :
    ZFI3Model E ↔ ZFModel E ∧ Internal.HasI3 E :=
  Turing.Theory.I3.Membership.models_withI3_iff Turing.Theory.ZF.Axiom inh

theorem ZFCI3Model.toZFI3 (h : ZFCI3Model E) : ZFI3Model E :=
  fun p hp => h p (hp.elim Or.inl (fun e => .inr (.inr e)))

theorem ZFCI3Model.zfc (h : ZFCI3Model E) : ZFCModel E :=
  fun p hp env => h p (hp.elim Or.inl (fun e => Or.inr (Or.inl e))) env

theorem ZFCI3Model.has_i3 (h : ZFCI3Model E) (env : Nat → V) : Internal.HasI3 E :=
  UncheckedSetFormula.holds_i3.mp (h i3Axiom (Or.inr (Or.inr rfl)) env)

theorem zfI3_consistency_of_model {V : Type u} (E : V → V → Prop) (inhabited : Nonempty V)
    (model : ZFI3Model E) : ZFI3Consistent :=
  Turing.Logic.Membership.Theory.consistent_of_model E ZFI3Axiom inhabited model

theorem consistency_of_model {V : Type u} (E : V → V → Prop) (inhabited : Nonempty V)
    (model : ZFCI3Model E) : ZFCI3Consistent :=
  Turing.Logic.Membership.Theory.consistent_of_model E ZFCI3Axiom inhabited model


end Turing.Theory.I3
