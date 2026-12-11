module
public import Turing.Logic.Membership.Deduction
public import Turing.Logic.Membership.TheorySemantics
@[expose] public section

namespace Turing.Logic.Membership.Theory

open Turing.Logic.AxiomSet (extend)

theorem derives_base {base extra : Theory} {p : Formula} (h : base.Derives p) :
    Derives (extend base extra) p := h.mono fun _ => Or.inl

theorem derives_extra {base extra : Theory} {p : Formula} (h : extra.Derives p) :
    Derives (extend base extra) p := h.mono fun _ => Or.inr

theorem models_extend_iff {V : Type u} (base extra : Theory) (E : V → V → Prop) :
    Models (extend base extra) E ↔ base.Models E ∧ extra.Models E :=
  ⟨fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem derives_adjoin_iff {base : Theory} {σ p : Formula} :
    Derives (extend base (· = σ)) p ↔ (base.add σ).Derives p :=
  ⟨fun h => h.mono fun _ hp => hp.symm, fun h => h.mono fun _ hp => hp.symm⟩

end Turing.Logic.Membership.Theory
