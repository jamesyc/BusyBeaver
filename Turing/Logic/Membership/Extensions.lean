module
public import Turing.Logic.Membership.Deduction
public import Turing.Logic.Membership.TheorySemantics
@[expose] public section

namespace Turing.Logic.Membership.Theory

/-- A package may contain one sentence, a schema, or another theory. -/
def extend (base extra : Theory) : Theory := fun p => base p ∨ extra p

theorem derives_base {base extra : Theory} {p : Formula} (h : base.Derives p) :
    (extend base extra).Derives p := h.mono fun _ => Or.inl

theorem derives_extra {base extra : Theory} {p : Formula} (h : extra.Derives p) :
    (extend base extra).Derives p := h.mono fun _ => Or.inr

theorem models_extend_iff {V : Type u} (base extra : Theory) (E : V → V → Prop) :
    (extend base extra).Models E ↔ base.Models E ∧ extra.Models E :=
  ⟨fun h => ⟨fun p hp => h p (.inl hp), fun p hp => h p (.inr hp)⟩,
    fun h p hp => hp.elim (h.1 p) (h.2 p)⟩

theorem derives_adjoin_iff {base : Theory} {σ p : Formula} :
    (extend base (· = σ)).Derives p ↔ (base.add σ).Derives p :=
  ⟨fun h => h.mono fun _ hp => hp.symm, fun h => h.mono fun _ hp => hp.symm⟩

end Turing.Logic.Membership.Theory
