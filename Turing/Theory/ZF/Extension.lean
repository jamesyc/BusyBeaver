module
public import Turing.Logic.Completeness
public import Turing.Logic.Membership.TheorySemantics
public import Turing.Theory.ZF.SchemaScope

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Theory.ZF
open Turing.Logic.FirstOrder

/-- Ordinary first-order ZF with one additional sentence. -/
def ExtensionAxiom (sentence : Formula) (p : Formula) : Prop := Axiom p ∨ p = sentence

def ExtensionConsistent (sentence : Formula) : Prop :=
  Turing.Logic.Membership.Theory.Consistent (ExtensionAxiom sentence)

theorem axiom_closed {p : Formula} (h : Axiom p) : Closed p := by
  rcases h with fixed | ⟨n, body, bound, rfl⟩ | ⟨n, body, bound, rfl⟩
  · exact fixed_closed fixed
  · exact separation_closed bound
  · exact replacement_closed bound

/-- Countable model existence for a consistent closed extension of ZF.
The proof uses the ordinary Henkin theorem and the actual ZF equality axioms. -/
theorem extension_model_of_consistency {sentence : Formula} (closed : Closed sentence)
    (consistent : ExtensionConsistent sentence) :
    ∃ (V : Type) (mem : V → V → Prop), Nonempty (Expanded.Listing V) ∧
      Model mem ∧ ∀ s : Nat → V, eval mem sentence s := by
  obtain ⟨V, mem, listing, model⟩ :=
    Theory.countable_model_of_consistency (ExtensionAxiom sentence) consistent
      (fun p hp => hp.elim axiom_closed (fun h => h ▸ closed))
      ⟨Or.inl (Or.inl (by simp [FixedAxiom])),
       Or.inl (Or.inl (by simp [FixedAxiom])),
       Or.inl (Or.inl (by simp [FixedAxiom])),
       Or.inl (Or.inl (by simp [FixedAxiom]))⟩
  exact ⟨V, mem, listing, fun p hp => model p (Or.inl hp), model sentence (Or.inr rfl)⟩

/-- If every inhabited ZF model satisfying the source sentence satisfies the target
sentence, consistency transfers from the source extension to the target extension. -/
theorem extensionConsistent_of_imp {source target : Formula} (closed : Closed source)
    (implies : ∀ {V : Type} (mem : V → V → Prop), Nonempty V → Model mem →
      ∀ s, eval mem source s → eval mem target s)
    (consistent : ExtensionConsistent source) : ExtensionConsistent target := by
  obtain ⟨V, mem, ⟨listing⟩, zf, sourceValid⟩ := extension_model_of_consistency closed consistent
  have inhabited : Nonempty V := ⟨listing.get 0⟩
  apply Turing.Logic.Membership.Theory.consistent_of_model mem (ExtensionAxiom target) inhabited
  intro p hp s
  rcases hp with h | rfl
  · exact zf p h s
  · exact implies mem inhabited zf s (sourceValid s)

/-- Equivalent closed sentences yield equiconsistent extensions of ZF. -/
theorem extensionConsistent_iff_of_eval_iff {p q : Formula} (hp : Closed p) (hq : Closed q)
    (same : ∀ {V : Type} (mem : V → V → Prop), Nonempty V → Model mem →
      ∀ s, eval mem p s ↔ eval mem q s) :
    ExtensionConsistent p ↔ ExtensionConsistent q :=
  ⟨extensionConsistent_of_imp hp (fun mem h zf s => (same mem h zf s).mp),
   extensionConsistent_of_imp hq (fun mem h zf s => (same mem h zf s).mpr)⟩

end Turing.Theory.ZF
