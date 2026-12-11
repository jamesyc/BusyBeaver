module
public import Turing.Calculus.CGB2.Named.Debruijn.Deduction
public import Turing.Calculus.CGB2.Named.Closure
public import Turing.Logic.Completeness
public import Turing.Logic.Membership.Equality

open Turing.Logic.Membership
@[expose] public section

namespace Turing.Calculus.CGB2.Named.Debruijn
open Turing.ClassicalProof.Named

/-- The closed de Bruijn sentences provable in a given named theory. -/
def SentenceTheory (Ax : FOFormula → Prop) (p : Turing.Logic.Membership.Formula) : Prop :=
  Turing.Logic.Membership.Closed p ∧ ND Ax [] (encode id p)

/-- Consistency is transferred by translating a finite deduction, including
every quantifier rule, rather than by identifying two consistency predicates. -/
theorem sentenceTheory_consistent {Ax : FOFormula → Prop} (consistent : ¬ND Ax [] .bot) :
    Turing.Logic.Membership.Theory.Consistent (SentenceTheory Ax) := by
  rintro ⟨Γ, axioms, proof⟩
  obtain ⟨B, compile⟩ := compile (Ax := Ax) proof
  have translated := compile (fun _ => B) (fun _ => Nat.le_refl _)
  apply consistent
  apply context_map (proof := translated)
  intro q hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  obtain ⟨closed, proof⟩ := axioms p hp
  simpa only [encode_closed p closed (fun _ => B) id] using proof

theorem sentenceTheory_equality (Ax : FOFormula → Prop) :
    Turing.Logic.Membership.Theory.EqualityDerivations (SentenceTheory Ax) := by
  apply Theory.EqualityDerivations.of_axioms
  · refine ⟨by simp [Turing.Logic.Membership.Closed, Turing.Logic.Membership.Bound, Turing.Logic.Membership.fixedRefl], ?_⟩
    change ND Ax [] (.all 0 (.eq 0 0))
    exact .allI (by simp) (.eqRefl 0)
  · refine ⟨by simp [Turing.Logic.Membership.Closed, Turing.Logic.Membership.Bound, Turing.Logic.Membership.fixedSym], ?_⟩
    change ND Ax [] (.all 1 (.all 0 (.imp (.eq 1 0) (.eq 0 1))))
    exact .allI (by simp) (.allI (by simp) (.impI (ND.eqSymm ND.hyp0)))
  · refine ⟨by simp [Turing.Logic.Membership.Closed, Turing.Logic.Membership.Bound, Turing.Logic.Membership.fixedTrans], ?_⟩
    change ND Ax [] (.all 2 (.all 1 (.all 0 (.imp (.eq 2 1) (.imp (.eq 1 0) (.eq 2 0))))))
    exact .allI (by simp) (.allI (by simp) (.allI (by simp)
      (.impI (.impI (ND.eqTrans' ND.hyp1 ND.hyp0)))))
  · refine ⟨by simp [Turing.Logic.Membership.Closed, Turing.Logic.Membership.Bound, Turing.Logic.Membership.fixedEqElem], ?_⟩
    change ND Ax [] (.all 3 (.all 2 (.all 1 (.all 0
      (.imp (.eq 3 1) (.imp (.eq 2 0) (.imp (.mem 3 2) (.mem 1 0))))))))
    exact .allI (by simp) (.allI (by simp) (.allI (by simp) (.allI (by simp)
      (.impI (.impI (.impI (ND.eqMemRE ND.hyp1 (ND.eqMemLE ND.hyp2 ND.hyp0))))))))

theorem countable_sentence_model {Ax : FOFormula → Prop} (consistent : ¬ND Ax [] .bot) :
    ∃ (V : Type) (mem : V → V → Prop), Nonempty (Turing.Logic.FirstOrder.Expanded.Listing V) ∧
      ∀ p, SentenceTheory Ax p → ∀ s : Nat → V, Turing.Logic.Membership.eval mem p s :=
  Turing.Logic.Membership.Theory.countable_model_of_consistency (SentenceTheory Ax)
    (sentenceTheory_consistent consistent) (fun _ h => h.1) (sentenceTheory_equality Ax)

/-- Countable model existence for the actual named calculus. The construction
uses a proved syntax roundtrip and the shared de Bruijn Henkin theorem. -/
theorem countable_named_model {Ax : FOFormula → Prop} (consistent : ¬ND Ax [] .bot) :
    ∃ (V : Type) (mem : V → V → Prop), Nonempty (Turing.Logic.FirstOrder.Expanded.Listing V) ∧
      ∀ p, Ax p → ∀ s : Nat → V, Turing.Calculus.CGB2.Named.Semantics.eval mem p s := by
  obtain ⟨V, mem, listing, model⟩ := countable_sentence_model consistent
  refine ⟨V, mem, listing, fun p hp s => ?_⟩
  obtain ⟨q, closed, proof, meaning⟩ := closed_translation (Ax := Ax) (p := p) (.ax hp)
  exact meaning V mem s (model q ⟨closed, proof⟩ s)

end Turing.Calculus.CGB2.Named.Debruijn
