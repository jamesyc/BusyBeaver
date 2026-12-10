module
public import Turing.SetTheory.Membership.ZF
public import Turing.Logic.SatisfactionSemantics
@[expose] public section

namespace Turing.Logic.FirstOrder

def ZFCModel {V : Type u} (E : V → V → Prop) : Prop :=
  ∀ p, Axiom p ∨ p = choiceAxiom → ∀ env, eval E p env

namespace ZFCModel

variable {V : Type} {E : V → V → Prop}

variable (h : ZFCModel E)
include h

theorem zf : ZFModel E := fun p hp => h p (.inl hp)

theorem choice (env : Nat → V) (family : V) (nonempty : ∀ a, E a family → ∃ x, E x a) :
    ∃ f, Internal.FunctionOn E f family ∧
      ∀ x y, E x family → Internal.At E f x y → E y x := by
  have ax := h choiceAxiom (Or.inr rfl) env
  have own := (eval_congr_bound choiceAxiom choice_closed
    (t := SetFormula.assignment 0 env (env 0)) (fun i hi => by omega)).mp ax
  let p := SetFormula.every fun family =>
    SetFormula.implies (SetFormula.eachIn family fun x =>
      SetFormula.someIn x fun y => SetFormula.eq y y)
      (SetFormula.someSet fun f => SetFormula.both (SetFormula.functionOn f family)
        (SetFormula.eachIn family fun x => SetFormula.every fun y =>
          SetFormula.implies (SetFormula.graphValue f x y) (SetFormula.mem y x)))
  change SetFormula.holds E p 0 env (env 0) at own
  simp (disch := omega) only [p, SetFormula.holds_every, SetFormula.holds_implies, SetFormula.holds_eachIn,
    SetFormula.holds_someIn, SetFormula.holds_eq, SetFormula.holds_someSet, SetFormula.holds_both,
    SetFormula.holds_functionOn, SetFormula.holds_graphValue, SetFormula.holds_mem, SetFormula.assign_here,
    SetFormula.assign_earlier, and_true] at own
  obtain ⟨f, hf, value⟩ := own family nonempty
  exact ⟨f,hf,fun x y hx hy => value x hx y hy⟩

theorem extensional (env : Nat → V) : Internal.Extensional E :=
  h.zf.extensional env

theorem empty (env : Nat → V) : ∃ a, Internal.Empty E a :=
  h.zf.empty env

theorem pairing (env : Nat → V) (a b : V) : ∃ p, Internal.Pair E a b p :=
  h.zf.pairing env a b

theorem union (env : Nat → V) (a : V) :
    ∃ u, ∀ x, E x u ↔ ∃ y, E y a ∧ E x y :=
  h.zf.union env a

theorem power (env : Nat → V) (a : V) :
    ∃ u, ∀ x, E x u ↔ ∀ y, E y x → E y a :=
  h.zf.power env a

theorem omega (env : Nat → V) : ∃ w, Internal.Omega E w :=
  h.zf.omega env

theorem foundation (env : Nat → V) (a : V) (hasMember : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y x → ¬E y a :=
  h.zf.foundation env a hasMember

theorem separation_open {p : Formula} {n : Nat} (bound : Bound p (n + 1))
    (env : Nat → V) (source : V) :
    ∃ output, ∀ x, E x output ↔ E x source ∧ eval E p (pushValue env x) :=
  h.zf.separation_open bound env source

theorem replacement_open {p : Formula} {n : Nat} (bound : Bound p (n + 2))
    (env : Nat → V)
    (functional : ∀ x y z, eval E p (pushValue (pushValue env y) x) →
      eval E p (pushValue (pushValue env z) x) → y = z) (source : V) :
    ∃ output, ∀ y, E y output ↔ ∃ x, E x source ∧ eval E p (pushValue (pushValue env y) x) :=
  h.zf.replacement_open bound env functional source

theorem separation_binary {r : V → V → Prop}
    (definition : Expanded.Binary E (fun _ _ => False) r) (source anchor : V) :
    ∃ output, ∀ x, E x output ↔ E x source ∧ r x anchor :=
  h.zf.separation_binary definition source anchor

theorem replacement_binary {r : V → V → Prop}
    (definition : Expanded.Binary E (fun _ _ => False) r)
    (functional : ∀ x y z, r x y → r x z → y = z) (source : V) :
    ∃ output, ∀ y, E y output ↔ ∃ x, E x source ∧ r x y :=
  h.zf.replacement_binary definition functional source
end ZFCModel
end Turing.Logic.FirstOrder
