module
public import Turing.Theory.ZF.Axioms
public import Turing.SetTheory.Axioms.Semantics
public import Turing.Logic.NamedParameters
public import Turing.SetTheory.Membership.Formulas
public import Turing.Logic.SetGraphs

open Turing.SetTheory.Axioms

open Turing.Logic.Membership
open Turing.Theory.ZF
@[expose] public section

open Turing

namespace Turing.Logic.FirstOrder

/-- The ordinary membership theory, including only its pure schemas. -/
abbrev ZFModel {V : Type u} (E : V → V → Prop) := Turing.Theory.ZF.Model E

variable {V : Type} {E : V → V → Prop}

theorem allPrefix_elim {p : Formula} (n : Nat) (h : ∀ env, eval E (allPrefix n p) env) :
    ∀ env, eval E p env := by
  induction n with
  | zero => exact h
  | succ n ih =>
    apply ih
    intro env
    let tail := fun i => env (i + 1)
    have same : pushValue tail (env 0) = env := by
      funext i
      cases i <;> rfl
    exact same ▸ h tail (env 0)

namespace ZFModel

variable (h : ZFModel E)
include h

theorem extensional (env : Nat → V) : Internal.Extensional E := by
  have ax := h fixedExt (Or.inl (by simp [FixedAxiom])) env
  exact fun x y eq => ax x y (fun p => (eq p).mp) (fun p => (eq p).mpr)

theorem empty (env : Nat → V) : ∃ a, Turing.SetTheory.Arithmetic.Empty E a :=
  h fixedEmpty (Or.inl (by simp [FixedAxiom])) env

theorem pairing (env : Nat → V) (a b : V) : ∃ p, Turing.SetTheory.Arithmetic.Pair E a b p := by
  obtain ⟨p, hp⟩ := h fixedPair (Or.inl (by simp [FixedAxiom])) env a b
  exact ⟨p, fun x => ⟨(hp x).1,(hp x).2⟩⟩

theorem union (env : Nat → V) (a : V) :
    ∃ u, ∀ x, E x u ↔ ∃ y, E y a ∧ E x y := by
  obtain ⟨p, hp⟩ := h fixedUnion (Or.inl (by simp [FixedAxiom])) env a
  exact ⟨p,fun x => ⟨(hp x).1,(hp x).2⟩⟩

theorem power (env : Nat → V) (a : V) :
    ∃ u, ∀ x, E x u ↔ ∀ y, E y x → E y a := by
  obtain ⟨p, hp⟩ := h fixedPower (Or.inl (by simp [FixedAxiom])) env a
  exact ⟨p,fun x => ⟨(hp x).1,(hp x).2⟩⟩

theorem omega (env : Nat → V) : ∃ w, Turing.SetTheory.Arithmetic.Omega E w := by
  obtain ⟨w, data⟩ := h fixedOmega (Or.inl (by simp [FixedAxiom])) env
  refine ⟨w, ?_⟩
  simpa only [Turing.SetTheory.Arithmetic.Omega, Turing.SetTheory.Arithmetic.Inductive, Turing.SetTheory.Arithmetic.Empty, Turing.SetTheory.Arithmetic.Succ, iff_def, eval, pushValue] using data

theorem foundation (env : Nat → V) (a : V) (hasMember : ∃ x, E x a) :
    ∃ x, E x a ∧ ∀ y, E y x → ¬E y a :=
  h fixedFoundation (Or.inl (by simp [FixedAxiom])) env a hasMember

theorem separation_open {p : Formula} {n : Nat} (bound : Bound p (n + 1))
    (env : Nat → V) (source : V) :
    ∃ output, ∀ x, E x output ↔ E x source ∧ eval E p (pushValue env x) := by
  have ax := h (separationSchema n p) (Or.inr (Or.inl ⟨n,p,bound,rfl⟩))
  exact (Turing.SetTheory.Axioms.eval_separation p env).mp (allPrefix_elim n ax env) source

theorem replacement_open {p : Formula} {n : Nat} (bound : Bound p (n + 2))
    (env : Nat → V)
    (functional : ∀ x y z, eval E p (pushValue (pushValue env y) x) →
      eval E p (pushValue (pushValue env z) x) → y = z) (source : V) :
    ∃ output, ∀ y, E y output ↔ ∃ x, E x source ∧ eval E p (pushValue (pushValue env y) x) := by
  have ax := h (replacementSchema n p) (Or.inr (Or.inr ⟨n,p,bound,rfl⟩))
  exact (Turing.SetTheory.Axioms.eval_replacement p env).mp (allPrefix_elim n ax env) functional source

theorem separation_binary {r : V → V → Prop}
    (definition : Expanded.Binary E (fun _ _ => False) r) (source anchor : V) :
    ∃ output, ∀ x, E x output ↔ E x source ∧ r x anchor := by
  obtain ⟨n,p,parameters,scope,meaning⟩ := Expanded.lower_binary E definition source
  obtain ⟨target, contents⟩ := h.separation_open (n := n + 1) scope (pushValue parameters anchor) source
  exact ⟨target, fun x => (contents x).trans (and_congr_right fun _ => meaning x anchor)⟩

theorem replacement_binary {r : V → V → Prop}
    (definition : Expanded.Binary E (fun _ _ => False) r)
    (functional : ∀ x y z, r x y → r x z → y = z) (source : V) :
    ∃ output, ∀ y, E y output ↔ ∃ x, E x source ∧ r x y := by
  obtain ⟨n,p,parameters,scope,meaning⟩ := Expanded.lower_binary E definition source
  obtain ⟨target, contents⟩ := h.replacement_open scope parameters
    (fun x y z hy hz => functional x y z ((meaning x y).mp hy) ((meaning x z).mp hz)) source
  exact ⟨target, fun y => (contents y).trans (exists_congr fun x => and_congr_right fun _ => meaning x y)⟩

theorem operations (env : Nat → V) : Turing.SetTheory.Membership.Operations E :=
  ⟨h.extensional env, h.empty env, h.pairing env, h.power env, h.union env⟩

theorem schemas : Turing.SetTheory.Membership.Schemas E (Expanded.Binary E (fun _ _ => False)) :=
  ⟨fun _ => h.separation_binary, fun _ => h.replacement_binary⟩

open Turing.SetTheory.Membership in
theorem pureSchemas :
    Schemas E (PureBinary E) := by
  have parameters (params : List V) (source x y : V) (i : Nat) (hi : i < params.length) :
      pushValue (pushValue (fun j => params[j]?.getD source) y) x (2 + i) = params[i] := by
    rw [Nat.add_comm]
    change params[i]?.getD source = params[i]
    simp [List.getElem?_eq_getElem hi]
  constructor
  · rintro r ⟨params, p, bound, meaning⟩ source anchor
    obtain ⟨t, ht⟩ := h.separation_open (n := params.length + 1) bound
      (pushValue (fun i => params[i]?.getD source) anchor) source
    exact ⟨t, fun x => (ht x).trans (and_congr_right fun _ => meaning _ (parameters params source x anchor))⟩
  · rintro r ⟨params, p, bound, meaning⟩ functional source
    let env := fun i : Nat => params[i]?.getD source
    have hr (x y : V) : eval E p (pushValue (pushValue env y) x) ↔ r x y :=
      meaning _ (parameters params source x y)
    obtain ⟨t, ht⟩ := h.replacement_open bound env
      (fun x y z hy hz => functional x y z ((hr x y).mp hy) ((hr x z).mp hz)) source
    exact ⟨t, fun y => (ht y).trans (exists_congr fun x => and_congr_right fun _ => hr x y)⟩

end ZFModel

end Turing.Logic.FirstOrder
