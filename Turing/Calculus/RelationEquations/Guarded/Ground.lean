module
public import Turing.Calculus.RelationEquations.Guarded.TermAlgebra
public import Turing.Calculus.RelationEquations.Guarded.Derivation
@[expose] public section

open Turing.Rewriting

namespace Turing.Equational

open Turing.Calculus.RelationEquations.Guarded.Templates

/-- Ground derivability for the ten equations of the guarded calculus. -/
abbrev Derives := DerivesFrom equations

namespace Derives
abbrev refl (t : RawTerm) : Derives t t := DerivesFrom.refl t
abbrev symm {s t} (h : Derives s t) : Derives t s := DerivesFrom.symm h
abbrev trans {r s t} (h : Derives r s) (k : Derives s t) : Derives r t := DerivesFrom.trans h k
abbrev instanceOf {eq : Equation} (listed : eq ∈ equations) (values : Fin 4 → RawTerm)
    (safe : Guarded (values 3)) : Derives (eq.1.instantiate values) (eq.2.instantiate values) :=
  DerivesFrom.instanceOf listed values safe
abbrev context (ctx : RawContext) {s t} (h : Derives s t) : Derives (ctx.fill s) (ctx.fill t) :=
  DerivesFrom.context ctx h
end Derives

theorem Derives.sound {A : Type} {M : NativeAlgebra A} (model : M.Models) {s t : RawTerm}
    (h : Derives s t) : M.evalRaw s = M.evalRaw t := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i₁ i₂ => exact i₁.trans i₂
  | instanceOf listed _ safe => exact model.ground listed _ safe
  | context ctx _ ih =>
    induction ctx with
    | hole => exact ih
    | app tag before nested after ihCtx =>
      simp only [RawContext.fill, NativeAlgebra.evalRaw, RawTerm.fold_app, List.map_append,
        List.map_cons, NativeAlgebra.evalRaw] at ihCtx ⊢
      rw [ihCtx]

namespace Derives

def congruence : TermCongruence where
  r := Derives
  iseqv := ⟨refl, symm, trans⟩
  context := Derives.context

abbrev setoid := congruence.toSetoid
abbrev Classes := congruence.Classes
abbrev classOf := congruence.classOf
theorem class_eq_iff {s t} : classOf s = classOf t ↔ Derives s t := congruence.class_eq_iff

abbrev Application := TermCongruence.Application congruence
abbrev application := TermCongruence.application (c := congruence)
abbrev applyApp := TermCongruence.applyApp (c := congruence)
theorem applyApp_map (tag : Nat) (children before : List RawTerm) :
    applyApp tag (children.map classOf) before = classOf (.app tag (before ++ children)) :=
  congruence.applyApp_map tag children before

abbrev termAlgebra := congruence.termAlgebra
theorem operation_termAlgebra (tag : Nat) (args : List Classes) :
    termAlgebra.operation tag args = applyApp tag args [] :=
  congruence.operation_termAlgebra tag args
theorem evalRaw_termAlgebra (t : RawTerm) : termAlgebra.evalRaw t = classOf t :=
  congruence.evalRaw_termAlgebra t

theorem models_termAlgebra : termAlgebra.Models := by
  apply NativeAlgebra.models_of_raw
  intro eq listed a b c d safe
  induction a using Quotient.inductionOn with | _ a =>
  induction b using Quotient.inductionOn with | _ b =>
  induction c using Quotient.inductionOn with | _ c =>
  let values := NativeAlgebra.valuation a b c d
  have safe' : Guarded (values 3) := safe
  have valuation_eval : termAlgebra.evalRaw ∘ values =
      NativeAlgebra.valuation (classOf a) (classOf b) (classOf c) (termAlgebra.evalRaw d) := by
    funext i
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases cases with rfl | rfl | rfl | rfl <;> simp [values, NativeAlgebra.valuation,
      evalRaw_termAlgebra] <;> rfl
  have inst : termAlgebra.evalRaw (eq.1.instantiate values) =
      termAlgebra.evalRaw (eq.2.instantiate values) := by
    simpa only [evalRaw_termAlgebra] using class_eq_iff.mpr (instanceOf listed values safe')
  simpa only [NativeAlgebra.eval_instantiate, valuation_eval, classOf, TermCongruence.classOf] using inst

end Derives

/-- Equational completeness for the guarded syntax, before any interpretation
as membership relations. -/
theorem guarded_derives_iff (s t : RawTerm) :
    Derives s t ↔ ∀ (A : Type) (M : NativeAlgebra A), M.Models → M.evalRaw s = M.evalRaw t := by
  refine ⟨fun h _ _ model => h.sound model, fun h => Derives.class_eq_iff.mp ?_⟩
  simpa only [Derives.evalRaw_termAlgebra] using
    h _ Derives.termAlgebra Derives.models_termAlgebra

end Turing.Equational
