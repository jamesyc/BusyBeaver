module
public import I0469.ArithmeticSoundness
public import I0469.NativeEffectiveSet
public import Foundation.FirstOrder.Incompleteness.Consistency

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.Entailment FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open NativeInternalLogic (searchedTheory searched_refutation_iff)

/-- PA identifies the effective search theory's consistency with the
absence of a proof of the native contradiction code. -/
theorem pa_native_consistency_iff_searched :
    𝗣𝗔 ⊢ (∼ArithmeticDerivation.refutable.val) 🡘 searchedTheory.consistent.val := by
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro M _ _
  have consistency : searchedTheory.consistent.val.Evalb (![] : Fin 0 → M) ↔
      ¬ Bootstrapping.Provable searchedTheory (^⊥ : M) := by
    simpa only [Theory.Consistent, FirstOrder.Sentence.quote_falsum] using
      (consistent.defined (T := searchedTheory) (V := M))
  have raw : ArithmeticDerivation.refutable.val.Evalb (![] : Fin 0 → M) ↔
      Bootstrapping.Provable searchedTheory (^⊥ : M) :=
    (ArithmeticDerivation.refutable_eval (V := M)).trans searched_refutation_iff.symm
  simpa only [models_iff, Semiformula.Realize, LogicalConnective.HomClass.map_iff,
    LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.iff_eq, LogicalConnective.Prop.neg_eq,
    ← Semiformula.Evalb.eq_1] using (not_congr raw).trans consistency.symm

/-- Nonhalting entails consistency of the exact effective presentation
of the searched set theory, in PA's internal proof predicate. -/
theorem pa_nonhalting_implies_searched_consistency :
    𝗣𝗔 ⊢ (∼arithmeticHalting.val) 🡒 searchedTheory.consistent.val :=
  C_trans pa_nonhalting_implies_native_consistency (K_left pa_native_consistency_iff_searched)

/-- The literal arithmetic run and the searched consistency sentence
are equivalent in PA, including at internally nonstandard clocks. -/
theorem pa_nonhalting_iff_searched_consistency :
    𝗣𝗔 ⊢ (∼arithmeticHalting.val) 🡘 searchedTheory.consistent.val := by
  apply Arithmetic.complete.{0} 𝗣𝗔 _
  intro M _ _
  have halt : arithmeticHalting.val.Evalb (![] : Fin 0 → M) ↔
      Bootstrapping.Provable searchedTheory (^⊥ : M) :=
    (Iff.intro halt_implies_refutation refutation_implies_halt).trans searched_refutation_iff.symm
  have consistency : searchedTheory.consistent.val.Evalb (![] : Fin 0 → M) ↔
      ¬ Bootstrapping.Provable searchedTheory (^⊥ : M) := by
    simpa only [Theory.Consistent, FirstOrder.Sentence.quote_falsum] using
      (consistent.defined (T := searchedTheory) (V := M))
  simpa only [models_iff, Semiformula.Realize, LogicalConnective.HomClass.map_iff,
    LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.iff_eq, LogicalConnective.Prop.neg_eq,
    ← Semiformula.Evalb.eq_1] using (not_congr halt).trans consistency.symm

end PalomarI0469.ArithmeticMachine
