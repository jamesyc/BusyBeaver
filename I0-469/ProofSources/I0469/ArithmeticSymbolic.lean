module
public import I0469.ArithmeticFormulaMacros
public import I0469.ArithmeticDerivation

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization (cantor cantorLeft cantorRight)
open I0451.Runtime (putRegister putRegister_overwrite)
open ArithmeticDerivation (modelTag)
open ArithmeticDerivation.ArithmeticValue (modelEval)
open SymbolicFormula (Bank Value put push step)
open FormulaMacros (Macro paramRank)

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def modelValues (s : Bank) (r : Fin 9 → V) : Fin 9 → V := fun i => modelEval r (s i)

@[simp] theorem modelValues_input (r : Fin 9 → V) : modelValues Value.input r = r := rfl

@[simp] theorem modelValues_put (s : Bank) (i : Fin 9) (v : Value) (r : Fin 9 → V) :
    modelValues (put s i v) r = putRegister (modelValues s r) i (modelEval r v) := by
  funext j
  by_cases same : j = i <;> simp [modelValues, put, putRegister, same]

@[simp] theorem modelValues_push (s : Bank) (r : Fin 9 → V) : modelValues (push s) r = savedRegisters (modelValues s r) := by
  simp only [push, modelValues_put, modelEval, savedRegisters, Nat.cast_zero] <;> rfl

private theorem symbolic_step {op : Macro} {s t : Bank} (runs : step op s = some t) (r : Fin 9 → V) :
    formulaMacro op (modelValues s r) = modelValues t r := by
  cases op with
  | literal _ | param _ | clear _ =>
    simp only [step] at runs
    have same := Option.some.inj runs
    subst t
    simp only [formulaMacro, modelValues_put, modelValues_push, modelEval, emittedRegisters, Nat.cast_zero] <;> rfl
  | bump i =>
    cases value : s (paramRank i) <;> simp [step, value] at runs
    subst t
    simp [formulaMacro, modelValues, value, modelEval, Nat.cast_succ]
  | combine tag =>
    cases value : s 2 <;> simp [step, value] at runs
    rename_i head tail
    subst t
    have stored : modelValues s r 2 = cantor (modelEval r head) (modelEval r tail) := by
      simp [modelValues, value, modelEval]
    simp only [formulaMacro, consRegisters, modelValues_put, modelEval, stored,
      I0451.Arithmetization.cantorLeft_pair, I0451.Arithmetization.cantorRight_pair,
      I0451.Runtime.putRegister_at, putRegister_overwrite, modelTag]
    all_goals rfl

/-- A checked symbolic constructor word evaluates to the same formulas
in every arithmetic model, without evaluating their numeric codes. -/
theorem formulaRun_symbolic {ops : List Macro} {s t : Bank}
    (resolved : SymbolicFormula.run ops s = some t) (r : Fin 9 → V) :
    formulaRun ops (modelValues s r) = modelValues t r := by
  induction ops generalizing s with
  | nil => exact congrArg (fun bank => modelValues bank r) (Option.some.inj resolved)
  | cons op rest ih =>
    simp only [SymbolicFormula.run] at resolved
    obtain ⟨mid, one, more⟩ := Option.bind_eq_some_iff.mp resolved
    exact (congrArg (formulaRun rest) (symbolic_step one r)).trans (ih more)

end PalomarI0469.ArithmeticMachine
