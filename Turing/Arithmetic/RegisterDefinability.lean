module
public import Turing.RegisterMachine.ModelArithmetic
@[expose] public section

/-! Definability follows the register interface, independently of the number
of registers and the program that uses them. -/

namespace Turing.Arithmetic.RegisterDefinability
open FirstOrder FirstOrder.Language Turing.Arithmetic.Model

variable {A : Type*} [L_arith.Structure A]

/-- Pack a coordinatewise definable finite register family. -/
theorem pack (hPA : A ⊨ PA) {n : Nat} {regs : A → Fin n → A}
    (defined : ∀ i, DefinableFun1 A (fun x => regs x i)) :
    DefinableFun1 A (fun x => packFinA A (regs x)) := by
  induction n with
  | zero => exact DefinableFun1.const (zeroA A)
  | succ n ih =>
    exact DefinableFun1.app2 (pa_definableFun2_cPair hPA) (defined 0)
      (ih (fun i => defined i.succ))

/-- Updating one fixed register preserves coordinatewise definability. -/
theorem update {Reg : Type*} [DecidableEq Reg] {regs : A → Reg → A}
    {value : A → A} (r : Reg)
    (defined : ∀ i, DefinableFun1 A (fun x => regs x i))
    (value_defined : DefinableFun1 A value) :
    ∀ i, DefinableFun1 A (fun x => Turing.Store.set (regs x) r (value x) i) := by
  intro i
  by_cases h : i = r
  · simpa only [Turing.Store.set, ite_eq_left h] using value_defined
  · simpa only [Turing.Store.set, ite_eq_right h] using defined i

end Turing.Arithmetic.RegisterDefinability
