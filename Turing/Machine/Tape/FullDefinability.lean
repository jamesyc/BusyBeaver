module
public import Turing.Machine.Tape.ModelDefinability
public import Turing.Arithmetic.FullDefinability

open Turing.Encoding.Bits
@[expose] public section

namespace Turing.Machine.Tape.Model
open Turing.ArithmeticMachine Turing.ArithmeticModel
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem word_fully_definable {n : Nat} (xs : List Atom)
    (vals : Nat → (Fin n → M) → M)
    (defined : ∀ i, Language.DefinableFunction ℒₒᵣ (vals i)) :
    Language.DefinableFunction ℒₒᵣ (fun v : Fin n → M => word (fun i => vals i v) xs) := by
  induction xs with
  | nil => exact .const 0
  | cons a xs ih =>
    cases a with
    | bit b =>
      letI : ℒₒᵣ-function₁ (pushBit (M := M) b) := sigma_definable (pushBit_definable b)
      exact Language.DefinableFunction₁.comp (F := pushBit b) ih
    | rep i =>
      letI : ℒₒᵣ-function₂ (repeatBit (M := M) true) := sigma_definable (n := 1) (by infer_instance)
      exact Language.DefinableFunction₂.comp (F := repeatBit true) (defined i) ih

end Turing.Machine.Tape.Model
