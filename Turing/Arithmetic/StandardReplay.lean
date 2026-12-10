module
public import Turing.Arithmetic.StandardRun
@[expose] public section

namespace Turing.ArithmeticMachine

open Turing.Machine.Packed

variable {format : Turing.Machine.Packed.RowFormat}

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic

variable {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

theorem clock_cast (m : Machine format) (n c : Nat) :
    clock m (n : M) (c : M) =
      ((clock (M := Nat) m n c : Nat) : M) :=
  binary_value_cast (clockBlueprint m).resultDef
    (clock m) (clock m)
    (fun _ _ => (clock_eval _ _ _ _).mpr rfl)
    (clock_eval _) n c

theorem replay_of_run (m : Machine format) {n : Nat} {start stop : Configuration}
    (runTo : run m n start = some stop) :
    clock m (n : M) (encodeLiteral start : M) = (encodeLiteral stop : M) := by
  rw [clock_cast,clock_nat,totalRun_of_run _ runTo]

end Turing.ArithmeticMachine

namespace Turing.Machine.Packed.StandardRun
export Turing.ArithmeticMachine (totalStep totalRun clock_nat clock_cast replay_of_run haltsFromDef_nat)
end Turing.Machine.Packed.StandardRun
