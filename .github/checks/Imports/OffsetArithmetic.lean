module
import Turing.Arithmetic.Offset.StandardReplay

open Turing.Machine.Offset Turing.ArithmeticMachine.Offset
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

example : (haltsDef ⟨7⟩).val.Evalb (![] : Fin 0 → Nat) :=
  (haltsDef_nat ⟨7⟩).2 ⟨1, ⟨1, 0, 0⟩, by decide, by decide⟩

example {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {table : Table} {n : Nat} {c : Config}
    (ran : run table n (blank 0) = some c) :
    atTime table (n : M) = modelConfig c.state (c.left : M) (c.right : M) :=
  replay_of_run ran
