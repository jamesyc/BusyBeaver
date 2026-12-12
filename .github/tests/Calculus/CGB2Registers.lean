module
import Turing.Calculus.CGB2.Registers

open Turing.Calculus.CGB2

-- Logical roles place into any caller register domain, including larger universes.
universe u v
example {Reg : Type u} [DecidableEq Reg] (placement : Turing.Store.Placement RegisterRole Reg)
    (covers : placement.Covers) (state : Registers (Type v)) (next : Type v) :
    Turing.Store.set (placement.assembleTotal covers state.get) (placement.encode .top) next =
      placement.assembleTotal covers (state.set .top next).get :=
  Registers.assembleTotal_set placement covers .top state next
