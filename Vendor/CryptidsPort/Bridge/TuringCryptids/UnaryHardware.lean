/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Cryptids.Zf173.Core.TuringMachine
public import Turing.RegisterMachine.Tape.UnaryHardware

/-! Unary arithmetic hardware checks on Cryptids machines. -/

@[expose] public section

namespace TuringCryptids.UnaryHardware

open ZfcIndependentTm
open Turing.RegisterMachine.UnaryProtocol (Hardware)

abbrev go {N : Nat} (write : Bool) : Turing.Dir → Fin N → Transition N
  | .left => Transition.go write .L
  | .right => Transition.go write .R

abbrev Checked {N R : Nat} (M : TM N) (hw : Hardware N R) : Prop :=
  hw.Checked M.trans go

def check {N R : Nat} (M : TM N) (hw : Hardware N R) : Bool :=
  hw.check M.trans go

theorem checked_of_check {N R : Nat} (M : TM N) (hw : Hardware N R)
    (h : check M hw = true) : Checked M hw :=
  hw.checked_of_check M.trans go h

end TuringCryptids.UnaryHardware
