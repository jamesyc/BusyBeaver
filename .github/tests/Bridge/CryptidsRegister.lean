module
import TuringCryptids.RegisterMachine
import TuringCryptids.UnaryHardware
import TuringCryptids.CGB2

set_option warningAsError true in
assert_not_imported ZfThirdParty.Tree

open ZfcIndependentTm.VMCorrectness
open TuringCryptids.RegisterMachine

example {registers labels : Nat} (p : RMProg registers labels) (s : RMState registers labels) :
    RMHalts p s ↔ Turing.PartialRun.Halts (Turing.RegisterMachine.step (program p)) (state s) :=
  halts_iff p s

open ZfcIndependentTm

example {n r : Nat} (M : TM n) (hw : Turing.RegisterMachine.UnaryProtocol.Hardware n r)
    (checked : TuringCryptids.UnaryHardware.check M hw = true) :
    M.trans hw.copy0 false = Transition.go true .L hw.copy1 :=
  (TuringCryptids.UnaryHardware.checked_of_check M hw checked).copy0Off

example : Turing.Calculus.CGB2.CGB2Inconsistent ↔ ConjectureMachines.Zf173.Logic.CGB2Inconsistent :=
  TuringCryptids.CGB2.cGB2Inconsistent_iff
