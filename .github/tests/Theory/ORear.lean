module
import Turing.Theory.ZF.ORear.Equiconsistency

set_option warningAsError true in
assert_not_imported Turing.Theory.ZF.ORear.Internal.Refutation Turing.Theory.ZF.ORear.StandardSoundness

example : Turing.Calculus.CGB2.CGB2Inconsistent ↔ Turing.Calculus.ORear.ZFInconsistent :=
  Turing.Theory.ZF.ORear.nativeInconsistent_iff_zfInconsistent
