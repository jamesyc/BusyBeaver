module
import Turing.Arithmetic.Presentation.EnumeratedTheory

set_option warningAsError true in
assert_not_imported Turing.Calibration.Interpretation.CraigPadding
  Turing.Calibration.Interpretation.EnumeratedTheory

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open Turing.Arithmetic.Craig

noncomputable example (L : Language) [L.Encodable] [L.LORDefinable] (enumerates : 𝚺ᴬ₁.Semisentence 1) :
    (enumeratedTheory enumerates L).Δ₁ := inferInstance
