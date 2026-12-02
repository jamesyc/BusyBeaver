module
public import ZF192Support.Machine.RegisterProgram.Projection

@[expose] public section
namespace M180.Calibration
open RegisterMachine.Source

/-- The prescribed contextual source seed in file order. -/
def sourceStart : ScalarState := ⟨21, fun r => if r = 0 then 3 else 0⟩

end M180.Calibration
