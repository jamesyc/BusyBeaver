module
public import I0469.Literal

@[expose] public section
namespace PalomarI0469
open BinaryTape

/-- The rehomed, unmerged S32 reference in released numbering, with
the restored node_16.0 numbered 470. -/
def unmerged (q : Nat) (b : Bool) : Option (Bool × Bool × Nat) :=
  if q = 470 then
    if b then some (false, false, 40) else some (false, true, 55)
  else if b then
    if q = 39 then some (true, true, 74)
    else if q = 30 then some (true, true, 470)
    else machine q b
  else machine q b

end PalomarI0469
