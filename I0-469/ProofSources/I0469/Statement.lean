module
public import I0469.Bootstrap
public import I0469.TapeEncoding

@[expose] public section
namespace PalomarI0469
open BinaryTape

/-- Shape of the exact table and the two blank-run checkpoints, including
the head-relative contents of the entire tape at each endpoint. -/
def LoaderClaim : Prop :=
  workingStates = 469 ∧
  (∀ q b, (machine q b).isSome = true ↔ q < 469) ∧
  (∀ q b, (machine q b).all (fun row => row.2.2 ≤ 469) = true) ∧
  (∀ q b, (machine q b).any (fun row => row.2.2 == 469) = true ↔ q = 145 ∧ b = true) ∧
  (run machine 39753 blank).map pack = some loaderExit ∧
  (run machine 1005660 blank).map pack = some calibrationExit ∧
  loaderExit.1 = root ∧ calibrationExit.1 = root

end PalomarI0469
