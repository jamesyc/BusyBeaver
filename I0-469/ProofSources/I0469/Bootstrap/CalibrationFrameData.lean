module
public import I0469.Bootstrap.Checkpoints

@[expose] public section
namespace PalomarI0469

def calibratedWord : List Bool := [false, true, false, false]
def calibratedGap : Nat := 127
def calibratedBank : List Nat := List.replicate 132 0 ++ [1] ++ List.replicate 63 0 ++ [1] ++ List.replicate 3 0 ++ [3]
def initialGap : Nat := 19
def initialBank : List Nat := List.replicate 132 0 ++ [1] ++ List.replicate 68 0

end PalomarI0469
