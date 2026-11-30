module
public import I0469.Replay

@[expose] public section
namespace PalomarI0469
open BinaryTape

/-- Each checkpoint records an interval length and the configuration at its end. -/
abbrev Checkpoint := Nat × Packed

/-- Every successive interval of this checkpoint list is an exact run of the machine. -/
inductive ReplayChain (M : TMN) : Packed → List Checkpoint → Prop
  | done (start : Packed) : ReplayChain M start []
  | next {start finish : Packed} {steps : Nat} {rest : List Checkpoint}
      (interval : packedRun M steps start = some finish)
      (tail : ReplayChain M finish rest) :
      ReplayChain M start ((steps, finish) :: rest)

def endOfChain (start : Packed) : List Checkpoint → Packed
  | [] => start
  | (_, finish) :: rest => endOfChain finish rest

/-- Compose checked intervals into one uninterrupted run. -/
theorem ReplayChain.run {M : TMN} {start : Packed} {checkpoints : List Checkpoint}
    (checked : ReplayChain M start checkpoints) :
    packedRun M ((checkpoints.map Prod.fst).sum) start =
      some (endOfChain start checkpoints) := by
  induction checked with
  | done => rfl
  | next interval _ ih => exact join interval ih

end PalomarI0469
