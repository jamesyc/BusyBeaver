module
public import I0469.RegisterTape

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

private structure IncrementRows (M : TMN) : Prop where
  scan : BankScanRows M incrementScan 77 95
  write : M 95 false = some (true, false, returnSuccess.entry)
  breakOne : M breakZero true = some (false, false, breakZero)

private theorem increment_rows :
    IncrementRows canonicalMachine ∧ IncrementRows unmerged := by
  constructor <;> constructor
  all_goals first | decide +kernel | (constructor <;> decide +kernel)

private theorem outward {M : TMN} (rows : IncrementRows M)
    (gap n : Nat) (ns : List Nat) (l r : List Bool) :
    Reach M (zc incrementScan l (List.replicate gap false ++ registerBlocks (n :: ns) ++ false :: r))
      (zl returnSuccess.entry ((registerBlocks (n :: ns)).reverse ++ List.replicate gap false ++ l)
        (true :: r)) :=
  (rows.scan.bank gap n ns l (false :: r)).trans (Reach.of_step (zL rows.write))

/-- On the framed INC input, using the last selector mark instead of a new
strobe cell changes only the number of moves. Both runs rejoin at break-zero
with exactly the same updated register tape. -/
theorem strobe_agrees (gap n : Nat) (ns : List Nat) (left right : List Bool) :
    let input := zc incrementPort left
      (true :: false :: (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++ false :: right))
    let output := zl breakZero left
      (List.replicate (gap + 4) false ++ registerBlocks (n :: ns) ++ true :: right)
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output := by
  let bank := List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++ false :: right
  have entry : canonicalMachine canonicalIncrementEntry false =
      some (true, true, incrementScan) := by decide +kernel
  have old1 := Reach1.of_step (zR (l := left) (r := false :: bank) strobe_rows.1)
  have old2 := moveRight (l := true :: left) (r := bank) entry
  have old3 := outward increment_rows.1 (gap + 2) n ns (true :: true :: left) right
  have old4 := return_success_rows.1.bank gap (n :: ns) (true :: left) (true :: right)
  have old5 := moveLeft (l := left)
    (r := List.replicate (gap + 3) false ++ registerBlocks (n :: ns) ++ true :: right)
    increment_rows.1.breakOne
  have new1 := Reach1.of_step (zR (l := left) (r := false :: bank) strobe_rows.2)
  have new2 := outward increment_rows.2 (gap + 3) n ns (true :: left) right
  have new3 := return_success_rows.2.bank (gap + 1) (n :: ns) left (true :: right)
  constructor
  · exact old1.trans_reach (old2.trans (old3.trans (old4.trans old5)))
  · exact new1.trans_reach (new2.trans new3)

end PalomarI0469.Runtime
