module
public import I0469.Dispatch
public import I0469.RegisterSelect

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

/-- After decoding an arithmetic instruction, a selector pass shifts the
delimiter by one register and returns to the same word with one more flag. -/
theorem selector_pass (op : RegisterOp) {i m : Nat} (bounded : i < 9) (waiting : m ≤ i)
    {word : List Bool} (safe : SafeDispatch 0 word.reverse)
    (gap n : Nat) (ns : List Nat) (value : Nat) (tail : List Bool) :
    let input := zc (issueControl op i) (word.reverse ++ [true])
      (List.replicate m true ++ false :: false ::
        (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++
          registerBlocks [value] ++ false :: tail))
    let output := zc root [true]
      (word ++ List.replicate (m + 1) true ++
        (List.replicate (gap + 3) false ++ registerBlocks (n :: ns) ++
          false :: (registerBlocks [value] ++ tail)))
    Reach canonicalMachine input output ∧ Reach unmerged input output := by
  let rev := List.replicate m true ++ word.reverse
  let inBank := List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++
    registerBlocks [value] ++ false :: tail
  let outBank := List.replicate (gap + 3) false ++ registerBlocks (n :: ns) ++
    false :: (registerBlocks [value] ++ tail)
  have issue := issue_selector op bounded waiting (word.reverse ++ [true]) (false :: inBank)
  have shift := selector_shift gap n ns value (false :: (rev ++ [true])) tail
  have back := append_flag (safe.ones m) outBank
  have leftEq : List.replicate m true ++ (word.reverse ++ [true]) = rev ++ [true] :=
    (List.append_assoc _ _ _).symm
  have rightEq : rev.reverse ++ true :: outBank =
      word ++ List.replicate (m + 1) true ++ outBank := by
    simp only [rev, List.reverse_append, List.reverse_reverse, List.reverse_replicate,
      List.replicate_succ', List.append_assoc, List.singleton_append]
  dsimp only at issue shift back
  rw [leftEq] at issue
  rw [rightEq] at back
  exact ⟨issue.1.trans (shift.1.trans back.1), issue.2.trans (shift.2.trans back.2)⟩

/-- Once the selected delimiter has been placed, the arithmetic issue
chain preserves the frame required by the two INC implementations. -/
theorem selected_increment {i : Nat} (bounded : i < 9) (gap n : Nat)
    (ns : List Nat) (left right : List Bool) :
    let input := zc (issueControl .inc i) left
      (List.replicate i true ++ true :: false ::
        (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++ false :: right))
    let output := zl breakZero (List.replicate i true ++ left)
      (List.replicate (gap + 4) false ++ registerBlocks (n :: ns) ++ true :: right)
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output := by
  have issue := issue_increment bounded left
    (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++ false :: right)
  have strobe := strobe_agrees gap n ns (List.replicate i true ++ left) right
  exact ⟨issue.1.trans_reach1 strobe.1, issue.2.trans_reach1 strobe.2⟩

end PalomarI0469.Runtime
