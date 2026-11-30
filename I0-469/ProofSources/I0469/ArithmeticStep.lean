module
public import I0469.PreparedIncrement
public import I0469.RegisterDecrement

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

private theorem enter_selected_decrement {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl .dec i))
    (gap value : Nat) (before suffix : List Nat) (nonempty : before ≠ [])
    (rank : suffix.length = i) :
    let input := registerFrame word (gap + i + 4) (before ++ value :: suffix)
    let output := zc decrementEntry (List.replicate (i + 1) true ++ (word.reverse ++ [true]))
      (false :: (List.replicate (gap + 2) false ++ registerBlocks before ++
        false :: registerBlocks (value :: suffix)))
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output := by
  have arrange := prepare_arithmetic .dec bound path gap value before suffix nonempty rank []
  have enter := issue_decrement bound (word.reverse ++ [true])
    (false :: (List.replicate (gap + 2) false ++ registerBlocks before ++
      false :: registerBlocks (value :: suffix)))
  dsimp only at arrange
  rw [fresh_selector_frame, List.append_nil] at arrange
  exact ⟨arrange.1.trans_reach1 enter.1, arrange.2.trans_reach1 enter.2⟩

/-- A positive DEC instruction subtracts one from its register, grows the
gap by one, and advances the instruction word. -/
theorem decrement_step_positive {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl .dec i))
    (gap n value : Nat) (ns suffix : List Nat) (rank : suffix.length = i) :
    let input := registerFrame word (gap + i + 4) ((n :: ns) ++ (value + 1) :: suffix)
    let output := registerFrame (addressCarry word.reverse).reverse (gap + i + 5)
      ((n :: ns) ++ value :: suffix)
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output := by
  let bank := registerBlocks ((n :: ns) ++ value :: suffix)
  have entry := enter_selected_decrement bound path gap (value + 1) (n :: ns) suffix (by simp) rank
  have action := decrement_positive gap n value ns suffix
    (List.replicate (i + 1) true ++ (word.reverse ++ [true]))
  have back := carry_after_flags (canonical_safe_dispatch path) (i + 1)
    (List.replicate (gap + 4) false ++ bank)
  have gapBits (r : List Bool) :
      List.replicate (i + 1) false ++ (List.replicate (gap + 4) false ++ r) =
      List.replicate (gap + i + 5) false ++ r := by
    rw [← List.append_assoc, List.replicate_append_replicate, show i + 1 + (gap + 4) = gap + i + 5 by omega]
  constructor
  · refine (entry.1.trans_reach action.1).trans_reach ?_
    simpa only [registerFrame, bank, List.append_assoc, gapBits] using back.1
  · refine (entry.2.trans_reach action.2).trans_reach ?_
    simpa only [registerFrame, bank, List.append_assoc, gapBits] using back.2

private theorem split_zero {word : List Bool} (present : false ∈ word) :
    ∃ n rest, word = List.replicate n true ++ false :: rest := by
  induction word with
  | nil => contradiction
  | cons bit rest ih =>
    cases bit with
    | false => exact ⟨0, rest, rfl⟩
    | true =>
      have inside : false ∈ rest := by simpa only [List.mem_cons, Bool.false_eq_true, false_or] using present
      obtain ⟨n, tail, rfl⟩ := ih inside
      exact ⟨n + 1, tail, by rw [List.replicate_succ, List.cons_append]⟩

/-- A zero DEC preserves the bank and skips the nearest zero in the
reversed instruction word before carrying the remaining prefix. -/
theorem decrement_step_zero {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl .dec i))
    (gap last : Nat) (before suffix : List Nat) (rank : suffix.length = i) :
    ∃ trailing rest, word.reverse = List.replicate trailing true ++ false :: rest ∧
      let values := (before ++ [last]) ++ 0 :: suffix
      let input := registerFrame word (gap + i + 4) values
      let output := registerFrame (addressCarry rest).reverse (gap + i + trailing + 6) values
      Reach1 canonicalMachine input output ∧ Reach1 unmerged input output := by
  have hasZero : false ∈ word.reverse := List.mem_reverse.mpr (issue_word_has_zero .dec bound path)
  obtain ⟨trailing, rest, split⟩ := split_zero hasZero
  refine ⟨trailing, rest, split, ?_⟩
  let values := (before ++ [last]) ++ 0 :: suffix
  let bank := registerBlocks values
  have entry := enter_selected_decrement bound path gap 0 (before ++ [last]) suffix (by simp) rank
  have action := decrement_zero gap last before suffix
    (List.replicate (i + 1) true ++ (word.reverse ++ [true]))
  have safe := canonical_safe_dispatch path
  rw [split] at safe
  have safeTail := SafeDispatch.suffix (front := List.replicate trailing true)
    (back := false :: rest) safe
  have safeRest : SafeDispatch 0 rest := safeTail.tail
  have back := skip_zero_and_carry safeRest (i + 1 + trailing)
    (List.replicate (gap + 4) false ++ bank)
  have flags : List.replicate (i + 1) true ++ (word.reverse ++ [true]) =
      List.replicate (i + 1 + trailing) true ++ false :: (rest ++ [true]) := by
    rw [split, ← List.replicate_append_replicate (n := i + 1) (m := trailing) (a := true)]
    simp only [List.append_assoc, List.cons_append]
  have zeroCount (r : List Bool) :
      false :: (List.replicate (i + 1 + trailing) false ++
        (List.replicate (gap + 4) false ++ r)) =
      List.replicate (gap + i + trailing + 6) false ++ r := by
    rw [← List.append_assoc, List.replicate_append_replicate,
      show gap + i + trailing + 6 = ((i + 1 + trailing) + (gap + 4)) + 1 by omega,
      List.replicate_succ, List.cons_append]
  have bankEq : before ++ last :: 0 :: suffix = values := by
    simp [values, List.append_assoc]
  dsimp only at entry action
  rw [flags] at entry
  rw [flags, bankEq] at action
  constructor
  · refine (entry.1.trans_reach action.1).trans_reach ?_
    simpa only [registerFrame, bank, values, List.cons_append, List.append_assoc, zeroCount] using back.1
  · refine (entry.2.trans_reach action.2).trans_reach ?_
    simpa only [registerFrame, bank, values, List.cons_append, List.append_assoc, zeroCount] using back.2

end PalomarI0469.Runtime
