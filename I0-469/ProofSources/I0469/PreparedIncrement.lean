module
public import I0469.NumericDecode
public import I0469.SelectorPass

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

/-- At a marked root, the flags precede the gap. The extra separator
splits the bank into the unselected and selected lists. -/
def selectorFrame (word : List Bool) (flags gap : Nat) (before after : List Nat)
    (tail : List Bool) : Conf :=
  zc root [true] (word ++ List.replicate flags true ++ List.replicate gap false ++
    registerBlocks before ++ false :: (registerBlocks after ++ tail))

private theorem select_from_root (op : RegisterOp) {i m : Nat} (bound : i < 9) (waiting : m ≤ i)
    {word : List Bool} (path : Path canonicalDecoder canonicalRank root word (issueControl op i))
    (safe : SafeDispatch 0 word.reverse) (gap n : Nat) (ns : List Nat) (value : Nat)
    (done : List Nat) (tail : List Bool) :
    let input := selectorFrame word m (gap + 4) ((n :: ns) ++ [value]) done tail
    let output := selectorFrame word (m + 1) (gap + 3) (n :: ns) (value :: done) tail
    Reach canonicalMachine input output ∧ Reach unmerged input output := by
  let after := registerBlocks done ++ tail
  let body := List.replicate m true ++ false :: false ::
    (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++ registerBlocks [value] ++
      false :: after)
  have read := decode_issue op bound path body
  have pass := selector_pass op bound waiting safe gap n ns value after
  have zeros : List.replicate (gap + 4) false = false :: false :: List.replicate (gap + 2) false := by
    rw [show gap + 4 = ((gap + 2) + 1) + 1 by omega, List.replicate_succ, List.replicate_succ]
  have initialBank : registerBlocks (n :: (ns ++ [value])) =
      registerBlocks (n :: ns) ++ registerBlocks [value] :=
    registerBlocks_append (n :: ns) [value]
  have addBlock : registerBlocks (value :: done) = registerBlocks [value] ++ registerBlocks done :=
    registerBlocks_append [value] done
  constructor
  · simpa only [selectorFrame, zeros, initialBank, addBlock, body, after,
      List.append_assoc, List.cons_append] using read.1.trans pass.1
  · simpa only [selectorFrame, zeros, initialBank, addBlock, body, after,
      List.append_assoc, List.cons_append] using read.2.trans pass.2

/-- Repeated selector passes preserve the decoded word and register values,
moving a suffix of the bank across the delimiter. -/
theorem selector_many (op : RegisterOp) {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i))
    (safe : SafeDispatch 0 word.reverse) (gap n : Nat) (ns todo done : List Nat)
    (m : Nat) (within : m + todo.length ≤ i + 1) (tail : List Bool) :
    let input := selectorFrame word m (gap + todo.length + 3) ((n :: ns) ++ todo.reverse) done tail
    let output := selectorFrame word (m + todo.length) (gap + 3) (n :: ns) (todo.reverse ++ done) tail
    Reach canonicalMachine input output ∧ Reach unmerged input output := by
  induction todo generalizing m done with
  | nil =>
    simp only [List.length_nil, Nat.add_zero, List.reverse_nil, List.append_nil, List.nil_append]
    exact ⟨Reach.refl _ _, Reach.refl _ _⟩
  | cons value rest ih =>
    have available : m ≤ i := by simp only [List.length_cons] at within; omega
    have remaining : m + 1 + rest.length ≤ i + 1 := by
      simp only [List.length_cons] at within
      omega
    have pass := select_from_root op bound available path safe (gap + rest.length)
      n (ns ++ rest.reverse) value done tail
    have more := ih (value :: done) (m + 1) remaining
    have gapEq : gap + (value :: rest).length + 3 = gap + rest.length + 4 := by
      simp only [List.length_cons]
      omega
    have flagsEq : m + (value :: rest).length = m + 1 + rest.length := by
      simp only [List.length_cons]
      omega
    constructor
    · simpa only [gapEq, flagsEq, List.reverse_cons, List.singleton_append, List.append_assoc,
        List.cons_append, List.nil_append] using pass.1.trans more.1
    · simpa only [gapEq, flagsEq, List.reverse_cons, List.singleton_append, List.append_assoc,
        List.cons_append, List.nil_append] using pass.2.trans more.2

/-- The required number of selector passes prepares the delimiter and
returns the decoded arithmetic instruction to its issue control. -/
private theorem prepare_arithmetic_cons (op : RegisterOp) {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i))
    (gap n value : Nat) (ns suffix : List Nat)
    (rank : suffix.length = i) (tail : List Bool) :
    let input := selectorFrame word 0 (gap + i + 4) ((n :: ns) ++ value :: suffix) [] tail
    let output := zc (issueControl op i) (word.reverse ++ [true])
      (List.replicate i true ++ true :: false ::
        (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++ false ::
          (registerBlocks (value :: suffix) ++ tail)))
    Reach canonicalMachine input output ∧ Reach unmerged input output := by
  let selected := value :: suffix
  let todo := selected.reverse
  have length : todo.length = i + 1 := by simp [todo, selected, rank]
  have gapEq : gap + (i + 1) + 3 = gap + i + 4 := by omega
  have passes :=
    selector_many op bound path (canonical_safe_dispatch path) gap n ns todo [] 0
      (by simp [length]) tail
  dsimp only at passes
  simp only [length, gapEq, Nat.zero_add, todo, List.reverse_reverse, List.append_nil] at passes
  let regTail := registerBlocks selected ++ tail
  let right := List.replicate i true ++ true :: false ::
    (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++ false :: regTail)
  have prep : selectorFrame word (i + 1) (gap + 3) (n :: ns) selected tail =
      zc root [true] (word ++ right) := by
    dsimp only [selectorFrame, right, regTail]
    rw [List.replicate_succ' (n := i) (a := true),
      show gap + 3 = (gap + 2) + 1 by omega, List.replicate_succ (n := gap + 2) (a := false)]
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  rw [prep] at passes
  have issue := decode_issue op bound path right
  exact ⟨passes.1.trans issue.1, passes.2.trans issue.2⟩

theorem prepare_arithmetic (op : RegisterOp) {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i))
    (gap value : Nat) (before suffix : List Nat) (nonempty : before ≠ [])
    (rank : suffix.length = i) (tail : List Bool) :
    let input := selectorFrame word 0 (gap + i + 4) (before ++ value :: suffix) [] tail
    let output := zc (issueControl op i) (word.reverse ++ [true])
      (List.replicate i true ++ true :: false ::
        (List.replicate (gap + 2) false ++ registerBlocks before ++ false ::
          (registerBlocks (value :: suffix) ++ tail)))
    Reach canonicalMachine input output ∧ Reach unmerged input output := by
  cases before with
  | nil => exact (nonempty rfl).elim
  | cons n ns => exact prepare_arithmetic_cons op bound path gap n value ns suffix rank tail

/-- A decoded INC instruction starting at a fresh marked frame prepares its
own delimiter, issues the strobe, and increments its chosen register. -/
theorem increment_from_root {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl .inc i))
    (gap n value : Nat) (ns suffix : List Nat)
    (rank : suffix.length = i) (tail : List Bool) :
    let input := selectorFrame word 0 (gap + i + 4) ((n :: ns) ++ value :: suffix) [] tail
    let output := zl breakZero (List.replicate i true ++ (word.reverse ++ [true]))
      (List.replicate (gap + 4) false ++ registerBlocks (n :: ns) ++
        (registerBlocks ((value + 1) :: suffix) ++ tail))
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output := by
  let regTail := registerBlocks (value :: suffix) ++ tail
  have issue := prepare_arithmetic .inc bound path gap value (n :: ns) suffix (by simp) rank tail
  have increment := selected_increment bound gap n ns (word.reverse ++ [true]) regTail
  have bumped : true :: regTail = registerBlocks ((value + 1) :: suffix) ++ tail := by
    simp [regTail, registerBlocks, List.replicate_succ]
  dsimp only at increment
  rw [bumped] at increment
  exact ⟨issue.1.trans_reach1 increment.1, issue.2.trans_reach1 increment.2⟩

/-- A clean root frame has the whole bank on its right and a blank tail. -/
def registerFrame (word : List Bool) (gap : Nat) (values : List Nat) : Conf :=
  zc root [true] (word ++ List.replicate gap false ++ registerBlocks values)

theorem fresh_selector_frame (word : List Bool) (gap : Nat) (values : List Nat) :
    selectorFrame word 0 gap values [] [] = registerFrame word gap values := by
  simp only [selectorFrame, registerFrame, List.replicate_zero, List.append_nil, registerBlocks,
    zc, trim_append_false]

/-- A complete INC instruction updates its register and returns to the next
address with the same gap. -/
theorem increment_step {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl .inc i))
    (gap n value : Nat) (ns suffix : List Nat) (rank : suffix.length = i) :
    let input := registerFrame word (gap + i + 4) ((n :: ns) ++ value :: suffix)
    let output := registerFrame (addressCarry word.reverse).reverse (gap + i + 4)
      ((n :: ns) ++ (value + 1) :: suffix)
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output := by
  let bank := registerBlocks ((n :: ns) ++ (value + 1) :: suffix)
  have action := increment_from_root bound path gap n value ns suffix rank []
  have back := carry_after_flags (canonical_safe_dispatch path) i
    (List.replicate (gap + 4) false ++ bank)
  dsimp only at action back
  rw [fresh_selector_frame] at action
  simp only [List.append_nil, List.append_assoc] at action
  have zeros (rest : List Bool) :
      List.replicate i false ++ (List.replicate (gap + 4) false ++ rest) =
        List.replicate (gap + i + 4) false ++ rest := by
    rw [← List.append_assoc, List.replicate_append_replicate, show i + (gap + 4) = gap + i + 4 by omega]
  constructor
  · refine action.1.trans_reach ?_
    simpa only [bank, registerFrame, registerBlocks_append, List.append_assoc, zeros] using back.1
  · refine action.2.trans_reach ?_
    simpa only [bank, registerFrame, registerBlocks_append, List.append_assoc, zeros] using back.2

end PalomarI0469.Runtime
