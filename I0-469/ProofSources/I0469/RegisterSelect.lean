module
public import I0469.IncStrobe

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

def selectPort : Nat := 22
def decrementEntry : Nat := 38

private structure SelectRows (M : TMN) : Prop where
  scan : BankScanRows M 36 51 69
  entry : M selectPort false = some (true, true, 36)
  endScan : M 69 false = some (false, false, 90)
  shiftSeparator : M 90 false = some (true, false, 110)
  reverseOnes : M 110 true = some (true, false, 110)
  atPrevious : M 110 false = some (false, true, 90)
  makeGap : M 90 true = some (false, false, returnSuccess.entry)

private theorem select_rows :
    SelectRows canonicalMachine ∧ SelectRows unmerged := by
  constructor <;> constructor
  all_goals first | decide +kernel | (constructor <;> decide +kernel)

/-- Slide the extra zero to the left of the final block. The preceding
known separator is untouched and the unary value is preserved. -/
private theorem slide {M : TMN} (rows : SelectRows M)
    (value : Nat) (l r : List Bool) :
    Reach M (zc 69 ((registerBlocks [value]).reverse ++ false :: l) (false :: r))
      (zl returnSuccess.entry (false :: l) (false :: (registerBlocks [value] ++ r))) := by
  have shape : (registerBlocks [value]).reverse = false :: List.replicate (value + 1) true := by
    simp [registerBlocks, List.reverse_append, List.reverse_replicate]
  have first := Reach.of_step (zL (l := (registerBlocks [value]).reverse ++ false :: l)
    (r := r) rows.endScan)
  rw [shape] at first
  have shift := moveLeft (l := List.replicate (value + 1) true ++ false :: l)
    (r := false :: r) rows.shiftSeparator
  have back := scanL rows.reverseOnes (value + 1) (false :: l) (true :: false :: r)
  have turn := moveRight (l := l) (r := List.replicate (value + 1) true ++ true :: false :: r)
    rows.atPrevious
  have fill : List.replicate (value + 1) true ++ true :: false :: r =
      true :: (registerBlocks [value] ++ r) := by
    have rotate := (List.replicate_succ' (a := true) (n := value + 1)).symm.trans
      (List.replicate_succ (a := true) (n := value + 1))
    calc
      _ = (List.replicate (value + 1) true ++ [true]) ++ false :: r := by simp [List.append_assoc]
      _ = _ := by simp only [rotate, registerBlocks, List.nil_append, List.cons_append, List.append_assoc]
  rw [fill] at back turn
  have finish := Reach.of_step (zL (l := false :: l) (r := registerBlocks [value] ++ r) rows.makeGap)
  rw [shape]
  exact first.trans (shift.trans (back.trans (turn.trans finish)))

private theorem select_before {M : TMN} (rows : SelectRows M)
    (back : BankReturnRows M returnSuccess)
    (gap n : Nat) (ns : List Nat) (value : Nat) (l r : List Bool) :
    Reach M
      (zc selectPort l
        (false :: (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++
          registerBlocks [value] ++ false :: r)))
      (zl breakZero l
        (List.replicate (gap + 3) false ++ registerBlocks (n :: ns) ++
          false :: (registerBlocks [value] ++ r))) := by
  let markedGap := List.replicate (gap + 2) false ++ true :: l
  let reverseBank := (registerBlocks (n :: ns)).reverse ++ List.replicate (gap + 2) false ++ true :: l
  have entry := moveRight (l := l)
    (r := List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++
      registerBlocks [value] ++ false :: r) rows.entry
  have bank := rows.scan.bank (gap + 2) n ns (true :: l) (registerBlocks [value] ++ false :: r)
  have last := rows.scan.block rows.scan.sepOne value reverseBank (false :: r)
  obtain ⟨tail, ends⟩ := blocks_end_in_zero n ns
  have nonempty : reverseBank = false :: (tail ++ markedGap) := by simp [reverseBank, markedGap, ends, List.append_assoc]
  have shift : Reach M (zc 69 ((registerBlocks [value]).reverse ++ reverseBank) (false :: r))
      (zl returnSuccess.entry reverseBank (false :: (registerBlocks [value] ++ r))) := by
    rw [nonempty]
    exact slide rows value (tail ++ markedGap) r
  have finish := back.bank gap (n :: ns) l (false :: (registerBlocks [value] ++ r))
  have walk := bank.trans (last.trans (shift.trans finish))
  simpa only [List.append_assoc] using entry.trans
    (by simpa only [List.append_assoc, returnSuccess] using walk)

/-- Move one selector delimiter across the immediately preceding register
in either exact table. All unselected and selected block values are preserved. -/
theorem selector_shift (gap n : Nat) (ns : List Nat) (value : Nat) (l r : List Bool) :
    let input := zc selectPort l
      (false :: (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++
        registerBlocks [value] ++ false :: r))
    let output := zl breakZero l
      (List.replicate (gap + 3) false ++ registerBlocks (n :: ns) ++
        false :: (registerBlocks [value] ++ r))
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  ⟨select_before select_rows.1 return_success_rows.1 gap n ns value l r,
   select_before select_rows.2 return_success_rows.2 gap n ns value l r⟩

inductive RegisterOp where
  | inc
  | dec
  deriving DecidableEq

/-- Numeric issue controls in register rank order. -/
def issueControl (op : RegisterOp) (rank : Nat) : Nat :=
  (match op with
   | .inc => [incrementPort, 80, 61, 45, 62, 113, 94, 74, 55]
   | .dec => [25, 81, 63, 47, 60, 44, 31, 23, 14])[rank]?.getD selectPort

private structure IssueRows (M : TMN) : Prop where
  flag : ∀ i : Fin 8, ∀ op : RegisterOp,
    M (issueControl op (i.val + 1)) true = some (true, true, issueControl op i.val)
  separator : ∀ i : Fin 9, ∀ op : RegisterOp,
    M (issueControl op i.val) false = some (false, true, selectPort)

private theorem issue_rows : IssueRows canonicalMachine ∧ IssueRows unmerged := by
  constructor <;> constructor
  all_goals
    intro i op
    cases op <;> decide +revert +kernel

private theorem count_flags {M : TMN} (rows : IssueRows M) (op : RegisterOp)
    {i m : Nat} (bounded : i < 9) (ready : m ≤ i) (l r : List Bool) :
    Reach M (zc (issueControl op i) l (List.replicate m true ++ r))
      (zc (issueControl op (i - m)) (List.replicate m true ++ l) r) := by
  induction m generalizing i l with
  | zero => exact Reach.refl _ _
  | succ m ih =>
    cases i with
    | zero => omega
    | succ i =>
      have rank : i + 1 - (m + 1) = i - m := by omega
      have input : List.replicate (m + 1) true ++ r = true :: (List.replicate m true ++ r) := by
        rw [List.replicate_succ, List.cons_append]
      have output : List.replicate m true ++ true :: l = List.replicate (m + 1) true ++ l := by
        simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
      rw [rank, input, ← output]
      exact (moveRight (l := l) (r := List.replicate m true ++ r) (rows.flag ⟨i, by omega⟩ op)).trans
        (ih (i := i) (by omega) (by omega) (true :: l))

private theorem issue_before {M : TMN} (rows : IssueRows M) (op : RegisterOp) {i m : Nat}
    (bounded : i < 9) (ready : m ≤ i) (l r : List Bool) :
    Reach M (zc (issueControl op i) l (List.replicate m true ++ false :: r))
      (zc selectPort (false :: (List.replicate m true ++ l)) r) := by
  have throughFlags := count_flags rows op bounded ready l (false :: r)
  have next := moveRight (l := List.replicate m true ++ l) (r := r)
    (rows.separator ⟨i - m, by omega⟩ op)
  exact throughFlags.trans next

theorem issue_selector (op : RegisterOp) {i m : Nat} (bounded : i < 9) (ready : m ≤ i)
    (l r : List Bool) :
    let input := zc (issueControl op i) l (List.replicate m true ++ false :: r)
    let output := zc selectPort (false :: (List.replicate m true ++ l)) r
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  ⟨issue_before issue_rows.1 op bounded ready l r, issue_before issue_rows.2 op bounded ready l r⟩

/-- Exactly the requested number of prior flags leads to the final INC flag.
The following zero is kept available for the shared strobe contract. -/
theorem issue_increment {i : Nat} (bounded : i < 9) (l r : List Bool) :
    let input := zc (issueControl .inc i) l (List.replicate i true ++ true :: false :: r)
    let output := zc incrementPort (List.replicate i true ++ l) (true :: false :: r)
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  by
    have old := count_flags issue_rows.1 .inc bounded (Nat.le_refl i) l (true :: false :: r)
    have new := count_flags issue_rows.2 .inc bounded (Nat.le_refl i) l (true :: false :: r)
    rw [Nat.sub_self] at old new
    exact ⟨old, new⟩

private theorem issue_decrement_run {M : TMN} (rows : IssueRows M)
    (entry : M (issueControl .dec 0) true = some (true, true, decrementEntry))
    {i : Nat} (bound : i < 9) (l r : List Bool) :
    Reach1 M (zc (issueControl .dec i) l (List.replicate i true ++ true :: r))
      (zc decrementEntry (List.replicate (i + 1) true ++ l) r) := by
  have flags := count_flags rows .dec bound (Nat.le_refl i) l (true :: r)
  rw [Nat.sub_self] at flags
  have enter := Reach1.of_step (zR (l := List.replicate i true ++ l) (r := r) entry)
  simpa only [List.replicate_succ, List.cons_append] using flags.trans_reach1 enter

theorem issue_decrement {i : Nat} (bound : i < 9) (l r : List Bool) :
    let input := zc (issueControl .dec i) l (List.replicate i true ++ true :: r)
    let output := zc decrementEntry (List.replicate (i + 1) true ++ l) r
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output :=
  ⟨issue_decrement_run issue_rows.1 (by decide +kernel) bound l r,
   issue_decrement_run issue_rows.2 (by decide +kernel) bound l r⟩

end PalomarI0469.Runtime
