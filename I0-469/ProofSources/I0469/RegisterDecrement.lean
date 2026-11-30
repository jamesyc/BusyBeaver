module
public import I0469.Dispatch
public import I0469.RegisterSelect

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

def returnFailure : ReturnControls := ⟨72, 92, 112, breakOne⟩

private structure DecRows (M : TMN) : Prop where
  enter : M decrementEntry false = some (true, true, 53)
  inspect : M decrementEntry true = some (true, false, 54)
  gapZero : M 53 false = some (false, true, 53)
  gapOne : M 53 true = some (false, true, 71)
  blockOne : M 71 true = some (true, true, 71)
  blockZero : M 71 false = some (true, true, 91)
  nextBlock : M 91 true = some (false, true, 71)
  endBank : M 91 false = some (false, true, 111)
  seekOne : M 111 true = some (true, true, 111)
  seekZero : M 111 false = some (false, false, decrementEntry)
  zero : M 54 false = some (false, false, returnFailure.entry)
  positive : M 54 true = some (true, true, 73)
  shiftOne : M 73 true = some (false, true, 73)
  shiftZero : M 73 false = some (true, true, 93)
  checkOne : M 93 true = some (true, true, 111)
  checkZero : M 93 false = some (false, false, selectPort)
  clear : M selectPort true = some (false, false, returnSuccess.entry)

private theorem dec_rows : DecRows canonicalMachine ∧ DecRows unmerged := by
  constructor <;> constructor <;> decide +kernel

private theorem failure_rows :
    BankReturnRows canonicalMachine returnFailure ∧ BankReturnRows unmerged returnFailure := by
  constructor <;> constructor <;> decide +kernel

private theorem ones_rotate (n : Nat) (l : List Bool) :
    List.replicate n true ++ true :: l = true :: (List.replicate n true ++ l) := by
  have run := (List.replicate_succ' (n := n) (a := true)).symm.trans
    (List.replicate_succ (n := n) (a := true))
  have tail := congrArg (· ++ l) run
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using tail

private theorem shift_block {M : TMN} (rows : DecRows M) {q : Nat}
    (entry : M q true = some (false, true, 71)) (n : Nat) (l r : List Bool) :
    Reach M (zc q l (registerBlocks [n] ++ r))
      (zc 91 (List.replicate (n + 1) true ++ false :: l) r) := by
  have first := moveRight (l := l) (r := List.replicate n true ++ false :: r) entry
  have body := scanR rows.blockOne n (false :: l) (false :: r)
  have last := moveRight (l := List.replicate n true ++ false :: l) (r := r) rows.blockZero
  simpa only [registerBlocks, List.replicate_succ, List.cons_append, List.append_assoc,
    List.nil_append] using first.trans (body.trans last)

private theorem shift_bank {M : TMN} (rows : DecRows M)
    (ns : List Nat) (l r : List Bool) :
    Reach M (zc 91 l (registerBlocks ns ++ false :: r))
      (zc 111 ((registerBlocks ns).reverse ++ false :: l) r) := by
  induction ns generalizing l with
  | nil => exact moveRight rows.endBank
  | cons n ns ih =>
    have first := shift_block rows rows.nextBlock n l (registerBlocks ns ++ false :: r)
    have tail := ih (List.replicate (n + 1) true ++ false :: l)
    simpa only [registerBlocks, List.reverse_append, List.reverse_cons, List.reverse_replicate,
      List.cons_append, List.append_assoc, List.nil_append] using first.trans tail

private theorem shift_entry {M : TMN} (rows : DecRows M)
    (gap n : Nat) (ns : List Nat) (l r : List Bool) :
    Reach M (zc decrementEntry l
      (false :: (List.replicate (gap + 2) false ++ registerBlocks (n :: ns) ++ false :: r)))
      (zc 111 ((registerBlocks (n :: ns)).reverse ++ List.replicate (gap + 3) false ++ true :: l) r) := by
  let shaped := registerBlocks [n] ++ (registerBlocks ns ++ false :: r)
  let marker := List.replicate (gap + 2) false ++ true :: l
  have enter := moveRight (l := l) (r := List.replicate (gap + 2) false ++ shaped) rows.enter
  have scan := scanR rows.gapZero (gap + 2) (true :: l) shaped
  have first := shift_block rows rows.gapOne n marker (registerBlocks ns ++ false :: r)
  have rest := shift_bank rows ns (List.replicate (n + 1) true ++ false :: marker) r
  have bank : registerBlocks (n :: ns) = registerBlocks [n] ++ registerBlocks ns :=
    registerBlocks_append [n] ns
  have back : (registerBlocks [n]).reverse = false :: List.replicate (n + 1) true := by
    simp [registerBlocks, List.reverse_append, List.reverse_replicate]
  have zero : List.replicate (gap + 3) false = false :: List.replicate (gap + 2) false :=
    List.replicate_succ
  simpa only [bank, back, zero, shaped, marker, List.reverse_append, List.append_assoc,
    List.cons_append] using enter.trans (scan.trans (first.trans rest))

/-- Inspect the penultimate cell after scanning the selected unary run.
The final true and its separator remain immediately to the right. -/
private theorem inspect_tail {M : TMN} (rows : DecRows M) (n : Nat) (l r : List Bool) :
    Reach M (zc 111 (true :: l) (List.replicate n true ++ false :: r))
      (zl 54 (List.replicate n true ++ l) (true :: false :: r)) := by
  have scan := scanR rows.seekOne n (true :: l) (false :: r)
  rw [ones_rotate] at scan
  have turn := Reach.of_step (zL (l := true :: (List.replicate n true ++ l)) (r := r) rows.seekZero)
  have inspect := moveLeft (l := List.replicate n true ++ l) (r := false :: r) rows.inspect
  exact scan.trans (turn.trans inspect)

private theorem inspect_block {M : TMN} (rows : DecRows M) (n : Nat) (l r : List Bool) :
    Reach M (zc 111 l (registerBlocks [n] ++ r))
      (zl 54 (List.replicate n true ++ l) (true :: false :: r)) := by
  have entry := moveRight (l := l) (r := List.replicate n true ++ false :: r) rows.seekOne
  simpa only [registerBlocks, List.replicate_succ, List.cons_append, List.append_assoc,
    List.nil_append] using entry.trans (inspect_tail rows n l r)

private theorem shift_suffix {M : TMN} (rows : DecRows M) (ns : List Nat) (l : List Bool) :
    Reach M (zc 73 l (false :: registerBlocks ns))
      (zl returnSuccess.entry ((registerBlocks ns).reverse ++ l) []) := by
  induction ns generalizing l with
  | nil =>
    have write := moveRight (l := l) (r := []) rows.shiftZero
    have test := Reach.of_step (zL (l := true :: l) (r := []) rows.checkZero)
    have empty : zc 93 (true :: l) [false] = zc 93 (true :: l) [] := by
      simp [zc, trim_cons]
    rw [empty] at test
    have clear := moveLeft (l := l) (r := [false]) rows.clear
    have pad : zl returnSuccess.entry l [false, false] = zl returnSuccess.entry l [] := by
      unfold zl zc
      rw [trim_cons_congr _ (show trim [false, false] = trim [] by rfl)]
    rw [pad] at clear
    exact write.trans (test.trans clear)
  | cons n ns ih =>
    let tail := registerBlocks ns
    have write := moveRight (l := l) (r := true :: (List.replicate n true ++ false :: tail))
      rows.shiftZero
    have test := moveRight (l := true :: l) (r := List.replicate n true ++ false :: tail) rows.checkOne
    have inspect := inspect_tail rows n (true :: l) tail
    rw [ones_rotate] at inspect
    have turn := moveRight (l := List.replicate n true ++ l) (r := true :: false :: tail)
      rows.positive
    have erase := moveRight (l := true :: (List.replicate n true ++ l)) (r := false :: tail)
      rows.shiftOne
    have remaining := ih (false :: true :: (List.replicate n true ++ l))
    have block : registerBlocks (n :: ns) = true :: (List.replicate n true ++ false :: tail) := rfl
    have reversed : (registerBlocks (n :: ns)).reverse =
        tail.reverse ++ false :: (true :: List.replicate n true) := by
      rw [show registerBlocks (n :: ns) = registerBlocks [n] ++ tail from registerBlocks_append [n] ns,
        List.reverse_append]
      have interchange : List.replicate n true ++ [true] = true :: List.replicate n true := by
        simpa only [List.append_nil] using ones_rotate n []
      simp [registerBlocks, List.reverse_append, List.reverse_replicate, List.replicate_succ, interchange]
    rw [reversed, block]
    simpa only [List.append_assoc, List.cons_append] using
      write.trans (test.trans (inspect.trans (turn.trans (erase.trans remaining))))

private theorem positive_decrement {M : TMN} (rows : DecRows M)
    (back : BankReturnRows M returnSuccess) (gap n value : Nat) (ns following : List Nat)
    (l : List Bool) :
    Reach M (zc decrementEntry l (false :: (List.replicate (gap + 2) false ++
      registerBlocks (n :: ns) ++ false :: registerBlocks ((value + 1) :: following))))
      (zl breakZero l (List.replicate (gap + 4) false ++
        registerBlocks ((n :: ns) ++ value :: following))) := by
  let shifted := (registerBlocks (n :: ns)).reverse ++ List.replicate (gap + 3) false ++ true :: l
  have enter := shift_entry rows gap n ns l (registerBlocks ((value + 1) :: following))
  have inspect := inspect_block rows (value + 1) shifted (registerBlocks following)
  rw [← registerBlocks_append [value + 1] following,
    List.replicate_succ (n := value), List.cons_append] at inspect
  have turn := moveRight (l := List.replicate value true ++ shifted)
    (r := true :: false :: registerBlocks following) rows.positive
  have erase := moveRight (l := true :: (List.replicate value true ++ shifted))
    (r := false :: registerBlocks following) rows.shiftOne
  have shift := shift_suffix rows following (false :: true :: (List.replicate value true ++ shifted))
  have finish := back.bank (gap + 1) ((n :: ns) ++ value :: following) l []
  have layout :
      (registerBlocks ((n :: ns) ++ value :: following)).reverse ++ List.replicate (gap + 3) false ++ true :: l =
      (registerBlocks following).reverse ++ false :: true :: (List.replicate value true ++ shifted) := by
    rw [show value :: following = [value] ++ following from rfl, registerBlocks_append, registerBlocks_append,
      List.reverse_append, List.reverse_append]
    simp [shifted, registerBlocks, List.reverse_append, List.reverse_replicate, List.replicate_succ,
      List.append_assoc, ones_rotate]
  rw [layout] at finish
  exact enter.trans (inspect.trans (turn.trans (erase.trans (shift.trans (by
    simpa only [List.append_nil, returnSuccess] using finish)))))

private theorem zero_decrement {M : TMN} (rows : DecRows M)
    (back : BankReturnRows M returnFailure) (gap last : Nat) (before following : List Nat)
    (l : List Bool) :
    Reach M (zc decrementEntry l (false :: (List.replicate (gap + 2) false ++
      registerBlocks (before ++ [last]) ++ false :: registerBlocks (0 :: following))))
      (zl breakOne l (List.replicate (gap + 4) false ++
        registerBlocks (before ++ last :: 0 :: following))) := by
  let marked := List.replicate (gap + 3) false ++ true :: l
  let leftBank := (registerBlocks before).reverse ++ marked
  let endBank := List.replicate (last + 1) true ++ leftBank
  let shifted := (registerBlocks (before ++ [last])).reverse ++ marked
  let tail := registerBlocks following
  have entry : Reach M (zc decrementEntry l (false :: (List.replicate (gap + 2) false ++
      registerBlocks (before ++ [last]) ++ false :: registerBlocks (0 :: following))))
      (zc 111 shifted (registerBlocks (0 :: following))) := by
    dsimp only [shifted, marked]
    cases before with
    | nil => simpa only [List.nil_append, List.append_assoc] using shift_entry rows gap last [] l (registerBlocks (0 :: following))
    | cons n ns =>
      simpa only [List.cons_append, List.append_assoc] using shift_entry rows gap n (ns ++ [last]) l (registerBlocks (0 :: following))
  have layout : shifted = false :: endBank := by
    simp [shifted, endBank, leftBank, registerBlocks_append, List.reverse_append,
      registerBlocks, List.reverse_replicate, List.append_assoc]
  have inspect := inspect_block rows 0 shifted tail
  simp only [List.replicate_zero, List.nil_append, layout] at inspect
  rw [← registerBlocks_append [0] following] at inspect
  rw [layout] at entry
  have fail := moveLeft (l := endBank) (r := true :: false :: tail) rows.zero
  have lastBlock := scanL back.returnOne (last + 1) leftBank (false :: true :: false :: tail)
  have finish := back.bank (gap + 1) before l (registerBlocks (last :: 0 :: following))
  have resume : List.replicate (last + 1) true ++ false :: true :: false :: tail =
      registerBlocks (last :: 0 :: following) := rfl
  rw [resume] at lastBlock
  exact entry.trans (inspect.trans (fail.trans (lastBlock.trans (by
    simpa only [returnFailure, registerBlocks_append, List.append_assoc] using finish))))

/-- A selected positive register is decremented with the same result in
both tables. The register bank's right exterior is blank. -/
theorem decrement_positive (gap n value : Nat) (ns following : List Nat) (l : List Bool) :
    let input := zc decrementEntry l (false :: (List.replicate (gap + 2) false ++
      registerBlocks (n :: ns) ++ false :: registerBlocks ((value + 1) :: following)))
    let output := zl breakZero l (List.replicate (gap + 4) false ++
      registerBlocks ((n :: ns) ++ value :: following))
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  ⟨positive_decrement dec_rows.1 return_success_rows.1 gap n value ns following l,
   positive_decrement dec_rows.2 return_success_rows.2 gap n value ns following l⟩

/-- A selected zero register is unchanged and takes the failure return. -/
theorem decrement_zero (gap last : Nat) (before following : List Nat) (l : List Bool) :
    let input := zc decrementEntry l (false :: (List.replicate (gap + 2) false ++
      registerBlocks (before ++ [last]) ++ false :: registerBlocks (0 :: following)))
    let output := zl breakOne l (List.replicate (gap + 4) false ++
      registerBlocks (before ++ last :: 0 :: following))
    Reach canonicalMachine input output ∧ Reach unmerged input output :=
  ⟨zero_decrement dec_rows.1 failure_rows.1 gap last before following l,
   zero_decrement dec_rows.2 failure_rows.2 gap last before following l⟩

end PalomarI0469.Runtime
