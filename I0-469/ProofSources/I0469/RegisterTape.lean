module
public import I0469.RoutedDecoder

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

/-- A register is one nonempty unary block followed by a separator. -/
def registerBlocks : List Nat → List Bool
  | [] => []
  | n :: ns => List.replicate (n + 1) true ++ false :: registerBlocks ns

theorem registerBlocks_append (as bs : List Nat) :
    registerBlocks (as ++ bs) = registerBlocks as ++ registerBlocks bs := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [registerBlocks, ih, List.append_assoc]

theorem blocks_end_in_zero (n : Nat) (ns : List Nat) :
    ∃ remainder, (registerBlocks (n :: ns)).reverse = false :: remainder := by
  induction ns generalizing n with
  | nil =>
    refine ⟨List.replicate (n + 1) true, ?_⟩
    simp [registerBlocks, List.reverse_append, List.reverse_replicate]
  | cons k ks ih =>
    obtain ⟨tail, eq⟩ := ih k
    refine ⟨tail ++ (registerBlocks [n]).reverse, ?_⟩
    rw [show n :: k :: ks = [n] ++ k :: ks from rfl, registerBlocks_append,
      List.reverse_append, eq]
    rfl

theorem moveRight {M : TMN} {q q' : Nat} {bit write : Bool} {l r : List Bool}
    (row : M q bit = some (write, true, q')) :
    Reach M (zc q l (bit :: r)) (zc q' (write :: l) r) :=
  Reach.of_step (zR row)

theorem moveLeft {M : TMN} {q q' : Nat} {bit write : Bool} {l r : List Bool}
    (row : M q bit = some (write, false, q')) :
    Reach M (zl q (bit :: l) r) (zl q' l (write :: r)) :=
  Reach.of_step (zL row)

/-- The read-only outward scan shared by increment and selection. -/
structure BankScanRows (M : TMN) (gap ones separator : Nat) : Prop where
  gapZero : M gap false = some (false, true, gap)
  gapOne : M gap true = some (true, true, ones)
  onesOne : M ones true = some (true, true, ones)
  onesZero : M ones false = some (false, true, separator)
  sepOne : M separator true = some (true, true, ones)

theorem BankScanRows.block {M : TMN} {gap ones separator q : Nat}
    (rows : BankScanRows M gap ones separator) (entry : M q true = some (true, true, ones))
    (n : Nat) (l r : List Bool) :
    Reach M (zc q l (registerBlocks [n] ++ r))
      (zc separator ((registerBlocks [n]).reverse ++ l) r) := by
  have first := moveRight (l := l) (r := List.replicate n true ++ false :: r) entry
  have scan := scanR rows.onesOne n (true :: l) (false :: r)
  have last := moveRight (l := List.replicate n true ++ true :: l) (r := r) rows.onesZero
  have block : registerBlocks [n] = true :: (List.replicate n true ++ [false]) := rfl
  have back : (registerBlocks [n]).reverse = false :: (List.replicate n true ++ [true]) := by
    rw [block, List.reverse_cons, List.reverse_append, List.reverse_replicate]
    rfl
  rw [back, block]
  simp only [List.cons_append, List.append_assoc]
  exact first.trans (scan.trans last)

theorem BankScanRows.blocks {M : TMN} {gap ones separator : Nat}
    (rows : BankScanRows M gap ones separator) (ns : List Nat) (l r : List Bool) :
    Reach M (zc separator l (registerBlocks ns ++ r))
      (zc separator ((registerBlocks ns).reverse ++ l) r) := by
  induction ns generalizing l with
  | nil => exact Reach.refl _ _
  | cons n ns ih =>
    rw [show n :: ns = [n] ++ ns from rfl, registerBlocks_append]
    simpa only [List.reverse_append, List.append_assoc] using
      (rows.block rows.sepOne n l (registerBlocks ns ++ r)).trans
        (ih ((registerBlocks [n]).reverse ++ l))

theorem BankScanRows.bank {M : TMN} {gap ones separator : Nat}
    (rows : BankScanRows M gap ones separator) (blankCount n : Nat)
    (ns : List Nat) (l r : List Bool) :
    Reach M (zc gap l (List.replicate blankCount false ++ registerBlocks (n :: ns) ++ r))
      (zc separator ((registerBlocks (n :: ns)).reverse ++ List.replicate blankCount false ++ l) r) := by
  have acrossGap := scanR rows.gapZero blankCount l (registerBlocks (n :: ns) ++ r)
  have head := rows.block rows.gapOne n (List.replicate blankCount false ++ l)
    (registerBlocks ns ++ r)
  have tail := rows.blocks ns ((registerBlocks [n]).reverse ++ List.replicate blankCount false ++ l) r
  rw [show n :: ns = [n] ++ ns from rfl, registerBlocks_append] at acrossGap ⊢
  simp only [List.reverse_append, List.append_assoc] at acrossGap head tail ⊢
  exact acrossGap.trans (head.trans tail)

/-- Return controls for a register operation. -/
structure ReturnControls where
  entry : Nat
  oneZero : Nat
  gap : Nat
  finish : Nat

def breakZero : Nat := 24

def returnSuccess : ReturnControls := ⟨37, 52, 70, breakZero⟩

structure BankReturnRows (M : TMN) (ports : ReturnControls) : Prop where
  returnOne : M ports.entry true = some (true, false, ports.entry)
  returnZero : M ports.entry false = some (false, false, ports.oneZero)
  afterZeroOne : M ports.oneZero true = some (true, false, ports.entry)
  afterZeroZero : M ports.oneZero false = some (false, false, ports.gap)
  returnGapZero : M ports.gap false = some (false, false, ports.gap)
  returnGapOne : M ports.gap true = some (false, false, ports.finish)

theorem return_success_rows :
    BankReturnRows canonicalMachine returnSuccess ∧ BankReturnRows unmerged returnSuccess := by
  constructor <;> constructor <;> decide +kernel

private theorem back_one_block {M : TMN} {ports : ReturnControls} (rows : BankReturnRows M ports)
    (n : Nat) (l r : List Bool) :
    Reach M (zl ports.entry (false :: (List.replicate (n + 1) true ++ l)) r)
      (zl ports.entry l (List.replicate (n + 1) true ++ false :: r)) := by
  have sep := moveLeft (l := true :: (List.replicate n true ++ l)) (r := r) rows.returnZero
  have first := moveLeft (l := List.replicate n true ++ l) (r := false :: r) rows.afterZeroOne
  have rest := scanL rows.returnOne n l (true :: false :: r)
  have output : List.replicate n true ++ true :: false :: r =
      List.replicate (n + 1) true ++ false :: r := by
    simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
  rw [← output]
  exact sep.trans (first.trans rest)

private theorem back_blocks {M : TMN} {ports : ReturnControls} (rows : BankReturnRows M ports)
    (ns : List Nat) (l r : List Bool) :
    Reach M (zl ports.entry ((registerBlocks ns).reverse ++ l) r)
      (zl ports.entry l (registerBlocks ns ++ r)) := by
  induction ns generalizing l r with
  | nil => exact Reach.refl _ _
  | cons n ns ih =>
    have tail := ih (false :: (List.replicate (n + 1) true ++ l)) r
    have head := back_one_block rows n l (registerBlocks ns ++ r)
    simpa [registerBlocks, List.reverse_append, List.reverse_replicate,
      List.append_assoc] using tail.trans head

private theorem back_gap {M : TMN} {ports : ReturnControls} (rows : BankReturnRows M ports)
    (gap : Nat) (l r : List Bool) :
    Reach M (zl ports.entry (List.replicate (gap + 2) false ++ true :: l) r)
      (zl ports.finish l (List.replicate (gap + 3) false ++ r)) := by
  have first := moveLeft (l := false :: (List.replicate gap false ++ true :: l))
    (r := r) rows.returnZero
  have second := moveLeft (l := List.replicate gap false ++ true :: l)
    (r := false :: r) rows.afterZeroZero
  have scan := scanL rows.returnGapZero gap (true :: l) (false :: false :: r)
  have last := moveLeft (l := l) (r := List.replicate gap false ++ false :: false :: r)
    rows.returnGapOne
  have output : false :: (List.replicate gap false ++ false :: false :: r) =
      List.replicate (gap + 3) false ++ r := by
    have append := List.replicate_append_replicate (n := gap) (m := 2) (a := false)
    have two : List.replicate 2 false = [false, false] := rfl
    rw [show gap + 3 = (gap + 2) + 1 by omega, List.replicate_succ, List.cons_append]
    simpa only [List.append_assoc, two, List.cons_append, List.nil_append] using
      congrArg (fun bits => false :: (bits ++ r)) append
  rw [← output]
  exact first.trans (second.trans (scan.trans last))

theorem BankReturnRows.bank {M : TMN} {ports : ReturnControls} (rows : BankReturnRows M ports)
    (gap : Nat) (ns : List Nat) (l r : List Bool) :
    Reach M (zl ports.entry ((registerBlocks ns).reverse ++ List.replicate (gap + 2) false ++ true :: l) r)
      (zl ports.finish l (List.replicate (gap + 3) false ++ registerBlocks ns ++ r)) := by
  simpa only [List.append_assoc] using
    (back_blocks rows ns (List.replicate (gap + 2) false ++ true :: l) r).trans
      (back_gap rows gap l (registerBlocks ns ++ r))

end PalomarI0469.Runtime
