module
public import I0469.ArithmeticBank
public import I0469.RegisterDecrement

@[expose] public section
namespace PalomarI0469.ArithmeticMachine

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open I0451.Arithmetization
open ArithmeticHalting (table)
open Runtime Decoder

variable {V : Type} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

local notation "Runs" => ModelReaches table

attribute [local irreducible] modelConfig modelFromLeft modelPush modelRepeat trace

/-! The arithmetic trace follows the same block operations as
`I0451.ArithmeticDecrement`, with the literal I0-469 control rows. -/

private theorem enter : machine decrementEntry false = some (true, true, 53) := by decide +kernel
private theorem inspect : machine decrementEntry true = some (true, false, 54) := by decide +kernel
private theorem gapZero : machine 53 false = some (false, true, 53) := by decide +kernel
private theorem gapOne : machine 53 true = some (false, true, 71) := by decide +kernel
private theorem blockOne : machine 71 true = some (true, true, 71) := by decide +kernel
private theorem blockZero : machine 71 false = some (true, true, 91) := by decide +kernel
private theorem nextBlock : machine 91 true = some (false, true, 71) := by decide +kernel
private theorem endBank : machine 91 false = some (false, true, 111) := by decide +kernel
private theorem seekOne : machine 111 true = some (true, true, 111) := by decide +kernel
private theorem seekZero : machine 111 false = some (false, false, decrementEntry) := by decide +kernel
private theorem inspectZero : machine 54 false = some (false, false, returnFailure.entry) := by decide +kernel
private theorem inspectOne : machine 54 true = some (true, true, 73) := by decide +kernel
private theorem shiftOne : machine 73 true = some (false, true, 73) := by decide +kernel
private theorem shiftZero : machine 73 false = some (true, true, 93) := by decide +kernel
private theorem checkOne : machine 93 true = some (true, true, 111) := by decide +kernel
private theorem checkZero : machine 93 false = some (false, false, selectPort) := by decide +kernel
private theorem clearLast : machine selectPort true = some (false, false, returnSuccess.entry) := by decide +kernel

private theorem return_failure : BankReturnRows machine returnFailure := by
  constructor <;> decide +kernel

private theorem across_block {q : Nat} (row : machine q true = some (false, true, 71))
    (n l r : V) :
    Runs (modelConfig q l (modelBlocks [n] r))
      (modelConfig 91 (modelRepeat true (n + 1) (modelPush false l)) r) := by
  simp only [modelBlocks, modelRepeat_succ]
  exact (ModelReaches.right (row_transition row) l _).trans
    ((ModelReaches.scanRight (row_transition blockOne) n (modelPush false l) _).trans
      (ModelReaches.right (row_transition blockZero) _ _))

private theorem shift_prefix (ns : List V) (l r : V) :
    Runs (modelConfig 91 l (modelBlocks ns (modelPush false r)))
      (modelConfig 111 (modelReverseBlocks ns (modelPush false l)) r) := by
  induction ns generalizing l with
  | nil => exact ModelReaches.right (row_transition endBank) l r
  | cons x xs ih =>
    exact (across_block nextBlock x l (modelBlocks xs (modelPush false r))).trans
      (ih (modelRepeat true (x + 1) (modelPush false l)))

private theorem shift_entry (gap n : V) (ns : List V) (l r : V) :
    Runs (modelConfig decrementEntry l (modelPush false (modelRepeat false (gap + 1 + 1)
      (modelBlocks (n :: ns) (modelPush false r)))))
      (modelConfig 111
        (modelReverseBlocks (n :: ns) (modelRepeat false (gap + 1 + 1 + 1) (modelPush true l))) r) := by
  let gapLeft := modelRepeat false (gap + 1 + 1) (modelPush true l)
  let body := modelBlocks (n :: ns) (modelPush false r)
  have first := ModelReaches.right (row_transition enter) l (modelRepeat false (gap + 1 + 1) body)
  have across := ModelReaches.scanRight (row_transition gapZero) (gap + 1 + 1) (modelPush true l) body
  have blocks : Runs (modelConfig 53 gapLeft body)
      (modelConfig 111 (modelReverseBlocks (n :: ns) (modelPush false gapLeft)) r) :=
    (across_block gapOne n gapLeft (modelBlocks ns (modelPush false r))).trans
      (shift_prefix ns (modelRepeat true (n + 1) (modelPush false gapLeft)) r)
  rw [modelRepeat_succ false (gap + 1 + 1) (modelPush true l)]
  exact first.trans (across.trans blocks)

private theorem inspect_target (n l r : V) :
    Runs (modelConfig 111 l (modelRepeat true (n + 1) (modelPush false r)))
      (modelFromLeft 54 (modelRepeat true n l) (modelPush true (modelPush false r))) := by
  have scan := ModelReaches.scanRight (row_transition seekOne) (n + 1) l (modelPush false r)
  rw [modelRepeat_succ true n l] at scan
  exact scan.trans ((ModelReaches.enterLeft (row_transition seekZero) _ r).trans
    (ModelReaches.moveLeft (row_transition inspect) _ _))

private theorem shift_suffix (ns : List V) (l : V) :
    Runs (modelConfig 73 l (modelPush false (modelBlocks ns 0)))
      (modelFromLeft returnSuccess.entry (modelReverseBlocks ns l) 0) := by
  induction ns generalizing l with
  | nil =>
    have stop : Runs (modelConfig 93 (modelPush true l) (0 : V))
        (modelFromLeft selectPort (modelPush true l) 0) := by
      simpa only [modelPush_false_zero] using
        ModelReaches.enterLeft (row_transition checkZero) (modelPush true l) (0 : V)
    simpa only [modelBlocks, modelReverseBlocks, modelPush_false_zero] using
      (ModelReaches.right (row_transition shiftZero) l (0 : V)).trans
        (stop.trans (ModelReaches.moveLeft (row_transition clearLast) l (0 : V)))
  | cons n ns ih =>
    let tail := modelBlocks ns (0 : V)
    let written := modelRepeat true n l
    have first := ModelReaches.right (row_transition shiftZero) l
      (modelPush true (modelRepeat true n (modelPush false tail)))
    have entry := ModelReaches.right (row_transition checkOne) (modelPush true l)
      (modelRepeat true n (modelPush false tail))
    have scanned := ModelReaches.scanRight (row_transition seekOne) n (modelPush true (modelPush true l))
      (modelPush false tail)
    rw [modelRepeat_push, modelRepeat_push] at scanned
    have turned := ModelReaches.enterLeft (row_transition seekZero) (modelPush true (modelPush true written)) tail
    have examine := ModelReaches.moveLeft (row_transition inspect) (modelPush true written) (modelPush false tail)
    have next := ModelReaches.leaveLeft (row_transition inspectOne) written (modelPush true (modelPush false tail))
    have clear := ModelReaches.right (row_transition shiftOne) (modelPush true written) (modelPush false tail)
    have rest := ih (modelPush false (modelPush true written))
    simpa only [modelBlocks, modelReverseBlocks, modelRepeat_succ, written, tail] using
      first.trans (entry.trans (scanned.trans (turned.trans (examine.trans (next.trans (clear.trans rest))))))

/-- A positive selected unary block loses one unit in any arithmetic model. -/
theorem decrement_positive (gap x n : V) (xs following : List V) (l : V) :
    Runs (modelConfig decrementEntry l (modelPush false (modelRepeat false (gap + 1 + 1)
      (modelBlocks (x :: xs) (modelPush false (modelBlocks ((n + 1) :: following) 0))))))
      (modelFromLeft breakZero l
        (modelRepeat false (gap + 1 + 1 + 1 + 1) (modelBlocks ((x :: xs) ++ n :: following) 0))) := by
  let shifted := modelReverseBlocks (x :: xs) (modelRepeat false (gap + 1 + 1 + 1) (modelPush true l))
  let tail := modelBlocks following (0 : V)
  have entry := shift_entry gap x xs l (modelBlocks ((n + 1) :: following) 0)
  have examine := inspect_target (n + 1) shifted tail
  rw [modelRepeat_succ true n shifted] at examine
  have jump := ModelReaches.leaveLeft (row_transition inspectOne) (modelRepeat true n shifted)
    (modelPush true (modelPush false tail))
  have clear := ModelReaches.right (row_transition shiftOne) (modelPush true (modelRepeat true n shifted))
    (modelPush false tail)
  have rest := shift_suffix following (modelPush false (modelPush true (modelRepeat true n shifted)))
  have finish := return_bank return_success (gap + 1) ((x :: xs) ++ n :: following) l (0 : V)
  rw [modelReverseBlocks_append] at finish
  simp only [modelReverseBlocks, modelRepeat_succ true n, returnSuccess] at finish
  exact entry.trans (examine.trans (jump.trans (clear.trans (rest.trans finish))))

/-- A zero selected register preserves the bank and takes the failure return. -/
theorem decrement_zero (gap last : V) (before following : List V) (l : V) :
    Runs (modelConfig decrementEntry l (modelPush false (modelRepeat false (gap + 1 + 1)
      (modelBlocks (before ++ [last]) (modelPush false (modelBlocks (0 :: following) 0))))))
      (modelFromLeft breakOne l
        (modelRepeat false (gap + 1 + 1 + 1 + 1) (modelBlocks (before ++ last :: 0 :: following) 0))) := by
  let gapLeft := modelRepeat false (gap + 1 + 1 + 1) (modelPush true l)
  let leftPrefix := modelReverseBlocks before gapLeft
  let leftOnes := modelRepeat true (last + 1) leftPrefix
  let tail := modelBlocks following (0 : V)
  have entry : Runs (modelConfig decrementEntry l (modelPush false (modelRepeat false (gap + 1 + 1)
      (modelBlocks (before ++ [last]) (modelPush false (modelBlocks (0 :: following) 0))))))
      (modelConfig 111 (modelReverseBlocks (before ++ [last]) gapLeft) (modelBlocks (0 :: following) 0)) := by
    cases before with
    | nil => exact shift_entry gap last [] l _
    | cons b bs => exact shift_entry gap b (bs ++ [last]) l _
  have layout : modelReverseBlocks (before ++ [last]) gapLeft = modelPush false leftOnes := by
    rw [modelReverseBlocks_append] <;> rfl
  rw [layout] at entry
  have examine := inspect_target 0 (modelPush false leftOnes) tail
  rw [modelRepeat_zero] at examine
  have failed := ModelReaches.moveLeft (row_transition inspectZero) leftOnes (modelPush true (modelPush false tail))
  have across := ModelReaches.scanLeft (row_transition return_failure.returnOne) (last + 1) leftPrefix
    (modelPush false (modelPush true (modelPush false tail)))
  have finish := return_bank return_failure (gap + 1) before l
    (modelRepeat true (last + 1) (modelPush false (modelPush true (modelPush false tail))))
  rw [modelBlocks_append before (last :: 0 :: following) (0 : V)]
  simpa only [modelBlocks, modelRepeat_succ true (0 : V), modelRepeat_zero, returnFailure, tail] using
    entry.trans (examine.trans (failed.trans (across.trans finish)))

end PalomarI0469.ArithmeticMachine
