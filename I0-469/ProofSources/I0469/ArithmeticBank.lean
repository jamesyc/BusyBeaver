module
public import I0469.ArithmeticMachine
public import I0469.RegisterSelect
public import I0451.ArithmeticRegisters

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

theorem scan_block {gap ones separator q : Nat} (rows : BankScanRows machine gap ones separator)
    (entry : machine q true = some (true, true, ones)) (n l r : V) :
    Runs (modelConfig q l (modelBlocks [n] r))
      (modelConfig separator (modelReverseBlocks [n] l) r) := by
  simp only [modelBlocks, modelReverseBlocks, modelRepeat_succ]
  rw [← modelRepeat_push true n l]
  exact (ModelReaches.right (row_transition entry) l _).trans
    ((ModelReaches.scanRight (row_transition rows.onesOne) n _ _).trans
      (ModelReaches.right (row_transition rows.onesZero) _ r))

private theorem scan_blocks {gap ones separator : Nat} (rows : BankScanRows machine gap ones separator)
    (ns : List V) (l r : V) :
    Runs (modelConfig separator l (modelBlocks ns r))
      (modelConfig separator (modelReverseBlocks ns l) r) := by
  induction ns generalizing l with
  | nil => exact ModelReaches.refl table _
  | cons n ns ih =>
    exact (scan_block rows rows.sepOne n l (modelBlocks ns r)).trans
      (ih (modelReverseBlocks [n] l))

theorem scan_bank {gap ones separator : Nat} (rows : BankScanRows machine gap ones separator)
    (width n : V) (ns : List V) (l r : V) :
    Runs (modelConfig gap l (modelRepeat false width (modelBlocks (n :: ns) r)))
      (modelConfig separator (modelReverseBlocks (n :: ns) (modelRepeat false width l)) r) :=
  (ModelReaches.scanRight (row_transition rows.gapZero) width l _).trans
    ((scan_block rows rows.gapOne n (modelRepeat false width l) (modelBlocks ns r)).trans
      (scan_blocks rows ns _ r))

private theorem return_block {ports : ReturnControls} (rows : BankReturnRows machine ports) (n l r : V) :
    Runs (modelFromLeft ports.entry (modelReverseBlocks [n] l) r)
      (modelFromLeft ports.entry l (modelBlocks [n] r)) := by
  simp only [modelBlocks, modelReverseBlocks, modelRepeat_succ]
  rw [← modelRepeat_push true n (modelPush false r)]
  exact (ModelReaches.moveLeft (row_transition rows.returnZero) _ _).trans
    ((ModelReaches.moveLeft (row_transition rows.afterZeroOne) _ _).trans
      (ModelReaches.scanLeft (row_transition rows.returnOne) n _ _))

private theorem return_blocks {ports : ReturnControls} (rows : BankReturnRows machine ports)
    (ns : List V) (l r : V) :
    Runs (modelFromLeft ports.entry (modelReverseBlocks ns l) r)
      (modelFromLeft ports.entry l (modelBlocks ns r)) := by
  induction ns generalizing l r with
  | nil => exact ModelReaches.refl table _
  | cons n ns ih =>
    exact (ih (modelReverseBlocks [n] l) r).trans (return_block rows n l (modelBlocks ns r))

theorem return_bank {ports : ReturnControls} (rows : BankReturnRows machine ports)
    (gap : V) (ns : List V) (l r : V) :
    Runs (modelFromLeft ports.entry
      (modelReverseBlocks ns (modelRepeat false (gap + 1 + 1) (modelPush true l))) r)
      (modelFromLeft ports.finish l (modelRepeat false (gap + 1 + 1 + 1) (modelBlocks ns r))) := by
  refine (return_blocks rows ns _ r).trans ?_
  simp only [modelRepeat_succ]
  refine (ModelReaches.moveLeft (row_transition rows.returnZero) _ _).trans
    ((ModelReaches.moveLeft (row_transition rows.afterZeroZero) _ _).trans
      ((ModelReaches.scanLeft (row_transition rows.returnGapZero) gap _ _).trans ?_))
  rw [← modelRepeat_push, ← modelRepeat_push]
  exact ModelReaches.moveLeft (row_transition rows.returnGapOne) l _

theorem return_success : BankReturnRows machine returnSuccess := by
  constructor <;> decide +kernel

private theorem increment_scan : BankScanRows machine incrementScan 77 95 := by
  constructor <;> decide +kernel

/-- The literal increment strobe and the register-bank return work for
internally finite unary blocks and for arbitrary arithmetic-model tails. -/
theorem increment_strobe (gap n : V) (ns : List V) (l r : V) :
    Runs (modelConfig incrementPort l (modelPush true (modelPush false
      (modelRepeat false (gap + 1 + 1) (modelBlocks (n :: ns) (modelPush false r))))))
      (modelFromLeft breakZero l (modelRepeat false (gap + 1 + 1 + 1 + 1)
        (modelBlocks (n :: ns) (modelPush true r)))) := by
  have strobe : machine incrementPort true = some (true, true, incrementScan) := by decide +kernel
  have turn : machine 95 false = some (true, false, returnSuccess.entry) := by decide +kernel
  refine (ModelReaches.right (row_transition strobe) l _).trans ?_
  rw [← modelRepeat_succ false (gap + 1 + 1)]
  refine (scan_bank increment_scan (gap + 1 + 1 + 1) n ns (modelPush true l) _).trans ?_
  exact (ModelReaches.enterLeft (row_transition turn) _ r).trans
    (return_bank return_success (gap + 1) (n :: ns) l (modelPush true r))

private theorem select_scan : BankScanRows machine 36 51 69 := by
  constructor <;> decide +kernel

private theorem reverse_separator (n : V) (ns : List V) (tail : V) :
    ∃ body, modelReverseBlocks (n :: ns) tail = modelPush false body := by
  induction ns generalizing n tail with
  | nil => exact ⟨_, rfl⟩
  | cons k ks ih => exact ih k (modelPush false (modelRepeat true (n + 1) tail))

private theorem slide_separator (value l r : V) :
    Runs (modelConfig 69 (modelReverseBlocks [value] (modelPush false l)) (modelPush false r))
      (modelFromLeft returnSuccess.entry (modelPush false l) (modelPush false (modelBlocks [value] r))) := by
  have start : machine 69 false = some (false, false, 90) := by decide +kernel
  have slide : machine 90 false = some (true, false, 110) := by decide +kernel
  have across : machine 110 true = some (true, false, 110) := by decide +kernel
  have turn : machine 110 false = some (false, true, 90) := by decide +kernel
  have finish : machine 90 true = some (false, false, returnSuccess.entry) := by decide +kernel
  refine (ModelReaches.enterLeft (row_transition start) _ r).trans ?_
  refine (ModelReaches.moveLeft (row_transition slide) _ _).trans ?_
  have sweep := ModelReaches.scanLeft (row_transition across) (value + 1)
    (modelPush false l) (modelPush true (modelPush false r))
  rw [modelRepeat_push true (value + 1) (modelPush false r)] at sweep
  exact sweep.trans ((ModelReaches.leaveLeft (row_transition turn) l _).trans
    (ModelReaches.enterLeft (row_transition finish) (modelPush false l) _))

/-- The selector moves a delimiter across an entire register, even when
the block's unary length is nonstandard in the arithmetic model. -/
theorem select_preceding (gap n : V) (ns : List V) (value l r : V) :
    Runs (modelConfig selectPort l (modelPush false (modelRepeat false (gap + 1 + 1)
      (modelBlocks ((n :: ns) ++ [value]) (modelPush false r)))))
      (modelFromLeft breakZero l (modelRepeat false (gap + 1 + 1 + 1)
        (modelBlocks (n :: ns) (modelPush false (modelBlocks [value] r))))) := by
  have start : machine selectPort false = some (true, true, 36) := by decide +kernel
  let leftBank := modelReverseBlocks (n :: ns) (modelRepeat false (gap + 1 + 1) (modelPush true l))
  rw [modelBlocks_append]
  refine (ModelReaches.right (row_transition start) l _).trans ?_
  refine (scan_bank select_scan (gap + 1 + 1) n ns (modelPush true l) _).trans ?_
  change Runs (modelConfig 69 leftBank (modelBlocks [value] (modelPush false r))) _
  refine (scan_block select_scan select_scan.sepOne value leftBank (modelPush false r)).trans ?_
  have slide : Runs (modelConfig 69 (modelReverseBlocks [value] leftBank) (modelPush false r))
      (modelFromLeft returnSuccess.entry leftBank (modelPush false (modelBlocks [value] r))) := by
    obtain ⟨body, shape⟩ := reverse_separator n ns (modelRepeat false (gap + 1 + 1) (modelPush true l))
    rw [show leftBank = modelPush false body from shape]
    exact slide_separator value body r
  exact slide.trans (return_bank return_success gap (n :: ns) l (modelPush false (modelBlocks [value] r)))

end PalomarI0469.ArithmeticMachine
