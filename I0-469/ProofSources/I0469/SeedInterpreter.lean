module
public import I0469.NativeStartup
public import I0469.Seed

@[expose] public section
namespace PalomarI0469.Seed
open PalomarI0469.Runtime Decoder

set_option maxRecDepth 10000

/-- Normalized sites of the rehomed seed, through entry to READ. -/
def site : PC → List Bool
  | .fresh => [false, false, false]
  | .debitDone => [false, false, true]
  | .testNext => [false, true, false, false]
  | .creditList => [false, true, false, true, false, false]
  | .creditScratch => [false, true, false, true, false, true]
  | .copyBack => [false, true, false, true, true]
  | .creditNext => [false, true, true, false, false]
  | .testScratch => [false, true, true, false, true]
  | .restoreBack => [false, true, true, true]
  | .reader => [true, false, false, false, false]

/-- The five untouched registers, from Param2 down to TopWFF, preceded by
the other scratch lane. -/
def middle (r : Registers) : List Nat :=
  [r.scratch1, r.other 4, r.other 3, r.other 2, r.other 1, r.other 0]

def bank (reserve : List Nat) (r : Registers) : List Nat :=
  reserve ++ r.proofList :: r.scratch2 :: (middle r ++ [r.nextProof])

def encode (reserve : List Nat) (pc : PC) (r : Registers) : ProgramState :=
  ⟨site pc, bank reserve r⟩

/-- Trailing zeros in the stored address have no effect on decoding. -/
def Matches (reserve : List Nat) (s : ProgramState) (c : PC × Registers) : Prop :=
  tapeCode s.address = tapeCode (site c.1) ∧ s.bank = bank reserve c.2

private inductive Lane where
  | candidate | work | pending

private def Lane.rank : Lane → Fin 9
  | .candidate => 0
  | .work => 7
  | .pending => 8

private def Lane.read (c : Lane) (r : Registers) : Nat :=
  match c with
  | .candidate => r.nextProof
  | .work => r.scratch2
  | .pending => r.proofList

private def Lane.write (c : Lane) (r : Registers) (v : Nat) : Registers :=
  match c with
  | .candidate => { r with nextProof := v }
  | .work => { r with scratch2 := v }
  | .pending => { r with proofList := v }

private def Lane.before (c : Lane) (reserve : List Nat) (r : Registers) : List Nat :=
  match c with
  | .candidate => reserve ++ ([r.proofList, r.scratch2] ++ middle r)
  | .work => reserve ++ [r.proofList]
  | .pending => reserve

private def Lane.after (c : Lane) (r : Registers) : List Nat :=
  match c with
  | .candidate => []
  | .work => middle r ++ [r.nextProof]
  | .pending => r.scratch2 :: (middle r ++ [r.nextProof])

private theorem Lane.slot (c : Lane) (reserve : List Nat) (r : Registers) (v : Nat) :
    bank reserve (c.write r v) = c.before reserve r ++ v :: c.after r := by
  cases c <;> simp [bank, Lane.before, Lane.after, Lane.write, middle, List.append_assoc]

private theorem Lane.read_slot (c : Lane) (reserve : List Nat) (r : Registers) :
    bank reserve r = c.before reserve r ++ c.read r :: c.after r := by
  cases c <;> simp [bank, Lane.before, Lane.after, Lane.read, List.append_assoc]

private theorem Lane.rank_ok (c : Lane) (r : Registers) : (c.after r).length = c.rank.val := by
  cases c <;> rfl

private theorem Lane.has_reserve (c : Lane) {reserve : List Nat} (h : reserve ≠ [])
    (r : Registers) : c.before reserve r ≠ [] := by
  cases c <;> simp [Lane.before, h]

private theorem arithmetic_site {pc : PC} {c : Lane} {op : RegisterOp}
    (decoded : decodeInstruction 118 root (tapeCode (site pc)) =
      some (site pc, issueControl op c.rank, 0))
    (reserve : List Nat) (nonempty : reserve ≠ []) (r : Registers) :
    execute (encode reserve pc r) =
      match op, c.read r with
      | .inc, v => some (some
          (⟨(addressCarry (site pc).reverse).reverse, bank reserve (c.write r (v + 1))⟩, 0))
      | .dec, v + 1 => some (some
          (⟨(addressCarry (site pc).reverse).reverse, bank reserve (c.write r v)⟩, 1))
      | .dec, 0 => (stripMarked false (site pc).reverse 1).map fun rest =>
          some (⟨(addressCarry rest).reverse, bank reserve r⟩, (site pc).length - rest.length + 1) := by
  have reduce : execute (encode reserve pc r) =
      arithmeticEffect (site pc) (bank reserve r) op c.rank := by
    simpa [execute, encode, decoded] using execute_at_issue (site pc) (bank reserve r) op c.rank
  rw [reduce, c.read_slot reserve r, arithmetic_on_split _ _ _ _ _ _ (c.rank_ok r)
    (c.has_reserve nonempty r)]
  cases op <;> cases c.read r <;> simp only [Lane.slot]

private theorem inc_site {pc next : PC} {c : Lane}
    (decoded : decodeInstruction 118 root (tapeCode (site pc)) =
      some (site pc, issueControl .inc c.rank, 0))
    (advance : tapeCode (addressCarry (site pc).reverse).reverse = tapeCode (site next))
    (reserve : List Nat) (nonempty : reserve ≠ []) (r : Registers)
    (model : step true (pc, r) = (next, c.write r (c.read r + 1))) :
    ∃ s growth, execute (encode reserve pc r) = some (some (s, growth)) ∧
      Matches reserve s (step true (pc, r)) := by
  rw [model]
  exact ⟨_, 0, arithmetic_site decoded reserve nonempty r, advance, rfl⟩

private theorem dec_site {pc yes no : PC} {c : Lane} {rest : List Bool}
    (decoded : decodeInstruction 118 root (tapeCode (site pc)) =
      some (site pc, issueControl .dec c.rank, 0))
    (advance : tapeCode (addressCarry (site pc).reverse).reverse = tapeCode (site yes))
    (skip : stripMarked false (site pc).reverse 1 = some rest)
    (skipTarget : tapeCode (addressCarry rest).reverse = tapeCode (site no))
    (reserve : List Nat) (nonempty : reserve ≠ []) (r : Registers)
    (model : step true (pc, r) =
      if c.read r = 0 then (no, r) else (yes, c.write r (c.read r - 1))) :
    ∃ s growth, execute (encode reserve pc r) = some (some (s, growth)) ∧
      Matches reserve s (step true (pc, r)) := by
  have execution := arithmetic_site decoded reserve nonempty r
  cases value : c.read r with
  | zero =>
    simp [value] at model
    simp only [value, skip, Option.map_some] at execution
    rw [model]
    exact ⟨_, _, execution, skipTarget, rfl⟩
  | succ v =>
    simp [value] at model
    simp only [value] at execution
    rw [model]
    exact ⟨_, 1, execution, advance, rfl⟩

private theorem jump_site {pc next : PC} {port growth : Nat} {address : List Bool}
    (decoded : decodeInstruction 118 root (tapeCode (site pc)) = some (site pc, port, 0))
    (pure : purePort port = true) (regular : port ≠ workingStates)
    (action : pureUpdate port (site pc) = some (address, growth))
    (target : tapeCode address = tapeCode (site next))
    (reserve : List Nat) (r : Registers)
    (model : step true (pc, r) = (next, r)) :
    ∃ s growth, execute (encode reserve pc r) = some (some (s, growth)) ∧
      Matches reserve s (step true (pc, r)) := by
  rw [model]
  refine ⟨⟨address, bank reserve r⟩, growth, ?_, target, rfl⟩
  simp [execute, encode, decoded, executeEffect, pure, regular, action]

private theorem seed_control (pc : PC) (r : Registers) (reserve : List Nat)
    (nonempty : reserve ≠ []) (inside : pc ≠ .reader) :
    ∃ s growth, execute (encode reserve pc r) = some (some (s, growth)) ∧
      Matches reserve s (step true (pc, r)) := by
  cases pc with
  | fresh =>
    exact dec_site (c := .pending) (yes := .debitDone) (no := .testNext) (rest := [false, false]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) reserve nonempty r rfl
  | debitDone =>
    exact jump_site (port := breakOne) (growth := 2) (address := [true]) (next := .reader)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) reserve r rfl
  | testNext =>
    exact dec_site (c := .candidate) (yes := .creditList) (no := .creditNext) (rest := [false, true, false]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) reserve nonempty r rfl
  | creditList =>
    exact inc_site (c := .pending) (next := .creditScratch) (by decide +kernel)
      (by decide +kernel) reserve nonempty r rfl
  | creditScratch =>
    exact inc_site (c := .work) (next := .copyBack) (by decide +kernel)
      (by decide +kernel) reserve nonempty r rfl
  | copyBack =>
    exact jump_site (port := continueOne) (growth := 2) (address := [false, true, false])
      (next := .testNext) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) reserve r rfl
  | creditNext =>
    exact inc_site (c := .candidate) (next := .testScratch) (by decide +kernel)
      (by decide +kernel) reserve nonempty r rfl
  | testScratch =>
    exact dec_site (c := .work) (yes := .restoreBack) (no := .reader) (rest := [true, true, false]) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) reserve nonempty r rfl
  | restoreBack =>
    exact jump_site (port := continueZero) (growth := 1) (address := [false, true, true])
      (next := .creditNext) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) reserve r rfl
  | reader => exact (inside rfl).elim

private theorem matches_execute {reserve : List Nat} {s : ProgramState} {c : PC × Registers}
    (input : Matches reserve s c) (nonempty : reserve ≠ []) (inside : c.1 ≠ .reader) :
    ∃ next growth, execute s = some (some (next, growth)) ∧
      Matches reserve next (step true c) := by
  have executeEq : execute s = execute (encode reserve c.1 c.2) := by
    simp only [execute, encode, input.1, input.2]
  rw [executeEq]
  exact seed_control c.1 c.2 reserve nonempty inside

private theorem reader_absorbs (fuel : Nat) (r : Registers) :
    run true fuel (.reader, r) = (.reader, r) := by
  induction fuel with
  | zero => rfl
  | succ n ih => exact ih

/-- A successful symbolic seed calculation reaches the exact native
reader. The replay stops at that boundary, even if the symbolic run
continues to count idle steps there. -/
theorem realizes_reader {reserve : List Nat} {s : ProgramState} {c : PC × Registers}
    {fuel : Nat} {result : Registers}
    (input : Matches reserve s c) (nonempty : reserve ≠ [])
    (finished : run true fuel c = (.reader, result)) :
    ∃ ticks next, ticks ≤ fuel ∧ runProgram ticks s = some next ∧
      Matches reserve next (.reader, result) := by
  induction fuel generalizing s c with
  | zero =>
    have initial : c = (.reader, result) := finished
    exact ⟨0, s, Nat.le_refl _, rfl, initial ▸ input⟩
  | succ n ih =>
    by_cases already : c.1 = .reader
    · have pair : c = (.reader, c.2) := Prod.ext already rfl
      have same : run true (n + 1) c = c := by
        calc
          _ = run true (n + 1) (.reader, c.2) := congrArg (run true (n + 1)) pair
          _ = (.reader, c.2) := reader_absorbs _ _
          _ = _ := pair.symm
      have initial := same.symm.trans finished
      exact ⟨0, s, Nat.zero_le _, rfl, initial ▸ input⟩
    · obtain ⟨middle, _, execution, matched⟩ := matches_execute input nonempty already
      have remainder : run true n (step true c) = (.reader, result) := finished
      obtain ⟨k, next, bound, replay, target⟩ := ih matched remainder
      exact ⟨k + 1, next, Nat.succ_le_succ bound, by simpa [runProgram, execution] using replay, target⟩

/-- The exact empty-header path installs the candidate and restores
the two scratch counters before READ. -/
theorem executable_fresh_empty {reserve : List Nat} {s : ProgramState} {r : Registers}
    (input : Matches reserve s (.fresh, r)) (nonempty : reserve ≠ [])
    (empty : r.proofList = 0) (scratch₁ : r.scratch1 = 0) (scratch₂ : r.scratch2 = 0) :
    ∃ ticks next, ticks ≤ 7 * r.nextProof + 4 ∧ runProgram ticks s = some next ∧
      Matches reserve next (.reader, { r with nextProof := r.nextProof + 1, proofList := r.nextProof }) :=
  realizes_reader input nonempty (fresh_empty true r empty scratch₁ scratch₂)

/-- A nonempty header debits the proof list and leaves the other slots unchanged. -/
theorem executable_fresh_nonempty {reserve : List Nat} {s : ProgramState} {r : Registers}
    (input : Matches reserve s (.fresh, r)) (nonempty : reserve ≠ [])
    (full : r.proofList ≠ 0) :
    ∃ ticks next, ticks ≤ 2 ∧ runProgram ticks s = some next ∧
      Matches reserve next (.reader, { r with proofList := r.proofList - 1 }) :=
  realizes_reader input nonempty (fresh_nonempty true r full)

theorem reader_decodes :
    decodeInstruction 118 root (tapeCode (site .reader)) =
      some (site .reader, issueControl .dec 8, 0) := by
  decide +kernel

def initialReserve : List Nat := initialBank.take 192

def clean : Registers := ⟨0, 0, 0, 0, fun _ => 0⟩

/-- The program's first READ boundary has candidate zero installed and
the next candidate counter set to one. -/
theorem native_reader_run :
    ∃ ticks s, runProgram ticks nativeInitial = some s ∧
      Matches initialReserve s (.reader, { clean with nextProof := 1 }) := by
  have initial : Matches initialReserve nativeInitial (.fresh, clean) := by
    constructor <;> decide +kernel
  obtain ⟨ticks, s, _, path, after⟩ := executable_fresh_empty initial
    (by decide +kernel) rfl rfl rfl
  exact ⟨ticks, s, path, after⟩

end PalomarI0469.Seed
