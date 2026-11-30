module
public import I0469.NativeResolver
public import I0469.SeedInterpreter

@[expose] public section
namespace PalomarI0469.NativeReader
open NativeControl M6.Source.Cantor
open PalomarI0469.Runtime

set_option maxRecDepth 10000

/-- The Cantor unpacking loop reaches a boundary with the decoded
coordinates in the two scratch counters. -/
structure Split (stem : Site) (source : Fin 9) : Prop where
  take : Decrement (atSite stem "000") (atSite stem "00100") (atSite stem "010") source
  incSecond : Increment (atSite stem "00100") (atSite stem "0010100") 7
  testFirst : Decrement (atSite stem "0010100") (atSite stem "0010101") (atSite stem "0010110") 6
  keepSecond : Jump (atSite stem "0010101") (atSite stem "0011") breakOne
  wrap : Transfer (atSite stem "0010110") (atSite stem "0011") 7 6
  repeatLoop : Jump (atSite stem "0011") (atSite stem "000") continueOne

def Split.Check (stem : Site) (source : Fin 9) : Prop :=
  let p := atSite stem
  NativeResolver.decrement (p "000") source = some (p "00100", p "010") ∧
  NativeResolver.increment (p "00100") 7 = some (p "0010100") ∧
  NativeResolver.decrement (p "0010100") 6 = some (p "0010101", p "0010110") ∧
  NativeResolver.jump (p "0010101") breakOne = some (p "0011") ∧
  NativeResolver.transferEnd (p "0010110") 7 6 = some (p "0011") ∧
  NativeResolver.jump (p "0011") continueOne = some (p "000")

instance (stem : Site) (source : Fin 9) : Decidable (Split.Check stem source) := by
  unfold Split.Check
  infer_instance

theorem Split.ofCheck {stem : Site} {source : Fin 9} (check : Split.Check stem source) : Split stem source := by
  obtain ⟨take, bump, test, keep, wrap, back⟩ := check
  exact ⟨NativeResolver.decrement_sound take, NativeResolver.increment_sound bump,
    NativeResolver.decrement_sound test, NativeResolver.jump_sound keep,
    NativeResolver.transfer_sound wrap, NativeResolver.jump_sound back⟩

def setPair (r : Registers) (p : Nat × Nat) : Registers :=
  write (write r 6 p.1) 7 p.2

private theorem advance_pair {reserve : List Nat} (nonempty : reserve ≠ []) {stem : Site} {src : Fin 9}
    (rows : Split stem src) (r : Registers) : Advances reserve (atSite stem "00100") r (atSite stem "0011")
      (setPair r (advance (r 6, r 7))) := by
  let up := write r 7 (r 7 + 1)
  have add : Advances reserve (atSite stem "00100") r (atSite stem "0010100") up :=
    rows.incSecond.run nonempty r
  have sameFirst : up 6 = r 6 := by simp [up]
  cases first : r 6 with
  | zero =>
    have zero := sameFirst.trans first
    have moved := rows.wrap.run (by decide) nonempty up
    have same : transfer 7 6 up = setPair r (advance (0, r 7)) := by
      funext i
      by_cases h₆ : i = 6
      · subst i
        simp [transfer, setPair, advance, first, up, write]
      · by_cases h₇ : i = 7
        · subst i
          simp [transfer, setPair, advance, up, write]
        · simp [transfer, setPair, up, write, h₆, h₇]
    rw [← same]
    exact add.trans ((rows.testFirst.run_zero nonempty zero).trans moved)
  | succ a =>
    have pos := sameFirst.trans first
    have same : write up 6 a = setPair r (advance (a + 1, r 7)) := by
      funext i
      by_cases h₆ : i = 6
      · subst i
        simp [setPair, advance, up, write]
      · simp [setPair, advance, up, write, h₆]
    rw [← same]
    exact add.trans ((rows.testFirst.run_pos nonempty pos).trans
      (rows.keepSecond.run reserve (write up 6 a)))

def unpaired (src : Fin 9) (r : Registers) : Registers :=
  setPair (write r src 0) (decode (pair (r 6) (r 7) + r src))

theorem unpaired_clean (src : Fin 9) (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    unpaired src r = write (write (write r src 0) 6 (decode (r src)).1) 7 (decode (r src)).2 := by
  simp [unpaired, setPair, pair, triangle, first, second]

theorem Split.run {stem : Site} {src : Fin 9} (rows : Split stem src)
    (h6 : src ≠ 6) (h7 : src ≠ 7) {reserve : List Nat} (nonempty : reserve ≠ [])
    (r : Registers) : Advances reserve (atSite stem "000") r (atSite stem "010") (unpaired src r) := by
  generalize count : r src = n
  induction n generalizing r with
  | zero =>
    have same : write r src 0 = r := by simpa only [count] using write_same r src
    simpa [unpaired, count, setPair, decode_pair, same] using rows.take.run_zero nonempty count
  | succ n ih =>
    let spent := write r src n
    let p := advance (spent 6, spent 7)
    let next := setPair spent p
    have remain : next src = n := by simp [next, spent, setPair, h6, h7]
    have xy : (next 6, next 7) = p := by simp [next, setPair, write]
    have pairNext := pair_advance (spent 6, spent 7)
    have code : pair (next 6) (next 7) + next src = pair (r 6) (r 7) + r src := by
      have paired := congrArg (fun x : Nat × Nat => pair x.1 x.2) xy
      change pair (next 6) (next 7) = pair p.1 p.2 at paired
      rw [remain, paired, pairNext, count]
      simp [spent, h6.symm, h7.symm, Nat.add_assoc, Nat.add_comm 1 n]
    have same : unpaired src next = unpaired src r := by
      unfold unpaired
      rw [code]
      funext i
      by_cases h₇ : i = 7
      · simp [setPair, write, h₇]
      · by_cases h₆ : i = 6
        · simp [setPair, write, h₆]
        · by_cases hsrc : i = src
          · simp [setPair, write, hsrc]
          · simp [setPair, write, h₆, h₇, hsrc, next, spent]
    rw [← same]
    exact (rows.take.run_pos nonempty count).trans
      ((advance_pair nonempty rows spent).trans
        ((rows.repeatLoop.run reserve next).trans (ih next remain)))

inductive Reader where
  | selector | operand | pop | axiomInput

def Reader.stem : Reader → Site
  | .selector => bits "10"
  | .operand => bits "110"
  | .pop => bits "111010010111"
  | .axiomInput => bits "11101001001001010"

def Reader.entry (reader : Reader) : Site := atSite reader.stem "000"
def Reader.exit : Reader → Site
  | .selector => bits "110"
  | .operand => bits "1110"
  | .pop => bits "111010011"
  | .axiomInput => bits "111010010010010110000"

def Reader.source : Reader → Fin 9
  | .selector | .operand | .axiomInput => 8
  | .pop => 2

def Reader.destination : Reader → Fin 9
  | .selector => 3
  | .operand => 4
  | .pop | .axiomInput => 5

private theorem reader_split (reader : Reader) : Split reader.stem reader.source := by
  apply Split.ofCheck
  cases reader <;> decide +kernel

private theorem restore_list (reader : Reader) :
    Transfer (atSite reader.stem "010") (atSite reader.stem "10") 7 reader.source := by
  refine ⟨atSite reader.stem "0110", atSite reader.stem "0111", continueOne, ?_, ?_, ?_⟩ <;>
    cases reader <;> decide +kernel

private theorem write_result (reader : Reader) :
    Transfer (atSite reader.stem "10") reader.exit 6 reader.destination := by
  refine ⟨atSite reader.stem "110", atSite reader.stem "111", continueOne, ?_, ?_, ?_⟩ <;>
    cases reader <;> decide +kernel

def readResult (reader : Reader) (r : Registers) : Registers :=
  let xy := decode (r reader.source)
  write (write r reader.source xy.2) reader.destination (r reader.destination + xy.1)

/-- A reader destructively decodes one word of its source. The first
coordinate is added to the destination and both scratches clear. -/
theorem read {reserve : List Nat} (nonempty : reserve ≠ []) (reader : Reader)
    (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve reader.entry r reader.exit (readResult reader r) := by
  have distinct : (6 : Fin 9) ≠ reader.destination := by cases reader <;> decide
  have restore : (7 : Fin 9) ≠ reader.source := by cases reader <;> decide
  have source₁ : reader.source ≠ 6 := by cases reader <;> decide
  have replay := ((reader_split reader).run source₁ restore.symm nonempty r).trans
    (((restore_list reader).run restore nonempty (unpaired reader.source r)).trans
      ((write_result reader).run distinct nonempty (transfer 7 reader.source (unpaired reader.source r))))
  have eq : transfer 6 reader.destination (transfer 7 reader.source (unpaired reader.source r)) =
      readResult reader r := by
    funext i
    by_cases hsrc : i = reader.source <;> by_cases h₇ : i = 7 <;> by_cases h₆ : i = 6 <;>
      cases reader <;> simp_all [transfer, unpaired, readResult, Reader.destination, Reader.source,
        setPair, write, pair, triangle]
  exact eq ▸ replay

def parsed (r : Registers) : Registers := readResult .operand (readResult .selector r)

theorem parsed_registers (r : Registers) :
    let selector := decode (r 8)
    let operand := decode selector.2
    parsed r = write (write (write r 8 operand.2) 3 (r 3 + selector.1)) 4 (r 4 + operand.1) := by
  funext i
  by_cases atFour : i = 4 <;> by_cases atThree : i = 3 <;> by_cases atList : i = 8 <;>
    simp [parsed, readResult, Reader.destination, Reader.source, write, atFour, atThree, atList]

/-- The selector and the first operand are read before the machine enters
the dispatch tree. This includes the zero alias used for empty input. -/
theorem read_both {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve Reader.selector.entry r Reader.operand.exit (parsed r) := by
  let middle := readResult .selector r
  have clear₁ : middle 6 = 0 := by simpa [middle, readResult, Reader.destination, Reader.source] using first
  have clear₂ : middle 7 = 0 := by simpa [middle, readResult, Reader.destination, Reader.source] using second
  refine (read nonempty .selector r first second).trans ?_
  intro s atStart
  have same : tapeCode Reader.selector.exit = tapeCode Reader.operand.entry := by decide +kernel
  exact (read nonempty .operand middle clear₁ clear₂) s ⟨atStart.1.trans same, atStart.2⟩

def firstCommandRegisters : Registers := write (fun _ => 0) 0 1

end PalomarI0469.NativeReader
