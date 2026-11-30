module
public import I0469.NumericDecode

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

def purePort (q : Nat) : Bool :=
  (q == breakOne) || ((q == continueZero) || ((q == continueOne) || (q == canonicalContinueTwo)))

def continuations (q : Nat) : Nat :=
  if q = canonicalContinueTwo then 2 else if q = continueOne then 1 else 0

def requiredMarks (q : Nat) (bit : Bool) : Nat :=
  if bit then continuations q else if q = breakOne then 1 else 0

private def validMarks (q readAt : Nat) (read write direction mark : Bool) : Prop :=
  (0 < canonicalRank readAt ∨ rightExit readAt = true ∨ purePort readAt = true) ∧
  (0 < canonicalRank readAt →
    prefixMarks readAt mark ≤ prefixMarks q mark + (read == mark).toNat) ∧
  (purePort readAt = true →
    read = true ∧ write = false ∧ direction = false ∧ requiredMarks readAt mark ≤ prefixMarks q mark)

private theorem mark_cert (i : Fin canonicalLimit) (read mark : Bool) :
    (canonicalDecoder i read).all (fun (write, direction, next) =>
      decide (
        (0 < canonicalRank next ∨ rightExit next = true ∨ purePort next = true) ∧
        (0 < canonicalRank next →
          prefixMarks next mark ≤ prefixMarks i mark + (read == mark).toNat) ∧
        (purePort next = true →
          read = true ∧ write = false ∧ direction = false ∧
            requiredMarks next mark ≤ prefixMarks i mark))) = true := by
  decide +revert +kernel

private theorem mark_row {q next : Nat} {read write direction : Bool}
    (row : canonicalDecoder q read = some (write, direction, next)) (mark : Bool) :
    validMarks q next read write direction mark := by
  have bound : q < canonicalLimit := by
    by_cases h : q < canonicalLimit
    · exact h
    · simp [canonicalDecoder, canonicalRank, h] at row
  have certificate := mark_cert ⟨q, bound⟩ read mark
  simpa only [row, Option.all_some, decide_eq_true_eq, validMarks] using certificate

theorem canonical_exit_class {word : List Bool} {q port : Nat}
    (path : Path canonicalDecoder canonicalRank q word port) :
    rightExit port = true ∨ purePort port = true := by
  induction path with
  | exit row outside =>
    rcases (mark_row row true).1 with live | right | pure
    · omega
    · exact Or.inl right
    · exact Or.inr pure
  | branch _ _ _ ih => exact ih

/-- Every numeric port is one of the nine INC or DEC issue controls. -/
theorem numeric_issue {q : Nat} (numeric : numericPort q = true) :
    ∃ (op : RegisterOp) (i : Fin 9), q = issueControl op i := by
  have limit : numericPorts < 2 ^ canonicalLimit := by decide +kernel
  have inRange : q < canonicalLimit := by
    by_cases h : q < canonicalLimit
    · exact h
    · have small := Nat.lt_of_lt_of_le limit
        (Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_gt h))
      have impossible : numericPort q = false := Nat.testBit_lt_two_pow small
      rw [impossible] at numeric
      contradiction
  have finite (p : Fin canonicalLimit) : numericPort p = true →
      ∃ i : Fin 9, p.val = issueControl .inc i ∨ p.val = issueControl .dec i := by
    decide +revert +kernel
  obtain ⟨i, h | h⟩ := finite ⟨q, inRange⟩ numeric
  · exact ⟨.inc, i, h⟩
  · exact ⟨.dec, i, h⟩

theorem canonical_instruction {word : List Bool} {q port : Nat}
    (path : Path canonicalDecoder canonicalRank q word port) :
    (∃ (op : RegisterOp) (i : Fin 9), port = issueControl op i) ∨
      purePort port = true ∨ port = workingStates := by
  rcases canonical_exit_class path with right | pure
  · simp only [rightExit, Bool.or_eq_true, beq_iff_eq] at right
    exact right.elim (fun numeric => Or.inl (numeric_issue numeric)) (fun halt => Or.inr (Or.inr halt))
  · exact Or.inr (Or.inl pure)

theorem canonical_before_step {a b : Conf} (inside : commonPort a.q = false)
    (row : step canonicalMachine a = some b) :
    BeforePort canonicalMachine commonPort (pack a) (pack b) := by
  refine .step inside ?_ (.refl _)
  rw [← pack_step, row, Option.map_some]

private theorem pure_prefix {q port : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank q word port) (pure : purePort port = true)
    (seen tail : List Bool) (counts : ∀ b, prefixMarks q b ≤ seen.count b) :
    ∃ rev, word.reverse ++ seen = true :: rev ∧
      (∀ b, requiredMarks port b ≤ rev.count b) ∧
      BeforePort canonicalMachine commonPort
        (pack (zc q (seen ++ [true]) (word ++ tail)))
        (pack (zl port (rev ++ [true]) (false :: tail))) := by
  induction path generalizing seen with
  | @exit q next read write direction row _ =>
    obtain ⟨rfl, rfl, rfl, _⟩ := (mark_row row true).2.2 pure
    obtain ⟨actual, before, _⟩ := decoder_edge row
    refine ⟨seen, rfl, ?_, ?_⟩
    · intro b
      exact Nat.le_trans ((mark_row row b).2.2 pure).2.2.2 (counts b)
    · exact canonical_before_step before (zL actual)
  | @branch q next port bit suffix row internal path ih =>
    have larger (b : Bool) : prefixMarks next b ≤ (bit :: seen).count b := by
      rw [List.count_cons]
      have carry := (mark_row row b).2.1 internal
      have prior := counts b
      cases bit <;> cases b <;> simp_all <;> omega
    obtain ⟨rev, done, enough, result⟩ := ih pure (bit :: seen) larger
    obtain ⟨actual, inside, _⟩ := decoder_edge row
    refine ⟨rev, ?_, enough, ?_⟩
    · simpa only [List.reverse_cons, List.append_assoc, List.singleton_append] using done
    · exact (canonical_before_step inside (zR actual)).trans result

/-- Each pure exit consumes its last one, erases it, and leaves the
right-hand suffix untouched. There are enough earlier marks for the
continuation or break. -/
theorem pure_decode_prefix {port : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word port) (pure : purePort port = true)
    (tail : List Bool) :
    ∃ rev, word.reverse = true :: rev ∧ (∀ bit, requiredMarks port bit ≤ rev.count bit) ∧
      BeforePort canonicalMachine commonPort
        (pack (zc root [true] (word ++ tail)))
        (pack (zl port (rev ++ [true]) (false :: tail))) := by
  have empty (bit : Bool) : prefixMarks root bit ≤ ([] : List Bool).count bit := by
    cases bit <;> decide +kernel
  simpa only [List.append_nil, List.nil_append] using pure_prefix path pure [] tail empty

private theorem halt_rows : commonPort workingStates = true ∧ rightExit workingStates = true := by
  decide +kernel

/-- The halt word reaches the literal halt label before either machine can
take a runtime step. The remaining tape is arbitrary. -/
theorem halt_word {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word workingStates) (tail : List Bool) :
    let input := zc root [true] (word ++ tail)
    let output := zc workingStates (word.reverse ++ [true]) tail
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output := by
  have actual := read_right_word path halt_rows.2 1 (tapeCode tail)
  have marker : tapeCode [true] = 1 := rfl
  apply mirror_first_port _ halt_rows.1
  simpa only [pack_zc, tapeCode_append, marker] using actual

theorem halt_word_halts {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word workingStates) (tail : List Bool) :
    Halts canonicalMachine (zc root [true] (word ++ tail)) ∧
      Halts unmerged (zc root [true] (word ++ tail)) := by
  have reached := halt_word path tail
  have noRows : ∀ bit, canonicalMachine workingStates bit = none ∧ unmerged workingStates bit = none := by
    intro bit
    cases bit <;> decide +kernel
  constructor
  · exact ⟨_, reached.1.reach, by simp only [step_zc, (noRows _).1]⟩
  · exact ⟨_, reached.2.reach, by simp only [step_zc, (noRows _).2]⟩

end PalomarI0469.Runtime
