module
public import I0469.CanonicalDecoder
public import I0469.RegisterSelect
public import I0469.TapeEncoding
public import I0469.Dispatch

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

def rightExit (q : Nat) : Bool := numericPort q || (q == workingStates)

private theorem decoder_rows (i : Fin canonicalLimit) (bit : Bool) :
    0 < canonicalRank i →
      commonPort i = false ∧
      (canonicalMachine i bit).all (fun (write, right, next) =>
        !rightExit next || ((write == bit) && right)) = true := by
  decide +revert +kernel

theorem decoder_edge {q next : Nat} {bit write direction : Bool}
    (row : canonicalDecoder q bit = some (write, direction, next)) :
    canonicalMachine q bit = some (write, direction, next) ∧
      commonPort q = false ∧ (rightExit next = true → write = bit ∧ direction = true) := by
  unfold canonicalDecoder at row
  split at row
  · rename_i live
    have bounded : q < canonicalLimit := by
      by_cases h : q < canonicalLimit
      · exact h
      · simp [canonicalRank, h] at live
    obtain ⟨before, exit⟩ := decoder_rows ⟨q, bounded⟩ bit live
    refine ⟨row, before, fun numeric => ?_⟩
    simpa only [row, Option.all_some, numeric, Bool.not_true, Bool.false_or,
      Bool.and_eq_true, beq_iff_eq] using exit
  · contradiction

/-- A canonical arithmetic path consumes exactly its instruction word,
preserves it in reverse to the left, and stops at the first runtime port. -/
theorem read_right_word {q next : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank q word next) (rightward : rightExit next = true)
    (left right : Nat) :
    BeforePort canonicalMachine commonPort (q, left, word.foldr pushBit right)
      (next, word.reverse.foldr pushBit left, right) := by
  induction path generalizing left with
  | @exit q next bit write direction row _ =>
    obtain ⟨actual, inside, orientation⟩ := decoder_edge row
    obtain ⟨rfl, rfl⟩ := orientation rightward
    apply BeforePort.step inside _ (.refl _)
    simp only [List.foldr_cons, List.foldr_nil, packedStep, pushBit_head, pushBit_tail, actual,
      List.reverse_cons, List.reverse_nil, List.nil_append]
  | @branch q next port bit suffix row _ rest ih =>
    obtain ⟨actual, inside, _⟩ := decoder_edge row
    have edge : packedStep canonicalMachine
        (q, left, (bit :: suffix).foldr pushBit right) =
        some (next, pushBit bit left, suffix.foldr pushBit right) := by
      simp only [List.foldr_cons, packedStep, pushBit_head, pushBit_tail, actual]
    exact .step inside edge (by
      simpa only [List.reverse_cons, List.foldr_append, List.foldr_cons, List.foldr_nil]
        using ih rightward (pushBit bit left))

private theorem numeric_word {q next : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank q word next) (numeric : numericPort next = true)
    (left right : Nat) :
    BeforePort canonicalMachine commonPort (q, left, word.foldr pushBit right)
      (next, word.reverse.foldr pushBit left, right) :=
  read_right_word path (by simp [rightExit, numeric]) left right

private theorem issue_ports {i : Nat} (bound : i < 9) (op : RegisterOp) :
    numericPort (issueControl op i) = true ∧ commonPort (issueControl op i) = true := by
  have finite (i : Fin 9) : ∀ op : RegisterOp,
      numericPort (issueControl op i) = true ∧ commonPort (issueControl op i) = true := by
    intro op
    cases op <;> decide +revert +kernel
  exact finite ⟨i, bound⟩ op

private theorem list_replay {M : TMN} {q : Nat} {r l' r' : List Bool}
    (before : BeforePort M commonPort (pack (zc root [true] r)) (pack (zc q l' r')))
    (port : commonPort q = true) :
    Reach1 M (zc root [true] r) (zc q l' r') := by
  obtain ⟨n, replay⟩ := before.run
  cases n with
  | zero =>
    rw [packedRun, Option.some.injEq] at replay
    have label : root = q := congrArg Prod.fst replay
    have inside : commonPort root = false := by decide +kernel
    rw [← label, inside] at port
    contradiction
  | succ n => exact ⟨n, run_of_packed_zc replay⟩

/-- An exact canonical first-port trace fixes the same full endpoint for
the routed decoder. -/
theorem mirror_first_port {q : Nat} {r l' r' : List Bool}
    (before : BeforePort canonicalMachine commonPort (pack (zc root [true] r)) (pack (zc q l' r')))
    (port : commonPort q = true) :
    Reach1 canonicalMachine (zc root [true] r) (zc q l' r') ∧
      Reach1 unmerged (zc root [true] r) (zc q l' r') := by
  obtain ⟨finish, reached, source, target⟩ := routed_first_port 0 (tapeCode r)
  have packed : pack (zc root [true] r) = (root, pushBit true 0, tapeCode r) := by
    rw [pack_zc]
    rfl
  rw [← packed] at source target
  have stopped : commonPort (pack (zc q l' r')).1 = true := by rwa [pack_zc]
  have same := before.finish_eq source stopped reached
  rw [← same] at target
  exact ⟨list_replay before port, list_replay target port⟩

/-- Both physical tables consume the exact arithmetic word and leave the
same uninspected suffix under the issue head. -/
theorem decode_issue (op : RegisterOp) {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i)) (tail : List Bool) :
    let input := zc root [true] (word ++ tail)
    let output := zc (issueControl op i) (word.reverse ++ [true]) tail
    Reach canonicalMachine input output ∧ Reach unmerged input output := by
  obtain ⟨numeric, atPort⟩ := issue_ports bound op
  have exactPath := numeric_word path numeric 1 (tapeCode tail)
  have marker : tapeCode [true] = 1 := rfl
  have before : BeforePort canonicalMachine commonPort
      (pack (zc root [true] (word ++ tail))) (pack (zc (issueControl op i) (word.reverse ++ [true]) tail)) := by
    simpa only [pack_zc, tapeCode_append, marker] using exactPath
  have paired := mirror_first_port before atPort
  exact ⟨paired.1.reach, paired.2.reach⟩

private theorem spacing_cert (i : Fin canonicalLimit) (bit : Bool) :
    (canonicalDecoder i bit).all (fun (_, _, next) =>
      decide (nextZeroCount (priorZeros i) bit ≤ 7) &&
        (canonicalRank next == 0 ||
          decide (nextZeroCount (priorZeros i) bit ≤ priorZeros next))) = true := by
  decide +revert +kernel

private theorem extend_safe {q next : Nat} {bit write direction : Bool} {rev : List Bool}
    (row : canonicalDecoder q bit = some (write, direction, next))
    (safe : SafeDispatch 0 rev) (known : leadingZeros rev ≤ priorZeros q) :
    SafeDispatch 0 (bit :: rev) ∧
      (0 < canonicalRank next → leadingZeros (bit :: rev) ≤ priorZeros next) := by
  have within : q < canonicalLimit := by
    by_cases h : q < canonicalLimit
    · exact h
    · simp [canonicalDecoder, canonicalRank, h] at row
  have edge := spacing_cert ⟨q, within⟩ bit
  simp only [row, Option.all_some, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    beq_iff_eq] at edge
  cases bit with
  | false =>
    have short : 1 + leadingZeros rev ≤ 7 := by
      simp only [nextZeroCount, Bool.false_eq_true, ite_false] at edge
      omega
    refine ⟨⟨by decide, safe.recount short⟩, ?_⟩
    intro positive
    rcases edge.2 with done | nextBound
    · omega
    · change leadingZeros rev + 1 ≤ priorZeros next
      simp only [nextZeroCount, Bool.false_eq_true, ite_false] at nextBound
      omega
  | true =>
    exact ⟨⟨by decide, safe⟩, fun _ => Nat.zero_le _⟩

private theorem path_reverse_safe {q next : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank q word next) {rev : List Bool}
    (safe : SafeDispatch 0 rev) (known : leadingZeros rev ≤ priorZeros q) :
    SafeDispatch 0 (word.reverse ++ rev) := by
  induction path generalizing rev with
  | exit row _ =>
    simpa only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
      using (extend_safe row safe known).1
  | branch row inside _ ih =>
    obtain ⟨safe', bound⟩ := extend_safe row safe known
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih safe' (bound inside)

theorem canonical_safe_dispatch {word : List Bool} {port : Nat}
    (path : Path canonicalDecoder canonicalRank root word port) :
    SafeDispatch 0 word.reverse := by
  have empty : SafeDispatch 0 [] := trivial
  simpa only [List.append_nil] using
    path_reverse_safe path empty (show leadingZeros [] ≤ priorZeros root from Nat.zero_le _)

/-- An all-ones word reaches the continuation port, so every arithmetic
word contains a zero for the failure branch's address skip. -/
theorem issue_word_has_zero (op : RegisterOp) {i : Nat} (bound : i < 9) {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word (issueControl op i)) :
    false ∈ word := by
  by_cases present : false ∈ word
  · exact present
  · have ones : word = List.replicate word.length true := by
      apply List.eq_replicate_of_mem
      intro bit mem
      cases bit
      · exact (present mem).elim
      · rfl
    let run := List.replicate 11 true
    let cut : Window := ⟨continueOne, List.replicate 10 true, [true, false]⟩
    have trace : Window.walk canonicalMachine (fun w => commonPort w.state) 11
        ⟨root, [true], List.replicate 11 true⟩ = some
          ⟨continueOne, List.replicate 10 true, [true, false]⟩ := by decide +kernel
    have allOnes := Window.walk_before_port (port := commonPort) (fun _ h => h) trace 0
      ((List.replicate word.length true).foldr pushBit 0)
    obtain ⟨numeric, port⟩ := issue_ports bound op
    have arithmetic := numeric_word path numeric 1 (run.foldr pushBit 0)
    have sameInput :
        word.foldr pushBit (run.foldr pushBit 0) =
          run.foldr pushBit ((List.replicate word.length true).foldr pushBit 0) := by
      have commute : word ++ run = run ++ List.replicate word.length true := by
        calc
          word ++ run = List.replicate word.length true ++ run := congrArg (· ++ run) ones
          _ = _ := by simp only [run, List.replicate_append_replicate, Nat.add_comm]
      simp only [← List.foldr_append, commute]
    rw [sameInput] at arithmetic
    have common : commonPort cut.state = true := by decide +kernel
    have eq := arithmetic.finish_eq allOnes port common
    have label : issueControl op i = continueOne := congrArg Prod.fst eq
    have impossible : numericPort continueOne = false := by decide +kernel
    rw [label, impossible] at numeric
    contradiction

end PalomarI0469.Runtime
