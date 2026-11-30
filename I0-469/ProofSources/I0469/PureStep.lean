module
public import I0469.PureDecode
public import I0469.PreparedIncrement

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

set_option maxRecDepth 10000

/-- Remove bits from a reversed word through the requested marks. -/
def stripMarked (mark : Bool) : List Bool → Nat → Option (List Bool)
  | word, 0 => some word
  | [], _ + 1 => none
  | bit :: rest, n + 1 => stripMarked mark rest (if bit == mark then n else n + 1)

/-- The pure source instruction changes only its address and the number
of blank cells preceding the bank. -/
def pureUpdate (port : Nat) (word : List Bool) : Option (List Bool × Nat) := do
  let breaking := port == breakOne
  let rest ← stripMarked (!breaking) word.reverse (if breaking then 1 else continuations port + 1)
  pure ((if breaking then addressCarry rest else rest).reverse, word.length - rest.length)

private theorem split_mark {mark : Bool} {rev : List Bool} (present : mark ∈ rev) :
    ∃ n rest, rev = List.replicate n (!mark) ++ mark :: rest := by
  induction rev with
  | nil => contradiction
  | cons bit rest ih =>
    by_cases same : bit = mark
    · subst bit
      exact ⟨0, rest, rfl⟩
    · have other : bit = !mark := by cases bit <;> cases mark <;> simp_all
      have later : mark ∈ rest := by simpa only [List.mem_cons, Ne.symm same, false_or] using present
      obtain ⟨n, suffix, rfl⟩ := ih later
      exact ⟨n + 1, suffix, by rw [List.replicate_succ, List.cons_append, other]⟩

theorem strip_first (mark : Bool) (n count : Nat) (rest : List Bool) :
    stripMarked mark (List.replicate n (!mark) ++ mark :: rest) (count + 1) =
      stripMarked mark rest count := by
  induction n with
  | zero => cases mark <;> rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    cases mark <;> exact ih

private theorem drop_safe {mark : Bool} {rev rest : List Bool} {n : Nat}
    (safe : SafeDispatch 0 rev) (heq : rev = List.replicate n (!mark) ++ mark :: rest) :
    SafeDispatch 0 rest := by
  rw [heq] at safe
  exact (safe.suffix (front := List.replicate n (!mark))).tail

private theorem left_pair {port : Nat} {start l r : List Bool}
    (first : BeforePort canonicalMachine commonPort
      (pack (zc root [true] start)) (pack (zl port l r)))
    (common : commonPort port = true) :
    Reach1 canonicalMachine (zc root [true] start) (zl port l r) ∧
      Reach1 unmerged (zc root [true] start) (zl port l r) :=
  mirror_first_port first common

/-- In the canonical machine the removed CONT2 control scans to the first
previous one and hands the remaining skip to the shared CONT1 control. -/
private theorem original_continue_two (zeros : Nat) (rev r : List Bool) :
    BeforePort canonicalMachine commonPort
      (pack (zl canonicalContinueTwo (List.replicate zeros false ++ true :: (rev ++ [true])) r))
      (pack (zl continueOne (rev ++ [true]) (false :: (List.replicate zeros false ++ r)))) := by
  have inside : commonPort canonicalContinueTwo = false := by decide +kernel
  have zero : canonicalMachine canonicalContinueTwo false = some (false, false, canonicalContinueTwo) := by
    decide +kernel
  have one : canonicalMachine canonicalContinueTwo true = some (false, false, continueOne) := by
    decide +kernel
  induction zeros generalizing r with
  | zero => exact canonical_before_step inside (zL one)
  | succ n ih =>
    have first := canonical_before_step inside
      (zL (l := List.replicate n false ++ true :: (rev ++ [true])) (r := r) zero)
    have rest := ih (false :: r)
    have shifted : List.replicate n false ++ false :: r = List.replicate (n + 1) false ++ r := by
      simp only [List.replicate_succ', List.append_assoc, List.singleton_append]
    rw [shifted] at rest
    rw [List.replicate_succ, List.cons_append]
    exact first.trans rest

private theorem finish_both {input middle output : Conf}
    (decode : Reach1 canonicalMachine input middle ∧ Reach1 unmerged input middle)
    (run : Reach canonicalMachine middle output ∧ Reach unmerged middle output) :
    Reach1 canonicalMachine input output ∧ Reach1 unmerged input output :=
  ⟨decode.1.trans_reach run.1, decode.2.trans_reach run.2⟩

private theorem join_zeros (a b : Nat) (r : List Bool) :
    List.replicate a false ++ (List.replicate b false ++ r) =
      List.replicate (a + b) false ++ r := by
  rw [← List.append_assoc, List.replicate_append_replicate]

private theorem single_consumed {word rev rest : List Bool} {mark : Bool} {n : Nat}
    (last : word.reverse = true :: rev)
    (split : rev = List.replicate n (!mark) ++ mark :: rest) :
    word.length - rest.length = n + 2 := by
  have length := congrArg List.length last
  simp only [split, List.length_reverse, List.length_cons, List.length_append, List.length_replicate] at length
  omega

private theorem single_padding (gap n : Nat) (right : List Bool) :
    false :: (List.replicate n false ++ false :: (List.replicate gap false ++ right)) =
      List.replicate (gap + (n + 2)) false ++ right := by
  change List.replicate 1 false ++ (List.replicate n false ++
    (List.replicate 1 false ++ (List.replicate gap false ++ right))) = _
  simp only [join_zeros]
  congr 2 <;> omega

/-- Exact root-to-root simulation of all canonical pure instructions,
including the two-mark continuation compiled away in the routed table. -/
theorem pure_step {port : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank root word port) (pure : purePort port = true)
    (gap : Nat) (bank : List Nat) :
    ∃ address growth, pureUpdate port word = some (address, growth) ∧
      Reach1 canonicalMachine (registerFrame word gap bank) (registerFrame address (gap + growth) bank) ∧
      Reach1 unmerged (registerFrame word gap bank) (registerFrame address (gap + growth) bank) := by
  let body := List.replicate gap false ++ registerBlocks bank
  obtain ⟨rev, shape, enough, first⟩ := pure_decode_prefix path pure body
  have safe := canonical_safe_dispatch path
  rw [shape] at safe
  have safeRev : SafeDispatch 0 rev := safe.tail
  simp only [purePort, Bool.or_eq_true, beq_iff_eq] at pure
  rcases pure with rfl | rfl | rfl | rfl
  · have count : 1 ≤ rev.count false := by simpa [requiredMarks] using enough false
    obtain ⟨n, rest, split⟩ := split_mark (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) count))
    rw [split] at first
    simp only [Bool.not_false, List.append_assoc, List.cons_append] at first
    have scan := left_pair first (show commonPort breakOne = true by decide +kernel)
    have scanned : SafeDispatch 0 rest := drop_safe safeRev split
    have finish := finish_both scan (skip_zero_and_carry scanned n (false :: body))
    have consumed := single_consumed shape split
    have stripped : stripMarked false word.reverse 1 = some rest := by
      rw [shape]
      change stripMarked false rev 1 = some rest
      rw [split, strip_first]
      simp only [stripMarked]
    have padding := single_padding gap n (registerBlocks bank)
    refine ⟨(addressCarry rest).reverse, n + 2, ?_, ?_⟩
    · simp [pureUpdate, stripped, consumed]
    · simpa only [registerFrame, body, List.append_assoc, padding] using finish
  · have scan := left_pair first (show commonPort continueZero = true by decide +kernel)
    have finish := finish_both scan (continue_to_root safeRev (false :: body))
    have consumed : word.length - rev.length = 1 := by
      have length := congrArg List.length shape
      simp only [List.length_reverse, List.length_cons] at length
      omega
    have padding : false :: body = List.replicate (gap + 1) false ++ registerBlocks bank := by
      rw [List.replicate_succ, List.cons_append]
    refine ⟨rev.reverse, 1, ?_, ?_⟩
    · simp [pureUpdate, breakOne, continueZero, continueOne, canonicalContinueTwo, continuations,
        shape, stripMarked, consumed]
    · simpa only [registerFrame, body, List.append_assoc, padding] using finish
  · have count : 1 ≤ rev.count true := by
      simpa [requiredMarks, continuations, continueOne, canonicalContinueTwo] using enough true
    obtain ⟨n, rest, split⟩ := split_mark (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) count))
    rw [split] at first
    simp only [Bool.not_true, List.append_assoc, List.cons_append] at first
    have scan := left_pair first (show commonPort continueOne = true by decide +kernel)
    have scanned : SafeDispatch 0 rest := drop_safe safeRev split
    have finish := finish_both scan (skip_one_to_root scanned n (false :: body))
    have consumed := single_consumed shape split
    have stripped : stripMarked true word.reverse 2 = some rest := by
      rw [shape]
      change stripMarked true rev 1 = some rest
      rw [split, strip_first]
      simp only [stripMarked]
    have padding := single_padding gap n (registerBlocks bank)
    refine ⟨rest.reverse, n + 2, ?_, ?_⟩
    · simp [pureUpdate, breakOne, continueOne, canonicalContinueTwo, continuations, stripped, consumed]
    · simpa only [registerFrame, body, List.append_assoc, padding] using finish
  · have count : 2 ≤ rev.count true := by
      simpa [requiredMarks, continuations] using enough true
    obtain ⟨n, middle, split₁⟩ := split_mark
      (List.count_pos_iff.mp (Nat.lt_of_lt_of_le (by decide) count))
    have count₁ : 0 < middle.count true := by
      have absent : (List.replicate n (!true)).count true = 0 := by simp [List.count_replicate]
      have length : 2 ≤ 0 + (middle.count true + 1) := by
        simpa only [split₁, List.count_append, List.count_cons_self, absent] using count
      omega
    obtain ⟨m, rest, split₂⟩ := split_mark (List.count_pos_iff.mp count₁)
    rw [split₁] at first
    simp only [Bool.not_true, List.append_assoc, List.cons_append] at first
    have cut := first.trans (original_continue_two n middle (false :: body))
    rw [split₂] at cut
    simp only [Bool.not_true, List.append_assoc, List.cons_append] at cut
    have scan := left_pair cut (show commonPort continueOne = true by decide +kernel)
    have safeMiddle : SafeDispatch 0 middle := drop_safe safeRev split₁
    have scanned : SafeDispatch 0 rest := drop_safe safeMiddle split₂
    have finish := finish_both scan (skip_one_to_root scanned m (false :: (List.replicate n false ++ false :: body)))
    have consumed : word.length - rest.length = n + m + 3 := by
      have length := congrArg List.length shape
      simp only [split₁, split₂, List.length_reverse, List.length_cons, List.length_append,
        List.length_replicate] at length
      omega
    have stripped : stripMarked true word.reverse 3 = some rest := by
      rw [shape]
      change stripMarked true rev 2 = some rest
      rw [split₁, strip_first, split₂, strip_first]
      simp only [stripMarked]
    have padding : false :: (List.replicate m false ++ false :: (List.replicate n false ++ false :: body)) =
        List.replicate (gap + (n + m + 3)) false ++ registerBlocks bank := by
      change List.replicate 1 false ++ (List.replicate m false ++
        (List.replicate 1 false ++ (List.replicate n false ++ (List.replicate 1 false ++
          (List.replicate gap false ++ registerBlocks bank))))) = _
      simp only [join_zeros]
      congr 2 <;> omega
    refine ⟨rest.reverse, n + m + 3, ?_, ?_⟩
    · simp [pureUpdate, breakOne, canonicalContinueTwo, continuations, stripped, consumed]
    · simpa only [registerFrame, body, List.append_assoc, padding] using finish

/-- A carry can grow the address on overflow and never shortens it. -/
theorem addressCarry_length (rev : List Bool) : rev.length ≤ (addressCarry rev).length := by
  induction rev with
  | nil => decide
  | cons bit rest ih =>
    cases bit
    · exact Nat.le_refl _
    · exact Nat.add_le_add_right ih 1

private theorem strip_length {mark : Bool} {rev rest : List Bool} {count : Nat}
    (strip : stripMarked mark rev count = some rest) : rest.length ≤ rev.length := by
  induction rev generalizing count with
  | nil =>
    cases count with
    | zero => simp [stripMarked] at strip; simp [← strip]
    | succ count => simp [stripMarked] at strip
  | cons bit word ih =>
    cases count with
    | zero => simp [stripMarked] at strip; simp [← strip]
    | succ count =>
      have nested : stripMarked mark word (if bit == mark then count else count + 1) = some rest := by
        simpa only [stripMarked] using strip
      exact Nat.le_trans (ih nested) (Nat.le_succ _)

/-- Removing instruction bits adds them to the blank gap. Carry overflow
can increase headroom by another cell. -/
theorem pure_headroom {port growth : Nat} {word next : List Bool}
    (update : pureUpdate port word = some (next, growth)) :
    word.length ≤ next.length + growth := by
  let breaking := port == breakOne
  let marks := if breaking then 1 else continuations port + 1
  change (stripMarked (!breaking) word.reverse marks).bind (fun rest =>
    some ((if breaking then addressCarry rest else rest).reverse, word.length - rest.length)) =
    some (next, growth) at update
  cases found : stripMarked (!breaking) word.reverse marks with
  | none => simp [found] at update
  | some rest =>
    simp only [found, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at update
    obtain ⟨address, blanks⟩ := update
    rw [← address, ← blanks, List.length_reverse]
    have smaller := strip_length found
    rw [List.length_reverse] at smaller
    have extension : rest.length ≤ (if breaking then addressCarry rest else rest).length := by
      cases h : breaking
      · exact Nat.le_refl _
      · exact addressCarry_length _
    omega

end PalomarI0469.Runtime
