module
public import I0469.PureStep

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

/-- An address is normalized when its packed bits are exactly those of a
complete canonical decoder word, with implicit trailing zeros. -/
def NormalAddress (address : List Bool) : Prop :=
  ∃ word port, Path canonicalDecoder canonicalRank root word port ∧ tapeCode address = tapeCode word

theorem canonical_path_address {word : List Bool} {port : Nat}
    (path : Path canonicalDecoder canonicalRank root word port) : NormalAddress word :=
  ⟨word, port, path, rfl⟩

private theorem path_live {q port : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank q word port) : 0 < canonicalRank q := by
  have active {b : Bool} {action : Bool × Bool × Nat}
      (row : canonicalDecoder q b = some action) : 0 < canonicalRank q := by
    by_cases h : 0 < canonicalRank q
    · exact h
    · simp [canonicalDecoder, h] at row
  cases path with
  | exit row _ => exact active row
  | branch row _ _ => exact active row

private theorem branch_of_more {q port : Nat} {bit : Bool} {tail : List Bool}
    (path : Path canonicalDecoder canonicalRank q (bit :: tail) port) (nonempty : tail ≠ []) :
    ∃ child, canonicalDecoder q bit = some (bit, true, child) ∧
      0 < canonicalRank child ∧ Path canonicalDecoder canonicalRank child tail port := by
  cases path with
  | exit _ _ => exact (nonempty rfl).elim
  | branch row inside rest => exact ⟨_, row, inside, rest⟩

/-- An unchanged strict prefix of a complete decoder word cannot encounter
an early exit. Decode the replacement suffix only after reading that prefix. -/
private theorem replace_suffix {front back : List Bool} {q port : Nat}
    (path : Path canonicalDecoder canonicalRank q (front ++ back) port)
    (strict : back ≠ []) (right : Nat) :
    ∃ word rest exit, word ≠ [] ∧ Path canonicalDecoder canonicalRank q (front ++ word) exit ∧
      right = word.foldr pushBit rest := by
  induction front generalizing q with
  | nil =>
    obtain ⟨word, rest, exit, tape, _, decode⟩ :=
      cover canonical_rows q right (path_live path)
    exact ⟨word, rest, exit, decode.nonempty, decode, tape⟩
  | cons bit front ih =>
    have live : front ++ back ≠ [] := fun h => strict (List.append_eq_nil_iff.mp h).2
    have before : Path canonicalDecoder canonicalRank q (bit :: (front ++ back)) port := by
      simpa only [List.cons_append] using path
    obtain ⟨child, row, inside, tail⟩ := branch_of_more before live
    obtain ⟨word, rest, exit, nonempty, decode, tape⟩ := ih tail
    exact ⟨word, rest, exit, nonempty, .branch row inside decode, tape⟩

private theorem foldr_lower_bound (word : List Bool) (rest : Nat) :
    rest ≤ word.foldr pushBit rest := by
  induction word with
  | nil => exact Nat.le_refl _
  | cons bit word ih =>
    simp only [List.foldr_cons, pushBit]
    omega

private theorem no_spill {word : List Bool} {rest value : Nat}
    (nonempty : word ≠ []) (tape : value = word.foldr pushBit rest) (bound : value ≤ 1) :
    rest = 0 := by
  cases word with
  | nil => contradiction
  | cons bit tail =>
    have lower := foldr_lower_bound tail rest
    simp only [List.foldr_cons, pushBit] at tape
    omega

private theorem extend_small {front back address : List Bool} {port right : Nat}
    (path : Path canonicalDecoder canonicalRank root (front ++ back) port) (strict : back ≠ [])
    (tape : tapeCode address = front.foldr pushBit right) (bound : right ≤ 1) :
    NormalAddress address := by
  obtain ⟨word, rest, exit, nonempty, path', tail⟩ := replace_suffix path strict right
  have spill := no_spill nonempty tail bound
  subst rest
  refine ⟨front ++ word, exit, path', ?_⟩
  rw [tape, tapeCode_append]
  exact congrArg (front.foldr pushBit) tail

theorem normal_zero {address : List Bool} (h : tapeCode address = 0) : NormalAddress address := by
  obtain ⟨word, rest, exit, tail, _, path⟩ := canonical_paths 0
  have spill := no_spill path.nonempty tail (by decide)
  subst rest
  exact ⟨word, exit, path, h.trans tail⟩

/-- Stripping an instruction leaves a normalized address because it
preserves an unchanged prefix and fills the rest with zeros. -/
theorem normal_prefix {front back : List Bool} {port : Nat}
    (path : Path canonicalDecoder canonicalRank root (front ++ back) port) : NormalAddress front := by
  cases back with
  | nil =>
    apply canonical_path_address
    simpa only [List.append_nil] using path
  | cons bit tail =>
    exact extend_small path (by simp) rfl (by decide)

private theorem carry_split (rev : List Bool) :
    (∃ n, addressCarry rev = List.replicate n false) ∨
      ∃ n rest, rev = List.replicate n true ++ false :: rest ∧
        addressCarry rev = List.replicate n false ++ true :: rest := by
  induction rev with
  | nil => exact Or.inl ⟨1, rfl⟩
  | cons bit rest ih =>
    cases bit with
    | false => exact Or.inr ⟨0, rest, rfl, rfl⟩
    | true =>
      rcases ih with ⟨n, overflow⟩ | ⟨n, kept, input, output⟩
      · exact Or.inl ⟨n + 1, by simp only [addressCarry, overflow, List.replicate_succ]⟩
      · refine Or.inr ⟨n + 1, kept, ?_, ?_⟩
        · simp only [List.replicate_succ, List.cons_append, input]
        · simp only [addressCarry, output, List.replicate_succ, List.cons_append]

theorem tapeCode_zeros (n : Nat) : tapeCode (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change pushBit false (tapeCode (List.replicate n false)) = 0
    rw [ih]
    rfl

/-- Carry preserves the prefix before the changed zero, consumes the new
one, and writes only zeros beyond it. Overflow is the all-zero address. -/
theorem normal_carry_prefix {front back : List Bool} {port : Nat}
    (path : Path canonicalDecoder canonicalRank root (front ++ back) port) :
    NormalAddress (addressCarry front.reverse).reverse := by
  rcases carry_split front.reverse with ⟨n, zeros⟩ | ⟨n, kept, input, output⟩
  · apply normal_zero
    rw [zeros, List.reverse_replicate, tapeCode_zeros]
  · have consumed : front = kept.reverse ++ false :: List.replicate n true := by
      simpa only [List.reverse_reverse, List.reverse_append, List.reverse_replicate,
        List.reverse_cons, List.append_assoc, List.singleton_append] using congrArg List.reverse input
    have shadow : Path canonicalDecoder canonicalRank root
        (kept.reverse ++ (false :: (List.replicate n true ++ back))) port := by
      simpa only [consumed, List.append_assoc, List.cons_append] using path
    have one : tapeCode (true :: List.replicate n false) = 1 := by
      change pushBit true (tapeCode (List.replicate n false)) = 1
      rw [tapeCode_zeros]
      rfl
    have tape : tapeCode (addressCarry front.reverse).reverse = kept.reverse.foldr pushBit 1 := by
      rw [output]
      simp only [List.reverse_append, List.reverse_replicate, List.reverse_cons, List.append_assoc,
        List.singleton_append, tapeCode_append, one]
    exact extend_small shadow (by simp) tape (by decide)

private theorem stripped_suffix {mark : Bool} {rev rest : List Bool} {count : Nat}
    (strip : stripMarked mark rev count = some rest) : ∃ erased, rev = erased ++ rest := by
  induction rev generalizing count with
  | nil =>
    cases count with
    | zero =>
      have eq : [] = rest := by simpa [stripMarked] using strip
      exact ⟨[], eq⟩
    | succ n => simp [stripMarked] at strip
  | cons bit tail ih =>
    cases count with
    | zero =>
      have eq : bit :: tail = rest := by simpa [stripMarked] using strip
      exact ⟨[], eq⟩
    | succ n =>
      have reduced : stripMarked mark tail (if bit == mark then n else n + 1) = some rest := by
        simpa only [stripMarked] using strip
      obtain ⟨erased, eq⟩ := ih reduced
      exact ⟨bit :: erased, congrArg (bit :: ·) eq⟩

theorem normal_pure_update {port : Nat} {word address : List Bool} {growth : Nat}
    (path : Path canonicalDecoder canonicalRank root word port)
    (update : pureUpdate port word = some (address, growth)) : NormalAddress address := by
  let breaking := port == breakOne
  let marks := if breaking then 1 else continuations port + 1
  change (stripMarked (!breaking) word.reverse marks).bind (fun rest =>
    some ((if breaking then addressCarry rest else rest).reverse, word.length - rest.length)) =
    some (address, growth) at update
  cases found : stripMarked (!breaking) word.reverse marks with
  | none => simp [found] at update
  | some rest =>
    simp only [found, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at update
    obtain ⟨ip, _⟩ := update
    obtain ⟨erased, split⟩ := stripped_suffix found
    have forward : word = rest.reverse ++ erased.reverse := by
      simpa only [List.reverse_reverse, List.reverse_append] using congrArg List.reverse split
    rw [forward] at path
    rw [← ip]
    cases h : breaking with
    | false => simpa only [h, Bool.false_eq_true, ite_false] using normal_prefix path
    | true =>
      simpa only [h, ite_true, List.reverse_reverse] using normal_carry_prefix path

theorem normal_increment {word : List Bool} {port : Nat}
    (path : Path canonicalDecoder canonicalRank root word port) :
    NormalAddress (addressCarry word.reverse).reverse :=
  normal_carry_prefix (back := []) (by simpa only [List.append_nil] using path)

theorem normal_zero_decrement {word residue : List Bool} {port trailing : Nat}
    (path : Path canonicalDecoder canonicalRank root word port)
    (split : word.reverse = List.replicate trailing true ++ false :: residue) :
    NormalAddress (addressCarry residue).reverse := by
  have forward : word = residue.reverse ++ false :: List.replicate trailing true := by
    simpa only [List.reverse_reverse, List.reverse_append, List.reverse_replicate, List.reverse_cons,
      List.append_assoc, List.singleton_append] using congrArg List.reverse split
  rw [forward] at path
  simpa only [List.reverse_reverse] using normal_carry_prefix path

theorem padded_address_eq {address word : List Bool} {span : Nat}
    (first : address.length ≤ span) (second : word.length ≤ span)
    (same : tapeCode address = tapeCode word) :
    address ++ List.replicate (span - address.length) false =
      word ++ List.replicate (span - word.length) false := by
  apply tapeCode_fixed_width
  · simp only [List.length_append, List.length_replicate]
    omega
  · simp only [tapeCode_append, tapeCode_zeros]
    simpa only [tapeCode] using same

theorem register_frame_address_eq {address word : List Bool} {span : Nat} (bank : List Nat)
    (first : address.length ≤ span) (second : word.length ≤ span)
    (same : tapeCode address = tapeCode word) :
    registerFrame address (span - address.length) bank =
      registerFrame word (span - word.length) bank :=
  congrArg (fun before => zc root [true] (before ++ registerBlocks bank))
    (padded_address_eq first second same)

private theorem path_depth {q port : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank q word port) : word.length ≤ canonicalRank q := by
  induction path with
  | exit row outside =>
    exact path_live (.exit row outside)
  | @branch q child port bit suffix row internal rest ih =>
    have live := path_live (.branch row internal rest)
    have valid := canonical_rows q live bit
    simp only [rowOK, row, Bool.and_eq_true, decide_eq_true_eq] at valid
    have smaller := valid.1
    simp only [List.length_cons]
    omega

theorem canonical_word_length {word : List Bool} {port : Nat}
    (path : Path canonicalDecoder canonicalRank root word port) : word.length ≤ 118 := by
  simpa only [canonical_root_rank] using path_depth path

end PalomarI0469.Runtime
