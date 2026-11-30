module
public import I0469.AddressInvariant
public import I0469.ArithmeticStep

@[expose] public section
namespace PalomarI0469.Runtime
open BinaryTape Decoder

structure ProgramState where
  address : List Bool
  bank : List Nat
  deriving DecidableEq

def ProgramState.frame (s : ProgramState) (span : Nat) : Conf :=
  registerFrame s.address (span - s.address.length) s.bank

/-- One abstract instruction. The optional result is the next bank and
address together with the change in gap. No result means a halt. -/
inductive InstructionEffect (word : List Bool) : Nat → List Nat → Option (ProgramState × Nat) → Prop
  | inc (i : Fin 9) (n value : Nat) (ns suffix : List Nat) (rank : suffix.length = i.val) :
    InstructionEffect word (issueControl .inc i) ((n :: ns) ++ value :: suffix)
      (some (⟨(addressCarry word.reverse).reverse, (n :: ns) ++ (value + 1) :: suffix⟩, 0))
  | decPositive (i : Fin 9) (n value : Nat) (ns suffix : List Nat) (rank : suffix.length = i.val) :
    InstructionEffect word (issueControl .dec i) ((n :: ns) ++ (value + 1) :: suffix)
      (some (⟨(addressCarry word.reverse).reverse, (n :: ns) ++ value :: suffix⟩, 1))
  | decZero (i : Fin 9) (last trailing : Nat) (before suffix : List Nat) (rest : List Bool)
      (rank : suffix.length = i.val)
      (split : word.reverse = List.replicate trailing true ++ false :: rest) :
    InstructionEffect word (issueControl .dec i) ((before ++ [last]) ++ 0 :: suffix)
      (some (⟨(addressCarry rest).reverse, (before ++ [last]) ++ 0 :: suffix⟩, trailing + 2))
  | pure {port growth : Nat} {address : List Bool} (bank : List Nat)
      (known : purePort port = true) (update : pureUpdate port word = some (address, growth)) :
    InstructionEffect word port bank (some (⟨address, bank⟩, growth))
  | halt (bank : List Nat) :
    InstructionEffect word workingStates bank none

def ProgramStep (s : ProgramState) (out : Option (ProgramState × Nat)) : Prop :=
  ∃ word port, Path canonicalDecoder canonicalRank root word port ∧
    tapeCode s.address = tapeCode word ∧ InstructionEffect word port s.bank out

def FrameContract (input : Conf) (word : List Bool) (gap : Nat) (bank : List Nat) :
    Option (ProgramState × Nat) → Prop
  | none => Halts canonicalMachine input ∧ Halts unmerged input
  | some (next, growth) =>
    NormalAddress next.address ∧ next.bank.length = bank.length ∧
    word.length ≤ next.address.length + growth ∧
    Reach1 canonicalMachine input (registerFrame next.address (gap + growth) next.bank) ∧
    Reach1 unmerged input (registerFrame next.address (gap + growth) next.bank)

private theorem zero_split_unique {trailing other : Nat} {rest suffix : List Bool}
    (same : List.replicate trailing true ++ false :: rest =
      List.replicate other true ++ false :: suffix) : trailing = other ∧ rest = suffix := by
  induction trailing generalizing other with
  | zero =>
    cases other with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.cons.injEq] at same
      exact ⟨rfl, same.2⟩
    | succ _ =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, List.cons.injEq, Bool.false_eq_true] at same
      exact same.1.elim
  | succ trailing ih =>
    cases other with
    | zero =>
      simp only [List.replicate_zero, List.nil_append, List.replicate_succ,
        List.cons_append, List.cons.injEq, Bool.true_eq_false] at same
      exact same.1.elim
    | succ other =>
      have reduced : List.replicate trailing true ++ false :: rest =
          List.replicate other true ++ false :: suffix := by
        simpa only [List.replicate_succ, List.cons_append, List.cons.injEq, true_and] using same
      obtain ⟨rfl, rfl⟩ := ih reduced
      exact ⟨rfl, rfl⟩

/-- Every instruction matches the full tape, preserves the bank length,
and preserves or increases the available headroom. -/
theorem InstructionEffect.realize {word : List Bool} {port : Nat} {bank : List Nat}
    {out : Option (ProgramState × Nat)}
    (effect : InstructionEffect word port bank out)
    (path : Path canonicalDecoder canonicalRank root word port) (gap : Nat) (room : 13 ≤ gap) :
    FrameContract (registerFrame word gap bank) word gap bank out := by
  cases effect with
  | inc i n value ns suffix rank =>
    let base := gap - i.val - 4
    have width : base + i.val + 4 = gap := by have := i.isLt; dsimp [base]; omega
    have run := increment_step i.isLt path base n value ns suffix rank
    dsimp only at run
    rw [width] at run
    refine ⟨normal_increment path, by simp, ?_, ?_⟩
    · simpa only [List.length_reverse, Nat.add_zero] using addressCarry_length word.reverse
    · simpa only [Nat.add_zero] using run
  | decPositive i n value ns suffix rank =>
    let base := gap - i.val - 4
    have width : base + i.val + 4 = gap := by have := i.isLt; dsimp [base]; omega
    have growth : base + i.val + 5 = gap + 1 := by omega
    have run := decrement_step_positive i.isLt path base n value ns suffix rank
    dsimp only at run
    rw [width, growth] at run
    refine ⟨normal_increment path, by simp, ?_, run⟩
    rw [List.length_reverse]
    have carries := addressCarry_length word.reverse
    rw [List.length_reverse] at carries
    omega
  | decZero i last trailing before suffix rest rank split =>
    let base := gap - i.val - 4
    have width : base + i.val + 4 = gap := by have := i.isLt; dsimp [base]; omega
    have growth : base + i.val + trailing + 6 = gap + (trailing + 2) := by omega
    obtain ⟨steps, tail, found, run⟩ :=
      decrement_step_zero i.isLt path base last before suffix rank
    obtain ⟨rfl, rfl⟩ := zero_split_unique (found.symm.trans split)
    dsimp only at run
    rw [width, growth] at run
    refine ⟨normal_zero_decrement path split, rfl, ?_, run⟩
    have size := congrArg List.length split
    simp only [List.length_reverse, List.length_append, List.length_replicate, List.length_cons] at size
    rw [List.length_reverse]
    have carries := addressCarry_length tail
    omega
  | pure bank known update =>
    obtain ⟨next, growth, exactUpdate, run⟩ := pure_step path known gap bank
    have eq := Option.some.inj (update.symm.trans exactUpdate)
    cases eq
    exact ⟨normal_pure_update path update, rfl, pure_headroom update, run⟩
  | halt bank =>
    simpa only [FrameContract, registerFrame, List.append_assoc] using
      halt_word_halts path (List.replicate gap false ++ registerBlocks bank)

/-- Standard-model simulation of one abstract step. The witness span for
the next state is determined by the exact length of its address and gap. -/
theorem ProgramStep.realize {s : ProgramState} {out : Option (ProgramState × Nat)}
    (action : ProgramStep s out) (span : Nat) (room : 131 ≤ span) (fits : s.address.length ≤ span) :
    let input := s.frame span
    match out with
    | none => Halts canonicalMachine input ∧ Halts unmerged input
    | some (next, _) =>
      ∃ span', span ≤ span' ∧ next.address.length ≤ span' ∧
        NormalAddress next.address ∧ next.bank.length = s.bank.length ∧
        Reach1 canonicalMachine input (next.frame span') ∧
        Reach1 unmerged input (next.frame span') := by
  obtain ⟨word, port, path, same, effect⟩ := action
  have bound := canonical_word_length path
  have fitsWord : word.length ≤ span := by omega
  have frame := register_frame_address_eq s.bank fits fitsWord same
  have contract := effect.realize path (span - word.length) (by omega)
  rw [← frame] at contract
  cases out with
  | none => exact contract
  | some result =>
    obtain ⟨next, growth⟩ := result
    obtain ⟨normal, size, length, old, new⟩ := contract
    let span' := next.address.length + (span - word.length + growth)
    have padding : span' - next.address.length = span - word.length + growth := by dsimp [span']; omega
    refine ⟨span', by dsimp [span']; omega, by dsimp [span']; omega, normal, size, ?_, ?_⟩
    · simpa only [ProgramState.frame, padding] using old
    · simpa only [ProgramState.frame, padding] using new

private theorem split_bank (bank : List Nat) (size : 10 ≤ bank.length) (i : Fin 9) :
    ∃ n ns value suffix, bank = (n :: ns) ++ value :: suffix ∧ suffix.length = i.val := by
  let reversed := bank.reverse
  have enough := i.isLt
  have bound : i.val < reversed.length := by simp only [reversed, List.length_reverse]; omega
  have split : reversed =
      reversed.take i.val ++ reversed[i.val] :: reversed.drop (i.val + 1) := by
    rw [List.getElem_cons_drop]
    exact (List.take_append_drop i.val reversed).symm
  have beforeLength : 0 < (reversed.drop (i.val + 1)).reverse.length := by
    simp only [List.length_reverse, List.length_drop, reversed]
    omega
  cases before : (reversed.drop (i.val + 1)).reverse with
  | nil => simp [before] at beforeLength
  | cons n ns =>
    have shape := congrArg List.reverse split
    simp only [show reversed.reverse = bank from List.reverse_reverse _, List.reverse_append,
      List.reverse_cons, before, List.append_assoc, List.singleton_append] at shape
    exact ⟨n, ns, reversed[i.val], (reversed.take i.val).reverse, shape, by
      simp only [List.length_reverse, List.length_take, Nat.min_eq_left (Nat.le_of_lt bound)]⟩

private theorem split_last (n : Nat) (ns : List Nat) :
    ∃ before last, n :: ns = before ++ [last] := by
  cases reversed : (n :: ns).reverse with
  | nil =>
    have size := congrArg List.length reversed
    simp at size
  | cons last tail =>
    have same := congrArg List.reverse reversed
    rw [List.reverse_reverse, List.reverse_cons] at same
    exact ⟨tail.reverse, last, same⟩

/-- Normal addresses always decode, and nine live ranks fit in any bank
with a nonempty reserve register. -/
theorem ProgramStep.total (s : ProgramState) (normal : NormalAddress s.address)
    (size : 10 ≤ s.bank.length) : ∃ out, ProgramStep s out := by
  obtain ⟨word, port, path, same⟩ := normal
  suffices effect : ∃ out, InstructionEffect word port s.bank out by
    obtain ⟨out, action⟩ := effect
    exact ⟨out, word, port, path, same, action⟩
  rcases canonical_instruction path with ⟨op, i, label⟩ | pure | halt
  · subst port
    obtain ⟨n, ns, value, suffix, shape, rank⟩ := split_bank s.bank size i
    rw [shape]
    cases op with
    | inc => exact ⟨_, .inc i n value ns suffix rank⟩
    | dec =>
      cases value with
      | succ value => exact ⟨_, .decPositive i n value ns suffix rank⟩
      | zero =>
        obtain ⟨before, last, bank⟩ := split_last n ns
        rw [bank]
        obtain ⟨trailing, rest, address, _⟩ :=
          decrement_step_zero i.isLt path 0 last before suffix rank
        exact ⟨_, .decZero i last trailing before suffix rest rank address⟩
  · obtain ⟨address, growth, update, _⟩ := pure_step path pure 0 s.bank
    exact ⟨_, .pure s.bank pure update⟩
  · subst port
    exact ⟨none, .halt s.bank⟩

/-- A complete finite register-program history ending on a halt word. -/
inductive ProgramHalts : ProgramState → Prop
  | stop {s} (action : ProgramStep s none) : ProgramHalts s
  | next {s t} {growth : Nat} (action : ProgramStep s (some (t, growth))) (tail : ProgramHalts t) :
    ProgramHalts s

theorem ProgramHalts.realize {s : ProgramState} (history : ProgramHalts s)
    (span : Nat) (room : 131 ≤ span) (fits : s.address.length ≤ span) :
    Halts canonicalMachine (s.frame span) ∧ Halts unmerged (s.frame span) := by
  induction history generalizing span with
  | stop action => exact action.realize span room fits
  | next action _ ih =>
    obtain ⟨span', more, fits', _, _, old, new⟩ := action.realize span room fits
    have ending := ih span' (Nat.le_trans room more) fits'
    exact ⟨Halts.of_reach old.reach ending.1, Halts.of_reach new.reach ending.2⟩

/-- A successful prefix of a deterministic run ending at a halt must
finish no later than that halt. -/
theorem halt_after_run {M : TMN} {a b final : Conf} {ticks steps : Nat}
    (segment : run M ticks a = some b) (trace : run M steps a = some final)
    (stop : step M final = none) :
    ticks ≤ steps ∧ run M (steps - ticks) b = some final := by
  have enough : ticks ≤ steps := by
    by_cases h : ticks ≤ steps
    · exact h
    · obtain ⟨extra, longer⟩ := Nat.exists_eq_add_of_le (show steps + 1 ≤ ticks by omega)
      rw [longer, Nat.add_assoc, run_add, trace] at segment
      have dead : run M (1 + extra) final = none := by
        rw [Nat.add_comm]
        simp only [run, stop]
      simp [dead] at segment
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  refine ⟨enough, ?_⟩
  simpa only [Nat.add_sub_cancel_left, run_add, segment] using trace

theorem halts_after_reach {M : TMN} {a b : Conf} (prefixRun : Reach M a b) :
    Halts M a ↔ Halts M b := by
  constructor
  · rintro ⟨final, ⟨steps, trace⟩, stop⟩
    obtain ⟨ticks, segment⟩ := prefixRun
    exact ⟨final, ⟨steps - ticks, (halt_after_run segment trace stop).2⟩, stop⟩
  · exact Halts.of_reach prefixRun

/-- Any literal halt on the routed interpreter must occur within a
finite history of these same register-program steps. -/
theorem ProgramHalts.of_unmerged {s : ProgramState} {span : Nat}
    (normal : NormalAddress s.address) (size : 10 ≤ s.bank.length)
    (room : 131 ≤ span) (fits : s.address.length ≤ span) (halt : Halts unmerged (s.frame span)) :
    ProgramHalts s := by
  obtain ⟨final, ⟨steps, trace⟩, stop⟩ := halt
  induction steps using Nat.strongRecOn generalizing s span with
  | ind steps ih =>
    obtain ⟨out, action⟩ := ProgramStep.total s normal size
    cases out with
    | none => exact .stop action
    | some result =>
      obtain ⟨next, growth⟩ := result
      obtain ⟨span', more, fits', normal', size', _, routed⟩ := action.realize span room fits
      obtain ⟨ticks, segment⟩ := routed
      obtain ⟨enough, tail⟩ := halt_after_run segment trace stop
      exact .next action (ih (steps - (ticks + 1)) (by omega) normal' (size' ▸ size)
        (Nat.le_trans room more) fits' tail)

theorem program_halts_iff_unmerged {s : ProgramState} {span : Nat}
    (normal : NormalAddress s.address) (size : 10 ≤ s.bank.length)
    (room : 131 ≤ span) (fits : s.address.length ≤ span) :
    ProgramHalts s ↔ Halts unmerged (s.frame span) :=
  ⟨fun h => (h.realize span room fits).2, ProgramHalts.of_unmerged normal size room fits⟩

end PalomarI0469.Runtime
