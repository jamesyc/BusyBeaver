module
public import I0469.RegisterProgram

@[expose] public section
namespace PalomarI0469.Runtime
open Decoder

set_option maxRecDepth 10000

/-- Read the instruction word from the low bits of the stored address.
The third component is the unused right suffix. -/
def decodeInstruction : Nat → Nat → Nat → Option (List Bool × Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, q, address => do
    let bit := address.testBit 0
    let (_, _, next) ← canonicalDecoder q bit
    if canonicalRank next = 0 then
      return ([bit], next, address / 2)
    else
      let (word, port, rest) ← decodeInstruction fuel next (address / 2)
      return (bit :: word, port, rest)

theorem decode_instruction_path {q port : Nat} {word : List Bool}
    (path : Path canonicalDecoder canonicalRank q word port) (rest : Nat)
    {fuel : Nat} (enough : word.length ≤ fuel) :
    decodeInstruction fuel q (word.foldr pushBit rest) = some (word, port, rest) := by
  induction path generalizing fuel with
  | @exit q port read write right row outside =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      simp only [decodeInstruction, List.foldr_cons, List.foldr_nil, row, pushBit_head, pushBit_tail]
      simp [outside]
  | @branch q next port read suffix row inside path ih =>
    cases fuel with
    | zero => simp at enough
    | succ fuel =>
      have tailBound : suffix.length ≤ fuel := by
        simp only [List.length_cons] at enough
        omega
      have tail := ih tailBound
      simp only [decodeInstruction, List.foldr_cons, row, pushBit_head, pushBit_tail]
      simp [Nat.ne_of_gt inside, tail]

def issueAt (port : Nat) : Option (RegisterOp × Fin 9) :=
  (List.finRange 9).findSome? fun (i : Fin 9) =>
    if port = issueControl .inc i.val then some (.inc, i)
    else if port = issueControl .dec i.val then some (.dec, i)
    else none

private theorem issue_lookup (op : RegisterOp) (i : Fin 9) :
    issueAt (issueControl op i) = some (op, i) ∧
      issueControl op i ≠ workingStates ∧ purePort (issueControl op i) = false := by
  cases op <;> decide +revert +kernel

def arithmeticEffect (word : List Bool) (bank : List Nat) (op : RegisterOp)
    (rank : Fin 9) : Option (Option (ProgramState × Nat)) := do
  if bank.length ≤ rank.val + 1 then none else
    let index := bank.length - (rank.val + 1)
    let value :: after := bank.drop index | none
    let before := bank.take index
    let advance := (addressCarry word.reverse).reverse
    match op, value with
    | .inc, v => return some (⟨advance, before ++ (v + 1) :: after⟩, 0)
    | .dec, v + 1 => return some (⟨advance, before ++ v :: after⟩, 1)
    | .dec, 0 =>
      let rest ← stripMarked false word.reverse 1
      return some (⟨(addressCarry rest).reverse, bank⟩, word.length - rest.length + 1)

def executeEffect (word : List Bool) (port : Nat) (bank : List Nat) :
    Option (Option (ProgramState × Nat)) := do
  if port = workingStates then
    return none
  else if purePort port then
    let (address, growth) ← pureUpdate port word
    return some (⟨address, bank⟩, growth)
  else
    let (op, rank) ← issueAt port
    arithmeticEffect word bank op rank

theorem execute_at_issue (word : List Bool) (bank : List Nat)
    (op : RegisterOp) (i : Fin 9) :
    executeEffect word (issueControl op i) bank = arithmeticEffect word bank op i := by
  obtain ⟨lookup, halt, pure⟩ := issue_lookup op i
  simp [executeEffect, halt, pure, lookup]

theorem arithmetic_on_split (word : List Bool) (before after : List Nat)
    (value : Nat) (op : RegisterOp) (i : Fin 9)
    (rank : after.length = i.val) (nonempty : before ≠ []) :
    arithmeticEffect word (before ++ value :: after) op i =
      match op, value with
      | .inc, v => some (some (⟨(addressCarry word.reverse).reverse, before ++ (v + 1) :: after⟩, 0))
      | .dec, v + 1 => some (some (⟨(addressCarry word.reverse).reverse, before ++ v :: after⟩, 1))
      | .dec, 0 =>
        (stripMarked false word.reverse 1).map fun rest =>
          some (⟨(addressCarry rest).reverse, before ++ 0 :: after⟩, word.length - rest.length + 1) := by
  have width : (before ++ value :: after).length = before.length + (i.val + 1) := by
    simp only [List.length_append, List.length_cons, rank]
  have limit : ¬ (before ++ value :: after).length ≤ i.val + 1 := by
    have positive := List.length_pos_iff.mpr nonempty
    omega
  have index : (before ++ value :: after).length - (i.val + 1) = before.length := by omega
  simp only [arithmeticEffect, limit, ite_false, index, List.drop_left, List.take_left]
  cases op <;> cases value <;> try rfl
  cases stripMarked false word.reverse 1 <;> rfl

private theorem execute_effect {word : List Bool} {port : Nat} {bank : List Nat}
    {out : Option (ProgramState × Nat)} (effect : InstructionEffect word port bank out) :
    executeEffect word port bank = some out := by
  cases effect with
  | inc i n value ns suffix rank =>
    rw [execute_at_issue, arithmetic_on_split word (n :: ns) suffix value .inc i rank (by simp)]
  | decPositive i n value ns suffix rank =>
    rw [execute_at_issue, arithmetic_on_split word (n :: ns) suffix (value + 1) .dec i rank (by simp)]
  | decZero i last trailing before suffix rest rank split =>
    have skipped : stripMarked false word.reverse 1 = some rest := by
      rw [split]
      simpa only [Bool.not_false, stripMarked] using strip_first false trailing 0 rest
    have size : word.length - rest.length + 1 = trailing + 2 := by
      have lengths := congrArg List.length split
      change word.reverse.length = (List.replicate trailing true ++ false :: rest).length at lengths
      simp only [List.length_reverse, List.length_append, List.length_replicate,
        List.length_cons] at lengths
      omega
    rw [execute_at_issue, arithmetic_on_split word (before ++ [last]) suffix 0 .dec i rank (by simp)]
    simp only [skipped, Option.map_some, size]
  | @pure port growth address bank pure update =>
    have notHalt : port ≠ workingStates := by
      intro eq
      subst port
      have impossible : purePort workingStates = false := by decide +kernel
      rw [impossible] at pure
      contradiction
    simp [executeEffect, notHalt, pure, update]
  | halt bank => simp [executeEffect]

/-- The outer option reports a malformed input, and the inner option
reports either halt or the next state with its gap growth. -/
def execute (s : ProgramState) : Option (Option (ProgramState × Nat)) := do
  let (word, port, rest) ← decodeInstruction 118 root (tapeCode s.address)
  if rest = 0 then executeEffect word port s.bank else none

theorem ProgramStep.execute_eq {s : ProgramState} {out : Option (ProgramState × Nat)}
    (action : ProgramStep s out) : execute s = some out := by
  obtain ⟨word, port, path, same, effect⟩ := action
  have decode : decodeInstruction 118 root (tapeCode s.address) = some (word, port, 0) := by
    rw [same]
    simpa only [tapeCode] using decode_instruction_path path 0 (canonical_word_length path)
  simp [execute, decode, execute_effect effect]

theorem ProgramStep.deterministic {s : ProgramState} {a b : Option (ProgramState × Nat)}
    (first : ProgramStep s a) (second : ProgramStep s b) : a = b :=
  Option.some.inj (first.execute_eq.symm.trans second.execute_eq)

theorem execute_iff_step {s : ProgramState} {out : Option (ProgramState × Nat)}
    (normal : NormalAddress s.address) (size : 10 ≤ s.bank.length) :
    execute s = some out ↔ ProgramStep s out := by
  constructor
  · intro run
    obtain ⟨result, action⟩ := ProgramStep.total s normal size
    have same := Option.some.inj (action.execute_eq.symm.trans run)
    cases same
    exact action
  · exact ProgramStep.execute_eq

def runProgram : Nat → ProgramState → Option ProgramState
  | 0, s => some s
  | steps + 1, s => do
    let some (next, _) ← execute s | none
    runProgram steps next

theorem runProgram_add (n m : Nat) (s : ProgramState) :
    runProgram (n + m) s = (runProgram n s).bind (runProgram m) := by
  induction n generalizing s with
  | zero => simp [runProgram]
  | succ n ih =>
    rw [Nat.succ_add]
    cases h : execute s with
    | none => simp [runProgram, h]
    | some action => cases action <;> simp [runProgram, h, ih]

private theorem advancing_invariants {s next : ProgramState} {growth : Nat}
    (step : ProgramStep s (some (next, growth))) :
    NormalAddress next.address ∧ next.bank.length = s.bank.length := by
  obtain ⟨word, port, path, _, effect⟩ := step
  have contract := effect.realize path 13 (by decide)
  exact ⟨contract.1, contract.2.1⟩

theorem runProgram_contract {s next : ProgramState} {n : Nat}
    (normal : NormalAddress s.address) (size : 10 ≤ s.bank.length)
    (run : runProgram n s = some next) :
    NormalAddress next.address ∧ next.bank.length = s.bank.length ∧
      (ProgramHalts s ↔ ProgramHalts next) := by
  induction n generalizing s with
  | zero =>
    have same : s = next := Option.some.inj run
    subst next
    exact ⟨normal, rfl, Iff.rfl⟩
  | succ n ih =>
    cases executed : execute s with
    | none => simp [runProgram, executed] at run
    | some result =>
      cases result with
      | none => simp [runProgram, executed] at run
      | some payload =>
        obtain ⟨middle, growth⟩ := payload
        have step := (execute_iff_step normal size).mp executed
        obtain ⟨middleNormal, middleSize⟩ := advancing_invariants step
        have continued : runProgram n middle = some next := by
          simpa [runProgram, executed] using run
        have enough : 10 ≤ middle.bank.length := by rwa [middleSize]
        obtain ⟨endNormal, endSize, rest⟩ := ih middleNormal enough continued
        refine ⟨endNormal, endSize.trans middleSize, ?_⟩
        constructor
        · intro halt
          cases halt with
          | stop action =>
            have impossible := Option.some.inj (executed.symm.trans action.execute_eq)
            cases impossible
          | next action tail =>
            have same := Option.some.inj (Option.some.inj (action.execute_eq.symm.trans executed))
            have sameState := congrArg Prod.fst same
            cases sameState
            exact rest.mp tail
        · exact fun halt => .next step (rest.mpr halt)

theorem halts_iff_after_program_run {s next : ProgramState} {n : Nat}
    (normal : NormalAddress s.address) (size : 10 ≤ s.bank.length)
    (run : runProgram n s = some next) : ProgramHalts s ↔ ProgramHalts next :=
  (runProgram_contract normal size run).2.2

/-- Halting has an exact executable finite-history witness. -/
theorem program_halts_iff_executable {s : ProgramState}
    (normal : NormalAddress s.address) (size : 10 ≤ s.bank.length) :
    ProgramHalts s ↔ ∃ n final, runProgram n s = some final ∧ execute final = some none := by
  constructor
  · intro history
    clear normal size
    induction history with
    | stop action => exact ⟨0, _, rfl, action.execute_eq⟩
    | next action _ ih =>
      obtain ⟨n, final, tail, stopped⟩ := ih
      exact ⟨n + 1, final, by simpa [runProgram, action.execute_eq] using tail, stopped⟩
  · rintro ⟨n, final, trace, stopped⟩
    obtain ⟨finalNormal, sameSize, halts⟩ := runProgram_contract normal size trace
    have enough : 10 ≤ final.bank.length := by rwa [sameSize]
    exact halts.mpr (.stop ((execute_iff_step finalNormal enough).mp stopped))

/-- The program halting predicate ignores trailing address zeros. -/
theorem program_halts_same_bits {s t : ProgramState}
    (address : tapeCode s.address = tapeCode t.address) (bank : s.bank = t.bank) :
    ProgramHalts s ↔ ProgramHalts t := by
  have sameStep (out : Option (ProgramState × Nat)) : ProgramStep s out ↔ ProgramStep t out := by
    simp only [ProgramStep, address, bank]
  constructor
  · intro run
    cases run with
    | stop action => exact .stop ((sameStep _).mp action)
    | next action tail => exact .next ((sameStep _).mp action) tail
  · intro run
    cases run with
    | stop action => exact .stop ((sameStep _).mpr action)
    | next action tail => exact .next ((sameStep _).mpr action) tail

end PalomarI0469.Runtime
