module
public import I0469.NativeScheduler
public import I0469.AXOutput
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace PalomarI0469.ProofSearch
open NativeControl NativeDispatch NativeSchedulerPrep SchedulerSimulation
open I0451.Logic M6.Source.Cantor

def registers (next queue mode : Nat) (s : ProofStore) : Registers :=
  ![next, s.top, s.stack, mode, s.operand, s.cache, 0, 0, queue]

def atBoundary (s : SearchState ProofStore) : Registers := registers s.nextCandidate s.queued 0 s.store

def axioms (c y f : Nat) (s : ProofStore) : ProofStore :=
  let a := s.operand
  let b := s.cache + y
  ⟨if c = a ∨ c = b then 0 else AXOutput.encoding.bundle a b c,
    (AXOutput.encoding.heads a b c f).foldr pair
      (pair (NativeFormula.all a s.cache) (pair s.top s.stack)), 0, 0⟩

def executeWith (choice rank : Nat) : CommandEval ProofStore
  | .mp p, s =>
    let arg := s.operand + p
    if s.cache = NativeFormula.imp s.top arg then some ⟨arg, pair 0 s.stack, arg, 0⟩
    else some ⟨0, s.stack, arg, 0⟩
  | .drop p, s => some ⟨s.cache, pair s.top s.stack, s.operand + p, s.cache⟩
  | .nip p, s => if s.cache = 1 then none
    else some ⟨s.top, (decode s.stack).2, s.operand + p, (decode s.stack).1⟩
  | .extra _, s => some ⟨rank, pair choice (pair s.top s.stack), 0, 0⟩
  | .ax c p y f, s => some (axioms c y f { s with operand := s.operand + p })

def execute : CommandEval ProofStore := executeWith ExtraOutput.choiceCode ExtraOutput.rankCode

private theorem register_positions (i : Fin 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by omega

private theorem ax_result (next tail mode y f : Nat) (s : ProofStore) :
    NativeAX.evaluate (registers next (pair y (pair f tail)) mode s) = registers next tail 0 (axioms mode y f s) := by
  rw [AXOutput.output _ rfl rfl]
  funext i
  rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [registers, axioms, AXOutput.finish, AXOutput.assembled, AXOutput.arguments, AXOutput.checkedFormula,
      decode_pair]

private theorem store_two (next tail lower upper : Nat) (s : ProofStore) :
    ExtraOutput.store (ExtraOutput.store (write (write (registers next tail 0 s) 4 0) 5 0) lower) upper =
      registers next tail 0 ⟨upper, pair lower (pair s.top s.stack), 0, 0⟩ := by
  funext i
  rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

attribute [local irreducible] ExtraOutput.choiceCode ExtraOutput.rankCode

private theorem extra_result (next tail : Nat) (s : ProofStore) :
    NativeExtra.evaluate (registers next tail 0 s) =
      registers next tail 0 ⟨ExtraOutput.rankCode, pair ExtraOutput.choiceCode (pair s.top s.stack), 0, 0⟩ := by
  exact (ExtraOutput.output (registers next tail 0 s) rfl).trans
    (store_two next tail ExtraOutput.choiceCode ExtraOutput.rankCode s)

private theorem loaded (next selector p tail : Nat) (s : ProofStore) :
    let packet := unpackCommand (pair selector (pair p tail))
    NativeScheduler.command (select selector) (registers next tail (selector - 4) { s with operand := s.operand + p }) =
      (execute packet.1 s).map (registers next packet.2 0) := by
  rcases selector with _ | _ | _ | _ | c
  · simp only [unpackCommand, decode_pair, select, NativeScheduler.command, execute, executeWith, Nat.zero_sub]
    unfold NativeMP.result NativeMP.probeCode
    by_cases hit : s.cache = NativeFormula.imp s.top (s.operand + p)
    · simp [registers, hit, NativeMP.cleared, NativeStack.emitted, NativeStack.saved] <;>
        (funext i; rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [registers])
    · simp [registers, hit, NativeMP.cleared] <;>
        (funext i; rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [registers])
  · simp only [unpackCommand, decode_pair, select, NativeScheduler.command, execute, executeWith, Option.map_some]
    congr 1
    funext i
    rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [registers, NativeStack.emitted, NativeStack.saved]
  · by_cases hit : s.cache = 1
    · simp [unpackCommand, decode_pair, select, NativeScheduler.command, execute, executeWith, registers, hit]
    · simp [unpackCommand, decode_pair, select, NativeScheduler.command, execute, executeWith, registers, hit] <;>
        (funext i; rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [registers, NativeNip.result])
  · simpa [unpackCommand, decode_pair, select, NativeScheduler.command, execute, executeWith] using
      congrArg some (extra_result next tail { s with operand := s.operand + p })
  · obtain ⟨⟨y, f⟩, shape⟩ : ∃ val : Nat × Nat, tail = pair val.1 (pair val.2 (decode (decode tail).2).2) := by
      exact ⟨((decode tail).1, (decode (decode tail).2).1), by rw [pair_decode, pair_decode]⟩
    rw [shape]
    simpa [unpackCommand, decode_pair, select, NativeScheduler.command, execute, executeWith, Nat.add_sub_cancel] using
      congrArg some (ax_result next (decode (decode tail).2).2 c y f { s with operand := s.operand + p })

private def payload (s : SearchState ProofStore) : Nat :=
  if s.queued = 0 then s.nextCandidate else s.queued - 1

private def nextCandidate (s : SearchState ProofStore) : Nat :=
  if s.queued = 0 then s.nextCandidate + 1 else s.nextCandidate

private theorem seeded_eq (s : SearchState ProofStore) :
    seeded (atBoundary s) = registers (nextCandidate s) (payload s) 0 s.store := by
  funext i
  by_cases empty : s.queued = 0 <;>
    rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [seeded, atBoundary, registers, payload, nextCandidate, empty]

private theorem prepared_eq (s : SearchState ProofStore) :
    let selector := decode (payload s)
    let argument := decode selector.2
    prepared (atBoundary s) = registers (nextCandidate s) argument.2 selector.1
      { s.store with operand := s.store.operand + argument.1 } := by
  unfold prepared
  rw [NativeReader.parsed_registers, seeded_eq]
  funext i
  rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [registers]

theorem step_eq (s : SearchState ProofStore) :
    NativeScheduler.step (atBoundary s) = (s.step execute).map atBoundary := by
  have prep := prepared_eq s
  dsimp only at prep
  unfold NativeScheduler.step NativeScheduler.arguments
  rw [prep]
  let header := decode (payload s)
  let operand := decode header.2
  let store := { s.store with operand := s.store.operand + operand.1 }
  have mode : write (registers (nextCandidate s) operand.2 header.1 store) 3 (header.1 - 4) =
      registers (nextCandidate s) operand.2 (header.1 - 4) store := by
    funext i
    rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [registers]
  have same := loaded (nextCandidate s) header.1 operand.1 operand.2 s.store
  dsimp only at same
  have packed : pair header.1 (pair operand.1 operand.2) = payload s := by
    rw [show pair operand.1 operand.2 = header.2 from pair_decode _, show pair header.1 header.2 = payload s from pair_decode _]
  change NativeScheduler.command (select header.1)
    (write (registers (nextCandidate s) operand.2 header.1 store) 3 (header.1 - 4)) = _
  rw [mode, same, packed]
  have projected : s.step execute = (execute (unpackCommand (payload s)).1 s.store).map
      (fun t => ⟨nextCandidate s, (unpackCommand (payload s)).2, t⟩) := by
    simp only [SearchState.step, beq_iff_eq, payload, nextCandidate]
  rw [projected]
  cases execute (unpackCommand (payload s)).1 s.store <;> rfl

private theorem iterate_eq (n : Nat) (s : SearchState ProofStore) :
    iterate NativeScheduler.step n (atBoundary s) = (s.run execute n).map atBoundary := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [iterate, SearchState.run, step_eq]
    cases moved : s.step execute <;> simp [ih]

/-- The literal scheduler enumerates exactly the shared packed command
words, with the transposed formula algebra at their execution boundary. -/
theorem literal_halts_iff_search : BinaryTape.Halts machine blank ↔
    SearchHalts execute ⟨0, 0, ⟨0, 0, 0, 0⟩⟩ := by
  let initial : SearchState ProofStore := ⟨0, 0, ⟨0, 0, 0, 0⟩⟩
  have start : atBoundary initial = NativeScheduler.cleanRegisters := by
    funext i
    rcases register_positions i with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [NativeScheduler.literal_halts_iff]
  change (∃ n, iterate NativeScheduler.step n NativeScheduler.cleanRegisters = none) ↔ SearchHalts execute initial
  simp only [← start, iterate_eq, SearchHalts, Option.map_eq_none_iff]

end PalomarI0469.ProofSearch
