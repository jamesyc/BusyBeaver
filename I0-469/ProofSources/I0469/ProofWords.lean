module
public import I0469.ProofWordEffects
public import I0469.NativeDerivation

@[expose] public section
namespace PalomarI0469.ProofWords
open NativeFormula (imp all)
open AXOutput (encoding)
open ProofSearch (execute executeWith axioms)
open M6.Source.Cantor
open I0451.Logic (Command ProofStore executeCommands)

attribute [local irreducible] ExtraOutput.choiceCode ExtraOutput.rankCode

theorem Derives.compile {f : Nat} (proof : Derives f) : Pushes ExtraOutput.choiceCode ExtraOutput.rankCode f := by
  induction proof with
  | truth => exact pushes_truth
  | choice => exact pushes_choice
  | rank => exact pushes_rank
  | head a b c x f member => exact pushes_head a b c x f member
  | bundle _ _ _ ha hb => exact pushes_bundle ha hb
  | gen label _ _ ih => exact pushes_all ih label
  | mp _ _ ia ib => exact pushes_mp ia ib

theorem word_halts_of_refutation (refutation : Derives 1) :
    ∃ rest, ∀ p store, executeCommands execute (.extra p :: rest) store = none :=
  word_halts_of_pushes refutation.compile

theorem search_halts_of_refutation (refutation : Derives 1) :
    BinaryTape.Halts machine blank := by
  obtain ⟨rest, works⟩ := word_halts_of_refutation refutation
  apply ProofSearch.literal_halts_iff_search.mpr
  exact I0451.Logic.halts_of_command_word (.extra 0) rest (Nat.zero_le _) (works 0)

private theorem axioms_closed (mode y formula : Nat) (s : ProofStore) (ready : s.Carries Derives) :
    (axioms mode y formula s).Carries Derives := by
  have saved := (I0451.Logic.codeStack_pair Derives s.top s.stack).mpr ⟨ready.top, ready.stack⟩
  have gen := Derives.gen s.operand s.cache ready.cache
  have base := (I0451.Logic.codeStack_pair Derives (all s.operand s.cache) _).mpr ⟨gen, saved⟩
  constructor
  · change Derives (if mode = s.operand ∨ mode = s.cache + y then 0
      else encoding.bundle s.operand (s.cache + y) mode)
    split
    · exact Derives.truth
    · rename_i different
      exact Derives.bundle _ _ _ (fun h => different (.inl h)) (fun h => different (.inr h))
  · exact I0451.Logic.CodeStack.foldr _ (fun f member => Derives.head _ _ _ _ f member) base
  · exact Derives.truth

private theorem command_closed (safe : ¬ Derives 1) (c : Command) {s : ProofStore} (ready : s.Carries Derives) :
    ∃ t, execute c s = some t ∧ t.Carries Derives := by
  cases c with
  | mp p =>
    by_cases hit : s.cache = imp s.top (s.operand + p)
    · have top := Derives.mp ready.top (hit ▸ ready.cache)
      have stack := (I0451.Logic.codeStack_pair Derives 0 s.stack).mpr ⟨Derives.truth, ready.stack⟩
      exact ⟨⟨s.operand + p, pair 0 s.stack, s.operand + p, 0⟩, by simp [execute, executeWith, hit],
        ⟨top, stack, Derives.truth⟩⟩
    · exact ⟨⟨0, s.stack, s.operand + p, 0⟩, by simp [execute, executeWith, hit],
        ⟨Derives.truth, ready.stack, Derives.truth⟩⟩
  | drop p =>
    exact ⟨_, rfl, ⟨ready.cache, (I0451.Logic.codeStack_pair Derives s.top s.stack).mpr
      ⟨ready.top, ready.stack⟩, ready.cache⟩⟩
  | nip p =>
    have miss : s.cache ≠ 1 := fun h => safe (h ▸ ready.cache)
    have pop := ready.stack.pop
    exact ⟨⟨s.top, (decode s.stack).2, s.operand + p, (decode s.stack).1⟩, by simp [execute, executeWith, miss],
      ⟨ready.top, pop.2, pop.1⟩⟩
  | extra p =>
    have saved := (I0451.Logic.codeStack_pair Derives s.top s.stack).mpr ⟨ready.top, ready.stack⟩
    exact ⟨_, rfl, ⟨Derives.rank, (I0451.Logic.codeStack_pair Derives ExtraOutput.choiceCode _).mpr
      ⟨Derives.choice, saved⟩, Derives.truth⟩⟩
  | ax mode p y formula =>
    exact ⟨_, rfl, axioms_closed mode y formula _ ⟨ready.top, ready.stack, ready.cache⟩⟩

private theorem no_halt_without_refutation (safe : ¬ Derives 1) {s : I0451.Logic.SearchState ProofStore}
    (ready : s.store.Carries Derives) : ¬ I0451.Logic.SearchHalts execute s := by
  intro halt
  obtain ⟨n, stopped⟩ := halt
  induction n generalizing s with
  | zero => simp [I0451.Logic.SearchState.run] at stopped
  | succ n ih =>
    let load := s.queued == 0
    let p := if load then s.nextCandidate else s.queued - 1
    let word := I0451.Logic.unpackCommand p
    obtain ⟨store, ran, good⟩ := command_closed safe word.1 ready
    let next : I0451.Logic.SearchState ProofStore :=
      ⟨if load then s.nextCandidate + 1 else s.nextCandidate, word.2, store⟩
    have moved : s.step execute = some next := by
      change (execute word.1 s.store).map
        (fun t => ⟨if load then s.nextCandidate + 1 else s.nextCandidate, word.2, t⟩) = some next
      rw [ran]
      rfl
    rw [I0451.Logic.SearchState.run, moved] at stopped
    exact ih good stopped

theorem literal_halts_iff_refutation : BinaryTape.Halts machine blank ↔ Derives 1 := by
  constructor
  · intro halted
    by_contra noDerivation
    have ready := I0451.Logic.initial_store_carries Derives.truth
    exact no_halt_without_refutation noDerivation ready (ProofSearch.literal_halts_iff_search.mp halted)
  · exact search_halts_of_refutation

end PalomarI0469.ProofWords
