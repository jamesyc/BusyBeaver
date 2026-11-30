module
public import I0469.Decoder
public import I0469.CanonicalDecoderData

@[expose] public section
namespace PalomarI0469.Decoder

set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

theorem canonical_rows (q : Nat) (live : 0 < canonicalRank q) (bit : Bool) :
    rowOK canonicalDecoder canonicalRank q bit = true := by
  have finite : ∀ i : Fin canonicalLimit, ∀ bit : Bool,
      0 < canonicalRank i → rowOK canonicalDecoder canonicalRank i bit = true := by
    decide +kernel
  by_cases bound : q < canonicalLimit
  · exact finite ⟨q, bound⟩ bit live
  · simp [canonicalRank, bound] at live

theorem canonical_root_rank : canonicalRank root = 118 := by decide +kernel

/-- Every instruction-pointer tape selects a canonical exit word. The word
fixes the path for every exterior tape agreeing on that prefix. -/
theorem canonical_paths (right : Nat) :
    ∃ word tail port, right = word.foldr pushBit tail ∧ word.length ≤ 118 ∧
      Path canonicalDecoder canonicalRank root word port := by
  have live : 0 < canonicalRank root := by rw [canonical_root_rank]; decide
  simpa only [canonical_root_rank] using cover canonical_rows root right live

/-- The marked canonical decoder always reaches a runtime port within
118 moves, independently of the full tapes outside its instruction word. -/
theorem canonical_decode (left right : Nat) :
    ∃ n finish, 0 < n ∧ n ≤ 118 ∧
      packedRun canonicalDecoder n (root, pushBit true left, right) = some finish ∧
      canonicalRank finish.1 = 0 := by
  obtain ⟨word, tail, port, tape, bound, path⟩ := canonical_paths right
  obtain ⟨window, trace, label, exit⟩ := path.window true []
  have run := Window.run_extend trace left tail
  change packedRun canonicalDecoder word.length (root, pushBit true left, word.foldr pushBit tail) =
    some (window.extend left tail) at run
  rw [← tape] at run
  exact ⟨word.length, window.extend left tail, List.length_pos_iff.mpr path.nonempty,
    bound, run, by simpa only [Window.extend, label] using exit⟩

end PalomarI0469.Decoder
