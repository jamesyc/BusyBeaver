module
public import Turing.Machine.Tape.Symbolic
@[expose] public section

namespace Turing.Machine.Tape

open Turing.Machine.Packed

theorem symStep_sound {format : RowFormat} {machine : Machine format}
    {straightRows : List (Nat × Bool)} {carryStates : List Nat} {carryTicks : Nat → Nat}
    (straight : ∀ {q dir}, (q, dir) ∈ straightRows → Slides machine q dir id 1)
    (carry : ∀ {q}, q ∈ carryStates → Slides machine q false (fun rear => 2*rear) (carryTicks q))
    {c t : WordConfig} (ok : symStep machine straightRows carryStates c = some t) :
    Realizes machine c t := by
  apply symStep_sound_of (relation := Realizes machine) _ _ _ _ ok
  · intro q dir rear b rest valid v
    refine ⟨1, ?_⟩
    simp only [run, WordConfig.decode, pack, moveBit_sound valid dir rear b rest v]
  · intro q dir rear rest i listed v
    exact ⟨v i * 1, slide_many (straight listed) (v i) (pack v rear) (pack v rest)⟩
  · intro q rear rest i listed v
    exact ⟨v i * carryTicks q, slide_many (carry listed) (v i) (pack v rear) (pack v rest)⟩
  · intro q dir rear i rest tail valid pulled v
    have move := moveBit_sound valid dir rear true (.rep i :: tail) v
    have frontEq : pack v (.rep i :: rest) = 2 * pack v (.rep i :: tail) + 1 := by
      simp only [pack, takeOne_sound pulled v, ones_push]
    refine ⟨1, ?_⟩
    simp only [WordConfig.decode, frontEq, run]
    simp only [Bool.toNat_true] at move
    rw [move]
    rfl

end Turing.Machine.Tape
