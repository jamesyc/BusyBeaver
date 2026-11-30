module
public import I0469.Replay

@[expose] public section
namespace PalomarI0469
open BinaryTape

/-- A replay can stop at a port, and it can only take steps before a port. -/
inductive BeforePort (M : TMN) (port : Nat → Bool) : Packed → Packed → Prop
  | refl (c : Packed) : BeforePort M port c c
  | step {a b c : Packed} (inside : port a.1 = false) (edge : packedStep M a = some b)
      (rest : BeforePort M port b c) : BeforePort M port a c

namespace BeforePort

theorem trans {M : TMN} {port : Nat → Bool} {a b c : Packed}
    (first : BeforePort M port a b) (second : BeforePort M port b c) :
    BeforePort M port a c := by
  induction first with
  | refl => exact second
  | step inside edge _ ih => exact .step inside edge (ih second)

theorem run {M : TMN} {port : Nat → Bool} {a b : Packed} (path : BeforePort M port a b) :
    ∃ n, packedRun M n a = some b := by
  induction path with
  | refl => exact ⟨0, rfl⟩
  | step _ edge _ ih =>
    obtain ⟨n, tail⟩ := ih
    exact ⟨n + 1, by simp only [packedRun, edge, Option.bind_some, tail]⟩

/-- Determinism identifies the endpoint of any two first-port replays. -/
theorem finish_eq {M : TMN} {port : Nat → Bool} {a b c : Packed}
    (first : BeforePort M port a b) (second : BeforePort M port a c)
    (stopped₁ : port b.1 = true) (stopped₂ : port c.1 = true) : b = c := by
  induction first generalizing c with
  | refl =>
    cases second with
    | refl => rfl
    | step inside _ _ => rw [inside] at stopped₁; contradiction
  | step inside edge tail ih =>
    cases second with
    | refl => rw [inside] at stopped₂; contradiction
    | step _ other rest =>
      have eq := Option.some.inj (other.symm.trans edge)
      cases eq
      apply ih rest <;> assumption

end BeforePort
end PalomarI0469
