module
public import I0469.Literal

/-! Packed replay adapted from ZF192's kernel-checked startup. -/
@[expose] public section
namespace PalomarI0469
open BinaryTape

abbrev Packed := Nat × Nat × Nat

def pushBit (b : Bool) (n : Nat) : Nat := 2 * n + b.toNat

def packedStep (M : TMN) : Packed → Option Packed
  | (q, l, r) =>
    match M q (r.testBit 0) with
    | none => none
    | some (w, true, next) => some (next, pushBit w l, r / 2)
    | some (w, false, next) => some (next, l / 2, pushBit (l.testBit 0) (pushBit w (r / 2)))

def packedRun (M : TMN) : Nat → Packed → Option Packed
  | 0, c => some c
  | n + 1, c => (packedStep M c).bind (packedRun M n)

theorem packedRun_add (M : TMN) (a b : Nat) (c : Packed) :
    packedRun M (a + b) c = (packedRun M a c).bind (packedRun M b) := by
  induction a generalizing c with
  | zero => simp [packedRun]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [packedRun]
    cases packedStep M c with
    | none => rfl
    | some d => exact ih d

theorem join {M : TMN} {a b : Nat} {c d e : Packed}
    (first : packedRun M a c = some d) (second : packedRun M b d = some e) :
    packedRun M (a + b) c = some e := by
  rw [packedRun_add, first]
  exact second

end PalomarI0469
