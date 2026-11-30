module
public import I0469.CanonicalDecoderData
public import I0469.Reference

@[expose] public section
namespace PalomarI0469
open BinaryTape Decoder

/-- The shared boot program before boot.D reads the first parity bit. -/
def loaderPrefix (q : Nat) (b : Bool) : Option (Bool × Bool × Nat) :=
  if q < 5 ∧ ¬ (q = 3 ∧ b = true) then machine q b else none

private theorem shared_row {q : Nat} {bit : Bool} (valid : (loaderPrefix q bit).isSome = true) :
    machine q bit = loaderPrefix q bit ∧
    canonicalMachine q bit = loaderPrefix q bit ∧ unmerged q bit = loaderPrefix q bit := by
  have finite : ∀ (i : Fin 5) (b : Bool), (loaderPrefix i b).isSome = true →
      machine i b = loaderPrefix i b ∧
      canonicalMachine i b = loaderPrefix i b ∧ unmerged i b = loaderPrefix i b := by
    decide +kernel
  by_cases bound : q < 5
  · exact finite ⟨q, bound⟩ bit valid
  · simp [loaderPrefix, bound] at valid

private theorem run_of_rows {source target : TMN}
    (agrees : ∀ q bit, (source q bit).isSome = true → target q bit = source q bit)
    {n : Nat} {a b : Packed} (trace : packedRun source n a = some b) :
    packedRun target n a = some b := by
  induction n generalizing a with
  | zero => exact trace
  | succ n ih =>
    obtain ⟨q, l, r⟩ := a
    cases row : source q (r.testBit 0) with
    | none => simp only [packedRun, packedStep, row, Option.bind_none, reduceCtorEq] at trace
    | some action =>
      have equal := agrees q (r.testBit 0) (by rw [row]; rfl)
      obtain ⟨w, d, t⟩ := action
      cases d <;> simp only [packedRun, packedStep, equal, row, Option.bind_some] at trace ⊢ <;>
        exact ih trace

theorem loader_prefix_literal {n : Nat} {a b : Packed}
    (trace : packedRun loaderPrefix n a = some b) : packedRun machine n a = some b :=
  run_of_rows (fun _ _ h => (shared_row h).1) trace

theorem loader_prefix_canonical {n : Nat} {a b : Packed}
    (trace : packedRun loaderPrefix n a = some b) : packedRun canonicalMachine n a = some b :=
  run_of_rows (fun _ _ h => (shared_row h).2.1) trace

theorem loader_prefix_unmerged {n : Nat} {a b : Packed}
    (trace : packedRun loaderPrefix n a = some b) : packedRun unmerged n a = some b :=
  run_of_rows (fun _ _ h => (shared_row h).2.2) trace

end PalomarI0469
