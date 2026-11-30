module
public import I0469.DecoderLookupData
public import I0469.ProgramInterpreter

@[expose] public section
namespace PalomarI0469.DecoderLookup
open Decoder

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

def next (q : Nat) (b : Bool) : Option (Nat × Bool) :=
  if q < canonicalLimit then
    let field := ((pages[q / 16]?.getD 0) >>> (10 * (2 * (q % 16) + b.toNat))) &&& 1023
    match field with
    | 0 => none
    | n + 1 => some (n / 2, n.testBit 0)
  else none

def project (row : Bool × Bool × Nat) : Nat × Bool := (row.2.2, decide (canonicalRank row.2.2 = 0))

private theorem first_half : ∀ q : Fin 245, ∀ b : Bool,
    next q.val b = (canonicalDecoder q.val b).map project := by decide +kernel

private theorem second_half : ∀ q : Fin 245, ∀ b : Bool,
    next (q.val + 245) b = (canonicalDecoder (q.val + 245) b).map project := by decide +kernel

theorem next_eq (q : Nat) (b : Bool) : next q b = (canonicalDecoder q b).map project := by
  by_cases low : q < 245
  · exact first_half ⟨q, low⟩ b
  by_cases bound : q < canonicalLimit
  · have inside : q - 245 < 245 := by simp only [canonicalLimit] at bound; omega
    have same : q - 245 + 245 = q := by omega
    simpa only [same] using second_half ⟨q - 245, inside⟩ b
  · simp [next, canonicalDecoder, canonicalRank, bound]

/-- This lookup interpreter implements the same canonical decoder.
The cached rows avoid shifting the full transition table at each bit. -/
def decode : Nat → Nat → Nat → Option (List Bool × Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, q, address => do
    let bit := address.testBit 0
    let (port, finished) ← next q bit
    if finished then return ([bit], port, address / 2)
    else
      let (word, final, rest) ← decode fuel port (address / 2)
      return (bit :: word, final, rest)

theorem decode_eq (fuel q address : Nat) : decode fuel q address = Runtime.decodeInstruction fuel q address := by
  induction fuel generalizing q address with
  | zero => rfl
  | succ fuel ih =>
    simp only [decode, Runtime.decodeInstruction, next_eq]
    cases row : canonicalDecoder q (address.testBit 0) with
    | none => simp
    | some t =>
      obtain ⟨w, d, p⟩ := t
      by_cases stop : canonicalRank p = 0 <;> simp [project, stop, ih]

/-- A successful decoder result partitions the input into its word and
the unconsumed tape. This removes a second numeric comparison on every
concrete checkpoint. -/
theorem reassembles {fuel q address port rest : Nat} {word : List Bool}
    (ok : decode fuel q address = some (word, port, rest)) : word.foldr pushBit rest = address := by
  induction fuel generalizing q address word port rest with
  | zero => contradiction
  | succ fuel ih =>
    rw [decode] at ok
    change ((next q (address.testBit 0)).bind fun r => _) = some (word, port, rest) at ok
    obtain ⟨⟨target, finished⟩, _, result⟩ := Option.bind_eq_some_iff.mp ok
    cases finished with
    | true =>
      have equal : ([address.testBit 0], target, address / 2) = (word, port, rest) := Option.some.inj result
      cases equal
      exact pushBit_split address
    | false =>
      change ((decode fuel target (address / 2)).bind fun (tail, exit, last) =>
        some (address.testBit 0 :: tail, exit, last)) = some (word, port, rest) at result
      obtain ⟨⟨tail, exit, last⟩, readTail, complete⟩ := Option.bind_eq_some_iff.mp result
      have equal : (address.testBit 0 :: tail, exit, last) = (word, port, rest) := Option.some.inj complete
      cases equal
      simpa only [List.foldr_cons, ih readTail] using pushBit_split address

end PalomarI0469.DecoderLookup
