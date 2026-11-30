module
public import I0469.DecoderLookup

@[expose] public section
namespace PalomarI0469.DecoderRuns
open Decoder

set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

/-- Consecutive active edges on eight equal bits of the cached decoder.
Zero marks a run containing an exit or a missing row. -/
def runPages : List Nat :=
  [0x1780000000000000001100000002b0000000000000000000000000000000000,
   0x0,
   0x0,
   0x0,
   0x0,
   0x0,
   0x0,
   0x0,
   0x0,
   0x7b000000000001e60000001de0000001d60073000000000001bc0000000000000001a600,
   0x8080000000000000007f00000007e80000000000000000000000007c800000000001ee00,
   0xf6005f8020c00000000000000020a007d8000000000000000000000000,
   0x898000000000008600878000000868000000818000000000000000000021200,
   0x24200900023c00000022c000000238000000000002c0023000000022e00000021800,
   0x998026200980000000818025a003d8000000940000000938024c00000023c0092000d800,
   0xd800a200284000000282008b0027c002c00278009d0027200860026c00000000000,
   0xa80029e00000029c00f10000000000029a003d8000000a58029400360029000818028e00,
   0xab000000000001c200aa800000000002a800a9802a40000000000000002a200000000000,
   0x3c20000002bc00ae8000000000000000ae002b40000001d400ac802b00000002ae00,
   0x3d200b4002ce00b30000000b200000006b8000000b1002c20000002c00000002be00,
   0xbb002d400ba0023200b9002e000b7800000000002200000002da00b58000000b48000000,
   0x304009e8030200000000000bf8026a00bf0000000be0025800bd003bc00bc0024600,
   0x31200000017600000000000000030c00a60015800000000000c20000000a28014200,
   0x32400740000000c800000006f8000000c680000006a8000000c58000000650000000,
   0xd280000005f8034400f480340006b8033a00f28000000cd0033000cb8000000ca801e000,
   0xd68000000000035800000000000d580000003d80354003600352002c0020600d40008600,
   0xe00037c00de0037400dc0036c00da0036400d8000d800000035e002c0000000d70000000,
   0xe68021000e6001fe00e5801f000e50039200e40038e00e30038a00e20038600e10038200,
   0x5f8015c0051003aa00ea003a600e90008600e88017e00e80015c00e78018e00e70015a00,
   0x3d800d8002c0008600,
   0x8b0023c00000000000]

def followed : Nat → Nat → Bool → Option Nat
  | 0, q, _ => some q
  | k + 1, q, bit => do
    let (target, false) ← DecoderLookup.next q bit | none
    followed k target bit

def eight (q : Nat) (bit : Bool) : Option Nat :=
  if q < canonicalLimit then
    let field := ((runPages[q / 16]?.getD 0) >>> (9 * (2 * (q % 16) + bit.toNat))) &&& 511
    match field with | 0 => none | p + 1 => some p
  else none

private theorem eight_low : ∀ q : Fin 245, ∀ b : Bool, eight q.val b = followed 8 q.val b := by decide +kernel

private theorem eight_high : ∀ q : Fin 245, ∀ b : Bool,
    eight (q.val + 245) b = followed 8 (q.val + 245) b := by decide +kernel

theorem eight_eq (q : Nat) (b : Bool) : eight q b = followed 8 q b := by
  by_cases low : q < 245
  · exact eight_low ⟨q, low⟩ b
  by_cases bound : q < canonicalLimit
  · have inside : q - 245 < 245 := by simp only [canonicalLimit] at bound; omega
    have same : q - 245 + 245 = q := by omega
    simpa only [same] using eight_high ⟨q - 245, inside⟩ b
  · simp [eight, followed, DecoderLookup.next, bound]

theorem decode_followed {bits q p : Nat} {bit : Bool} (run : followed bits q bit = some p)
    (fuel tail : Nat) :
    DecoderLookup.decode (bits + fuel) q ((List.replicate bits bit).foldr pushBit tail) =
      (DecoderLookup.decode fuel p tail).map (fun (word, port, rest) => (List.replicate bits bit ++ word, port, rest)) := by
  induction bits generalizing q with
  | zero =>
    have same : q = p := Option.some.inj run
    subst q
    cases decoded : DecoderLookup.decode fuel p tail with
    | none => simp [decoded]
    | some answer => rcases answer with ⟨word, port, rest⟩; simp [decoded]
  | succ bits ih =>
    cases edge : DecoderLookup.next q bit with
    | none => simp [followed, edge] at run
    | some edgeVal =>
      obtain ⟨mid, stopped⟩ := edgeVal
      cases stopped with
      | true => simp [followed, edge] at run
      | false =>
        have rest : followed bits mid bit = some p := by simpa [followed, edge] using run
        simp only [Nat.succ_add, List.replicate_succ, List.foldr_cons, DecoderLookup.decode,
          pushBit_head, pushBit_tail, edge]
        change (DecoderLookup.decode (bits + fuel) mid ((List.replicate bits bit).foldr pushBit tail)).bind
          (fun (word, port, rest) => some (bit :: word, port, rest)) = _
        rw [ih rest]
        cases got : DecoderLookup.decode fuel p tail with
        | none => rfl
        | some answer => rcases answer with ⟨word, port, tail'⟩; rfl

def sameBits : Nat → Bool → List Bool → Option (List Bool)
  | 0, _, xs => some xs
  | n + 1, b, head :: tail => if head = b then sameBits n b tail else none
  | _ + 1, _, [] => none

theorem sameBits_sound {n : Nat} {b : Bool} {xs tail : List Bool} (found : sameBits n b xs = some tail) :
    xs = List.replicate n b ++ tail := by
  induction n generalizing xs with
  | zero => exact Option.some.inj found
  | succ n ih =>
    cases xs with
    | nil => contradiction
    | cons head rest =>
      by_cases equal : head = b
      · subst head
        have result : sameBits n b rest = some tail := by simpa [sameBits] using found
        simp only [List.replicate_succ, List.cons_append, ih result]
      · simp [sameBits, equal] at found

def span8 (q : Nat) : List Bool → Option (Bool × Nat × List Bool)
  | [] => none
  | head :: rest => do
    let tail ← sameBits 7 head rest
    let next ← eight q head
    return (head, next, tail)

theorem span_sound {q p : Nat} {bit : Bool} {xs tail : List Bool} (found : span8 q xs = some (bit, p, tail)) :
    xs = List.replicate 8 bit ++ tail ∧ followed 8 q bit = some p := by
  cases xs with
  | nil => contradiction
  | cons head rest =>
    simp only [span8] at found
    obtain ⟨last, same, go⟩ := Option.bind_eq_some_iff.mp found
    obtain ⟨next, path, out⟩ := Option.bind_eq_some_iff.mp go
    have result : (head, next, last) = (bit, p, tail) := Option.some.inj out
    cases result
    exact ⟨by simp only [List.replicate_succ, List.cons_append, sameBits_sound same],
      (eight_eq _ _).symm.trans path⟩

def decodeLoop : Nat → Nat → Nat → List Bool → Option (List Bool × Nat × Nat)
  | 0, _, _, _ | _, 0, _, _ => none
  | steps + 1, fuel + 1, q, address =>
    match if 8 ≤ fuel + 1 then span8 q address else none with
    | some (bit, middle, tail) =>
      (decodeLoop steps (fuel + 1 - 8) middle tail).map
        fun (word, port, rest) => (List.replicate 8 bit ++ word, port, rest)
    | none => do
      let bit := address.headD false
      let (target, finish) ← DecoderLookup.next q bit
      if finish then return ([bit], target, tapeCode address.tail)
      else
        let (word, port, rest) ← decodeLoop steps fuel target address.tail
        return (bit :: word, port, rest)

/-- Decode directly from the stored address bits, skipping eight identical
bits when all the intervening edges are nonterminal. -/
def decode (fuel q : Nat) (address : List Bool) : Option (List Bool × Nat × Nat) :=
  decodeLoop fuel fuel q address

private theorem tape_head (xs : List Bool) : (tapeCode xs).testBit 0 = xs.headD false := by
  cases xs with
  | nil => rfl
  | cons bit rest => exact pushBit_head bit (tapeCode rest)

private theorem tape_tail (xs : List Bool) : tapeCode xs / 2 = tapeCode xs.tail := by
  cases xs with
  | nil => rfl
  | cons bit rest => exact pushBit_tail bit (tapeCode rest)

private theorem decodeLoop_eq (steps fuel q : Nat) (address : List Bool) (budget : fuel ≤ steps) :
    decodeLoop steps fuel q address = DecoderLookup.decode fuel q (tapeCode address) := by
  induction steps generalizing fuel q address with
  | zero =>
    have : fuel = 0 := Nat.eq_zero_of_le_zero budget
    subst fuel
    rfl
  | succ steps ih =>
    cases fuel with
    | zero => rfl
    | succ fuel =>
      cases found : (if 8 ≤ fuel + 1 then span8 q address else none) with
      | none =>
        rw [decodeLoop, found, DecoderLookup.decode, tape_head, tape_tail]
        have recurse (target : Nat) := ih fuel target address.tail (Nat.le_of_succ_le_succ budget)
        simp only [recurse] <;> rfl
      | some chosen =>
        obtain ⟨bit, middle, tail⟩ := chosen
        have enough : 8 ≤ fuel + 1 := by
          by_cases long : 8 ≤ fuel + 1
          · exact long
          · simp [long] at found
        have hit : span8 q address = some (bit, middle, tail) := by simpa [enough] using found
        obtain ⟨address_eq, run⟩ := span_sound hit
        have shorter : fuel + 1 - 8 ≤ steps := by omega
        rw [decodeLoop, found]
        change (decodeLoop steps (fuel + 1 - 8) middle tail).map
          (fun (word, port, rest) => (List.replicate 8 bit ++ word, port, rest)) = _
        rw [ih _ _ _ shorter]
        have splitFuel : 8 + (fuel + 1 - 8) = fuel + 1 := by omega
        have packed : tapeCode address = (List.replicate 8 bit).foldr pushBit (tapeCode tail) := by
          simp [address_eq, tapeCode, List.foldr_append]
        have proof := decode_followed run (fuel + 1 - 8) (tapeCode tail)
        rw [splitFuel, ← packed] at proof
        exact proof.symm

theorem decode_eq (fuel q : Nat) (address : List Bool) :
    decode fuel q address = DecoderLookup.decode fuel q (tapeCode address) :=
  decodeLoop_eq fuel fuel q address (Nat.le_refl fuel)

end PalomarI0469.DecoderRuns
