module
public import I0469.TableFacts
public import I0469.TapeEncoding
public import I0451.Sentence

@[expose] public section
namespace PalomarI0469

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.SetTheory
open scoped FFL.FirstOrder.Arithmetic
open ZF207.OmegaInterpretation

namespace ArithmeticHalting

def rowCode (i : Nat) : Nat :=
  match machine (i / 2) (i % 2 == 1) with
  | none => 0
  | some (write, right, next) => 4 * next + 2 * right.toNat + write.toNat + 1

private theorem rowCode_lt (i : Nat) : rowCode i < 2048 := by
  have target := table_target (i / 2) (i % 2 == 1)
  cases row : machine (i / 2) (i % 2 == 1) with
  | none => simp [rowCode, row]
  | some entry =>
    obtain ⟨w, d, q⟩ := entry
    have bound : q ≤ 469 := by simpa [row] using target
    cases w <;> cases d <;> simp [rowCode, row] <;> omega

def encodeRows (i : Nat) : Nat → Nat
  | 0 => 0
  | count + 1 => rowCode i + 2048 * encodeRows (i + 1) count

/-- The same transition table in the generic arithmetic machine's format.
Rows are derived from the exact literal rather than stored a second time. -/
def table : I0451.Table := encodeRows 0 (2 * workingStates)

private theorem digit_encodeRows (count i offset : Nat) :
    I0451.digit (encodeRows i count) offset = if offset < count then rowCode (i + offset) else 0 := by
  induction count generalizing i offset with
  | zero => simp [I0451.digit, encodeRows]
  | succ count ih =>
    cases offset with
    | zero => simp [I0451.digit, encodeRows, Nat.mod_eq_of_lt (rowCode_lt i)]
    | succ k =>
      have power : (2048 : Nat) ^ (k + 1) = 2048 * 2048 ^ k := by simp [Nat.pow_succ, Nat.mul_comm]
      change (rowCode i + 2048 * encodeRows (i + 1) count) / 2048 ^ (k + 1) % 2048 = _
      rw [power, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt (rowCode_lt i), Nat.zero_add]
      change I0451.digit (encodeRows (i + 1) count) k = _
      rw [ih]
      simp only [Nat.succ_lt_succ_iff, Nat.add_right_comm i 1 k, Nat.add_assoc]

theorem row_exact (q : Nat) (b : Bool) :
    I0451.row table q b = match machine q b with
      | none => 0
      | some (write, right, next) => 4 * next + 2 * right.toNat + write.toNat + 1 := by
  have state : (2 * q + b.toNat) / 2 = q := by cases b <;> simp <;> omega
  have bit : ((2 * q + b.toNat) % 2 == 1) = b := by cases b <;> simp
  have bound : 2 * q + b.toNat < 2 * workingStates ↔ q < workingStates := by
    cases b <;> simp <;> omega
  rw [I0451.row, table, digit_encodeRows, Nat.zero_add]
  by_cases valid : q < workingStates
  · rw [if_pos (bound.mpr valid), rowCode, state, bit]
  · exact (if_neg (fun h => valid (bound.mp h))).trans (by simp [machine, valid])

def config (p : Packed) : I0451.Config := ⟨p.1, p.2.1, p.2.2⟩

private theorem bit_eq (n : Nat) : I0451.bit n = n.testBit 0 := by
  by_cases h : n % 2 = 1 <;> simp [I0451.bit, Nat.testBit_zero, h]

private theorem push_eq (b : Bool) (n : Nat) : I0451.push b n = pushBit b n :=
  Nat.add_comm _ _

theorem step_exact (p : Packed) : I0451.step table (config p) = (packedStep machine p).map config := by
  obtain ⟨q, left, right⟩ := p
  simp only [I0451.step, config, bit_eq, row_exact, packedStep]
  cases row : machine q (right.testBit 0) with
  | none => rfl
  | some move =>
    obtain ⟨w, d, next⟩ := move
    have state : (4 * next + 2 * d.toNat + w.toNat) / 4 = next := by
      cases d <;> cases w <;> simp <;> omega
    have direction : I0451.bit ((4 * next + 2 * d.toNat + w.toNat) / 2) = d := by
      cases d <;> cases w <;> simp [I0451.bit] <;> omega
    have write : I0451.bit (4 * next + 2 * d.toNat + w.toNat) = w := by
      cases d <;> cases w <;> simp [I0451.bit] <;> omega
    cases d <;> simp only [I0451.move, state, direction, write, bit_eq, push_eq,
      Bool.false_eq_true, eq_self, ite_false, ite_true, Option.map_some, config]

private theorem step_from_tape (c : BinaryTape.Conf) :
    I0451.step table (config (pack c)) = (BinaryTape.step machine c).map (config ∘ pack) := by
  rw [step_exact, ← pack_step, Option.map_map]

theorem run_exact (n : Nat) (c : BinaryTape.Conf) :
    I0451.run table n (config (pack c)) = (BinaryTape.run machine n c).map (config ∘ pack) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [I0451.run, step_from_tape, BinaryTape.run]
    cases BinaryTape.step machine c <;> simp [ih]

theorem halts_exact : I0451.Halts table (I0451.blank 0) ↔ BinaryTape.Halts machine blank := by
  change I0451.Halts table (config (pack blank)) ↔ BinaryTape.Halts machine blank
  constructor
  · rintro ⟨n, p, atP, stopped⟩
    rw [run_exact] at atP
    obtain ⟨c, reach, rfl⟩ := Option.map_eq_some_iff.mp atP
    rw [Function.comp_apply, step_from_tape] at stopped
    exact ⟨c, ⟨n, reach⟩, by simpa using stopped⟩
  · rintro ⟨c, ⟨n, reach⟩, stopped⟩
    exact ⟨n, config (pack c), by rw [run_exact, reach]; rfl, by rw [step_from_tape, stopped]; rfl⟩

end ArithmeticHalting

abbrev arithmeticHalting := I0451.Arithmetization.haltsDef ArithmeticHalting.table

def setHalting : SetTheorySentence := arithmeticTranslation.translate arithmeticHalting.val

theorem arithmetic_halts_exact : ℕ↓[ℒₒᵣ] ⊧ arithmeticHalting.val ↔ BinaryTape.Halts machine blank :=
  (I0451.Arithmetization.haltsDef_nat _).trans ArithmeticHalting.halts_exact

theorem halting_unprovable {T : SetTheory} (sound : I0451.ArithmeticSigmaOneSound T)
    (never : ¬ BinaryTape.Halts machine blank) : T ⊬ setHalting := by
  intro proof
  exact never (arithmetic_halts_exact.mp (sound arithmeticHalting proof))

end PalomarI0469
