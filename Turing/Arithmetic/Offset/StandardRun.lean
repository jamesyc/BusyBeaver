module
public import Turing.Arithmetic.Offset.Clock
public import Turing.Arithmetic.Numerals
public import Turing.Machine.Offset

@[expose] public section
namespace Turing.Arithmetic.Machine.Offset

variable {format : Turing.Machine.Packed.RowFormat}
open Turing.Machine.Offset

/-- Leave a terminal configuration unchanged so the arithmetic clock is total. -/
def totalStep (table : Table format) (c : Config) : Config := (step table c).getD c

def totalRun (table : Table format) : Nat → Config → Config
  | 0, c => c
  | n + 1, c => totalRun table n (totalStep table c)

theorem totalRun_last (table : Table format) (n : Nat) (c : Config) :
    totalRun table (n + 1) c = totalStep table (totalRun table n c) := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => exact ih (totalStep table c)

noncomputable def encodeConfig (c : Config) : Nat := FFL.FirstOrder.Arithmetic.pair c.state (FFL.FirstOrder.Arithmetic.pair c.left c.right)

private theorem bit_as_remainder (n : Nat) : (Turing.Machine.Offset.bit n).toNat = n.mod 2 := by
  unfold Turing.Machine.Offset.bit
  have b : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases b with h | h
  · have standard : n.mod 2 = 0 := h
    rw [h, standard]
    rfl
  · have standard : n.mod 2 = 1 := h
    rw [h, standard]
    rfl

private theorem modelOfNat_nat (n : Nat) [n.AtLeastTwo] :
    @OfNat.ofNat Nat n (@instOfNatAtLeastTwo Nat n
      (FFL.FirstOrder.Arithmetic.natCast Nat) _) = n :=
  FFL.FirstOrder.Arithmetic.natCast_nat n

@[simp] theorem modelDiv_nat (a b : Nat) : modelDiv a b = Nat.div a b :=
  Turing.Arithmetic.Machine.divIn_nat a b

@[simp] theorem modelSub_nat (a b : Nat) : modelSub a b = Nat.sub a b := by
  symm
  apply FFL.FirstOrder.Arithmetic.sub_eq_iff.mpr
  constructor
  · intro bound
    have le : b ≤ a := (FFL.FirstOrder.Arithmetic.le_def.mp bound).elim (fun h => h ▸ Nat.le_refl _) Nat.le_of_lt
    exact (by simpa [Nat.add_comm] using (Nat.sub_add_cancel le).symm)
  · intro lt
    exact Nat.sub_eq_zero_of_le (Nat.le_of_lt lt)

@[simp] theorem modelRem_nat (a b : Nat) : modelRem a b = Nat.mod a b :=
  Turing.Arithmetic.Machine.remIn_nat a b

theorem modelDigit_nat (table : Table format) (q r : Nat) :
    modelDigit table q r = Turing.Machine.Offset.row table q (Turing.Machine.Offset.bit r) := by
  simp only [modelDigit, modelDiv_nat, modelRem_nat, FFL.FirstOrder.Arithmetic.numeral_eq_natCast_app,
    FFL.FirstOrder.Arithmetic.natCast_nat, modelOfNat_nat, FFL.FirstOrder.Arithmetic.exp_nat_eq_two_pow,
    Turing.Machine.Offset.row, Turing.Machine.Offset.digit, bit_as_remainder]
  have power : Nat.pow 2 (format.width * (2 * q + r.mod 2)) = Nat.pow format.radix (2 * q + r.mod 2) :=
    (pow_mul (2 : Nat) format.width (2 * q + r.mod 2))
  change (table.bits.div (Nat.pow 2 (format.width * (2 * q + r.mod 2)))).mod format.radix =
    (table.bits.div (Nat.pow format.radix (2 * q + r.mod 2))).mod format.radix
  rw [power]

theorem modelTick_nat (table : Table format) (c : Config) :
    modelTick table (encodeConfig c) = encodeConfig (totalStep table c) := by
  obtain ⟨q, l, r⟩ := c
  cases digit : Turing.Machine.Offset.row table q (Turing.Machine.Offset.bit r) with
  | zero =>
    simp [modelTick, encodeConfig, modelDigit_nat, digit, totalStep, step]
  | succ code =>
    by_cases dir : (code.div 2).mod 2 = 1
    · have branch : Turing.Machine.Offset.bit (code / 2) = true := by
        unfold Turing.Machine.Offset.bit
        exact beq_iff_eq.mpr dir
      simp [modelTick, encodeConfig, modelDigit_nat, digit, totalStep, step, move,
        branch, push, bit_as_remainder, modelOfNat_nat, Nat.add_comm]
      rw [ite_eq_left dir]
      rfl
    · have branch : Turing.Machine.Offset.bit (code / 2) = false :=
        beq_false_of_ne dir
      simp [modelTick, encodeConfig, modelDigit_nat, digit, totalStep, step, move,
        branch, push, bit_as_remainder, modelOfNat_nat]
      rw [ite_eq_right dir]
      congr 2
      change 4 * r.div 2 + 2 * code.mod 2 + l.mod 2 = l.mod 2 + 2 * (code.mod 2 + 2 * r.div 2)
      omega

theorem atTime_nat (table : Table format) (n : Nat) : atTime table n = encodeConfig (totalRun table n (blank 0)) := by
  induction n with
  | zero => simp [encodeConfig, totalRun, blank, FFL.FirstOrder.Arithmetic.pair]
  | succ n ih => rw [atTime_succ, ih, modelTick_nat, totalRun_last]

private theorem step_none_iff_row (table : Table format) (c : Config) :
    step table c = none ↔ Turing.Machine.Offset.row table c.state (Turing.Machine.Offset.bit c.right) = 0 := by
  cases h : Turing.Machine.Offset.row table c.state (Turing.Machine.Offset.bit c.right) <;> simp [step, h]

theorem halts_iff_totalRun (table : Table format) (start : Config) :
    Turing.PartialRun.Halts (Turing.Machine.Offset.step table) start ↔ ∃ n, step table (totalRun table n start) = none := by
  constructor
  · rintro ⟨n, last, reach, stop⟩
    have same : totalRun table n start = last := by
      induction n generalizing start with
      | zero =>
        simp only [Turing.PartialRun.advance, Option.some.injEq] at reach
        exact reach
      | succ n ih =>
        cases h : step table start with
        | none => simp [Turing.PartialRun.advance, h] at reach
        | some next =>
          simp only [totalRun, totalStep, h, Option.getD_some]
          exact ih next (by simpa [Turing.PartialRun.advance, h] using reach)
    exact ⟨n, by rw [same]; exact stop⟩
  · rintro ⟨n, stop⟩
    induction n generalizing start with
    | zero => exact ⟨0, start, rfl, stop⟩
    | succ n ih =>
      cases h : step table start with
      | none => exact ⟨0, start, rfl, h⟩
      | some next =>
        obtain ⟨m, last, reach, terminal⟩ := ih (start := next)
          (by simpa [totalRun, totalStep, h] using stop)
        exact ⟨m + 1, last, by simp [Turing.PartialRun.advance, h, reach], terminal⟩

/-- The arithmetic sentence says exactly that the supplied tape machine
halts from the blank tape in the standard natural numbers. -/
theorem haltsDef_nat (table : Table format) :
    (haltsDef table).val.Evalb (![] : Fin 0 → Nat) ↔ Turing.PartialRun.Halts (Turing.Machine.Offset.step table) (blank 0) := by
  rw [haltsDef_eval, halts_iff_totalRun]
  simp only [atTime_nat, modelDigit_nat, encodeConfig, FFL.FirstOrder.Arithmetic.pi₁_pair, FFL.FirstOrder.Arithmetic.pi₂_pair, step_none_iff_row]

end Turing.Arithmetic.Machine.Offset
