module
public import Std

/-! One least-significant-bit-first encoding shared by tape adapters. -/
@[expose] public section
namespace Turing.Encoding.Bits

abbrev zeros (n : Nat) : List Bool := List.replicate n false
abbrev ones (n : Nat) : List Bool := List.replicate n true

theorem repeat_slide (b : Bool) (n : Nat) (l : List Bool) :
    List.replicate n b ++ b :: l = b :: (List.replicate n b ++ l) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

@[simp] theorem reverse_ones (n : Nat) : (ones n).reverse = ones n := List.reverse_replicate
@[simp] theorem reverse_zeros (n : Nat) : (zeros n).reverse = zeros n := List.reverse_replicate

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Pack a zipper side, with the cell nearest the head first. -/
def bits : List Bool → Nat
  | [] => 0
  | b :: rest => 2 * bits rest + bit b

@[simp] theorem bits_mod (b : Bool) (rest : List Bool) : bits (b :: rest) % 2 = bit b := by
  cases b <;> simp only [bits, bit, Bool.false_eq_true, ↓reduceIte] <;> omega

@[simp] theorem bits_div (b : Bool) (rest : List Bool) : bits (b :: rest) / 2 = bits rest := by
  cases b <;> simp only [bits, bit, Bool.false_eq_true, ↓reduceIte] <;> omega

@[simp] theorem bits_append_zeros (t : List Bool) (n : Nat) : bits (t ++ List.replicate n false) = bits t := by
  induction t with
  | nil =>
    simp only [List.nil_append, bits]
    induction n with
    | zero => rfl
    | succ n ih => simp only [List.replicate_succ, bits, bit, Bool.false_eq_true,
        ↓reduceIte, ih, Nat.mul_zero, Nat.add_zero]
  | cons b t ih => simp only [List.cons_append, bits, ih]


end Turing.Encoding.Bits
