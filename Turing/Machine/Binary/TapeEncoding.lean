module

public import Turing.Machine.Binary

/-! Natural number encodings of binary tape halves. -/

@[expose] public section
namespace Turing.Machine.Binary.TapeEncoding

/-- Encode a finite list of bits, least significant bit first. -/
def packList : List Bool → Nat
  | [] => 0
  | bit :: tail => 2 * packList tail + bit.toNat

private theorem packList_append_blanks (bits : List Bool) (n : Nat) :
    packList (bits ++ List.replicate n false) = packList bits := by
  induction bits with
  | nil =>
    simp only [List.nil_append]
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, packList, ih]
  | cons bit tail ih => simp [packList, ih]

/-- The closest cell is the least significant bit. Trailing blanks contribute zero. -/
def packHalf (half : ListBlank Bool) : Nat :=
  half.liftOn packList (by
    rintro bits _ ⟨n, rfl⟩
    exact (packList_append_blanks bits n).symm)

@[simp] theorem packHalf_cons (bit : Bool) (half : ListBlank Bool) :
    packHalf (half.cons bit) = 2 * packHalf half + bit.toNat := by
  induction half using ListBlank.induction_on
  rfl

@[simp] theorem packHalf_head (half : ListBlank Bool) :
    packHalf half % 2 = half.head.toNat := by
  conv_lhs => rw [← ListBlank.cons_head_tail half, packHalf_cons]
  cases half.head <;> simp

@[simp] theorem packHalf_tail (half : ListBlank Bool) :
    packHalf half / 2 = packHalf half.tail := by
  conv_lhs => rw [← ListBlank.cons_head_tail half, packHalf_cons]
  cases half.head
  · simp
  · simp; omega

@[simp] theorem packHalf_mk (bits : List Bool) :
    packHalf (ListBlank.mk bits) = packList bits := rfl

end Turing.Machine.Binary.TapeEncoding
