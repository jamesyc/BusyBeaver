module

public import Turing.Machine.Binary
public import Turing.Encoding.Bits

/-! Natural number encodings of binary tape halves. -/

@[expose] public section
namespace Turing.Machine.Binary.TapeEncoding

open Turing.Encoding.Bits

/-- The closest cell is the least significant bit. Trailing blanks contribute zero. -/
def packHalf (half : ListBlank Bool) : Nat :=
  half.liftOn Turing.Encoding.Bits.bits (by
    rintro bits _ ⟨n, rfl⟩
    exact (bits_append_zeros bits n).symm)

@[simp] theorem packHalf_cons (bit : Bool) (half : ListBlank Bool) :
    packHalf (half.cons bit) = 2 * packHalf half + bit.toNat := by
  cases bit <;> induction half using ListBlank.induction_on <;> rfl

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
    packHalf (ListBlank.mk bits) = Turing.Encoding.Bits.bits bits := rfl

end Turing.Machine.Binary.TapeEncoding
