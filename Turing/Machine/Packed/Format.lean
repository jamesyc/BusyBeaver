module
public import Std

/-! Fixed-width binary transition rows. The two least significant bits give
direction (right = 1) and write symbol, followed by the next state. -/

@[expose] public section

namespace Turing.Machine.Packed

structure Row where
  next : Nat
  write : Bool
  right : Bool
  deriving DecidableEq, Repr

structure RowFormat where
  targetBits : Nat
  deriving DecidableEq, Repr

/-- A packed transition numeral indexed by the format of its rows. -/
structure Table (format : RowFormat) where
  bits : Nat
  deriving DecidableEq, Repr

namespace RowFormat

/-- The literal replay format has nine state bits and two action bits. -/
abbrev standard : RowFormat := ⟨9⟩
abbrev width (f : RowFormat) := f.targetBits + 2
abbrev capacity (f : RowFormat) := 2 ^ f.targetBits
abbrev radix (f : RowFormat) := 2 ^ f.width

end RowFormat

/-- Read one digit by its linear index in the packed table. -/
def Table.lookup {format : RowFormat} (table : Table format) (index : Nat) : Nat :=
  (table.bits >>> (format.width * index)) % format.radix

namespace RowFormat

def decode (code : Nat) : Row :=
  ⟨code / 4, decide (code / 2 % 2 = 1), decide (code % 2 = 1)⟩

def encode (row : Row) : Nat := 4 * row.next + 2 * row.write.toNat + row.right.toNat

@[simp] theorem decode_encode (r : Row) : decode (encode r) = r := by
  rcases r with ⟨n, w, d⟩
  cases w <;> cases d <;> simp [encode, decode, Nat.mul_comm 4 n] <;> omega

theorem encode_lt (f : RowFormat) (r : Row) (h : r.next < f.capacity) :
    encode r < f.radix := by
  have radix : f.radix = f.capacity * 4 := Nat.pow_add ..
  rcases r with ⟨n,w,d⟩
  cases w <;> cases d <;> simp only [encode, Bool.toNat_false, Bool.toNat_true] <;> simp only at h <;> omega

/-- Pack verified row digits, least significant first. -/
def pack (f : RowFormat) : List (Fin f.radix) → Table f
  | [] => ⟨0⟩
  | d :: ds => ⟨d.val + f.radix * (f.pack ds).bits⟩

theorem lookup_pack (f : RowFormat) (digits : List (Fin f.radix)) (i : Nat)
    (h : i < digits.length) : (f.pack digits).lookup i = (digits[i]).val := by
  induction digits generalizing i with
  | nil => contradiction
  | cons d ds ih =>
    have pos : 0 < f.radix := Nat.pow_pos (by decide)
    cases i with
    | zero => simp [Table.lookup, pack, Nat.mod_eq_of_lt d.isLt]
    | succ i =>
      simp only [List.getElem_cons_succ]
      rw [← ih i (by simpa using h)]
      simp only [Table.lookup, pack, Nat.shiftRight_eq_div_pow]
      rw [Nat.mul_succ, Nat.pow_add]
      rw [Nat.mul_comm (2 ^ (f.width * i)) (2 ^ f.width), ← Nat.div_div_eq_div_mul]
      rw [Nat.add_mul_div_left _ _ pos, Nat.div_eq_of_lt d.isLt, Nat.zero_add]

/-- Pack a list of rows, reporting the first unrepresentable target. -/
def packRows (f : RowFormat) (rows : List Row) : Except Nat (Table f) :=
  match h : rows.find? (fun r => decide (f.capacity ≤ r.next)) with
  | some r => .error r.next
  | none =>
    have fits (r : Row) (hr : r ∈ rows) : r.next < f.capacity := by
      have := List.find?_eq_none.mp h r hr
      simpa using this
    .ok (f.pack (rows.pmap (fun r hr => ⟨encode r, f.encode_lt r hr⟩) fits))

theorem decode_lookup_packRows (f : RowFormat) (rows : List Row) {table : Table f}
    (ok : f.packRows rows = .ok table) (i : Nat) (hi : i < rows.length) :
    decode (table.lookup i) = rows[i] := by
  unfold packRows at ok
  split at ok
  · contradiction
  · cases ok
    rw [lookup_pack, List.getElem_pmap, decode_encode]
    simpa only [List.length_pmap] using hi

end RowFormat

end Turing.Machine.Packed
