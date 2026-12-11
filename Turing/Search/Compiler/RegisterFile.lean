module
public import Turing.Search.Compiler.Forward
@[expose] public section

namespace Turing.Compiler

variable {count : Nat}

open Turing.Machine.Packed

/-- Read registers from right to left. Missing registers on the left read as zero. -/
def storeOf {V : Type} [OfNat V 0] (allRegisters : List V) : Store V (Fin count) :=
  fun r => if r.val < allRegisters.length then allRegisters[allRegisters.length - (r.val + 1)]?.getD 0 else 0

theorem storeOf_of_length {V : Type} [OfNat V 0] (rs : List V) (len : count ≤ rs.length) (r : Fin count) :
    storeOf rs r = rs[rs.length - (r.val + 1)]?.getD 0 :=
  ite_eq_left (Nat.lt_of_lt_of_le r.isLt len)

theorem storeOf_set {V : Type} [OfNat V 0] (rs : List V) (hLen : count ≤ rs.length) (p : Fin count) (value : V) :
    storeOf (rs.set (rs.length - (p.val + 1)) value) = (storeOf rs).set p value := by
  funext r
  rw [storeOf_of_length _ (by simpa using hLen)]
  simp only [List.length_set, Store.set, storeOf_of_length _ hLen]
  by_cases eq : r = p
  · subst r
    have idx : rs.length - (p.val + 1) < rs.length := by have h := p.isLt; omega
    simp only [List.getElem?_set_self idx, Option.getD_some, ↓reduceIte]
  · have different : rs.length - (r.val + 1) ≠ rs.length - (p.val + 1) := by
      intro same
      apply eq
      apply Fin.ext
      have hr := r.isLt
      have hp := p.isLt
      omega
    simp only [eq, ↓reduceIte, List.getElem?_set_ne different.symm]

end Turing.Compiler
