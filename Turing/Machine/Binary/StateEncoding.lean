module

public import Init.Data.List.FinRange
public import Mathlib.Data.Fin.Embedding

@[expose] public section
namespace Turing.Machine.Binary

/-- The enumeration fixes the order of rows in generated formulas. The embedding
fixes their numeral labels, which may be sparse and need not follow that order. -/
structure StateEncoding (Q : Type*) where
  states : List Q
  covers : ∀ q, q ∈ states
  code : Q ↪ Nat

/-- Enumerate finite state numbers in increasing order, preserving their values. -/
def StateEncoding.fin (n : Nat) : StateEncoding (Fin n) :=
  ⟨List.finRange n, List.mem_finRange, Fin.valEmbedding⟩

end Turing.Machine.Binary
