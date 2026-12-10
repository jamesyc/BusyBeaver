module
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.Syntax.Language
@[expose] public section

namespace Turing.FirstOrder

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- An ordered list gives its symbols their existing zero-based numeric codes. -/
def listCoding {X : Type} [DecidableEq X] (symbols : List X) (covers : ∀ x, x ∈ symbols) :
    Encodable X where
  encode x := symbols.idxOf x
  decode n := symbols[n]?
  encodek x := List.getElem?_idxOf (covers x)

theorem listCoding_range {X : Type} [DecidableEq X] (symbols : List X) (distinct : symbols.Nodup)
    (covers : ∀ x, x ∈ symbols) (n : Nat) :
    (∃ x, (listCoding symbols covers).encode x = n) ↔ n < symbols.length := by
  constructor
  · rintro ⟨x,rfl⟩
    exact List.idxOf_lt_length_of_mem (covers x)
  · intro hn
    exact ⟨symbols[n], distinct.idxOf_getElem n hn⟩

/-- An arity-indexed table whose recognizer accepts exactly the valid indices. -/
structure FiniteSymbolTable (Symbol : Nat → Type) where
  symbols : (arity : Nat) → List (Symbol arity)
  complete : ∀ {arity} (symbol : Symbol arity), symbol ∈ symbols arity
  distinct : ∀ arity, (symbols arity).Nodup
  recognizer : 𝚺ᴬ₀.Semisentence 2
  recognizes : ∀ arity code : Nat, code < (symbols arity).length ↔
    ℕ ⊧/![arity,code] recognizer.val

def FiniteSymbolTable.encoding {Symbol : Nat → Type} [∀ k, DecidableEq (Symbol k)]
    (table : FiniteSymbolTable Symbol) (arity : Nat) : Encodable (Symbol arity) :=
  listCoding (table.symbols arity) table.complete

theorem FiniteSymbolTable.recognizes_code {Symbol : Nat → Type} [∀ k, DecidableEq (Symbol k)]
    (table : FiniteSymbolTable Symbol) {arity code : Nat} :
    code ∈ Set.range (table.encoding arity).encode ↔ ℕ ⊧/![arity,code] table.recognizer.val :=
  (listCoding_range _ (table.distinct arity) table.complete code).trans (table.recognizes arity code)

/-- Enumerate all symbols when the caller supplies a bound on their arities. -/
def FiniteSymbolTable.fintype {Symbol : Nat → Type} [DecidableEq (Σ k, Symbol k)]
    (table : FiniteSymbolTable Symbol) (bound : Nat)
    (bounded : ∀ {k} (_ : Symbol k), k < bound) : Fintype (Σ k, Symbol k) :=
  Fintype.ofList ((List.range bound).flatMap fun k => (table.symbols k).map (Sigma.mk k)) (by
    rintro ⟨k,symbol⟩
    exact List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (bounded symbol),
      List.mem_map.mpr ⟨symbol,table.complete symbol,rfl⟩⟩)

/-- Assemble the arithmetic symbol recognizers for a language whose encoding comes from its tables. -/
def FiniteSymbolTable.languageRecognition {L : Language} [L.DecidableEq]
    (functions : FiniteSymbolTable L.Func) (relations : FiniteSymbolTable L.Rel) :
    letI : L.Encodable := ⟨functions.encoding, relations.encoding⟩
    L.LORDefinable := by
  letI : L.Encodable := ⟨functions.encoding, relations.encoding⟩
  exact ⟨functions.recognizer, relations.recognizer, functions.recognizes_code, relations.recognizes_code⟩

end Turing.FirstOrder
