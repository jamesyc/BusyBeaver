module
public import I0_387.Source.ExtraWord

@[expose] public section

/-! Numeric operands, accumulator and stack, before choosing a particular
pair encoding. The bottom element and the pre-existing stack are arbitrary. -/
namespace I0_387.Source

structure NumericOps (α : Type) where
  lit : Nat → α
  imp : α → α → α
  mem : α → α → α
  all : α → α → α
  eq : α → α → α

variable {α : Type} (K : NumericOps α)

def Named.code : Named → α
  | .truth => K.lit 0
  | .imp a b => K.imp (code a) (code b)
  | .mem x y => K.mem (K.lit x) (K.lit y)
  | .all x a => K.all (K.lit x) (code a)
  | .eq x y => K.eq (K.lit x) (K.lit y)

structure Stack (α : Type) where
  a : Nat
  b : Nat
  c : Nat
  values : List α

def numStep (s : Stack α) (op : Char) : Option (Stack α) := do
  let push n := {s with values := K.lit n :: s.values}
  match op with
  | 'A' => return {s with a := s.a + 1} | 'B' => return {s with b := s.b + 1}
  | 'C' => return {s with c := s.c + 1} | 'X' => return {s with a := 0}
  | 'Y' => return {s with b := 0} | 'Z' => return {s with c := 0}
  | 'a' => return push s.a | 'b' => return push s.b | 'c' => return push s.c
  | c =>
    if c.isDigit then return push (c.toNat - '0'.toNat)
    let r :: l :: rest := s.values | none
    let f ← match c with
      | 'i' => some K.imp | 'm' => some K.mem | 'u' => some K.all | 'e' => some K.eq | _ => none
    return {s with values := f l r :: rest}

def numRun (word : List Char) (tail : List α) : Option (Stack α) := word.foldlM (numStep K) ⟨0,0,0,tail⟩

private def foldedCode : Named → α
  | .truth => K.lit 0
  | .imp a b => K.imp (foldedCode a) (foldedCode b)
  | .mem 0 0 => K.lit 1
  | .mem x y => K.mem (K.lit x) (K.lit y)
  | .all x a => K.all (K.lit x) (foldedCode a)
  | .eq x y => K.eq (K.lit x) (K.lit y)

private theorem folded_eq (one : K.mem (K.lit 0) (K.lit 0) = K.lit 1) (p : Named) :
    foldedCode K p = p.code K := by
  induction p with
  | mem x y => cases x <;> cases y <;> simp [foldedCode, Named.code, one]
  | truth | eq => rfl
  | imp a b ha hb => simp [foldedCode, Named.code, ha, hb]
  | all x a ha => simp [foldedCode, Named.code, ha]

set_option maxRecDepth 10000 in
theorem numRun387 (one : K.mem (K.lit 0) (K.lit 0) = K.lit 1) (tail : List α) :
    numRun K word387 tail = some ⟨0,0,0,revised.rank.code K :: choice.code K :: tail⟩ := by
  rw [← folded_eq K one, ← folded_eq K one choice]
  rfl

/-- The native table uses the reversed Cantor pair of the two operands.
This closed-form constructor leaves the enormous generated numbers symbolic. -/
def taggedNat (tag lhs rhs : Nat) :=
  4 * ((rhs + lhs) * (rhs + lhs + 1) / 2 + lhs) + tag

def nativeOps : NumericOps Nat := ⟨id, taggedNat 0, taggedNat 1, taggedNat 2, taggedNat 3⟩

theorem native_output387 (tail : List Nat) : numRun nativeOps word387 tail =
    some ⟨0,0,0,revised.rank.code nativeOps :: choice.code nativeOps :: tail⟩ :=
  numRun387 nativeOps rfl tail

end I0_387.Source
