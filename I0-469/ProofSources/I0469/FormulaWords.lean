module
public import I0469.FormulaMacros

@[expose] public section
namespace PalomarI0469.FormulaWords
open NativeControl FormulaMacros

/-- Lower-case parameter symbols emit their values. Upper-case symbols
increment them, and X, Y, Z clear the corresponding parameter. Digits
and constructor symbols are the other operations used in the two words. -/
def macroSymbol : Char → Option Macro
  | 'a' => some (.param 1)
  | 'b' => some (.param 2)
  | 'c' => some (.param 0)
  | 'A' => some (.bump 1)
  | 'B' => some (.bump 2)
  | 'C' => some (.bump 0)
  | 'X' => some (.clear 1)
  | 'Y' => some (.clear 2)
  | 'Z' => some (.clear 0)
  | 'i' => some (.combine 0)
  | 'm' => some (.combine 1)
  | 'u' => some (.combine 2)
  | 'e' => some (.combine 3)
  | c => if 48 ≤ c.toNat ∧ c.toNat ≤ 57 then some (.literal (c.toNat - 48)) else none

def parse (source : String) : Option (List Macro) := source.toList.mapM macroSymbol

structure Block where
  source : String
  exit : Site

def Block.check (block : Block) (entry : Site) : Option Site :=
  (parse block.source).bind fun ops => resolve ops entry

def Block.ops (block : Block) : List Macro := (parse block.source).getD []

def Checks (entry : Site) : List Block → Prop
  | [] => True
  | b :: bs => b.check entry = some b.exit ∧ Checks b.exit bs

macro "checkFormulaBlocks" : tactic => `(tactic|
  repeat' (first | exact True.intro | refine ⟨by
    first | decide +kernel | fail "Lean could not verify this formula checkpoint", ?_⟩))

def finish (entry : Site) : List Block → Site
  | [] => entry
  | b :: bs => finish b.exit bs

def operations (blocks : List Block) : List Macro := blocks.flatMap Block.ops

theorem checks_append {entry : Site} {left right : List Block} (a : Checks entry left)
    (b : Checks (finish entry left) right) : Checks entry (left ++ right) := by
  induction left generalizing entry with
  | nil => exact b
  | cons block rest ih => exact ⟨a.1, ih a.2 b⟩

theorem checks_split {entry : Site} {blocks : List Block} {atIndex : Nat}
    (first : Checks entry (blocks.take atIndex))
    (last : Checks (finish entry (blocks.take atIndex)) (blocks.drop atIndex)) :
    Checks entry blocks := by
  simpa only [List.take_append_drop] using checks_append first last

/-- Replay uses the same decoder and arithmetic proofs at every block.
Only the word text and the expected control boundary are concrete data. -/
theorem replay {entry : Site} {blocks : List Block} (ok : Checks entry blocks)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) (first : r 6 = 0) (second : r 7 = 0) :
    Advances reserve entry r (finish entry blocks) (run (operations blocks) r) := by
  induction blocks generalizing entry r with
  | nil => exact Advances.refl reserve entry r
  | cons b bs ih =>
    obtain ⟨check, more⟩ := ok
    unfold Block.check at check
    obtain ⟨ops, words, resolved⟩ := Option.bind_eq_some_iff.mp check
    have ops_eq : b.ops = ops := by simp [Block.ops, words]
    have clear := run_keeps_scratch ops r
    have all := (run_resolves resolved nonempty r first second).trans
      (ih more (run ops r) (clear.1.trans first) (clear.2.trans second))
    simpa [operations, ops_eq, finish, FormulaMacros.run_append] using all

end PalomarI0469.FormulaWords
