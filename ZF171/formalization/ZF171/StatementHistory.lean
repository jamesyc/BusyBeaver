module

public import ZF171.StatementTheory
public import ZF171.Table

/-! The published history definitions included in the standalone Challenge. -/

@[expose] public section

namespace ZF171.Logic
open ZF171.Statement.Theory ZF171.Statement.Arithmetic

section
variable {V : Type u} (E : V → V → Prop)

/-- The scanned cell is the low bit of the right-hand stack.
The left-hand stack starts at the left neighbour. -/
def Move (b : Bool) (a : Action (Fin 171)) (l r l' r' : V) : Prop :=
  ∃ t, BitCons E b t r ∧
    match a.direction with
    | .right => BitCons E a.write l l' ∧ r' = t
    | .left => ∃ bit : Bool, ∃ middle,
        BitCons E bit l' l ∧ BitCons E a.write t middle ∧ BitCons E bit middle r'

/-- One successful transition. The state and both half-tapes are model objects. -/
def InternalStep (q l r q' l' r' : V) : Prop :=
  ∃ i : Fin 171, ∃ b : Bool, ∃ a, table i b = some a ∧
    Numeral E i.val q ∧ Numeral E a.next.val q' ∧ Move E b a l r l' r'

/-- Read the three histories at two consecutive times and check the intervening transition. -/
def EdgeAt (qs ls rs i j : V) : Prop :=
  ∃ q l r q' l' r', At E qs i q ∧ At E ls i l ∧ At E rs i r ∧
    At E qs j q' ∧ At E ls j l' ∧ At E rs j r' ∧ InternalStep E q l r q' l' r'

/-- A model-internal blank-tape run ending at state 120 on an even right stack.
Time ranges over the model's natural numbers and all three histories belong to it. -/
def InternalHalts : Prop :=
  ∃ k dom z qs ls rs, NatObject E k ∧ Succ E k dom ∧ ZF171.Statement.Arithmetic.Empty E z ∧
    FunctionOn E qs dom ∧ FunctionOn E ls dom ∧ FunctionOn E rs dom ∧
    At E qs z z ∧ At E ls z z ∧ At E rs z z ∧
    (∀ i, E i k → ∃ j, Succ E i j ∧ EdgeAt E qs ls rs i j) ∧
    ∃ q r t, At E qs k q ∧ At E rs k r ∧ Numeral E 120 q ∧ BitCons E false t r
end

/-- A fixed finite syntax tree accurately describes the run in all first-order ZF models. -/
def RepresentsHalting (H : Formula) : Prop :=
  Closed H ∧ ∀ (V : Type) (E : V → V → Prop), Nonempty V → Model E →
    ∀ s : Nat → V, eval E H s ↔ InternalHalts E

end ZF171.Logic
