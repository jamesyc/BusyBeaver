module
public import I0469.NativePairing

@[expose] public section
namespace PalomarI0469.NativeStack
open NativeControl NativePairing M6.Source.Cantor

/-- Save the top formula above the previous WFF stack, leaving the
accumulator ready for the next formula. -/
def saved (r : Registers) : Registers := write (write r 1 0) 2 (pair (r 1) (r 2))

structure Push (entry exit : Site) : Prop where
  rows : ∃ pairEntry store, Transfer entry pairEntry 2 6 ∧
    PairLoop pairEntry store 1 6 7 ∧ Transfer store exit 7 2

theorem Push.run {entry exit : Site} (layout : Push entry exit)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers)
    (scratch₁ : r 6 = 0) (scratch₂ : r 7 = 0) : Advances reserve entry r exit (saved r) := by
  obtain ⟨pairEntry, store, takeStack, pairLoop, putStack⟩ := layout.rows
  let lifted := transfer 2 6 r
  let packed := paired 1 6 7 lifted
  have sequence := (takeStack.run (by decide) nonempty r).trans
    ((pairLoop.run (by decide) (by decide) (by decide) nonempty lifted).trans
      (putStack.run (by decide) nonempty packed))
  have output : transfer 7 2 packed = saved r := by
    funext i
    by_cases top : i = 1 <;> by_cases stack : i = 2 <;>
      by_cases first : i = 6 <;> by_cases second : i = 7 <;>
      simp_all [packed, lifted, transfer, paired, saved, write]
  exact output ▸ sequence

/-- Save the current formula, then copy a parameter to the accumulator
while restoring the parameter and clearing the scratch. -/
def emitted (p : Fin 9) (r : Registers) : Registers := write (saved r) 1 (r p)

structure Emit (entry exit : Site) (p : Fin 9) : Prop where
  rows : ∃ copy restore, Push entry copy ∧ Duplicate copy restore p 6 1 ∧ Transfer restore exit 6 p

theorem Emit.run {entry exit : Site} {p : Fin 9} (layout : Emit entry exit p)
    (p₁ : p ≠ 1) (p₂ : p ≠ 2) (p₆ : p ≠ 6) {reserve : List Nat} (nonempty : reserve ≠ [])
    (r : Registers) (scratch₁ : r 6 = 0) (scratch₂ : r 7 = 0) :
    Advances reserve entry r exit (emitted p r) := by
  obtain ⟨copy, restore, push, takeValue, putValue⟩ := layout.rows
  let copied := duplicate p 6 1 (saved r)
  have sequence := (push.run nonempty r scratch₁ scratch₂).trans
    ((takeValue.run p₆ p₁ (by decide) nonempty (saved r)).trans
      (putValue.run p₆.symm nonempty copied))
  have output : transfer 6 p copied = emitted p r := by
    funext i
    by_cases atTop : i = 1 <;> by_cases atScratch : i = 6 <;> by_cases atParam : i = p <;>
      simp_all [copied, duplicate, transfer, saved, emitted, write, p₁.symm, p₆.symm]
  exact output ▸ sequence

end PalomarI0469.NativeStack
