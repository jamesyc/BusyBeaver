module
public import I0469.NativeControl
public import M6.Source.Cantor

@[expose] public section
namespace PalomarI0469.NativePairing
open NativeControl M6.Source.Cantor

/-- A positive proof-list header is one more than the Cantor code of its
head and tail. The tail always has a smaller code. -/
theorem tail_lt_header (head tail : Nat) : tail < M6.Source.Cantor.pair head tail + 1 := by
  unfold M6.Source.Cantor.pair
  omega

/-- One pass gathers the two inputs in the first register. If their sum
is positive, the loop moves the decremented sum into the second register,
credits the output once, and repeats. -/
structure PairLoop (entry exit : Site) (a b out : Fin 9) : Prop where
  rows : ∃ test move credit back port,
    Duplicate entry test b a out ∧ Decrement test move exit a ∧
    Transfer move credit a b ∧ Increment credit back out ∧ Jump back entry port

def paired (a b out : Fin 9) (r : Registers) : Registers :=
  write (write (write r a 0) b 0) out (r out + pair (r a) (r b))

/-- The scheduled pairing loop consumes the inputs and adds their Cantor
code to the output. A pass decreases their sum by one. -/
theorem PairLoop.run {entry exit : Site} {a b out : Fin 9} (layout : PairLoop entry exit a b out)
    (ab : a ≠ b) (ao : a ≠ out) (bo : b ≠ out)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve entry r exit (paired a b out r) := by
  obtain ⟨test, move, credit, back, port, gather, guard, moveBack, bump, again⟩ := layout.rows
  generalize total : r a + r b = n
  induction n generalizing r with
  | zero =>
    let filled := duplicate b a out r
    have emptyA : r a = 0 := by omega
    have emptyB : r b = 0 := by omega
    have atA : filled a = 0 := by simp [filled, duplicate, ao, total]
    have same : filled = paired a b out r := by
      funext i
      by_cases hₐ : i = a <;> by_cases hᵦ : i = b <;> by_cases hₒ : i = out <;>
        simp_all [filled, duplicate, paired, write, pair, triangle]
    rw [← same]
    exact (gather.run ab.symm bo ao nonempty r).trans (guard.run_zero nonempty atA)
  | succ n ih =>
    let filled := duplicate b a out r
    let spent := write filled a n
    let moved := transfer a b spent
    let next := write moved out (moved out + 1)
    have atA : filled a = n + 1 := by simp [filled, duplicate, ao, total]
    have atB : filled b = 0 := by simp [filled, duplicate, bo, ab.symm]
    have atOut : filled out = r out + r b := write_at _ _ _
    have beforeOut : moved out = filled out := by simp [moved, spent, transfer, ao.symm, bo.symm]
    have nextA : next a = 0 := by simp [next, moved, transfer, ab, ao]
    have nextB : next b = n := by simp [next, moved, transfer, spent, bo, ab.symm, atB]
    have nextOut : next out = r out + r b + 1 := by simp [next, beforeOut, atOut]
    have sum : next a + next b = n := by simp [nextA, nextB]
    have same : paired a b out next = paired a b out r := by
      funext i
      by_cases atOutput : i = out
      · subst i
        simp only [paired, write_at, nextOut, nextA, nextB, pair, Nat.zero_add, total, triangle]
        omega
      · by_cases atFirst : i = a
        · subst i
          simp [paired, ao, ab]
        · by_cases atSecond : i = b
          · subst i
            simp [paired, bo]
          · simp [paired, next, moved, spent, filled, transfer, duplicate, atOutput, atFirst, atSecond]
    rw [← same]
    exact (gather.run ab.symm bo ao nonempty r).trans ((guard.run_pos nonempty atA).trans
      ((moveBack.run ab nonempty spent).trans ((bump.run nonempty moved).trans
        ((again.run reserve next).trans (ih next sum)))))

end PalomarI0469.NativePairing
