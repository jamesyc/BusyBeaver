module
public import I0469.NativeResolver

@[expose] public section
namespace PalomarI0469.NativeControl
open PalomarI0469.Runtime NativeResolver

/-- Paired decrements compare two counters. If the right counter runs out
first, the marker distinguishes that case after the left counter is drained. -/
structure Compare (entry equal unequal : Site) (x y : Fin 9) : Prop where
  rows : ∃ testY back backPort marker drainX guard drainY miss missPort,
    Decrement entry testY guard x ∧ Decrement testY back marker y ∧ Jump back entry backPort ∧
    Increment marker drainX y ∧ Drain drainX guard x ∧ Decrement guard drainY equal y ∧
    Drain drainY miss y ∧ Jump miss unequal missPort

def clearPair (x y : Fin 9) (r : Registers) : Registers := write (write r x 0) y 0

@[simp] private theorem clear_write_left (x y : Fin 9) (r : Registers) (v : Nat) :
    clearPair x y (write r x v) = clearPair x y r := by simp [clearPair]

@[simp] private theorem clear_write_right {x y : Fin 9} (distinct : x ≠ y) (r : Registers) (v : Nat) :
    clearPair x y (write r y v) = clearPair x y r := by
  unfold clearPair
  rw [write_comm r distinct.symm v 0, write_twice]

/-- The compared counters clear in every case. Only equality enters the
success continuation. -/
theorem Compare.run {entry equal unequal : Site} {x y : Fin 9}
    (layout : Compare entry equal unequal x y) (distinct : x ≠ y)
    {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve entry r (if r x = r y then equal else unequal) (clearPair x y r) := by
  obtain ⟨testY, back, backPort, marker, drainX, guard, drainY, miss, missPort,
    left, right, backRow, bump, drainLeft, testGuard, drainRight, missRow⟩ := layout.rows
  have finish (s : Registers) (zero : s x = 0) : Advances reserve guard s
      (if s y = 0 then equal else unequal) (clearPair x y s) := by
    have same : write s x 0 = s := by simpa only [zero] using write_same s x
    cases amount : s y with
    | zero =>
      have sameY : write s y 0 = s := by simpa only [amount] using write_same s y
      simpa [amount, clearPair, same, sameY] using testGuard.run_zero nonempty amount
    | succ n =>
      have drained := drainRight.run nonempty (write s y n)
      rw [write_twice] at drained
      have path := (testGuard.run_pos nonempty amount).trans
        (drained.trans (missRow.run reserve (write s y 0)))
      simpa [amount, clearPair, same] using path
  generalize amount : r x = n
  induction n generalizing r with
  | zero =>
    have path := (left.run_zero nonempty amount).trans (finish r amount)
    simpa [amount, eq_comm (a := 0)] using path
  | succ n ih =>
    let spent := write r x n
    have other : spent y = r y := write_else r n distinct.symm
    cases balance : r y with
    | zero =>
      have test := (left.run_pos nonempty amount).trans (right.run_zero nonempty (other.trans balance))
      let marked := write spent y (spent y + 1)
      let emptied := write marked x 0
      have failed : emptied y ≠ 0 := by simp [emptied, marked, distinct.symm]
      have continuation := (bump.run nonempty spent).trans
        ((drainLeft.run nonempty marked).trans (finish emptied (write_at marked x 0)))
      have same : clearPair x y emptied = clearPair x y r := by
        simp [emptied, marked, spent, distinct]
      rw [ite_eq_right failed, same] at continuation
      simpa [amount, balance] using test.trans continuation
    | succ m =>
      let both := write spent y m
      have nextX : both x = n := by simp [both, spent, distinct]
      have nextY : both y = m := write_at spent y m
      have path := (left.run_pos nonempty amount).trans ((right.run_pos nonempty (other.trans balance)).trans
        ((backRow.run reserve both).trans (ih both nextX)))
      simpa [amount, balance, nextX, nextY, both, spent, distinct] using path

def comparisonEnds (entry : Site) (x y : Fin 9) : Option (Site × Site) := do
  let (testY, guard) ← decrement entry x
  let (back, marker) ← decrement testY y
  let restart ← jump back continueOne
  let drainX ← increment marker y
  let drainExit ← drainEnd drainX x
  let (drainY, equal) ← decrement guard y
  let miss ← drainEnd drainY y
  let unequal ← jump miss breakOne
  if restart = entry ∧ drainExit = guard then some (equal, unequal) else none

theorem comparison_sound {entry equal unequal : Site} {x y : Fin 9}
    (ok : comparisonEnds entry x y = some (equal, unequal)) : Compare entry equal unequal x y := by
  unfold comparisonEnds at ok
  obtain ⟨⟨testY, guard⟩, left, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨⟨back, marker⟩, right, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨restart, backRow, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨drainX, bump, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨drainExit, drainLeft, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨⟨drainY, yes⟩, testGuard, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨miss, drainRight, tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨no, missRow, tail⟩ := Option.bind_eq_some_iff.mp tail
  by_cases valid : restart = entry ∧ drainExit = guard
  · obtain ⟨rfl, rfl⟩ := valid
    have out : (yes, no) = (equal, unequal) := by simpa using tail
    cases out
    exact ⟨testY, back, continueOne, marker, drainX, _, drainY, miss, breakOne,
      decrement_sound left, decrement_sound right, jump_sound backRow, increment_sound bump,
      drain_sound drainLeft, decrement_sound testGuard, drain_sound drainRight, jump_sound missRow⟩
  · simp [valid] at tail

def discardIfEqual (x y : Fin 9) (r : Registers) : Registers :=
  if r x = r y then write (clearPair x y r) 1 0 else clearPair x y r

@[simp] theorem discardIfEqual_else (x y : Fin 9) (r : Registers) {i : Fin 9} (other : i ≠ 1) :
    discardIfEqual x y r i = clearPair x y r i := by
  unfold discardIfEqual
  split <;> simp [other]

def discardEnd (entry : Site) (x y : Fin 9) : Option Site := do
  let (equal, unequal) ← comparisonEnds entry x y
  let erased ← drainEnd equal 1
  if erased = unequal then some unequal else none

theorem discard_sound {entry exit : Site} {x y : Fin 9} (ok : discardEnd entry x y = some exit)
    (distinct : x ≠ y) {reserve : List Nat} (nonempty : reserve ≠ []) (r : Registers) :
    Advances reserve entry r exit (discardIfEqual x y r) := by
  unfold discardEnd at ok
  obtain ⟨⟨yes, no⟩, cmp, tail⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨erased, drained, tail⟩ := Option.bind_eq_some_iff.mp tail
  by_cases same : erased = no
  · subst erased
    have out : no = exit := by simpa using tail
    subst no
    have compare := (comparison_sound cmp).run distinct nonempty r
    by_cases equal : r x = r y
    · rw [ite_eq_left equal] at compare
      simpa only [discardIfEqual, ite_eq_left equal] using
        compare.trans ((drain_sound drained).run nonempty (clearPair x y r))
    · simpa only [discardIfEqual, ite_eq_right equal] using compare
  · simp [same] at tail

end PalomarI0469.NativeControl
