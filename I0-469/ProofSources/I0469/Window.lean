module
public import I0469.BeforePort

@[expose] public section
namespace PalomarI0469
open BinaryTape

theorem pushBit_head (bit : Bool) (n : Nat) : (pushBit bit n).testBit 0 = bit := by
  cases bit <;> simp [pushBit, Nat.testBit_zero]

theorem pushBit_tail (bit : Bool) (n : Nat) : pushBit bit n / 2 = n := by
  cases bit <;> simp [pushBit] <;> omega

theorem pushBit_split (n : Nat) : pushBit (n.testBit 0) (n / 2) = n := by
  rw [pushBit, Nat.toNat_testBit]
  simpa [Nat.mod_two_eq_one_iff_testBit_zero] using Nat.div_add_mod n 2

/-- Known cells on either side of the head, nearest first. The scanned cell
is the first cell on the right. -/
structure Window where
  state : Nat
  left : List Bool
  right : List Bool
  deriving DecidableEq

namespace Window

/-- Supply an arbitrary tape outside the known cells. -/
def extend (w : Window) (leftTail rightTail : Nat) : Packed :=
  (w.state, w.left.foldr pushBit leftTail, w.right.foldr pushBit rightTail)

def step (M : TMN) (w : Window) : Option Window := do
  let bit :: rest := w.right | none
  let (write, moveRight, next) ← M w.state bit
  if moveRight then
    return ⟨next, write :: w.left, rest⟩
  else
    let last :: left := w.left | none
    return ⟨next, left, last :: write :: rest⟩

def run (M : TMN) : Nat → Window → Option Window
  | 0, w => some w
  | n + 1, w => (step M w).bind (run M n)

theorem step_extend {M : TMN} {a b : Window} (edge : step M a = some b)
    (l r : Nat) : packedStep M (a.extend l r) = some (b.extend l r) := by
  obtain ⟨q, left, right⟩ := a
  cases right with
  | nil => simp [step] at edge
  | cons bit rest =>
    cases row : M q bit with
    | none => simp [step, row] at edge
    | some action =>
      obtain ⟨write, moveRight, next⟩ := action
      cases moveRight with
      | false =>
        cases left with
        | nil => simp [step, row] at edge
        | cons last left =>
          simp [step, row] at edge
          subst b
          simp only [extend, List.foldr_cons, packedStep, pushBit_head, pushBit_tail, row]
      | true =>
        simp [step, row] at edge
        subst b
        simp only [extend, List.foldr_cons, packedStep, pushBit_head, pushBit_tail, row]

/-- A finite-window replay is valid for every choice of the two outside tape
words, including when the last move lands at the right edge of the window. -/
theorem run_extend {M : TMN} {n : Nat} {a b : Window} (trace : run M n a = some b)
    (l r : Nat) : packedRun M n (a.extend l r) = some (b.extend l r) := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := Option.some.inj trace
    subst b
    rfl
  | succ n ih =>
    cases edge : step M a with
    | none => simp [run, edge] at trace
    | some next =>
      rw [packedRun, step_extend edge, Option.bind_some]
      exact ih (by simpa [run, edge] using trace)

/-- Stop at the first matching window, using at most the supplied moves. -/
def walk (M : TMN) (stop : Window → Bool) : Nat → Window → Option Window
  | 0, w => if stop w then some w else none
  | fuel + 1, w => if stop w then some w else (step M w).bind (walk M stop fuel)

theorem walk_before_port {M : TMN} {stop : Window → Bool} {fuel : Nat} {a b : Window}
    {port : Nat → Bool} (inside : ∀ w, stop w = false → port w.state = false)
    (trace : walk M stop fuel a = some b) (l r : Nat) :
    BeforePort M port (a.extend l r) (b.extend l r) := by
  induction fuel generalizing a with
  | zero =>
    by_cases done : stop a = true
    · have eq : a = b := by simpa [walk, done] using trace
      subst b
      exact .refl _
    · simp [walk, done] at trace
  | succ fuel ih =>
    by_cases done : stop a = true
    · have eq : a = b := by simpa [walk, done] using trace
      subst b
      exact .refl _
    · cases edge : step M a with
      | none => simp [walk, done, edge] at trace
      | some next =>
        have openWindow : stop a = false := Bool.eq_false_iff.mpr done
        exact .step (inside a openWindow) (step_extend edge l r)
          (ih (by simpa [walk, done, edge] using trace))

/-- Interpret a window directly on the normalized list tape. -/
def conf (w : Window) (leftTail rightTail : List Bool) : Conf :=
  zc w.state (w.left ++ leftTail) (w.right ++ rightTail)

theorem step_conf {M : TMN} {a b : Window} (edge : step M a = some b)
    (l r : List Bool) : BinaryTape.step M (a.conf l r) = some (b.conf l r) := by
  obtain ⟨q, left, right⟩ := a
  cases right with
  | nil => simp [step] at edge
  | cons bit rest =>
    cases row : M q bit with
    | none => simp [step, row] at edge
    | some action =>
      obtain ⟨write, moveRight, next⟩ := action
      cases moveRight with
      | false =>
        cases left with
        | nil => simp [step, row] at edge
        | cons last left =>
          simp [step, row] at edge
          subst b
          exact zL row
      | true =>
        simp [step, row] at edge
        subst b
        exact zR row

/-- Replay a finite window in the normalized list semantics. -/
theorem run_conf {M : TMN} {n : Nat} {a b : Window} (trace : run M n a = some b)
    (l r : List Bool) : BinaryTape.run M n (a.conf l r) = some (b.conf l r) := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := Option.some.inj trace
    subst b
    rfl
  | succ n ih =>
    cases edge : step M a with
    | none => simp [run, edge] at trace
    | some next =>
      rw [BinaryTape.run, step_conf edge]
      exact ih (by simpa [run, edge] using trace)

end Window
end PalomarI0469
