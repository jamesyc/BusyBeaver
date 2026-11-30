module
public import I0469.Window

@[expose] public section
namespace PalomarI0469.Decoder
open BinaryTape

/-- A canonical decoder reads its instruction pointer rightward. The last
instruction bit selects a runtime action, whose write and move may differ. -/
inductive Path (M : TMN) (rank : Nat → Nat) : Nat → List Bool → Nat → Prop
  | exit {q next : Nat} {read write right : Bool}
      (row : M q read = some (write, right, next)) (port : rank next = 0) :
      Path M rank q [read] next
  | branch {q next port : Nat} {read : Bool} {suffix : List Bool}
      (row : M q read = some (read, true, next)) (internal : 0 < rank next)
      (rest : Path M rank next suffix port) :
      Path M rank q (read :: suffix) port

/-- Positive ranks are decoder controls. A rank-zero target is a runtime
port. Each internal edge preserves the scanned bit and moves right. -/
def rowOK (M : TMN) (rank : Nat → Nat) (q : Nat) (read : Bool) : Bool :=
  match M q read with
  | none => false
  | some (write, right, next) =>
    decide (rank next < rank q) && (rank next == 0 || (write == read && right))

theorem Path.nonempty {M : TMN} {rank : Nat → Nat} {q port : Nat} {word : List Bool}
    (path : Path M rank q word port) : word ≠ [] := by
  cases path <;> simp

/-- The finite paths cover every possible right tape. A path ends on the
first exit and reads at most the rank of its start control. -/
theorem cover {M : TMN} {rank : Nat → Nat}
    (rows : ∀ q, 0 < rank q → ∀ b, rowOK M rank q b = true)
    (q right : Nat) (live : 0 < rank q) :
    ∃ word tail port, right = word.foldr pushBit tail ∧ word.length ≤ rank q ∧
      Path M rank q word port := by
  suffices go : ∀ n q right, 0 < rank q → rank q ≤ n →
      ∃ word tail port, right = word.foldr pushBit tail ∧ word.length ≤ rank q ∧
        Path M rank q word port from go (rank q) q right live (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro q right live bound
    omega
  | succ n ih =>
    intro q right live bound
    let read := right.testBit 0
    have good := rows q live read
    cases hrow : M q read with
    | none => simp only [rowOK, hrow, Bool.false_eq_true] at good
    | some action =>
      obtain ⟨write, direction, next⟩ := action
      simp only [rowOK, hrow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        beq_iff_eq] at good
      have head : pushBit read (right / 2) = right := pushBit_split right
      rcases good.2 with exit | ⟨rfl, rfl⟩
      · exact ⟨[read], right / 2, next, head.symm, live, .exit hrow exit⟩
      · by_cases exit : rank next = 0
        · exact ⟨[read], right / 2, next, head.symm, live, .exit hrow exit⟩
        · have nextLive : 0 < rank next := Nat.pos_of_ne_zero exit
          obtain ⟨suffix, tail, port, tape, length, path⟩ :=
            ih next (right / 2) nextLive (Nat.le_of_lt_succ (Nat.lt_of_lt_of_le good.1 bound))
          have length' : (read :: suffix).length ≤ rank q := by
            simp only [List.length_cons]
            omega
          exact ⟨read :: suffix, tail, port,
            head.symm.trans (congrArg (pushBit read) tape), length',
            .branch hrow nextLive path⟩

/-- The marker supplies a known left cell for the final move. Decoder paths
then replay on their finite windows, independent of both exterior tapes. -/
theorem Path.window {M : TMN} {rank : Nat → Nat} {q port : Nat} {word : List Bool}
    (path : Path M rank q word port) (marker : Bool) (left : List Bool) :
    ∃ finish : Window, Window.run M word.length ⟨q, marker :: left, word⟩ = some finish ∧
      finish.state = port ∧ rank port = 0 := by
  induction path generalizing marker left with
  | @exit q next read write right row port =>
    cases right
    · exact ⟨⟨next, left, [marker, write]⟩, by simp [Window.run, Window.step, row], rfl, port⟩
    · exact ⟨⟨next, write :: marker :: left, []⟩, by simp [Window.run, Window.step, row], rfl, port⟩
  | @branch q next port read suffix row internal rest ih =>
    obtain ⟨finish, replay, state, exit⟩ := ih read (marker :: left)
    exact ⟨finish, by simpa [Window.run, Window.step, row] using replay, state, exit⟩

end PalomarI0469.Decoder
