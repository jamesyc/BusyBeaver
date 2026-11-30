module
public import I0469.Window

@[expose] public section
namespace PalomarI0469.Decoder
open BinaryTape

/-- A control and the known left tape when the head is at the next unread bit. -/
structure Side where
  state : Nat
  left : List Bool
  deriving DecidableEq

def Side.config (s : Side) (left right : Nat) : Packed :=
  (s.state, s.left.foldr pushBit left, right)

def Side.reveal (s : Side) (bit : Bool) : Window :=
  ⟨s.state, s.left, [bit]⟩

structure Frontier where
  source : Side
  target : Side
  deriving DecidableEq

inductive Reply where
  | exit (actual : Window)
  | more (next : Frontier) (discarded : List Bool)

def waiting (port : Nat → Bool) (w : Window) : Bool :=
  port w.state || w.right.isEmpty

/-- A pair can stop at a shared port, or wait for another bit. Drop older
cells only when both tapes agree on them. -/
def classify (port : Nat → Bool) (a b : Window) : Option Reply :=
  if port a.state then
    if a = b then some (.exit a) else none
  else if port b.state = false ∧ a.right = [] ∧ b.right = [] ∧ a.left.drop 2 = b.left.drop 2 then
    some (.more ⟨⟨a.state, a.left.take 2⟩, ⟨b.state, b.left.take 2⟩⟩ (a.left.drop 2))
  else none

def advance (source target : TMN) (port : Nat → Bool) (fuel : Nat)
    (pair : Frontier) (bit : Bool) : Option Reply := do
  let a ← Window.walk source (waiting port) fuel (pair.source.reveal bit)
  let b ← Window.walk target (waiting port) fuel (pair.target.reveal bit)
  classify port a b

private theorem drop_into_tail (w : Window) (empty : w.right = []) (l r : Nat) :
    w.extend l r = (Side.mk w.state (w.left.take 2)).config ((w.left.drop 2).foldr pushBit l) r := by
  simp only [Window.extend, Side.config, empty, List.foldr_nil, ← List.foldr_append,
    List.take_append_drop]

/-- Soundness of a local comparison. The unread bit is the same on both
machines, and the untouched exterior words are arbitrary. -/
theorem advance_sound {source target : TMN} {port : Nat → Bool} {fuel : Nat}
    {pair : Frontier} {bit : Bool} {reply : Reply}
    (edge : advance source target port fuel pair bit = some reply) (l r : Nat) :
    match reply with
      | .exit actual =>
        port actual.state = true ∧
        BeforePort source port (pair.source.config l (pushBit bit r)) (actual.extend l r) ∧
        BeforePort target port (pair.target.config l (pushBit bit r)) (actual.extend l r)
      | .more next discarded =>
        BeforePort source port (pair.source.config l (pushBit bit r))
          (next.source.config (discarded.foldr pushBit l) r) ∧
        BeforePort target port (pair.target.config l (pushBit bit r))
          (next.target.config (discarded.foldr pushBit l) r) := by
  cases runA : Window.walk source (waiting port) fuel (pair.source.reveal bit) with
  | none => simp [advance, runA] at edge
  | some a =>
    cases runB : Window.walk target (waiting port) fuel (pair.target.reveal bit) with
    | none => simp [advance, runA, runB] at edge
    | some b =>
      simp only [advance, runA, runB] at edge
      change classify port a b = some reply at edge
      have inside (w : Window) (h : waiting port w = false) : port w.state = false := by
        simp only [waiting, Bool.or_eq_false_iff] at h
        exact h.1
      have replayA := Window.walk_before_port inside runA l r
      have replayB := Window.walk_before_port inside runB l r
      change BeforePort source port (pair.source.config l (pushBit bit r)) (a.extend l r) at replayA
      change BeforePort target port (pair.target.config l (pushBit bit r)) (b.extend l r) at replayB
      by_cases atPort : port a.state = true
      · by_cases agree : a = b
        · subst b
          simp [classify, atPort] at edge
          subst reply
          exact ⟨atPort, replayA, replayB⟩
        · simp [classify, atPort, agree] at edge
      · by_cases ready :
          port b.state = false ∧ a.right = [] ∧ b.right = [] ∧ a.left.drop 2 = b.left.drop 2
        · rw [classify, ite_eq_right atPort, ite_eq_left ready] at edge
          cases Option.some.inj edge
          constructor
          · rw [drop_into_tail a ready.2.1 l r] at replayA
            exact replayA
          · rw [drop_into_tail b ready.2.2.1 l r, ← ready.2.2.2] at replayB
            exact replayB
        · simp [classify, atPort, ready] at edge

/-- A finite indexed graph supplies a successor for each waiting edge.
Exit edges already include the common finishing window. -/
def edgeOK {size : Nat} (source target : TMN) (port : Nat → Bool) (rank : Nat → Nat)
    (fuel : Nat) (contexts : Fin size → Frontier) (successor : Fin size → Bool → Nat)
    (i : Fin size) (bit : Bool) : Bool :=
  match advance source target port fuel (contexts i) bit with
  | none => false
  | some (.exit _) => true
  | some (.more next _) =>
    let j := successor i bit
    if h : j < size then
      decide (contexts ⟨j, h⟩ = next ∧ rank next.source.state < rank (contexts i).source.state)
    else false

/-- Local agreement composes on every tape, by induction on the
canonical rank. No enumeration of complete instruction words is needed. -/
theorem route {size : Nat} {source target : TMN} {port : Nat → Bool} {rank : Nat → Nat}
    {fuel : Nat} {contexts : Fin size → Frontier} {successor : Fin size → Bool → Nat}
    (checked : ∀ i bit, edgeOK source target port rank fuel contexts successor i bit = true)
    (i : Fin size) (l r : Nat) :
    ∃ finish, port finish.1 = true ∧
      BeforePort source port ((contexts i).source.config l r) finish ∧
      BeforePort target port ((contexts i).target.config l r) finish := by
  suffices go : ∀ bound (i : Fin size) l r, rank (contexts i).source.state ≤ bound →
      ∃ finish, port finish.1 = true ∧
        BeforePort source port ((contexts i).source.config l r) finish ∧
        BeforePort target port ((contexts i).target.config l r) finish
    from go (rank (contexts i).source.state) i l r (Nat.le_refl _)
  intro bound
  induction bound using Nat.strongRecOn with
  | ind bound ih =>
    intro i l r rankBound
    let bit := r.testBit 0
    have valid := checked i bit
    have read : pushBit bit (r / 2) = r := pushBit_split r
    cases edge : advance source target port fuel (contexts i) bit with
    | none => simp [edgeOK, edge] at valid
    | some reply =>
      have agreement := advance_sound edge l (r / 2)
      cases reply with
      | exit finish =>
        rw [read] at agreement
        exact ⟨finish.extend l (r / 2), agreement⟩
      | more next discarded =>
        have inRange : successor i bit < size := by
          by_cases h : successor i bit < size
          · exact h
          · simp [edgeOK, edge, h] at valid
        let j : Fin size := ⟨successor i bit, inRange⟩
        have link : contexts j = next ∧ rank next.source.state < rank (contexts i).source.state := by
          have check : decide (contexts j = next ∧ rank next.source.state < rank (contexts i).source.state) = true := by
            simpa only [edgeOK, edge, inRange, dite_true, j] using valid
          exact of_decide_eq_true check
        have smaller : rank (contexts j).source.state < bound := by
          rw [link.1]
          exact Nat.lt_of_lt_of_le link.2 rankBound
        obtain ⟨finish, atPort, restA, restB⟩ :=
          ih _ smaller j (discarded.foldr pushBit l) (r / 2) (Nat.le_refl _)
        rw [link.1] at restA restB
        rw [read] at agreement
        exact ⟨finish, atPort, agreement.1.trans restA, agreement.2.trans restB⟩

end PalomarI0469.Decoder
