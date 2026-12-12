module
public import Turing.Logic.History
public import Turing.Machine.Binary.Transition
public import Turing.SetTheory.Arithmetic.Internal


/-! A binary run is recorded by three function graphs in the membership
structure. They share the model's successor of the final time as their domain,
so the initial square, tape stacks, and number of steps are all internal. -/

@[expose] public section
namespace Turing.SetTheory.Arithmetic
open Turing.Logic.FirstOrder
open Turing.Machine.Binary (Transition)

variable {V : Type u} (E : V → V → Prop)

def TapeMove (read write : Bool) (direction : Turing.Machine.Binary.Direction) (l r l' r' : V) : Prop :=
  ∃ t, BitCons E read t r ∧
    match direction with
    | .right => BitCons E write l l' ∧ r' = t
    | .left => ∃ bit : Bool, ∃ middle,
        BitCons E bit l' l ∧ BitCons E write t middle ∧ BitCons E bit middle r'

theorem move_iff (read write : Bool) (direction : Turing.Machine.Binary.Direction) (next : Nat)
    (s t : Internal.Configuration V) :
    Internal.Move E read write (match direction with | .right => true | .left => false) next s t ↔
      Numeral E next t.state ∧ TapeMove E read write direction s.left s.right t.left t.right := by
  cases direction with
  | right =>
    simp only [Internal.Move, TapeMove, ite_true]
    constructor
    · rintro ⟨tail, readOk, stateOk, rest⟩
      exact ⟨stateOk, tail, readOk, rest⟩
    · rintro ⟨stateOk, tail, readOk, rest⟩
      exact ⟨tail, readOk, stateOk, rest⟩
  | left =>
    simp only [Internal.Move, TapeMove, Bool.false_eq_true, ite_false]
    constructor
    · rintro ⟨tail, readOk, stateOk, left, bit, middle, leftOk, eq, rest⟩
      subst left
      exact ⟨stateOk, tail, readOk, bit, middle, leftOk, rest⟩
    · rintro ⟨stateOk, tail, readOk, bit, middle, leftOk, rest⟩
      exact ⟨tail, readOk, stateOk, t.left, bit, middle, leftOk, rfl, rest⟩

def BinaryStep {Q : Type v} (code : Q → Nat) (table : Transition Q)
    (s t : Internal.Configuration V) : Prop :=
  ∃ q : Q, ∃ b : Bool, ∃ action, table q b = some action ∧ Numeral E (code q) s.state ∧
    Internal.Move E b action.write
      (match action.direction with | .right => true | .left => false) (code action.next) s t

def EdgeAt (step : Internal.Configuration V → Internal.Configuration V → Prop)
    (qs ls rs i j : V) : Prop :=
  ∃ q l r q' l' r', At E qs i q ∧ At E ls i l ∧ At E rs i r ∧
    At E qs j q' ∧ At E ls j l' ∧ At E rs j r' ∧ step ⟨q, l, r⟩ ⟨q', l', r'⟩

/-- The graphs record an initial configuration, a sequence of successful
transitions, and a terminal configuration. The initial predicate can also
refer to the model object chosen as time zero. -/
def HaltingHistory (step : Internal.Configuration V → Internal.Configuration V → Prop)
    (initial : V → Internal.Configuration V → Prop)
    (terminal : Internal.Configuration V → Prop) : Prop :=
  ∃ k dom z qs ls rs, NatObject E k ∧ Succ E k dom ∧ Empty E z ∧
    FunctionOn E qs dom ∧ FunctionOn E ls dom ∧ FunctionOn E rs dom ∧
    (∃ q l r, At E qs z q ∧ At E ls z l ∧ At E rs z r ∧ initial z ⟨q, l, r⟩) ∧
    (∀ i, E i k → ∃ j, Succ E i j ∧ EdgeAt E step qs ls rs i j) ∧
    ∃ q l r, At E qs k q ∧ At E ls k l ∧ At E rs k r ∧ terminal ⟨q, l, r⟩

theorem haltingHistory_congr
    {step : Internal.Configuration V → Internal.Configuration V → Prop}
    {initial initial' : V → Internal.Configuration V → Prop}
    {terminal terminal' : Internal.Configuration V → Prop}
    (starts : ∀ z c, Empty E z → (initial z c ↔ initial' z c))
    (stops : ∀ c, terminal c ↔ terminal' c) :
    HaltingHistory E step initial terminal ↔ HaltingHistory E step initial' terminal' := by
  constructor
  · rintro ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr, beginRun, edges, endRun⟩
    obtain ⟨q, l, r, aq, al, ar, first⟩ := beginRun
    obtain ⟨q', l', r', aq', al', ar', last⟩ := endRun
    exact ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr,
      ⟨q, l, r, aq, al, ar, (starts _ _ hz).mp first⟩, edges,
      ⟨q', l', r', aq', al', ar', (stops _).mp last⟩⟩
  · rintro ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr, beginRun, edges, endRun⟩
    obtain ⟨q, l, r, aq, al, ar, first⟩ := beginRun
    obtain ⟨q', l', r', aq', al', ar', last⟩ := endRun
    exact ⟨k, dom, z, qs, ls, rs, hk, hd, hz, hq, hl, hr,
      ⟨q, l, r, aq, al, ar, (starts _ _ hz).mpr first⟩, edges,
      ⟨q', l', r', aq', al', ar', (stops _).mpr last⟩⟩

end Turing.SetTheory.Arithmetic
