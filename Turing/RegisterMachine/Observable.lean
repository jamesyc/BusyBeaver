module
public import Turing.RegisterMachine.Basic
public import Std

/-! A deterministic register program after eliminating silent control moves.
An undefined instruction is a decoding failure. Only the halt instruction
is a successful termination. -/
@[expose] public section
namespace Turing.RegisterMachine.Observable

inductive Instr (α : Type) where
  | inc (slot : Nat) (next : α)
  | dec (slot : Nat) (positive zero : α)
  | halt
  deriving Repr, DecidableEq

abbrev Program (α : Type) := α → Option (Instr α)
abbrev Store := Nat → Nat

export Turing.RegisterMachine (write)

inductive Halts (p : Program α) : α → Store → Prop
  | stop {x s} : p x = some .halt → Halts p x s
  | inc {x s r y} : p x = some (.inc r y) →
      Halts p y (write s r (s r + 1)) → Halts p x s
  | pos {x s r y z} : p x = some (.dec r y z) → s r ≠ 0 →
      Halts p y (write s r (s r - 1)) → Halts p x s
  | zero {x s r y z} : p x = some (.dec r y z) → s r = 0 →
      Halts p z s → Halts p x s

/-- The empty successor list is reserved for a matched halt. Both outcomes
of a decrement must be checked, independently of any particular store. -/
def successors (p : Program α) (q : Program β) (x : α × β) : Option (List (α × β)) :=
  match p x.1, q x.2 with
  | some .halt, some .halt => some []
  | some (.inc i a), some (.inc j b) =>
      if i = j then some [(a,b)] else none
  | some (.dec i a a'), some (.dec j b b') =>
      if i = j then some [(a,b),(a',b')] else none
  | _, _ => none

def Closed (p : Program α) (q : Program β) (r : α × β → Prop) :=
  ∀ x, r x → ∃ next, successors p q x = some next ∧ ∀ y ∈ next, r y

private theorem forward {p : Program α} {q : Program β} {r : α × β → Prop}
    (closed : Closed p q r) {a b s} (run : Halts p a s) (start : r (a,b)) : Halts q b s := by
  induction run generalizing b with
  | stop op =>
    obtain ⟨next, ok, _⟩ := closed _ start
    cases h : q b with
    | none => simp [successors, op, h] at ok
    | some instr => cases instr <;> simp_all [successors]; exact .stop h
  | inc op _ ih =>
    obtain ⟨next, ok, related⟩ := closed _ start
    cases h : q b with
    | none => simp [successors, op, h] at ok
    | some instr =>
      cases instr <;> simp [successors, op, h] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact .inc h (ih (related _ (by simp)))
  | pos op nonzero _ ih =>
    obtain ⟨next, ok, related⟩ := closed _ start
    cases h : q b with
    | none => simp [successors, op, h] at ok
    | some instr =>
      cases instr <;> simp [successors, op, h] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact .pos h nonzero (ih (related _ (by simp)))
  | zero op iszero _ ih =>
    obtain ⟨next, ok, related⟩ := closed _ start
    cases h : q b with
    | none => simp [successors, op, h] at ok
    | some instr =>
      cases instr <;> simp [successors, op, h] at ok
      obtain ⟨rfl, rfl⟩ := ok
      exact .zero h iszero (ih (related _ (by simp)))

private theorem successors_swap {p : Program α} {q : Program β} {a b ns}
    (h : successors p q (a,b) = some ns) :
    successors q p (b,a) = some (ns.map Prod.swap) := by
  cases hp : p a <;> cases hq : q b <;> simp [successors, hp, hq] at h ⊢
  rename_i i j
  cases i <;> cases j <;> simp_all
  all_goals rw [← h.2]; rfl

theorem halts_iff {p : Program α} {q : Program β} {r : α × β → Prop}
    (closed : Closed p q r) {a b} (start : r (a,b)) (s : Store) :
    Halts p a s ↔ Halts q b s := by
  refine ⟨fun run => forward closed run start, fun run => ?_⟩
  apply forward (r := fun x => r x.swap) _ run start
  rintro ⟨b,a⟩ ha
  obtain ⟨next, ok, inn⟩ := closed (a,b) ha
  refine ⟨_, successors_swap ok, ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  exact inn x hx

def nextState (op : Instr α) (s : Store) : Option (α × Store) :=
  match op with
  | .halt => none
  | .inc i a => some (a, write s i (s i + 1))
  | .dec i a b => if s i = 0 then some (b,s) else some (a,write s i (s i - 1))

theorem halts_unfold {p : Program α} {x s op} (h : p x = some op) :
    Halts p x s ↔ ∀ y t, nextState op s = some (y,t) → Halts p y t := by
  cases op with
  | halt =>
    exact ⟨fun _ _ _ eq => by contradiction, fun _ => .stop h⟩
  | inc i a =>
    constructor
    · intro run
      cases run <;> simp_all [nextState]
    · intro k; exact .inc h (k _ _ rfl)
  | dec i a b =>
    by_cases z : s i = 0
    · constructor
      · intro run
        cases run <;> simp_all [nextState]
      · intro k; exact .zero h z (k _ _ (by simp [nextState,z]))
    · constructor
      · intro run
        cases run <;> simp_all [nextState]
      · intro k; exact .pos h z (k _ _ (by simp [nextState,z]))

end Turing.RegisterMachine.Observable
