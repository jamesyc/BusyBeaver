/-
Copyright (c) 2026 James Chang

Use of this source code is governed by an MIT-style license that can be
found in the LICENSE file at the root of this repository.

SPDX-License-Identifier: MIT
-/
module
public import Turing.Machine.PartialRun

/-! A binary, two-way-infinite tape. Each side of the head is a stack of
bits encoded little-endian. The omitted high bits of either stack are all
zero. The left stack starts immediately to the left of the head, and the
right stack starts at the head. -/

@[expose] public section
namespace Turing.Machine.Offset

/-- Rows are base-2048 digits, ordered by state and read bit starting
with the least significant digit. Zero means no row. A move is a digit
`1 + 4*q + 2*d + b`, writing bit `b` and entering state `q`.
Direction `d = 1` moves right. -/
structure Table where
  bits : Nat
  deriving DecidableEq, Repr

/-- A digit in the eleven-bit offset encoding. Its type excludes carry into the next row. -/
abbrev Row := Fin 2048

/-- Decode a literal in this format. Other packed formats require their own constructor. -/
def Table.ofBits (bits : Nat) : Table := ⟨bits⟩

/-- Pack bounded rows, with row zero in the least significant position. -/
def Table.ofRows (rows : List Row) : Table :=
  ⟨rows.foldr (fun row rest => row.val + 2048 * rest) 0⟩

structure Config where
  state : Nat
  left : Nat
  right : Nat
  deriving DecidableEq, Repr

def bit (n : Nat) : Bool := n % 2 == 1

def push (b : Bool) (tail : Nat) : Nat := b.toNat + 2 * tail

def digit (table : Table) (index : Nat) : Nat :=
  table.bits / 2048 ^ index % 2048

def row (table : Table) (q : Nat) (read : Bool) : Nat :=
  digit table (2 * q + read.toNat)

/-- Shift-based lookup for finite verifiers that repeatedly read the same literal. -/
def rowFast (table : Table) (q : Nat) (read : Bool) : Nat :=
  (table.bits >>> (11 * (2 * q + read.toNat))) % 2048

theorem rowFast_eq (table : Table) (q : Nat) (read : Bool) :
    rowFast table q read = row table q read := by
  rw [rowFast, row, digit, Nat.shiftRight_eq_div_pow, Nat.pow_mul]

/-- Apply a known transition code to the current tape. -/
def move (code : Nat) (left right : Nat) : Config :=
  if bit (code / 2) then
    ⟨code / 4, push (bit code) left, right / 2⟩
  else
    ⟨code / 4, left / 2, push (bit left) (push (bit code) (right / 2))⟩

def step (table : Table) (c : Config) : Option Config :=
  match row table c.state (bit c.right) with
  | 0 => none
  | code + 1 => some (move code c.left c.right)

def run (table : Table) : Nat → Config → Option Config
  | 0, c => some c
  | k + 1, c => (step table c).bind (run table k)

def blank (state : Nat) : Config := ⟨state, 0, 0⟩

/-- A run halts when it reaches the first configuration with no next move. -/
def Halts (table : Table) (initial : Config) : Prop :=
  ∃ n c, run table n initial = some c ∧ step table c = none


@[simp] theorem bit_push (b : Bool) (tail : Nat) : bit (push b tail) = b := by
  cases b <;> unfold bit push <;> simp <;> omega

@[simp] theorem pop_push (b : Bool) (tail : Nat) : push b tail / 2 = tail := by
  cases b <;> unfold push <;> simp <;> omega

theorem run_eq_advance (table : Table) (n : Nat) (c : Config) :
    run table n c = Turing.PartialRun.advance (step table) c n := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [run, Turing.PartialRun.advance_succ_left]
    cases step table c with
    | none => rfl
    | some d => exact ih d

theorem run_add (table : Table) (m n : Nat) (c : Config) :
    run table (m + n) c = (run table m c).bind (run table n) := by
  change _ = (run table m c).bind (fun d => run table n d)
  simpa only [run_eq_advance] using Turing.PartialRun.advance_append (step table) c m n

theorem run_join {table : Table} {m n total : Nat} {a b c : Config}
    (first : run table m a = some b) (second : run table n b = some c)
    (length : m + n = total) : run table total a = some c := by
  subst total
  rw [run_add, first]
  exact second

theorem run_len_le_terminal {table : Table} {m n : Nat} {initial c d : Config}
    (front : run table m initial = some c) (finish : run table n initial = some d)
    (stop : step table d = none) : m ≤ n :=
  (Turing.PartialRun.remaining_of_halted_run
    (run_eq_advance .. ▸ front) (run_eq_advance .. ▸ finish) stop).1

theorem halts_iff_of_run {table : Table} {m : Nat} {c d : Config}
    (prefixRun : run table m c = some d) : Halts table c ↔ Halts table d := by
  constructor
  · rintro ⟨n, e, visit, stop⟩
    have le := run_len_le_terminal prefixRun visit stop
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [run_add, prefixRun] at visit
    exact ⟨k, e, visit, stop⟩
  · rintro ⟨k, e, visit, stop⟩
    exact ⟨m + k, e, by rw [run_add, prefixRun]; exact visit, stop⟩

/-- Encoding of a nonterminal row in the literal table. -/
def transitionCode (write right : Bool) (next : Nat) : Nat :=
  4 * next + 2 * right.toNat + write.toNat + 1

/-- Construct a nonterminal digit only when all fields fit. The offset makes
`write = right = true, next = 511` unrepresentable even though 511 fits nine bits. -/
def transition (write right : Bool) (next : Nat) : Option Row :=
  if bound : transitionCode write right next < 2048 then
    some ⟨transitionCode write right next, bound⟩
  else none

theorem transition_some_iff {write right : Bool} {next : Nat} {row : Row} :
    transition write right next = some row ↔ row.val = transitionCode write right next := by
  unfold transition
  split
  · simp only [Option.some.injEq]
    constructor
    · intro h; exact congrArg Fin.val h.symm
    · intro h; exact Fin.ext h.symm
  · rename_i tooLarge
    constructor
    · intro impossible; cases impossible
    · intro same; exact (tooLarge (same ▸ row.isLt)).elim

theorem transition_fits {write right : Bool} {next : Nat} {row : Row}
    (encoded : transition write right next = some row) : transitionCode write right next < 2048 := by
  rw [← transition_some_iff.mp encoded]
  exact row.isLt

@[simp] theorem digit_ofRows_zero (first : Row) (rest : List Row) :
    digit (Table.ofRows (first :: rest)) 0 = first.val := by
  simp [digit, Table.ofRows, Nat.add_mod, Nat.mod_eq_of_lt first.isLt]

theorem step_right {table : Table} {q t : Nat} {read write : Bool}
    (edge : row table q read = transitionCode write true t) (l r : Nat) :
    step table ⟨q, l, push read r⟩ = some ⟨t, push write l, r⟩ := by
  simp only [step, bit_push, edge, transitionCode]
  have state : (4 * t + 2 * true.toNat + write.toNat) / 4 = t := by
    cases write <;> simp <;> omega
  have direction : bit ((4 * t + 2 * true.toNat + write.toNat) / 2) = true := by
    cases write <;> simp [bit] <;> omega
  have cell : bit (4 * t + 2 * true.toNat + write.toNat) = write := by
    cases write <;> simp [bit] <;> omega
  simp only [move, direction, ite_true, cell, state, pop_push]

theorem step_left {table : Table} {q t : Nat} {read write : Bool}
    (edge : row table q read = transitionCode write false t) (a : Bool) (l r : Nat) :
    step table ⟨q, push a l, push read r⟩ = some ⟨t, l, push a (push write r)⟩ := by
  simp only [step, bit_push, edge, transitionCode]
  have state : (4 * t + 2 * false.toNat + write.toNat) / 4 = t := by
    cases write <;> simp <;> omega
  have direction : bit ((4 * t + 2 * false.toNat + write.toNat) / 2) = false := by
    cases write <;> simp [bit] <;> omega
  have cell : bit (4 * t + 2 * false.toNat + write.toNat) = write := by
    cases write <;> simp [bit] <;> omega
  simp only [move, direction, Bool.false_eq_true, ite_false, cell, state, bit_push, pop_push]

end Turing.Machine.Offset
