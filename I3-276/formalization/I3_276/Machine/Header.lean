module
public import I3_276.Machine.LocalTrace
@[expose] public section

open I3_276.Shared

open Turing
namespace I3_276.VM.Header
open Turing.Machine.Packed

/-- A positive word encodes finite known bits with a high sentinel. -/
def push (b : Bool) (s : Nat) := 2*s+b.toNat

def bits (s : Nat) : List Atom :=
  if s < 2 then [] else .bit (s%2 == 1) :: bits (s/2)
termination_by s
decreasing_by omega

private theorem bits_push {s : Nat} (h : s ≠ 0) (b : Bool) :
    bits (push b s) = .bit b :: bits s := by
  rw [bits]
  have ge : ¬ push b s < 2 := by cases b <;> simp [push] <;> omega
  rw [if_neg ge]
  congr 1
  · cases b <;> simp [push, Nat.add_mod]
  · congr 1; cases b <;> simp [push] <;> omega

def packBits : List Bool → Nat
  | [] => 1
  | b::bs => push b (packBits bs)

theorem pack_pos (bs) : packBits bs ≠ 0 := by
  induction bs with
  | nil => decide
  | cons b _ ih => simp only [packBits,push]; omega

theorem bits_pack (bs) : bits (packBits bs) = bs.map Turing.Machine.Tape.Atom.bit := by
  induction bs with
  | nil => rw [packBits,bits]; decide
  | cons b _ ih => rw [packBits,bits_push (pack_pos _),ih]; rfl

structure State where
  q : Nat
  dir : Bool
  rear : Nat
  front : Nat
  deriving BEq,DecidableEq

def State.window (s : State) : WordConfig := ⟨s.q,s.dir,bits s.rear,bits s.front⟩

/-- A literal step reads neither of the two opaque tails. -/
def advance (s : State) : Option State :=
  if s.front < 2 || s.rear == 0 || s.q ≥ machine.workingStates then none else
    let row := machine.table.lookup (2 * s.q + s.front % 2)
    let d := row%2 == 1
    let w := row/2%2 == 1
    if d == s.dir then some ⟨row/4,d,push w s.rear,s.front/2⟩
    else some ⟨row/4,d,push w (s.front/2),s.rear⟩

theorem advance_sound {s t} (e : advance s = some t) : symStep s.window = some t.window := by
  rcases s with ⟨q,dir,rear,front⟩
  simp only [advance] at e
  split at e
  · contradiction
  rename_i safe
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq,not_or] at safe
  obtain ⟨⟨known,back⟩,valid⟩ := safe
  have tail : front/2 ≠ 0 := by omega
  have eql : front%2 = (front%2 == 1).toNat := by
    rcases Nat.mod_two_eq_zero_or_one front with h|h <;> simp [h]
  change symStep ⟨q,dir,bits rear,bits front⟩ = _
  rw [bits.eq_def front, if_neg known]
  simp only [symStep, Turing.Machine.Tape.symStep, show q < machine.workingStates from by omega, ↓reduceIte]
  simp only [moveBit, Turing.Machine.Tape.moveBit]
  rw [← eql]
  clear eql
  split at e <;> simp only [Option.some.injEq] at e <;> subst t <;> simp_all [State.window,bits_push]

end I3_276.VM.Header
